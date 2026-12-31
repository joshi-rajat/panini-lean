import Panini.Certified.Opening
import Panini.Certified.Hiatus
import Panini.Whole.IkChainSites

/-!
# Decide designation before editing a word boundary

The first word is analyzed, with markers already removed. Read the
second word from an identified iti or a different vowel-initial word.
Use the project reading of the ordinary dual. Resolve optionality
once per outcome, even if more than one clause supplies the outcome.
-/

namespace Panini.Whole.WordContact
open Certified Pragrhya

inductive Next where
  | iti (vedic : Bool)
  | other (head : Initial.Vowel) (rest : Batch.B126.Form) (vedic : Bool)

def Next.head : Next → Initial.Vowel
  | .iti _ => .i
  | .other z _ _ => z

def Next.tail : Next → Batch.B126.Form
  | .iti _ => [.p .t,.p .i]
  | .other _ xs _ => xs

def Next.vedic : Next → Bool
  | .iti v | .other _ _ v => v

def Next.context : Next → Following
  | .iti false => .nonVedicIti
  | .iti true => .vedicIti
  | .other .. => .other

def Next.onset (n : Next) := TimedIk.actual n.head

def clause (w : Form) (n : Next) (o : Outcome) (r : Rule) :=
  Opening.licensed r ⟨w,n.context,o⟩

def Condition (w : Form) (n : Next) (o : Outcome) (r : Rule) :=
  Opening.meaning r ⟨w,n.context,o⟩

theorem clause_iff (w : Form) (n : Next) (o : Outcome) (r : Rule) :
    clause w n o r = true ↔ Condition w n o r := by
  unfold clause Condition
  cases r
  · have k := Opening.exactDual.iff_spec ⟨w,[],o⟩
    have h : Opening.licensed .dual ⟨w,n.context,o⟩ =
        Opening.regularDual ⟨w,[],o⟩ := by
      apply Bool.eq_iff_iff.mpr
      rw [Opening.regularDual,Opening.effect,Opening.effect]
      rfl
    rw [h,k]
    simp [Opening.meaning,Ground,Opening.regularDualSpec,and_assoc]
  · exact Opening.exactAdas.iff_spec _
  · exact Opening.exactShe.iff_spec _
  · exact Opening.exactSingle.iff_spec _
  · exact Opening.exactParticleO.iff_spec _
  · exact Opening.exactVocativeO.iff_spec _
  · exact Opening.exactUn.iff_spec _
  · exact Opening.exactNasalU.iff_spec _
  · exact Opening.exactLocative.iff_spec _

def Entitled (w : Form) (n : Next) (o : Outcome) :=
  (o = .plain ∧ ¬ ∃ r, Ground w n.context r) ∨ ∃ r, Condition w n o r

theorem outcome_iff (w : Form) (n : Next) (o : Outcome) :
    o ∈ outcomes w n.context ↔ Entitled w n o := by
  have a := Opening.combine ⟨w,n.context,o⟩
  change o ∈ outcomes w n.context ↔
    (o = .plain ∧ triggers w n.context = []) ∨ ∃ r, clause w n o r = true at a
  simpa only [Entitled,triggers_empty_iff,clause_iff] using a

def phone : Phone → Batch.B126.Phone
  | .listed src => .p src
  | .longA => .aa | .longI => .ii | .longU => .uu | .longR => .rr

theorem vowel (p : Phone) (h : Pragrhya.Vowel p) :
    (phone p).radical ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by
  have eq : (phone p).radical = p.base := by cases p <;> rfl
  rw [eq,← decode_aC]
  exact h

def oral (p : Batch.B126.Phone) : Hiatus.Letter := {value := some p}
def nasal (p : Batch.B126.Phone) : Hiatus.Letter := {value := some p, nasal := true}

theorem next_vowel (n : Next) : Hiatus.Vowel (oral n.onset) := by
  refine ⟨_,rfl,?_⟩
  rw [Next.onset, TimedIk.sound, ← decode_aC]
  exact Initial.base_mem_aC n.head

def special (w : Form) (n : Next) : Hiatus.Ang :=
  let x := oral (phone w.last)
  let y := oral n.onset
  ⟨{x,y,out := .protect (nasal (phone w.last)) y},
   if w = .ang then "āṅ" else "",n.vedic⟩

def VedicAng (w : Form) (n : Next) := w = .ang ∧ n.vedic = true

theorem special_iff (w : Form) (n : Next) :
    Hiatus.angRun (special w n) = true ↔ VedicAng w n := by
  rw [Hiatus.exactAng.iff_spec]
  constructor
  · intro h
    refine ⟨?_,h.2.1⟩
    have key : (if w = .ang then "āṅ" else "") = "āṅ" := h.2.2.1
    split at key
    · assumption
    · contradiction
  · rintro ⟨rfl,e⟩
    exact ⟨rfl,e,rfl,rfl,next_vowel n,_,rfl,rfl,rfl,rfl,rfl⟩

def keep (w : Form) (n : Next) (x : Hiatus.Letter) : Hiatus.Site :=
  {c := Hiatus.hold x (oral n.onset), position := w.initial.length,
   cause := w.initial.length+1, pragrhya := true}

theorem preserved (w : Form) (n : Next) (x : Hiatus.Letter) (hx : Hiatus.Vowel x) :
    Hiatus.protection (keep w n x) = true := by
  rw [Hiatus.exactProtection.iff_spec]
  exact ⟨⟨rfl,hx,next_vowel n,rfl⟩,.inl rfl,rfl⟩

-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | marked_kept | Every independently licensed marked word ends in a vowel protected at this actual following position.
theorem marked_kept (w : Form) (n : Next) (e : Entitled w n .marked) :
    Hiatus.protection (keep w n (oral (phone w.last))) = true := by
  exact preserved _ _ _ ⟨_,rfl,vowel _ (marked_vowel ((outcome_iff ..).mpr e))⟩

/-- Pending means the next operation belongs to a different part
of the grammar. It does not assert that the sounds stay unchanged. -/
inductive Action where
  | hold (last : Hiatus.Letter)
  | edit (history : TimedIk.History)
  | pending
  deriving DecidableEq

def regular (w : Form) (n : Next) : Action :=
  match IkChain.offer? (phone w.last) n.onset with
  | some h => .edit h
  | none => .pending

def Ordinary (w : Form) (n : Next) : Action → Prop
  | .edit h => IkChain.Proposal (phone w.last) n.onset h
  | .pending => ¬ ∃ h, IkChain.Proposal (phone w.last) n.onset h
  | .hold _ => False

theorem regular_iff (w : Form) (n : Next) (a : Action) :
    regular w n = a ↔ Ordinary w n a := by
  cases a <;> simp only [regular,Ordinary,← IkChain.offer_iff] <;>
    cases IkChain.offer? (phone w.last) n.onset <;> simp [eq_comm]

def step (w : Form) (n : Next) : Outcome → Action
  | .marked =>
    let x := oral (phone w.last)
    if Hiatus.protection (keep w n x) then .hold x else .pending
  | .nasalU =>
    let x := nasal .uu
    if Hiatus.protection (keep w n x) then .hold x else .pending
  | .plain =>
    if Hiatus.angRun (special w n) then .hold (nasal .aa) else regular w n

def Permitted (w : Form) (n : Next) (a : Action) : Outcome → Prop
  | .marked => a = .hold (oral (phone w.last))
  | .nasalU => a = .hold (nasal .uu)
  | .plain => (VedicAng w n ∧ a = .hold (nasal .aa)) ∨
      (¬ VedicAng w n ∧ Ordinary w n a)

theorem step_iff (w : Form) (n : Next) (a : Action) (o : Outcome)
    (e : Entitled w n o) : step w n o = a ↔ Permitted w n a o := by
  cases o with
  | marked => simp [step,marked_kept w n e,Permitted,eq_comm]
  | nasalU =>
    have hx : Hiatus.Vowel (nasal .uu) := ⟨_,rfl,by decide⟩
    simp [step,preserved w n _ hx,Permitted,eq_comm]
  | plain =>
    simp only [step,Permitted,← special_iff]
    split
    · rename_i h
      simp [h,eq_comm]
    · rename_i h
      simp [h,regular_iff]

abbrev Decision := Outcome × Action

def run (w : Form) (n : Next) : List Decision :=
  (outcomes w n.context).map fun o => (o, step w n o)

-- connects: Panini.Whole.IkChainSites | Panini.Certified.Hiatus | sound_complete | At a close boundary designation and Vedic protection precede the competition between glide and contraction.
theorem sound_complete (w : Form) (n : Next) (o : Outcome) (a : Action) :
    (o,a) ∈ run w n ↔ Entitled w n o ∧ Permitted w n a o := by
  simp only [run,List.mem_map,Prod.mk.injEq,outcome_iff]
  constructor
  · rintro ⟨_,h,rfl,k⟩
    exact ⟨h,(step_iff _ _ _ _ h).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨_,h,rfl,(step_iff _ _ _ _ h).mpr k⟩

theorem bound (w : Form) (n : Next) :
    1 ≤ (run w n).length ∧ (run w n).length ≤ 3 := by
  simpa only [run,List.length_map] using outcomes_bound w n.context

theorem no_duplicates (w : Form) (n : Next) : (run w n).Nodup := by
  rw [run,List.Nodup,List.pairwise_map]
  exact (outcomes_nodup w n.context).imp fun ne e => ne (Prod.mk.inj e).1

theorem pending_iff (w : Form) (n : Next) (o : Outcome) :
    (o, .pending) ∈ run w n ↔
    o = .plain ∧ Entitled w n .plain ∧ ¬ VedicAng w n ∧
      ¬ ∃ h, IkChain.Proposal (phone w.last) n.onset h := by
  rw [sound_complete]
  cases o <;> simp [Permitted,Ordinary]

/-- Every possible outcome has a realized boundary for an ik final.
The input need not carry a guarantee that the word is protected. -/
-- connects: Panini.Whole.IkChainSites | Panini.Whole.TimedIkChoice | no_pending_ik | A timed change exists at an unprotected ik final before every next vowel.
theorem no_pending_ik (w : Form) (n : Next) (x : TimedIk.Left)
    (hx : phone w.last = TimedIk.actual x.vowel) (o : Outcome) :
    (o, .pending) ∉ run w n := by
  intro e
  apply ((pending_iff ..).mp e).2.2.2
  let t := IkChain.clockFor x
  have on : TimedIk.Touch t x := by simp [t,TimedIk.Touch,IkChain.clockFor,TimedIk.ticks]
  obtain ⟨d,u,p⟩ := (TimedIk.total t x n.head).mpr on
  exact ⟨⟨TimedIk.winning x,d,u⟩,x,n.head,t,hx,rfl,(TimedIk.offer ..).mpr rfl,
    p,TimedIk.decides p⟩

abbrev Phrase := List Hiatus.Letter

def span (n : Next) : Action → Option Phrase
  | .hold x => some [x,oral n.onset]
  | .edit h => some (h.emitted.map oral)
  | .pending => none

def join (w : Form) (n : Next) (mid : Phrase) :=
  w.initial.map (oral ∘ phone) ++ mid ++ n.tail.map oral

def surfaces (w : Form) (n : Next) : List Phrase :=
  (run w n).filterMap fun d => (span n d.2).map (join w n)

def Spells (w : Form) (n : Next) (ys : Phrase) :=
  ∃ o a mid, Entitled w n o ∧ Permitted w n a o ∧
    span n a = some mid ∧ join w n mid = ys

theorem surfaces_iff (w : Form) (n : Next) (ys : Phrase) :
    ys ∈ surfaces w n ↔ Spells w n ys := by
  have existsMid (m : Option Phrase) : m.map (join w n) = some ys ↔
      ∃ mid, m = some mid ∧ join w n mid = ys := by cases m <;> simp
  simp only [surfaces,List.mem_filterMap,Prod.exists,existsMid,
    sound_complete,Spells]
  constructor
  · rintro ⟨o,a,⟨e,p⟩,mid,h,rfl⟩
    exact ⟨_,_,_,e,p,h,rfl⟩
  · rintro ⟨o,a,mid,e,p,h,rfl⟩
    exact ⟨_,_,⟨e,p⟩,_,h,rfl⟩

theorem realized_ik (w : Form) (n : Next) (x : TimedIk.Left)
    (hx : phone w.last = TimedIk.actual x.vowel) (o : Outcome) (e : Entitled w n o) :
    ∃ a mid, Permitted w n a o ∧ span n a = some mid ∧ join w n mid ∈ surfaces w n := by
  have p := (step_iff w n (step w n o) o e).mp rfl
  have complete (a : Action) (mid : Phrase) (k : Permitted w n a o)
      (h : span n a = some mid) : join w n mid ∈ surfaces w n :=
    (surfaces_iff ..).mpr ⟨o,a,mid,e,k,h,rfl⟩
  cases h : step w n o with
  | hold a =>
    rw [h] at p
    exact ⟨_,_,p,rfl,complete _ _ p rfl⟩
  | edit k =>
    rw [h] at p
    exact ⟨_,_,p,rfl,complete _ _ p rfl⟩
  | pending =>
    rw [h] at p
    exact (no_pending_ik w n x hx o ((sound_complete ..).mpr ⟨e,p⟩)).elim

def iti : Phrase := [oral (.p .i),oral (.p .t),oral (.p .i)]

set_option maxHeartbeats 1000000 in
theorem un_iti :
    surfaces .un (.iti false) =
      [oral (.p .v) :: iti, oral (.p .u) :: iti, nasal .uu :: iti] ∧
    surfaces .un (.iti true) = [oral (.p .u) :: iti] ∧
    surfaces (.particle [] (.listed .u)) (.iti false) = [oral (.p .u) :: iti] := by
  decide +kernel

theorem before_iti (n : Next) : n.context = .nonVedicIti ↔ n = .iti false := by
  cases n with
  | iti v => cases v <;> simp [Next.context]
  | other => simp [Next.context]

/-- The only input with two or more *realized* outputs here is uñ
before non-Vedic iti. In particular the ordinary branch of vocative
o must go to a different rule family. -/
theorem alternatives (w : Form) (n : Next) :
    2 ≤ (surfaces w n).length ↔ w = .un ∧ n = .iti false := by
  by_cases k : w = .un ∧ n.context = .nonVedicIti
  · obtain ⟨rfl,h⟩ := k
    rw [(before_iti _).mp h,un_iti.1]
    simp
  have one (o : Outcome) (e : outcomes w n.context = [o]) :
      (surfaces w n).length ≤ 1 := by
    simp only [surfaces,run,e,List.map_cons,List.map_nil]
    exact List.length_filterMap_le _ _
  have bound : (surfaces w n).length ≤ 1 := by
    by_cases g : w.analysis.ending = .sambuddhi ∧ w.last = .listed .o ∧
        n.context = .nonVedicIti
    · have skip : step w n .plain = .pending := by
        have a : ¬ VedicAng w n := by
          rintro ⟨rfl,_⟩
          exact (by decide : Form.ang.last ≠ .listed .o) g.2.1
        rw [step,if_neg (mt (special_iff ..).mp a)]
        simp [regular,g.2.1,phone,IkChain.offer?,IkChain.left?]
      have e : outcomes w n.context = [.plain,.marked] := by
        rw [outcomes_shape,if_neg k,if_pos g]
      simp only [surfaces,run,e,List.map_cons,List.map_nil,skip]
      simp only [List.filterMap_cons,show span n (.pending) = none from rfl,Option.map_none]
      cases span n (step w n .marked) <;> simp
    · have e := outcomes_shape w n.context
      rw [if_neg k,if_neg g] at e
      split at e <;> exact one _ e
  rw [← before_iti]
  exact iff_of_false (by omega) k

theorem ik_count (w : Form) (n : Next) (x : TimedIk.Left)
    (hx : phone w.last = TimedIk.actual x.vowel) :
    (surfaces w n).length =
      if w = .un ∧ n.context = .nonVedicIti then 3 else 1 := by
  split
  · next h =>
      obtain ⟨rfl,e⟩ := h
      rw [(before_iti _).mp e,un_iti.1]
      rfl
  · next h =>
      have upper : ¬ 2 ≤ (surfaces w n).length := by
        rw [alternatives,← before_iti]
        exact h
      have pos := (outcomes_bound w n.context).1
      obtain ⟨o,mem⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
      obtain ⟨a,mid,_,_,yes⟩ := realized_ik w n x hx o ((outcome_iff ..).mp mem)
      have lb := List.length_pos_of_mem yes
      omega

theorem distinct_ik (w : Form) (n : Next) (x : TimedIk.Left)
    (hx : phone w.last = TimedIk.actual x.vowel) : (surfaces w n).Nodup := by
  have eq := ik_count w n x hx
  split at eq
  · next h =>
      obtain ⟨rfl,e⟩ := h
      rw [(before_iti _).mp e,un_iti.1]
      decide +kernel
  · obtain ⟨ys,t⟩ := List.length_eq_one_iff.mp eq
    rw [t]
    simp

end Panini.Whole.WordContact
