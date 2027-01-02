import Panini.Whole.WordContact
import Panini.Whole.IkChainOrder

/-!
# Optional shortened hiatus on a designated word boundary

Add the 6.1.127 and 6.1.128 grants to WordContact. At this one
junction a regular proposal or a protected form is already available.
Each grant can supply a shortened vowel followed by an unchanged
neighbor. Distinguish the two reasons even where the output agrees.
Following the obligatory reading of 6.1.126 in Certified.Hiatus,
Vedic āṅ retains its nasal long ā. Its plain designation under
1.1.14 does not license a second, oral reading before ṛ or ḷ.
No pluta, Vedic supplements or special 6.1.91 preverb reading.
-/

namespace Panini.Whole.ShortGrant
open Certified WordContact
open TimedIk (Left actual)
open Pragrhya (Form Outcome)

structure Conditions where
  markers : List Sound := []
  fixed : Bool := false

inductive Reason where
  | dissimilar
  | liquid
  deriving DecidableEq, Repr

def ask (w : Form) (n : Next) (c : Conditions) (o : Outcome) : Hiatus.Sakala :=
  let x := if o == .nasalU then nasal .uu else oral (phone w.last)
  let y := oral n.onset
  let site : Hiatus.Site :=
    {c := {x,y,out := .protect (Hiatus.shorten x) y},
     position := w.initial.length, cause := w.initial.length + 1, pragrhya := o != .plain}
  {s := site, rightMarkers := c.markers, fixedCompound := c.fixed}

/-- Test the same independent protection as WordContact.step before
offering the original oral vowel to either shortening rule. -/
def grants (w : Form) (n : Next) (c : Conditions) (o : Outcome) (r : Reason) :=
  !Hiatus.angRun (special w n) && match r with
  | .dissimilar => Hiatus.different (ask w n c o)
  | .liquid => Hiatus.beforeR (ask w n c o)

def Ground (x : Left) (n : Next) (c : Conditions) : Reason → Prop
  | .dissimilar =>
    TimedIk.sameFamily x n.head = false ∧ Sound.s ∉ c.markers ∧ c.fixed = false
  | .liquid => n.head = .«ṛ» ∨ n.head = .«ḷ»

theorem route (w : Form) (n : Next) (c : Conditions) (o : Outcome)
    (x : Left) (h : phone w.last = actual x.vowel) :
    Hiatus.OnRoute (ask w n c o) ↔ o = .plain := by
  have a : Hiatus.AtTrigger (ask w n c o).s := by
    refine ⟨rfl,?_,next_vowel _,rfl⟩
    cases o <;> simp only [ask,h] <;>
      refine ⟨_,rfl,?_⟩ <;> cases x <;> decide
  rw [Hiatus.OnRoute,and_iff_right a,← Hiatus.prior_iff _ a]
  cases o <;> simp [ask,Hiatus.available,nasal,oral]

theorem agrees (x : Left) (z : Initial.Vowel) :
    (¬ Hiatus.Same (oral (actual x.vowel)) (oral (actual z))) ↔
      TimedIk.sameFamily x z = false := by
  rw [← Bool.not_eq_true,TimedIk.family_iff]
  unfold Hiatus.Same
  cases x <;> cases z <;> decide +kernel

theorem liquid_iff (z : Initial.Vowel) :
    (actual z = .p .«ṛ» ∨ actual z = .p .«ḷ») ↔ z = .«ṛ» ∨ z = .«ḷ» := by
  cases z <;> decide

-- connects: Panini.Certified.Hiatus | Panini.Whole.TimedIkReplay | grants_iff | Both shortening tests read the actual following vowel and respect the designation already selected.
theorem grants_iff (w : Form) (n : Next) (c : Conditions) (o : Outcome)
    (x : Left) (h : phone w.last = actual x.vowel) (r : Reason) :
    grants w n c o r = true ↔ o = .plain ∧ Ground x n c r := by
  have ok : Hiatus.Options (ask w n c .plain).s :=
    .inl ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  have ik : Hiatus.Ik (oral (actual x.vowel)) := by
    unfold Hiatus.Ik
    cases x <;> decide
  have ak : Hiatus.Ak (oral (actual x.vowel)) := .inr ik
  have clear : Hiatus.angRun (special w n) = false := by
    rw [← Bool.not_eq_true,special_iff]
    rintro ⟨rfl,_⟩
    cases x <;> contradiction
  simp only [grants,clear,Bool.not_false,Bool.true_and]
  cases r with
  | dissimilar =>
    rw [Hiatus.exactDifferent.iff_spec,Hiatus.DifferentSpec,route w n c o x h]
    apply and_congr_right
    rintro rfl
    rw [and_iff_left ok]
    change (Hiatus.Ik (oral (phone w.last)) ∧
      ¬ Hiatus.Same (oral (phone w.last)) (oral (actual n.head)) ∧
      Sound.s ∉ c.markers ∧ c.fixed = false) ↔ _
    rw [h,and_iff_right ik,agrees]
    rfl
  | liquid =>
    rw [Hiatus.exactBeforeR.iff_spec,Hiatus.BeforeRSpec,route w n c o x h]
    apply and_congr_right
    rintro rfl
    simp only [and_iff_left ok]
    simp [ask,h,Ground,Next.onset,liquid_iff,oral]
    exact fun _ => ak

def reasons (w : Form) (n : Next) (c : Conditions) :=
  if (run w n).any (fun d => d.1 == .plain) then
    [Reason.dissimilar, .liquid].filter (grants w n c .plain)
  else []

theorem enabled (w : Form) (n : Next) :
    (run w n).any (fun d => d.1 == .plain) = true ↔ Entitled w n .plain := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨o,a⟩,e,h⟩
    have eq : o = .plain := beq_iff_eq.mp h
    subst o
    exact ((sound_complete ..).mp e).1
  · intro e
    exact ⟨(.plain,step w n .plain),(sound_complete ..).mpr
      ⟨e,(step_iff w n _ _ e).mp rfl⟩,rfl⟩

-- connects: Panini.Whole.WordContact | Panini.Certified.Hiatus | reasons_iff | A shortening reason survives just when the nine designation clauses admit an ordinary branch and its independent sound and morphological conditions hold.
theorem reasons_iff (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) (r : Reason) :
    r ∈ reasons w n c ↔ Entitled w n .plain ∧ Ground x n c r := by
  have rmem : r ∈ [Reason.dissimilar,.liquid] := by cases r <;> decide
  rw [reasons]
  split
  · rename_i k
    rw [List.mem_filter,grants_iff _ _ _ _ x h, and_iff_right rmem,
      and_iff_right ((enabled ..).mp k),and_iff_right rfl]
  · rename_i k
    simp [mt (enabled ..).mpr k]

def short (w : Form) (n : Next) :=
  join w n [Hiatus.shorten (oral (phone w.last)),oral n.onset]

def result (w : Form) (n : Next) (c : Conditions) :=
  surfaces w n ++ (if reasons w n c = [] then [] else [short w n])

theorem nonempty_iff (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) :
    reasons w n c ≠ [] ↔ Entitled w n .plain ∧ ∃ r, Ground x n c r := by
  constructor
  · intro p
    obtain ⟨r,k⟩ := List.exists_mem_of_ne_nil _ p
    obtain ⟨a,b⟩ := (reasons_iff _ _ _ x h r).mp k
    exact ⟨a,r,b⟩
  · rintro ⟨a,r,b⟩ e
    have d := (reasons_iff _ _ _ x h r).mpr ⟨a,b⟩
    simp [e] at d

theorem surfaces_exact (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) (ys : Phrase) :
    ys ∈ result w n c ↔ Spells w n ys ∨
      (Entitled w n .plain ∧ (∃ r, Ground x n c r) ∧
       ys = join w n [oral (.p x.vowel.base),oral n.onset]) := by
  have eq : short w n = join w n [oral (.p x.vowel.base),oral n.onset] := by
    rw [short,h]
    cases x <;> rfl
  rw [result,List.mem_append,surfaces_iff]
  apply or_congr Iff.rfl
  rw [← and_assoc,← nonempty_iff w n c x h,eq]
  split <;> simp_all

def answers (w : Form) (n : Next) (c : Conditions) :=
  let xs := surfaces w n
  if reasons w n c = [] ∨ short w n ∈ xs then xs else xs ++ [short w n]

theorem vedic_ang (w : Form) (n : Next) (c : Conditions) (h : VedicAng w n) :
    reasons w n c = [] ∧ answers w n c = surfaces w n := by
  have none : reasons w n c = [] := by
    simp [reasons,grants,(special_iff w n).mpr h]
  exact ⟨none,by simp [answers,none]⟩

theorem answers_iff (w : Form) (n : Next) (c : Conditions) (ys : Phrase) :
    ys ∈ answers w n c ↔ ys ∈ result w n c := by
  simp only [answers,result,List.mem_append]
  by_cases e : reasons w n c = []
  · simp [e]
  by_cases k : short w n ∈ surfaces w n
  · simp [e,k]
    rintro rfl
    exact k
  · simp [e,k]

theorem answers_unique (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) : (answers w n c).Nodup := by
  have b := distinct_ik w n x h
  rw [answers]
  split
  · exact b
  · rename_i k
    rw [List.Nodup,List.pairwise_append]
    refine ⟨b,by simp,?_⟩
    intro y hy z hz t
    rw [List.mem_singleton] at hz
    exact k (.inr ((t.trans hz) ▸ hy))

theorem join_eq (w : Form) (n : Next) (a b : Phrase) :
    join w n a = join w n b ↔ a = b := by
  simp [join]

theorem never_edit (w : Form) (n : Next) (x : Left)
    (h : phone w.last = actual x.vowel) (hist : TimedIk.History)
    (p : Ordinary w n (.edit hist)) :
    join w n (hist.emitted.map oral) ≠ short w n := by
  intro eq
  have form := (join_eq ..).mp eq
  obtain ⟨x',z,t,_,_,ok⟩ := p
  have count := IkChain.output_count ok
  have out : hist.emitted = [.p x.vowel.base,n.onset] := by
    have k := congrArg (List.map Hiatus.Letter.value) form
    rw [h] at k
    simp [List.map_map,Function.comp_def,Hiatus.shorten,Hiatus.base,oral,TimedIk.sound] at k
    have j := congrArg (List.map (fun p => p.getD (.p .a))) k
    simpa [List.map_map,Function.comp_def] using j
  rw [out] at count
  have v := IkChain.vowel n.head
  have b : (Batch.B126.Phone.p x.vowel.base).vowel = true := by cases x <;> decide
  simp [IkChain.vowels,List.countP_cons,b,Next.onset,v] at count

theorem overlap (w : Form) (n : Next) (x : Left)
    (h : phone w.last = actual x.vowel) (e : Entitled w n .plain) :
    short w n ∈ surfaces w n ↔ w = .un ∧ n = .iti false := by
  constructor
  · intro m
    obtain ⟨o,a,mid,f,p,t,eq⟩ := (surfaces_iff ..).mp m
    have un (p : w = .un ∧ n.context = .nonVedicIti) :
        w = .un ∧ n = .iti false := ⟨p.1,(before_iti _).mp p.2⟩
    cases o with
    | plain =>
      rcases p with ⟨⟨ang,_⟩,_⟩|⟨_,ord⟩
      · rw [ang] at h
        cases x <;> contradiction
      · cases a with
        | hold => exact False.elim ord
        | pending => contradiction
        | edit hist =>
          cases t
          exact (never_edit _ _ _ h hist ord eq).elim
    | nasalU => exact un (Pragrhya.mem_outcomes_iff.mp ((outcome_iff ..).mpr f))
    | marked =>
      have a := Pragrhya.mem_outcomes_iff.mp ((outcome_iff ..).mpr e)
      have b := Pragrhya.mem_outcomes_iff.mp ((outcome_iff ..).mpr f)
      rcases a with no|voc|k
      · exact (no b).elim
      · rw [voc.2.1] at h
        cases x <;> contradiction
      · exact un k
  · rintro ⟨rfl,rfl⟩
    rw [un_iti.1]
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem collision (w : Form) (n : Next) (c : Conditions)
    (x : Left) (h : phone w.last = actual x.vowel) :
    (reasons w n c ≠ [] ∧ short w n ∈ surfaces w n) ↔
      w = .un ∧ n = .iti false ∧ Sound.s ∉ c.markers ∧ c.fixed = false := by
  rw [nonempty_iff w n c x h]
  constructor
  · rintro ⟨⟨e,r,k⟩,m⟩
    obtain ⟨rfl,rfl⟩ := (overlap _ _ _ h e).mp m
    cases r with
    | dissimilar => exact ⟨rfl,rfl,k.2⟩
    | liquid => simp [Ground, Next.head] at k
  · rintro ⟨rfl,rfl,u,v⟩
    have e : Entitled .un (.iti false) .plain := (outcome_iff ..).mp (by decide)
    have b : TimedIk.sameFamily x (Next.iti false).head = false := by
      cases x <;> first | contradiction | decide
    exact ⟨⟨e,.dissimilar,b,u,v⟩,(overlap _ _ _ h e).mpr ⟨rfl,rfl⟩⟩

theorem duplicate_reason :
    let w : Form := .word [] .longI {}
    let n : Next := .other .«ṛ» [] false
    reasons w n {} = [.dissimilar,.liquid] ∧
    (answers w n {}).length = 2 ∧
    reasons w n {fixed := true} = [.liquid] ∧
    answers w n {} = answers w n {fixed := true} := by decide +kernel

theorem protected_or_optional :
    reasons .un (.iti false) {} = [.dissimilar] ∧
    (result .un (.iti false) {}).length = 4 ∧
    answers .un (.iti false) {} = surfaces .un (.iti false) ∧
    reasons .un (.iti true) {} = [] := by decide +kernel

/-- Compare the same ṛṣi in both registers. Outside Vedic usage
the ordinary grade remains pending for another pass. -/
theorem ang_liquids :
    let rsi (v : Bool) : Next := .other .«ṛ» [.p .«ṣ»,.p .i] v
    reasons .ang (rsi true) {} = [] ∧
    answers .ang (rsi true) {} =
      [[nasal .aa,oral (.p .«ṛ»),oral (.p .«ṣ»),oral (.p .i)]] ∧
    answers .ang (.other .«ḷ» [] true) {} = [[nasal .aa,oral (.p .«ḷ»)]] ∧
    run .ang (rsi false) = [(.plain,.pending)] ∧
    reasons .ang (rsi false) {} = [.liquid] ∧
    answers .ang (rsi false) {} =
      [[oral (.p .a),oral (.p .«ṛ»),oral (.p .«ṣ»),oral (.p .i)]] := by decide

end Panini.Whole.ShortGrant
