import Panini.Whole.VowelScope
import Panini.Whole.FinalCluster
import Panini.Whole.Nominal
import Panini.Certified.SibilantLimits
import Panini.Certified.FirstMembers

/-!
# A surviving r at the next word

VowelScope supplies the actual kartṛ or hartṛ stem, including its grade
and the second, unchanged ṛ. Its two niṣṭhā alternatives fail at the
oblique junction. Use FinalCluster before its pausal step. Loss of s in
-urs exposes the plain r for 8.3.14. A second r causes another loss and
the surviving r of the right word conditions lengthening of the left u.
Before m there is no second loss or visarga. The entire right word comes
from Nominal, including any pause alternative at its own right edge.

The two inputs are separately analysed adjacent words in saṃhitā. Case
assignment and lexical interpretation are upstream. As in VowelScope
the calendar qualifies only the participles. Take only the simple aniṭ
agent nouns, ordinary ablative or genitive singular, and a regular
masculine or neuter short-a noun beginning in r or m. No compound, pitch,
further sentence sandhi, or claim of attestation for every combination.
The two words are printed together. LongStem treats plural genitives,
PitchControl the instrumental, FinalCluster the pause, and DentalJoin a
different pair of consonants. None passes this exposed r across the cut.

Kāśikā on the agent nouns, the -ur merger with s loss, and ro ri.
Nyāsa on 8.3.14 includes both kinds of r. On 6.3.111 the survivor must
condition the deletion. Numbering here follows the project and the
Kāśikā headings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

namespace Panini.Whole.LastWord
open Batch Certified
open B126 (Form Phone)

structure Input where
  source : VowelScope.Input
  cas : B063.Case
  count : Nat
  right : Nominal.Request
  joined : Bool := true

def Oblique (x : Input) := x.count = 1 ∧ (x.cas = .abl ∨ x.cas = .gen)

def Agent (x : Input) :=
  x.source.gap = [] ∧ x.source.role = .agent ∧ Oblique x

def front (x : Input) : Form := [.p (VowelScope.onset x.source.root),.p .a,.p .r,.p .t]

def noun (x : Input) : VowelScope.Result :=
  ([VowelScope.onset x.source.root,.a,.r,.t,.«ṛ»],.guru)

/-- Split only the generated word. The empty input has a nonvocalic
fallback and can never pass the oblique test. -/
def request (x : Input) (o : VowelScope.Result) : FinalCluster.Request :=
  ⟨o.1.dropLast.map Phone.p,.p (o.1.getLast?.getD .t),x.cas,x.count⟩

-- connects: Panini.Whole.VowelScope | Panini.Whole.FinalCluster | admissible | Among all licensed stems only the agent noun's untouched second ṛ admits the singular oblique ending.
theorem admissible (x : Input) (o : VowelScope.Result) (h : o ∈ VowelScope.run x.source) :
    FinalCluster.eligible (request x o) = true ↔ Oblique x ∧ o.2 = .guru := by
  rw [FinalCluster.eligible_iff]
  obtain ⟨_,⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := (VowelScope.complete ..).mp h
  · change (_ ∧ _ ∧ Phone.p .«ṛ» = .p .«ṛ») ↔ Oblique x ∧ B013.Weight.guru = .guru
    simp [Oblique,request]
  · change (_ ∧ _ ∧ Phone.p .a = .p .«ṛ») ↔ Oblique x ∧ B013.Weight.laghu = .guru
    simp
  · change (_ ∧ _ ∧ Phone.p .t = .p .«ṛ») ↔ Oblique x ∧ B013.Weight.laghu = .guru
    simp

theorem obstruction (x : Input) (o : VowelScope.Result)
    (h : o ∈ VowelScope.run x.source) (p : o.2 = .laghu) :
    ¬ FinalCluster.Accepted (request x o) := by
  rw [← FinalCluster.eligible_iff,admissible x o h,p]
  simp

def candidates (x : Input) :=
  (VowelScope.run x.source).filter fun o => FinalCluster.eligible (request x o)

theorem candidates_iff (x : Input) (o : VowelScope.Result) :
    o ∈ candidates x ↔ Agent x ∧ o = noun x := by
  rw [candidates,List.mem_filter]
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨a,w⟩ := (admissible x o h).mp k
    obtain ⟨d,⟨r,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ := (VowelScope.complete ..).mp h
    · exact ⟨⟨d,r,a⟩,rfl⟩
    · contradiction
    · contradiction
  · rintro ⟨⟨d,r,a⟩,rfl⟩
    have h := (VowelScope.complete x.source (noun x)).mpr ⟨d,.inl ⟨r,rfl⟩⟩
    exact ⟨h,(admissible x _ h).mpr ⟨a,rfl⟩⟩

def raw (p : Form) : FinalCluster.Word := ⟨p ++ [.p .u,.p .r,.p .s],none⟩
def surviving (p : Form) : Form := p ++ [.p .u,.p .r]

/-- Extract the pre-pausal intermediate of the earlier witness and use
the one-result bound to identify the entire cluster computation. -/
theorem reduced (p : Form) :
    FinalCluster.run (raw p) = [(FinalCluster.obliqueTrace p,surviving p)] := by
  let r : FinalCluster.Request := ⟨p,.p .«ṛ»,.gen,1⟩
  obtain ⟨_,w,d,_⟩ := FinalCluster.oblique_witness r ⟨rfl,.inr rfl,rfl⟩
  obtain ⟨z,real,written⟩ := d.2.2.2
  rw [FinalCluster.realization_iff] at real
  subst z
  have hw : w = surviving p := by
    change w = (p ++ [.p .u]) ++ [.p .r] at written
    simpa [surviving] using written
  rw [hw] at d
  have h : (FinalCluster.obliqueTrace p,surviving p) ∈ FinalCluster.run (raw p) :=
    (FinalCluster.exact ..).mpr d
  have n := FinalCluster.bound (raw p)
  cases e : FinalCluster.run (raw p) with
  | nil => simp [e] at h
  | cons a l =>
    have hl : l = [] := by simpa [e] using n
    simp only [e,hl,List.mem_singleton] at h
    rw [hl,h]

abbrev LeftTrace := VowelScope.Result × FinalCluster.Trace

/-- All retained stems are equal by candidates_iff. Taking the head
therefore preserves every possible history in this fragment. -/
def left (x : Input) : List (LeftTrace × Form) :=
  match (candidates x).head? with
  | none => []
  | some o =>
    (FinalCluster.run (FinalCluster.exposed (request x o))).map fun a => ((o,a.1),a.2)

def trace (x : Input) : LeftTrace := (noun x,FinalCluster.obliqueTrace (front x))

theorem left_eq (x : Input) (a : Agent x) :
    left x = [(trace x,surviving (front x))] := by
  have mem := (candidates_iff x _).mpr ⟨a,rfl⟩
  unfold left
  cases e : candidates x with
  | nil => simp [e] at mem
  | cons o os =>
    have h := ((candidates_iff x o).mp (by simp [e])).2
    subst o
    simp only [List.head?_cons,FinalCluster.exposed_eq]
    change (FinalCluster.run (raw (front x))).map _ = _
    rw [reduced]
    rfl

theorem left_none (x : Input) (h : ¬ Agent x) : left x = [] := by
  unfold left
  cases e : candidates x with
  | nil => rfl
  | cons o os => exact False.elim (h ((candidates_iff x o).mp (by simp [e])).1)

/-! The conditioning r is read back from the preserved right portion
of the deletion proposal. In particular the preceding s loss by itself
cannot license lengthening. -/

inductive Mode where | long | keep
  deriving DecidableEq

def contact (v : Phone) (tip onset : Sound) : Sibilants.Contact :=
  {before := [.plain v], x := Sibilants.lit tip, y := Sibilants.lit onset,
   out := ⟨[],[Sibilants.lit onset]⟩}

def loss (v : Phone) (tip onset : Sound) : FirstMembers.Loss :=
  {prev := v, lost := tip,
   survivor := (contact v tip onset).out.right.head?.bind Sibilants.base, out := .uu}

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.FirstMembers | length_iff | Require the conditioning second r of the actual deletion before extending the short u of the oblique.
theorem length_iff (onset : Sound) :
    (SibilantLimits.twinR (contact (.p .u) .r onset) = true ∧
     FirstMembers.lengthAn (loss (.p .u) .r onset) = true) ↔ onset = .r := by
  rw [SibilantLimits.exactTwinR.iff_spec,FirstMembers.exactAn.iff_spec]
  simp [SibilantLimits.TwinRSpec,Sibilants.Lost,contact,Sibilants.lit,
    FirstMembers.LongAn,FirstMembers.FollowsLoss,loss,Sibilants.base,B126.Phone.radical]

def read (s : String) : Option Sound :=
  if s.data.head? = some 'r' then some .r
  else if s.data.head? = some 'm' then some .m else none

def Starts (s : String) :=
  s.data.head? = some 'r' ∨ s.data.head? = some 'm'

def change (p : Form) (v : Phone) (tip : Sound) (s : String) (onset : Sound) :
    Option (Mode × String) :=
  if SibilantLimits.twinR (contact v tip onset) then
    if FirstMembers.lengthAn (loss v tip onset) then
      some (.long,FinalCluster.spell (p ++ [(loss v tip onset).out]) ++ s)
    else none
  else if Sibilants.khar (Sibilants.lit onset) then none
  else some (.keep,FinalCluster.spell (p ++ [v,.p tip]) ++ s)

def seam (w : Form) (s : String) : Option (Mode × String) :=
  match w.reverse with
  | .p .r :: .p .u :: rest => (read s).bind (change rest.reverse (.p .u) .r s)
  | _ => none

def Spoken (p : Form) (s : String) (m : Mode) (w : String) :=
  (s.data.head? = some 'r' ∧ m = .long ∧ w = FinalCluster.spell (p ++ [.uu]) ++ s) ∨
  (s.data.head? = some 'm' ∧ m = .keep ∧ w = FinalCluster.spell (surviving p) ++ s)

theorem seam_iff (p : Form) (s : String) (m : Mode) (w : String) :
    seam (surviving p) s = some (m,w) ↔ Spoken p s m w := by
  obtain ⟨r,d⟩ := (length_iff .r).mpr rfl
  have a : SibilantLimits.twinR (contact (.p .u) .r .m) ≠ true := by
    rw [Ne,SibilantLimits.exactTwinR.iff_spec]
    simp [SibilantLimits.TwinRSpec,contact,Sibilants.lit]
  have b : Sibilants.khar (Sibilants.lit .m) ≠ true := by decide
  by_cases hr : s.data.head? = some 'r'
  · simp [seam,surviving,read,hr,change,r,d,Spoken,eq_comm]
    intro _
    rfl
  · by_cases hm : s.data.head? = some 'm' <;>
      simp [seam,surviving,read,hr,hm,change,a,b,Spoken,eq_comm]

theorem order_matters (p : Form) (s : String) :
    seam (raw p).text s = none ∧
    FirstMembers.lengthAn (loss (.p .u) .s .r) = false := by
  exact ⟨by simp [seam,raw],rfl⟩

/-! The right noun is an open lexicon. Its actual inflected beginning
controls the seam. No onset field is accepted alongside the word. -/

theorem head_stable (q : Nominal.Request) (h : Nominal.History) (s : String)
    (k : Nominal.Licenses q h s) : s.data.head? = q.stem.data.head? := by
  have a := (Nominal.words true q s).mpr ⟨h,k⟩
  rw [Nominal.agreement] at a
  obtain ⟨b,n,hb,hn,_,_⟩ := k.1
  rw [Grammar.Paradigm.derive?,(Nominal.parse_iff ..).mpr hb,
    (Nominal.column ..).mpr hn] at a
  change s ∈ Grammar.Paradigm.forms b q.gender q.cas n at a
  rw [Grammar.Paradigm.forms,List.mem_map] at a
  obtain ⟨u,_,rfl⟩ := a
  rw [String.data_append,hb.1]
  cases e : b.data with
  | nil => exact False.elim (hb.2.1 e)
  | cons => rfl

abbrev RightTrace := Nominal.History × String × Mode

def emit (v : Form) (a : Nominal.History × String) : Option (RightTrace × String) :=
  (seam v a.2).map fun z => ((a.1,a.2,z.1),z.2)

def right (v : Form) (q : Nominal.Request) :=
  ((Nominal.grammar true).run q).filterMap (emit v)

theorem right_iff (p : Form) (q : Nominal.Request) (t : RightTrace) (w : String) :
    (t,w) ∈ right (surviving p) q ↔
      Nominal.Licenses q t.1 t.2.1 ∧ Spoken p t.2.1 t.2.2 w := by
  rcases t with ⟨h,s,m⟩
  rw [right,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,u⟩,a,k⟩
    obtain ⟨⟨v,z⟩,b,e⟩ := Option.map_eq_some'.mp k
    change ((j,u,v),z) = ((h,s,m),w) at e
    cases e
    exact ⟨(Nominal.sound_complete ..).mp a,(seam_iff ..).mp b⟩
  · rintro ⟨a,b⟩
    exact ⟨(h,s),(Nominal.sound_complete ..).mpr a,
      Option.map_eq_some'.mpr ⟨(m,w),(seam_iff ..).mpr b,rfl⟩⟩

abbrev History := LeftTrace × Form × RightTrace

def run (x : Input) : List (History × String) :=
  if x.joined then
    (left x).flatMap fun a =>
      (right a.2 x.right).map fun b => ((a.1,a.2,b.1),b.2)
  else []

def Domain (x : Input) :=
  x.joined = true ∧ Agent x ∧ Nominal.Domain x.right ∧ Starts x.right.stem

def Reading (x : Input) (t : History) (w : String) :=
  x.joined = true ∧ Agent x ∧ t.1 = trace x ∧ t.2.1 = surviving (front x) ∧
    Nominal.Licenses x.right t.2.2.1 t.2.2.2.1 ∧
    Spoken (front x) t.2.2.2.1 t.2.2.2.2 w

-- connects: Panini.Whole.FinalCluster | Panini.Whole.Nominal | sound_complete | The pre-pausal r from the first inflection is lost exactly before the r of the independently inflected next word.
theorem sound_complete (x : Input) (t : History) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨t,v,b⟩
  by_cases h : Agent x
  · simp only [run,List.mem_ite_nil_right,left_eq x h,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_map,Reading,h,true_and]
    constructor
    · rintro ⟨j,⟨u,z⟩,a,e⟩
      change ((trace x,surviving (front x),u),z) = ((t,v,b),w) at e
      cases e
      exact ⟨j,rfl,rfl,(right_iff ..).mp a⟩
    · rintro ⟨j,rfl,rfl,a⟩
      exact ⟨j,(b,w),(right_iff ..).mpr a,rfl⟩
  · simp [run,left_none x h,Reading,h]

theorem continues (x : Input) (d : Domain x) (h : Nominal.History) (s : String)
    (k : Nominal.Licenses x.right h s) :
    ∃ m w, ((trace x,surviving (front x),h,s,m),w) ∈ run x := by
  have a := head_stable _ _ _ k
  simp only [sound_complete,Reading]
  rcases d.2.2.2 with r|m
  · exact ⟨.long,_,d.1,d.2.1,trivial,trivial,k,.inl ⟨a.trans r,rfl,rfl⟩⟩
  · exact ⟨.keep,_,d.1,d.2.1,trivial,trivial,k,.inr ⟨a.trans m,rfl,rfl⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  constructor
  · intro d
    obtain ⟨h,s,k⟩ := ((Nominal.grammar true).progress x.right).mp d.2.2.1
    obtain ⟨m,w,a⟩ := continues x d h s k
    exact ⟨_,w,(sound_complete ..).mp a⟩
  · rintro ⟨t,w,j,a,_,_,k,b⟩
    refine ⟨j,a,((Nominal.grammar true).progress x.right).mpr ⟨_,_,k⟩,?_⟩
    unfold Starts
    rw [← head_stable _ _ _ k]
    exact b.imp And.left And.left

def grammar : Pass Input History String := ⟨Domain,Reading,run,sound_complete,progress⟩

/-- Two finite stem candidates, one surviving left word, and one
contact per right realization. No feedback into either inflection. -/
theorem bound (x : Input) :
    (VowelScope.run x.source).length ≤ 2 ∧ (left x).length ≤ 1 ∧ (run x).length ≤ 2 := by
  refine ⟨VowelScope.bound _,?_⟩
  by_cases h : Agent x
  · rw [left_eq x h]
    refine ⟨by simp,?_⟩
    unfold run
    split
    · simp only [left_eq x h,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_map]
      refine Nat.le_trans (List.length_filterMap_le _ _) ?_
      rw [← List.length_map (f := Prod.snd),← Pass.outputs,Nominal.agreement]
      unfold Grammar.Paradigm.derive?
      cases Integration.Retroflex.base? x.right.stem <;>
        cases Integration.NumberCase.number? x.right.count <;>
        simp [Grammar.Paradigm.alternatives]
      split <;> decide
    · decide
  · simp [run,left_none x h]

def cart : Input := ⟨VowelScope.maker,.gen,1,⟨"ratha",.masc,.nom,1⟩,true⟩
def friend : Input := {cart with right := ⟨"mitra",.neuter,.nom,1⟩}
def gems : Input :=
  {cart with source := {cart.source with root := .take}, right := ⟨"ratna",.neuter,.nom,2⟩}

theorem examples :
    grammar.outputs cart = ["kartūrathaḥ"] ∧ grammar.outputs friend = ["karturmitram"] ∧
    grammar.outputs gems = ["hartūratne"] ∧
    grammar.outputs {cart with cas := .abl} = ["kartūrathaḥ"] ∧
    grammar.outputs {friend with right := {friend.right with cas := .abl}} =
      ["karturmitrāt","karturmitrād"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    "karturrathaḥ" ∉ grammar.outputs cart ∧ "karturathaḥ" ∉ grammar.outputs cart ∧
    "kartūmitram" ∉ grammar.outputs friend ∧ "kartuḥmitram" ∉ grammar.outputs friend ∧
    grammar.outputs {cart with cas := .instr} = [] ∧
    grammar.outputs {cart with count := 2} = [] ∧
    grammar.outputs {cart with source := VowelScope.taken} = [] ∧
    grammar.outputs {cart with joined := false} = [] ∧
    grammar.outputs {cart with right := {cart.right with count := 0}} = [] ∧
    grammar.outputs {cart with right := {cart.right with stem := "deva"}} = [] := by
  rw [examples.1,examples.2.1]
  exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.LastWord
