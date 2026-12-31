import Panini.Whole.BodyKrt
import Panini.Whole.MakeKrt
import Panini.Whole.PartNasal
import Panini.Whole.NayaSign
import Panini.Whole.Nominal
import Panini.Derivation.ClassSigns
import Panini.Derivation.Khas
import Panini.Certified.CaseAssignment
import Panini.Certified.Quantity

/-!
# Why the piercer has tuda, and what can follow it

3.2.35 alone. Derivation.Khas supplies tuda in its right-member lexicon
and stops at the two spellings of each stem. Here we derive that missing
member. The ś of khaś licenses the competing signs. Their audible parts
are identical, but only the specific śa blocks the grade of tud. Reuse
Khas for the junction and pass *each* result into ordinary declension.
BodyKrt treats different objects and has no tudādi class exception.

The input is a segmented paraphrase. It supplies the lexical analysis,
role occurrence, expression records and a proposed technical inner suP.
That case is checked in the paraphrase only. Neither its spelling nor
its number is copied into the compound. The governed object of this
special grant is the referent of the sūtra's locative. Use ordinary
nonfinite upapada compounding with no aluk. The word keys are vidhu
‘moon’ and arus ‘wound, vulnerable spot’, the root tud vyathane.

We restrict the outer readings to the singular masculine name of Rāhu
and a neuter adjectival use on arus with ordinary agreement. These are
lexical choices here, not inferred gender rules for all such compounds.
The outer case is assigned. Use the two finished compounds as opaque
short-a stems at the Nominal interface, assuming regular inflection,
no exceptional compound-final operation and independence of the inner
contact from the outer ending. No general ordering claim about tripādī.
No accent, address, Vedic or external junction. Other affixes, objects,
genders and senses are outside the test.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.35.htm
  Kāśikā gives vidhuntudaḥ for Rāhu. Nyāsa explains arums → arum →
  aruṃ → arun before t. Tattvabodhinī quotes aruntudam. The other
  inflections and the unassimilated spellings below are predictions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
  Nyāsa explicitly gives śa and pararūpa for aruntuda.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.77.htm
  Kāśikā on śa overriding śap, Bālamanoramā on the blocked light guṇa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
-/

namespace Panini.Whole.BankKrt
open Batch Certified Derivation
open BodyKrt (Ending)
open B035 (Affix)

structure Input where
  word : String
  event : Nat
  arg : CaseAssignment.Query CaseAssignment.Argument
  base : AgentNouns.Base := .root "tud"
  prep : List String := []
  meaning : AgentNouns.Meaning := .agent
  finite : List Nat := []
  current : Option PastStems.Marker := none
  cas : B063.Case := .nom
  count : Nat := 1

def participant (x : Input) := x.arg.input.target.nominal

def object (x : Input) :=
  x.arg.input.target.predicate == x.event &&
    CaseAssignment.assign [.object] .acc x.arg

def frame (x : Input) : AgentNouns.Frame :=
  {base := x.base, word := x.word, prep := x.prep, meaning := x.meaning,
   link := if object x then .object else .absent}

def special (x : Input) := AgentNouns.pierce (AgentNouns.attach (frame x) "khaś")

def Evidence (x : Input) :=
  x.arg.input.target.predicate = x.event ∧ CaseAssignment.Unexpressed x.arg.input ∧
  x.arg.input.target.role = .object ∧ x.arg.row = .acc ∧
  B063.sup .acc x.arg.number = x.arg.affix

def Eligible (x : Input) :=
  Evidence x ∧ x.meaning = .agent ∧ x.prep = [] ∧ x.base = .root "tud" ∧
  (x.word = "vidhu" ∨ x.word = "arus")

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.AgentNouns | special_iff | Only a still unexpressed object of this occurrence with its own accusative citation can supply the link for khaś.
theorem special_iff (x : Input) : special x = true ↔ Eligible x := by
  have h : object x = true ↔ Evidence x := by
    simp only [object,Bool.and_eq_true,beq_iff_eq,CaseAssignment.exactObject.iff_spec,
      CaseAssignment.objectSpec,CaseAssignment.Reads,B063.readSupIff,Evidence]
  rw [special,AgentNouns.exactPierce.iff_spec,AgentNouns.PierceSpec,
    and_iff_left (MakeKrt.takes (frame x) "khaś")]
  by_cases e : Evidence x <;>
    simp [AgentNouns.Object,AgentNouns.Plain,AgentNouns.attach,frame,h,e,Eligible,and_assoc]

def schedule (x : Input) : Coordination.Query Coordination.Governor :=
  let p := (participant x,x.event)
  ⟨⟨⟨⟨⟨p.1,x.word,none⟩,⟨p.2,"tud",none⟩,[p]⟩,x.finite⟩,
    if special x then [p] else []⟩,.join .tatpurusa [p.1,p.2]⟩

def analysis (x : Input) : Quantity.Expression :=
  ⟨⟨[],[]⟩,x.event,.group (if Coordination.regular (schedule x) then some .tatpurusa else none)⟩

def Compound (x : Input) :=
  participant x ≠ x.event ∧ participant x ∉ x.finite ∧ x.event ∉ x.finite ∧ Eligible x

-- connects: Panini.Certified.Coordination | Panini.Certified.Quantity | compound_iff | An uncombined pair fails the group test even if it has the lexical readings of the two members.
theorem compound_iff (x : Input) : Quantity.extended (analysis x) = true ↔ Compound x := by
  have h : Coordination.regular (schedule x) = true ↔ Compound x := by
    rw [Coordination.exactUpapada.iff_spec]
    by_cases e : Eligible x <;>
      simp [Coordination.regularSpec,Coordination.Upapada,Coordination.Compatible,
        Coordination.Pair.ids,schedule,special_iff,e,Compound,and_assoc]
  rw [Quantity.exactExtendedStem.iff_spec]
  by_cases e : Compound x <;> simp [Quantity.stem,analysis,h,e]

/-! Inspect the actual surviving markers of the outer kṛt. The general
class resolver of PartNasal is used without a participle assumption. -/

def site (a : Ending) (o : Option PastStems.Marker) : PastStems.Input :=
  {root := .lex "tud",form := .vocalized [.c "t"] .u ["d"],gana := .tud,
   next := .other a.key,current := o,
   sarva := Absolutives.assigns (BodyKrt.designation a .sarvadhatuka) .sarvadhatuka}

def chosen (a : Ending) (o : Option PastStems.Marker) : Option Affix :=
  match PartNasal.themeOf (site a o) with
  | some .sha => some .sha
  | some .shap => some .shap
  | _ => none

open PastStems in
-- connects: Panini.Whole.BodyKrt | Panini.Certified.PastStems | priority | Khaś admits both proposals in the vacant slot, but the tudādi grant alone survives. Khac has the same audible vowel and opens neither route.
theorem priority (a : Ending) (o : Option PastStems.Marker) :
    (run sap (trial (site a o) .sap) = true ↔ a = .khash ∧ o = none) ∧
    chosen a o = (if a = .khash ∧ o = none then some .sha else none) := by
  have given (m : PastStems.Marker) : Gives (trial (site a o) m) m :=
    (shape_iff _ _ _ _ _).mp rfl
  have sv : (site a o).sarva = true ↔ a = .khash := by
    simp only [site,Absolutives.exactSarva.iff_spec,Absolutives.SarvaSpec,
      BodyKrt.designation,(BodyKrt.parsed a).2.2.2.2.1]
    cases a <;> simp
  have st : Stem (site a o) ↔ a = .khash ∧ o = none := by
    rw [Stem,Vacant,and_iff_left (show Agent (site a o) from .inl rfl),sv]
    rfl
  unfold chosen PartNasal.themeOf
  simp only [exactSap.iff_spec,exactTudadi.iff_spec,
    exactDivadi.iff_spec,Sap,Tudadi,Divadi,given,
    show ∀ m, (trial (site a o) m).x = site a o from fun _ => rfl,
    st,show (site a o).gana = .tud from rfl]
  by_cases e : a = .khash ∧ o = none <;> simp [e]

def label (m : Affix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := ClassSigns.marks m,out := [.sarvadhatuka]}

def transfer (m : Affix) := Naya.assignNg (label m) .a ((ClassSigns.marks m).contains 'p')

def test (m : Affix) : VerbAlternation.Site :=
  {left := ['t'], trial := 'u', right := ['d'], out := ['t','o','d'],
   a := {cls := if Absolutives.assigns (label m) .sarvadhatuka then .sarva else .other,
         text := (B035.body m).toList,
         marks := if Retention.fromClass (transfer m) then [.ng] else [.p]}}

def radical (m : Affix) :=
  if VerbAlternation.internalRun (test m) then String.mk (test m).out else "tud"

-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | grade_iff | Assigned ṅit on the intervening sign blocks the otherwise available light penultimate grade.
theorem grade_iff (m : Affix) (hm : m = .sha ∨ m = .shap) :
    VerbAlternation.internalRun (test m) = true ↔ m = .shap := by
  have sv : Absolutives.assigns (label m) .sarvadhatuka = true := by
    apply (Absolutives.exactSarva.iff_spec _).mpr
    refine ⟨rfl,.inr ?_,rfl⟩
    rcases hm with rfl | rfl <;> decide
  have ng : Retention.fromClass (transfer m) = true ↔ m = .sha := by
    rw [Retention.exactClass.iff_spec]
    simp only [Retention.classSpec,transfer,Naya.assignNg,sv,if_true]
    rcases hm with rfl | rfl <;>
      simp [label,ClassSigns.marks]
  have lt : VerbAlternation.Light (test m) :=
    ⟨.inr (.inl rfl),'d',by decide,rfl⟩
  have g : VerbAlternation.Graded (test m) :=
    ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal]
  simp only [lt,g,true_or,and_true]
  simp only [VerbAlternation.Free,VerbAlternation.Verbal,
    test,sv,ng,if_true]
  rcases hm with rfl | rfl <;> simp

def right (a : Ending) (m : Affix) : Option String :=
  if B035.body m == "a" && BodyKrt.vowel a == "a" && PresentGrade.coalesces .a then
    some (radical m ++ BodyKrt.vowel a)
  else none

theorem realization (a : Ending) :
    right a .sha = some "tuda" ∧ right a .shap = some "toda" := by
  have yes := (grade_iff .shap (.inr rfl)).mpr rfl
  have no := mt (grade_iff .sha (.inl rfl)).mp (by decide)
  simp only [right,radical,(BodyKrt.parsed a).2.2.2.2.2,
    (PresentGrade.coalesces_iff .a).mpr rfl,no,yes,if_false,if_true]
  exact ⟨rfl,rfl⟩

/-! The older junction gets the result of sign competition, with no
call to its lexical right-member lookup. -/

def junction (u r : String) :=
  (Khas.firstMembers (Khas.obj u .tud) r).flatMap fun z => Khas.join z r

def initial (x : Input) := if x.word = "vidhu" then "vidhu" else "aru"

def gender (x : Input) : Grammar.Paradigm.Gender :=
  if x.word = "vidhu" then .masc else .neuter

def stem (x : Input) (n : String) := initial x ++ n ++ "tuda"

theorem junction_eq (x : Input) (h : Eligible x) :
    junction x.word "tuda" = [stem x "ṃ",stem x "n"] := by
  rcases h.2.2.2.2 with v | v <;> simp only [stem,initial,v]
  · change (Khas.nasals .t).map (fun n => "vidhu" ++ n ++ "tuda") = _
    rw [Khas.junction_cases]
    rfl
  · change (Khas.nasals .t).map (fun n => "aru" ++ n ++ "tuda") = _
    rw [Khas.junction_cases]
    rfl

def outer (x : Input) (w : String) : Nominal.Request := ⟨w,gender x,x.cas,x.count⟩

def Number (x : Input) := 0 < x.count ∧ (x.word = "vidhu" → x.count = 1)

def Domain (x : Input) := Compound x ∧ Number x ∧ x.current = none

abbrev Trace := Ending × Affix × String

def grant (x : Input) : Option Ending :=
  if Quantity.extended (analysis x) && decide (0 < x.count) &&
      (x.word != "vidhu" || x.count == 1) then some .khash else none

def build (x : Input) : List (Trace × Nominal.Request) :=
  (grant x).toList.flatMap fun a =>
    (chosen a x.current).toList.flatMap fun m =>
      (right a m).toList.flatMap fun r =>
        (junction x.word r).map fun s => ((a,m,r),outer x s)

def path (x : Input) (n : String) : Trace × Nominal.Request :=
  ((.khash,.sha,"tuda"),outer x (stem x n))

open Classical in
theorem build_eq (x : Input) :
    build x = if Domain x then [path x "ṃ",path x "n"] else [] := by
  have ready : grant x = some .khash ↔ Compound x ∧ Number x := by
    by_cases v : x.word = "vidhu" <;>
      simp [grant,compound_iff,Number,v,and_assoc,Nat.pos_iff_ne_zero]
  by_cases h : Compound x ∧ Number x
  · have e := junction_eq x h.1.2.2.2
    rw [build,ready.mpr h]
    by_cases o : x.current = none <;>
      simp [Domain,h.1,h.2,o,(priority .khash x.current).2,(priority .khash none).2,
        (realization .khash).1,e,path]
  · have fail : grant x = none := by
      have f := mt ready.mp h
      unfold grant at f ⊢
      split <;> simp_all
    simp [build,fail,Domain,show ¬ (Compound x ∧ Number x ∧ x.current = none)
      from fun z => h ⟨z.1,z.2.1⟩]

def Grounds (x : Input) (t : Trace) (q : Nominal.Request) :=
  Domain x ∧ t = (.khash,.sha,"tuda") ∧
    ∃ n, (n = "ṃ" ∨ n = "n") ∧ q = outer x (stem x n)

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Grounds
  run := build
  checked := by
    intro x t q
    rw [build_eq]
    by_cases e : Domain x
    · rw [if_pos e]
      simp only [List.mem_cons,List.not_mem_nil,or_false,path,Prod.mk.injEq,
        Grounds,e,true_and]
      constructor
      · rintro (⟨a,b⟩|⟨a,b⟩)
        · exact ⟨a,"ṃ",.inl rfl,b⟩
        · exact ⟨a,"n",.inr rfl,b⟩
      · rintro ⟨a,n,(rfl|rfl),b⟩
        · exact .inl ⟨a,b⟩
        · exact .inr ⟨a,b⟩
    · simp [Grounds,e]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,rfl,"ṃ",.inl rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem base (x : Input) (n : String) (h : n = "ṃ" ∨ n = "n") :
    Nominal.BaseOf (stem x n) (initial x ++ n ++ "tud") := by
  apply (Nominal.parse_iff ..).mp
  unfold stem initial
  split <;> rcases h with rfl | rfl <;> rfl

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  rintro x t q ⟨d,_,n,h,rfl⟩
  exact ⟨⟨_,base x n h⟩,d.2.1.1⟩

def grammar := formation.chain (Nominal.grammar false) feeds

theorem sound_complete (x : Input) (t : Trace) (q : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((t,q,h),w) ∈ grammar.run x ↔ Grounds x t q ∧ Nominal.Licenses q h w :=
  grammar.checked x (t,q,h) w

def Reading (x : Input) (w : String) :=
  Domain x ∧ ∃ n k, (n = "ṃ" ∨ n = "n") ∧ Nominal.Numbered x.count k ∧
    (x.cas,k) ∈ Grammar.Paradigm.analyze (stem x n) (gender x) w

-- connects: Panini.Derivation.Khas | Panini.Whole.Nominal | words | Both recovered nasal variants enter the outer case analysis with the same newly derived right member.
theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨t,q,h⟩,⟨d,_,n,b,rfl⟩,l⟩
    obtain ⟨k,a,v⟩ := (Nominal.inverse _ _).mp ⟨h,l⟩
    exact ⟨d,n,k,b,a,v⟩
  · rintro ⟨d,n,k,b,a,v⟩
    obtain ⟨h,l⟩ := (Nominal.inverse (outer x (stem x n)) w).mpr ⟨k,a,v⟩
    exact ⟨((.khash,.sha,"tuda"),_,h),⟨d,rfl,n,b,rfl⟩,l⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem continues {x : Input} {t : Trace} {q : Nominal.Request} (h : (t,q) ∈ build x) :
    ∃ l w, ((t,q,l),w) ∈ grammar.run x :=
  formation.continues (Nominal.grammar false) feeds h

/-- Finite scans and a fixed chain. Two nasal variants, each with
precisely one outer history except at the singular ablative. -/
theorem count (x : Input) (k : B063.Count) (d : Domain x) (a : Nominal.Numbered x.count k) :
    (grammar.run x).length = if x.cas = .abl ∧ k = .sg then 4 else 2 := by
  have f (n : String) (b : n = "ṃ" ∨ n = "n") :=
    Nominal.multiplicity false (outer x (stem x n)) _ k (base x n b) a
  simp only [grammar,Pass.chain,formation,build_eq,if_pos d,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_append,List.length_map,path,
    f "ṃ" (.inl rfl),f "n" (.inr rfl)]
  change (if x.cas = .abl ∧ k = .sg then 2 else 1) +
    (if x.cas = .abl ∧ k = .sg then 2 else 1) = _
  split <;> rfl

theorem bound (x : Input) : (grammar.run x).length ≤ 4 := by
  by_cases d : Domain x
  · cases e : Integration.NumberCase.number? x.count with
    | none =>
      exact False.elim ((Nat.ne_of_gt d.2.1.1) ((Integration.NumberCase.count_iff _).1.mp e))
    | some k =>
      rw [count x k d ((Nominal.column ..).mp e)]
      split <;> decide
  · have empty : grammar.run x = [] := Classical.byContradiction (mt (progress x).mpr d)
    simp [empty]

def moon : Input :=
  {word := "vidhu",event := 7,arg := ⟨⟨⟨7,3,.object⟩,[]⟩,.sg,.acc,"am"⟩}

def wound : Input := {moon with word := "arus"}

theorem contrast :
    B035.body .sha = B035.body .shap ∧
    right .khash .sha = some "tuda" ∧ right .khash .shap = some "toda" ∧
    chosen .khash none = some .sha ∧ chosen .khac none = none :=
  ⟨rfl,(realization _).1,(realization _).2,(priority _ _).2.trans rfl,
    (priority _ _).2.trans (if_neg (by simp))⟩

theorem examples :
    grammar.outputs moon = ["vidhuṃtudaḥ","vidhuntudaḥ"] ∧
    grammar.outputs wound = ["aruṃtudam","aruntudam"] ∧
    grammar.outputs {wound with cas := .abl} =
      ["aruṃtudāt","aruṃtudād","aruntudāt","aruntudād"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem ambiguity :
    grammar.outputs {wound with count := 2} = ["aruṃtude","aruntude"] ∧
    grammar.outputs {wound with count := 2,cas := .acc} = ["aruṃtude","aruntude"] ∧
    grammar.outputs {wound with cas := .loc} = ["aruṃtude","aruntude"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {wound with word := "aru"} = [] ∧
    grammar.outputs {moon with arg.row := .nom} = [] ∧
    grammar.outputs {wound with arg.input.marks := [⟨⟨7,3,.object⟩,some .krt⟩]} = [] ∧
    grammar.outputs {wound with event := 8} = [] ∧
    grammar.outputs {moon with finite := [7]} = [] ∧
    grammar.outputs {wound with current := some .sap} = [] ∧
    grammar.outputs {moon with prep := ["ud"]} = [] ∧
    grammar.outputs {wound with count := 0} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BankKrt
