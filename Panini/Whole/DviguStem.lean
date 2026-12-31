import Panini.Whole.Pass
import Panini.Certified.FeminineDerivations
import Panini.Certified.LexicalNumber
import Panini.Certified.SecondaryQualities
import Panini.Certified.StemElisions
import Panini.Certified.StemEndings

/-!
# From a compound reading to the body used by its feminine affix

The input is segmented IAST. The left string excludes the final a or an.
Citation, the supplied compound parse, lexical classes, initial constituents
and possibility of weak-stem loss come from the analyst. The numeral in a
dvigu history is its lexical numeral, before sandhi. The machine builds the
whole spelling and the flags for luk, length and the compound type.

The collective branch uses the short-a feminine supplement to 2.4.17.
In the ārhīya branch an already authorized pending affix is supplied.
We follow only its luk derivation under 5.1.28, excluding later replacements
of that affix and any branch where it remains overt. Linear and vertical
standards use 5.2.37 and 5.2.38, with the compulsory dvigu luk recalled in
the Kāśikā on 4.1.23–24. Kṣetra applies to the whole referent. The
puruṣa standard is distinct from paying with men and collecting men.

The bahuvrīhis here are hāyana and ordinary an stems outside the vanip
and kvanip alternative. Ūdhas must already have undergone anaṅ. The
input to the nine-citation branch includes terminal contributors for
4.1.15. Separate gaṇa prescriptions and later sound changes such as
those in māmikā are outside the model. See the Kāśikā and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.28.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.30.htm

The result is a body and a marked operation, before sandhi, accent,
consonant adjustments or nominal inflection. In particular bare means
retain the uninflected stem and ṭāp is kept separate from final a.
-/

namespace Panini.Whole.DviguStem
open Certified Feminines
open FeminineDerivations SecondaryQualities

inductive Reading where
  | collective (patradi : Bool)
  | exchange (use : Exchange.Use) (affix : String) (allDimensions : Bool)
  | extent (fromCase toCase : Batch.B105.Vibhakti) (dimension : Extent.Reading)
      (affix : Extent.Suffix)
  | years
  | possessive (weak : Bool) (samasanta : Option String)
  | citation (contributors : List Sources.Entry)

structure Input where
  left : String
  key : String
  reading : Reading
  basis : Basis := .stem
  gender : Batch.B063.Gender := .feminine
  subordinate : Bool := false
  classes : List Gana := []
  numeral : String := "dvi"
  initial : List Initial := []
  age : Bool := false
  field : Bool := false
  name : Bool := false
  vedic : Bool := false

def stem (x : Input) : Stem :=
  let a : Stem := {
    word := x.left ++ "a", basis := x.basis, gender := x.gender,
    citation := x.key, subordinate := x.subordinate, classes := x.classes,
    name := x.name, vedic := x.vedic, before := x.initial }
  match x.reading with
  | .collective _ => { a with kind := .dvigu }
  | .exchange _ _ m => { a with kind := .dvigu, taddhitaLuk := true, parimana := m, field := x.field }
  | .extent .. => { a with kind := .dvigu, taddhitaLuk := true, field := x.field, standard := true }
  | .years => { a with kind := .bahuvrihi, age := x.age }
  | .possessive w h => { a with kind := .bahuvrihi, word := x.left ++ "an", upadhaLoss := w, samasanta := h }
  | .citation _ => a

def history (x : Input) : Bool :=
  match x.reading with
  | .collective p =>
    CompoundGender.check LexicalNumber.genderChoices
      ⟨⟨.counted .aggregate,.shortA,p⟩,LexicalNumber.feminine⟩
  | .exchange u a _ =>
    Exchange.processLoss (fun q => q.form.eligible) false
      ⟨.dvigu x.numeral,x.key,u,a,.luk a,x.name⟩
  | .extent c d m a =>
    let q : Extent.Query := ⟨x.key,c,d,m,a⟩
    (m == .linear || m == .vertical) &&
      ((x.key == "kāṇḍa" && Extent.extent q) ||
       (x.key == "puruṣa" && Extent.alsoAn ⟨q,some x.numeral,true⟩))
  | .years => x.key == "hāyana"
  | .possessive w h =>
    x.key != "hāyana" && (x.key != "ūdhas" || (h == some "anaṅ" && w)) &&
      (x.key != "dāman" || w)
  | .citation _ => Batch.B064.kevalaGroup.contains x.key

def History (x : Input) : Prop :=
  match x.reading with
  | .collective p => p = false
  | .exchange u _ _ => Exchange.Arhiya u ∧ x.name = false
  | .extent c d m a =>
    (m = .linear ∨ m = .vertical) ∧
      ((x.key = "kāṇḍa" ∧ c = .nom ∧ d = .gen ∧ Extent.UnitPlan m a) ∨
       (x.key = "puruṣa" ∧ c = .nom ∧ d = .gen ∧
         ((Extent.Measured m ∧ a = .an) ∨ Extent.UnitPlan m a)))
  | .years => x.key = "hāyana"
  | .possessive w h =>
    x.key ≠ "hāyana" ∧ (x.key ≠ "ūdhas" ∨ (h = some "anaṅ" ∧ w)) ∧
      (x.key ≠ "dāman" ∨ w)
  | .citation _ => Nine x.key

theorem history_iff (x : Input) : history x = true ↔ History x := by
  unfold history History
  cases x.reading with
  | collective p =>
    simp [LexicalNumber.exactAggregate.iff_spec,LexicalNumber.GenderChoices,
      LexicalNumber.feminine]
  | exchange u a m =>
    simp [Exchange.exactLoss.iff_spec,Exchange.LossScope,Exchange.Compound,Exchange.Dvigu]
  | extent c d m a =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Extent.exactExtent.iff_spec,
      Extent.exactAdditionalAn.iff_spec,Extent.Extra]
    simp [and_assoc]
    by_cases h : x.key = "puruṣa" <;> simp [h]
  | years => simp
  | possessive _ _ => simp [and_assoc]
  | citation _ => simp [nine_iff]

def asks (s : Stem) (o : Offer) : Query := ⟨s,s.word,o⟩

/-- The short-a fallback must itself be licensed. For an we check both
undisturbed options on the very same stem before the special overrides. -/
def base (x : Input) : Bool :=
  let s := stem x
  match x.reading with
  | .possessive .. =>
    Early.options ⟨s,s.word.toList,.dap⟩ && Early.options ⟨s,s.word.toList,.bare⟩
  | _ => run regularA (asks s .tap)

def BasisOK (x : Input) : Prop :=
  let s := stem x
  match x.reading with
  | .possessive .. => Feminine s ∧
      ((∃ p, p ++ ['m','a','n'] = s.word.toList) ∨ PossessiveAn s)
  | _ => Feminine s ∧ (Gana.ajadi ∈ s.classes ∨ Ends s 'a')

theorem base_iff (x : Input) : base x = true ↔ BasisOK x := by
  unfold base BasisOK
  cases x.reading <;>
    simp [exactTap.iff_spec,regularASpec,Early.exactOptions.iff_spec,Early.optionSpec,
      asks,Puts]

def valid (x : Input) := main (stem x) && history x && base x
def Domain (x : Input) := Principal (stem x) ∧ History x ∧ BasisOK x

theorem valid_iff (x : Input) : valid x = true ↔ Domain x := by
  simp [valid,Domain,main_iff,history_iff,base_iff,and_assoc]

/-! The six steps carry both the operative suffix and which boundary
actually feeds its stem operation. A veto is never returned as an affix. -/

inductive Step where
  | aTap | aNgip | anNgis | anNgip | anDap | anBare
  deriving DecidableEq

def short (grant veto restore either : Bool) : List Step :=
  if either then [.aTap,.aNgip]
  else if restore then [.aNgip]
  else if veto || !grant then [.aTap] else [.aNgip]

def Short (g v r e : Prop) (t : Step) :=
  (t = .aNgip ∧ (e ∨ r ∨ (g ∧ ¬v))) ∨
  (t = .aTap ∧ (e ∨ (¬r ∧ (v ∨ ¬g))))

theorem short_iff (g v r e : Bool) (t : Step) :
    t ∈ short g v r e ↔ Short g v r e t := by
  cases e <;> cases r <;> cases v <;> cases g <;> simp [short,Short,or_comm]

def longAn (general first cord weak required : Bool) : List Step :=
  if first then [.anNgip]
  else if general then [.anNgis]
  else if cord || required then [.anNgip]
  else if weak then [.anBare,.anDap,.anNgip] else [.anBare,.anDap]

def LongAn (u f c w r : Prop) (t : Step) :=
  (t = .anNgis ∧ u ∧ ¬f) ∨
  (t = .anNgip ∧ (f ∨ (¬u ∧ (c ∨ w ∨ r)))) ∨
  ((t = .anBare ∨ t = .anDap) ∧ ¬u ∧ ¬f ∧ ¬c ∧ ¬r)

theorem longAn_iff (u f c w r : Bool) (t : Step) :
    t ∈ longAn u f c w r ↔ LongAn u f c w r t := by
  cases f <;> cases u <;> cases c <;> cases w <;> cases r <;>
    simp [longAn,LongAn,or_assoc,or_comm,or_left_comm]

def select (x : Input) : List Step :=
  let s := stem x
  let yes := asks s .ngip
  let no := asks s .vetoNgip
  match x.reading with
  | .possessive .. =>
    longAn (run udder (asks s .ngis)) (run initialUdhas yes) (run cordYears yes)
      (run alternatives yes) (run obligatory yes)
  | .years => short (run cordYears yes) false false false
  | .citation es =>
    short (Sources.twelve ⟨s,es,s.word,.ngip⟩) (run named no) (run named yes) false
  | _ =>
    short (run countGrant yes) (run restriction no || run kanda no)
      (run kanda yes) (run purusa no)

/-- The disjuncts of Short and LongAn describe the grounds for each
surviving operation independently of execution order. -/
def Survives (x : Input) (t : Step) : Prop :=
  let s := stem x
  let yes := asks s .ngip
  let no := asks s .vetoNgip
  match x.reading with
  | .possessive .. =>
    LongAn (udderSpec (asks s .ngis)) (initialSpec yes) (cordSpec yes)
      (alternativeSpec yes) (obligatorySpec yes) t
  | .years => Short (cordSpec yes) False False False t
  | .citation es =>
    Short (Sources.twelveSpec ⟨s,es,s.word,.ngip⟩) (namedSpec no) (namedSpec yes) False t
  | _ =>
    Short (countSpec yes) (restrictionSpec no ∨ kandaSpec no)
      (kandaSpec yes) (purusaSpec no) t

theorem select_iff (x : Input) (t : Step) : t ∈ select x ↔ Survives x t := by
  unfold select Survives
  cases x.reading <;> simp only [short_iff,longAn_iff,Bool.or_eq_true,Bool.false_eq_true,
    exactUdhas.iff_spec,exactInitial.iff_spec,exactCord.iff_spec,exactLoss.iff_spec,
    exactObligatory.iff_spec,Sources.exactTwelve.iff_spec,exactNine.iff_spec,
    exactDvigu.iff_spec,exactLuk.iff_spec,exactKanda.iff_spec,exactPurusa.iff_spec]

private theorem short_live (g v r e : Bool) : short g v r e ≠ [] := by
  unfold short
  repeat' first | split | simp

private theorem long_live (u f c w r : Bool) : longAn u f c w r ≠ [] := by
  unfold longAn
  repeat' first | split | simp

theorem select_live (x : Input) : select x ≠ [] := by
  unfold select
  cases x.reading <;> first | apply short_live | apply long_live

abbrev Boundary := List Char × Step
abbrev Result := List Char × Offer

def choose : Pass Input Step Boundary where
  accepts := Domain
  allows x t m := Domain x ∧ Survives x t ∧ m = (x.left.toList,t)
  run x := if valid x then (select x).map (fun t => (t,x.left.toList,t)) else []
  checked := by
    intro x t m
    by_cases h : Domain x <;> simp [valid_iff,h,select_iff]
    constructor
    · rintro ⟨_,h',rfl,rfl⟩
      exact ⟨h',rfl⟩
    · rintro ⟨h',rfl⟩
      exact ⟨t,h',rfl,rfl⟩
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (select_live x)
      exact ⟨t,_,h,(select_iff x t).mp ht,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-!
## Realization

Only the final a or an is inspected in the sound rules. The left string
is copied verbatim. In the SLP1 interfaces I is exposed ī, A is ā, N
is ṅ, z is ṣ and q is ḍ. These sites take bha before the vowel as given.
The weak branch assumes the absence of an independent retention rule.
-/

def iSite (l b : List Char) : StemEndings.Junction :=
  ⟨true,l,'a',{ tag := .feminineNi, taddhita := false, exposed := ['I'] },b⟩

def anSite (l b : List Char) (mark : Char) : StemElisions.An :=
  { left := l, penult := 'a', last := 'n', bha := true,
    following := { sounds := ['I'], marks := ['N',mark] }, out := b }

def dapSite (l b : List Char) : StemElisions.Bha :=
  { prior := l, part := .other, body := ['a','n'], bha := true,
    following := { sounds := ['A'], marks := ['q','p'] }, out := b }

theorem cut_iff (l b : List Char) :
    StemElisions.tiDrop (dapSite l b) = true ↔ b = l := by
  have k : StemElisions.tiDrop (dapSite l l) = true := by
    rw [StemElisions.exactTiDrop.iff_spec]
    exact ⟨by simp [dapSite], 'a', ['n'], rfl, by decide, by decide⟩
  simp only [StemElisions.tiDrop,Bool.and_eq_true,beq_iff_eq,dapSite] at k ⊢
  simp only [k.1,k.2,true_and,Option.some.injEq,List.reverse_inj]
  exact eq_comm

/-- The evidence checks the actual proposed body at the licensed
boundary, including the ḍit cut distinct from penultimate loss. -/
def Realizes (m : Boundary) (y : Result) : Prop :=
  match m.2 with
  | .aTap => y = (m.1 ++ ['a'],.tap)
  | .aNgip => y.2 = .ngip ∧ StemEndings.elideAI (iSite m.1 y.1)
  | .anNgip => y.2 = .ngip ∧ StemElisions.dropA (anSite m.1 y.1 'p')
  | .anNgis => y.2 = .ngis ∧ StemElisions.dropA (anSite m.1 y.1 'z')
  | .anDap => y.2 = .dap ∧ StemElisions.tiDrop (dapSite m.1 y.1)
  | .anBare => y = (m.1 ++ ['a','n'],.bare)

def edit (m : Boundary) : Result :=
  match m.2 with
  | .aTap => (m.1 ++ ['a'],.tap)
  | .aNgip => (m.1,.ngip)
  | .anNgip => (m.1 ++ ['n'],.ngip)
  | .anNgis => (m.1 ++ ['n'],.ngis)
  | .anDap => (m.1,.dap)
  | .anBare => (m.1 ++ ['a','n'],.bare)

theorem edit_iff (m : Boundary) (y : Result) : y = edit m ↔ Realizes m y := by
  obtain ⟨l,t⟩ := m
  obtain ⟨b,o⟩ := y
  cases t <;>
    simp [edit,Realizes,cut_iff,StemEndings.exactAI.iff_spec,iSite,
      StemElisions.exactDropA.iff_spec,StemElisions.DropA,StemElisions.AnTest,anSite,and_comm]

def realize : Pass Boundary _root_.Unit Result where
  accepts _ := True
  allows m _ y := Realizes m y
  run m := [((), edit m)]
  checked := by
    rintro m ⟨⟩ y
    simp [edit_iff]
  progress := fun m => iff_of_true trivial ⟨(),_,(edit_iff m _).mp rfl⟩

def pipeline := choose.chain realize (fun _ _ _ _ => trivial)

def Step.ending : Step → List Char
  | .aTap | .aNgip => ['a']
  | _ => ['a','n']

private theorem short_end {g v r e : Bool} {t : Step} (h : t ∈ short g v r e) :
    t.ending = ['a'] := by
  rw [short_iff] at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl

private theorem long_end {u f c w r : Bool} {t : Step} (h : t ∈ longAn u f c w r) :
    t.ending = ['a','n'] := by
  rw [longAn_iff] at h
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl | rfl,_⟩ <;> rfl

/-- No edit can switch the terminal segment tested in the first pass. -/
theorem same_stem (x : Input) (t : Step) (h : Survives x t) :
    (stem x).word.toList = x.left.toList ++ t.ending := by
  rw [← select_iff] at h
  unfold select at h
  cases e : x.reading <;> simp only [e] at h <;>
    first | rw [short_end h] | rw [long_end h]
  all_goals unfold stem; rw [e]; rfl

def Derives (x : Input) (y : Result) : Prop :=
  Domain x ∧ ∃ t, Survives x t ∧ (stem x).word.toList = x.left.toList ++ t.ending ∧
    Realizes (x.left.toList,t) y

-- connects: Panini.Certified.Feminines | Panini.Certified.StemElisions | complete | Resolve the feminine competition on a single analyzed compound, then check the exact body selected by the surviving suffix, distinguishing ḍit and weak an loss.
theorem complete (x : Input) (y : Result) :
    y ∈ pipeline.outputs x ↔ Derives x y := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨t,m,_⟩,⟨h,ht,hm⟩,hy⟩
    change m = (x.left.toList,t) at hm
    subst m
    exact ⟨h,t,ht,same_stem x t ht,hy⟩
  · rintro ⟨h,t,ht,_,hy⟩
    exact ⟨(t,(x.left.toList,t),()),⟨h,ht,rfl⟩,hy⟩

theorem productive (x : Input) :
    Domain x ↔ ∃ y, y ∈ pipeline.outputs x := by
  change pipeline.accepts x ↔ _
  rw [pipeline.progress]
  simp only [Pass.realizes]
  exact exists_comm

/-- Execution takes two acyclic passes. The first examines finite input
lists and returns at most three branches. Each branch has one edit. -/
theorem outputs_eq (x : Input) :
    pipeline.outputs x =
      if valid x then (select x).map (fun t => edit (x.left.toList,t)) else [] := by
  unfold pipeline
  rw [Pass.outputs_chain]
  by_cases h : valid x = true <;>
    simp [Pass.outputs,choose,realize,h,List.flatMap_map,Function.comp_def]
  induction select x with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem bound (x : Input) : (pipeline.outputs x).length ≤ 3 := by
  rw [outputs_eq]
  split
  · rw [List.length_map]
    unfold select
    cases x.reading <;> simp only [short,longAn]
    all_goals repeat' first | split | decide
  · decide

theorem distinct (x : Input) : (pipeline.outputs x).Nodup := by
  rw [outputs_eq]
  split
  · unfold select
    cases x.reading <;> simp only [short,longAn]
    all_goals repeat' first | split | simp [edit]
  · simp

private theorem short_two (g v r e : Bool) :
    (short g v r e).length = 2 ↔ e = true := by
  cases e <;> cases r <;> cases g <;> cases v <;> decide

/-- The lexical and semantic conditions for a real two-way decision
are recovered from the output count. In particular, luk by itself,
or even luk with the same lexical citation, does not suffice. -/
-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Feminines | two_dvigu | Characterize two distinct surviving operations by the puruṣa length analysis, its licensed measurement history and exclusion from ajādi.
theorem two_dvigu (x : Input) (hd : (stem x).kind = .dvigu) :
    (pipeline.outputs x).length = 2 ↔
      Domain x ∧ x.key = "puruṣa" ∧ Gana.ajadi ∉ x.classes ∧
        ∃ c d m a, x.reading = .extent c d m a := by
  rw [outputs_eq]
  by_cases hv : Domain x
  · rw [if_pos ((valid_iff x).mpr hv), List.length_map]
    have hp := hv.1
    unfold select
    cases e : x.reading <;> try contradiction
    all_goals try simp [stem,e] at hd
    all_goals
      simp only [short_two,exactPurusa.iff_spec,purusaSpec,asks,Puts,Dvigu,hp,hv]
      simp [stem,e]
    have ha : Ends (stem x) 'a' := by
      refine ⟨x.left.toList,?_⟩
      unfold stem
      rw [e]
      rfl
    simp [stem,e] at ha
    simp [ha,and_comm]
  · simp [valid_iff,hv]

/-! ## Positive and rejecting controls -/

private def men : Input := { left := "dvipuruṣ", key := "puruṣa", reading := .collective false }
private def ditch : Input := { men with reading := .extent .nom .gen .vertical .dvayasac }
private def rope : Input := {
  left := "dvikāṇḍ", key := "kāṇḍa", reading := .extent .nom .gen .linear .matrac }

example :
    pipeline.outputs men = [("dvipuruṣ".toList,.ngip)] ∧
    pipeline.outputs {men with reading := .exchange .purchase "ṭhak" false} =
      [("dvipuruṣa".toList,.tap)] ∧
    pipeline.outputs ditch = [("dvipuruṣa".toList,.tap),("dvipuruṣ".toList,.ngip)] ∧
    pipeline.outputs rope = [("dvikāṇḍ".toList,.ngip)] ∧
    pipeline.outputs {rope with field := true} = [("dvikāṇḍa".toList,.tap)] := by decide

example :
    pipeline.outputs {men with reading := .collective true} = [] ∧
    pipeline.outputs {men with subordinate := true} = [] ∧
    pipeline.outputs {ditch with reading := .extent .acc .gen .vertical .dvayasac} = [] ∧
    pipeline.outputs {rope with reading := .extent .nom .gen .linear .dvayasac} = [] ∧
    pipeline.outputs {men with reading := .exchange .purchase "ṭhak" false, name := true} = []
    := by decide

example :
    pipeline.outputs {
      left := "triphal", key := "phala", numeral := "tri",
      reading := .collective false, classes := [.ajadi]} = [("triphala".toList,.tap)] ∧
    pipeline.outputs {
      left := "dvibist", key := "bista",
      reading := .exchange .purchase "ṭhañ" true} = [("dvibista".toList,.tap)]
    := by decide

private def udderForm : Input := {
  left := "kuṇḍodh", key := "ūdhas", initial := [.other],
  reading := .possessive true (some "anaṅ") }
private def kings : Input := {
  left := "bahurāj", key := "rājan", initial := [.other], reading := .possessive true none }
private def years : Input := {
  left := "dvihāyan", key := "hāyana", initial := [.numeral], reading := .years }

example :
    pipeline.outputs udderForm = [("kuṇḍodhn".toList,.ngis)] ∧
    pipeline.outputs {udderForm with left := "dvividhodh", initial := [.numeral,.other]} =
      [("dvividhodhn".toList,.ngip)] ∧
    pipeline.outputs {udderForm with reading := .possessive true none} = [] ∧
    pipeline.outputs {kings with left := "dvidām", key := "dāman", initial := [.numeral]} =
      [("dvidāmn".toList,.ngip)] ∧
    pipeline.outputs years = [("dvihāyana".toList,.tap)] ∧
    pipeline.outputs {years with age := true} = [("dvihāyan".toList,.ngip)] := by decide

example :
    pipeline.outputs kings = [("bahurājan".toList,.bare),("bahurāj".toList,.dap),
      ("bahurājn".toList,.ngip)] ∧
    pipeline.outputs {kings with vedic := true} = [("bahurājn".toList,.ngip)] ∧
    pipeline.outputs {kings with
      left := "suparv", key := "parvan",
      reading := .possessive false none} =
      [("suparvan".toList,.bare),("suparv".toList,.dap)] := by decide

private def mine : Input := {
  left := "māmak", key := "māmaka",
  reading := .citation [⟨.suffix "aṇ" "a",['ṇ'],false,true⟩] }

example :
    Sources.twelve ⟨stem mine,[⟨.suffix "aṇ" "a",['ṇ'],false,true⟩],"māmaka",.ngip⟩ ∧
    pipeline.outputs mine = [("māmaka".toList,.tap)] ∧
    pipeline.outputs {mine with name := true} = [("māmak".toList,.ngip)] ∧
    ("māmaka".toList,.ngip) ∉ pipeline.outputs {mine with name := true} := by decide

end Panini.Whole.DviguStem
