import Panini.RuleExact

/-!
Local substitutions in the second book. The unit tested is the edit of a
particular grammatical position. The surrounding string is arbitrary and
unchanged by that edit. `keep` always retains the input at that position.
An empty list means this rule offers no edit, even if another rule does.

Readings follow Jayāditya's Kāśikā, second book, fourth pāda
(https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/).
In particular 2.4.35 introduces the *intended* ārdhadhātuka domain. The
trigger need not have been inserted when a replacement takes place.
The classification is therefore supplied by the analysis of the intended
suffix, independently of the identity of the root and the requested edit.
-/
namespace Panini.Certified.RootChanges

private def test {α : Type} [DecidableEq α] (xs : List α) (x : α) : Bool :=
  xs.contains x

private theorem test_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    test xs x = true ↔ x ∈ xs := by simp [test]

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

/-- Lexical identities. iṇ (motion), ik and iṅ (study) are different
entries even where all three are pronounced i. The last constructor is the
complement of all the named entries. -/
inductive Root where
  | han | iN | ik | iNg | asBeing | bru | aj | other
  deriving DecidableEq, Repr

inductive Affix where
  | lung | lrng | lit | nic | san | cang | ghan | ap | kyap | lyut | other
  deriving DecidableEq, Repr

/-- Full replacement identities before later marker deletion. In particular
the final a of vadha is real (2.4.42), the i of gami and vaci is a mere
pronunciation aid and gāṅ is distinct from gā (2.4.49 and 1.2.1). -/
inductive Edit where
  | keep | vadha | ga | gam | gaNg | bhu | vac | vi
  deriving DecidableEq, Repr

structure Query where
  root : Root
  first : Affix
  edit : Edit
  ardha : Bool
  following : List Affix := []
  pada : Pada := .parasmai
  bodhana : Bool := false
  /-- as is the auxiliary of the ām perfect under 3.1.40. -/
  auxiliary : Bool := false
  /-- Initial sound of the operative affix belongs to val. -/
  valInitial : Bool := false
  deriving Repr

private def applyAt (steps : Query → List Edit) (q : Query) : Bool :=
  q.ardha && test (steps q) q.edit

private theorem at_iff (steps : Query → List Edit) (q : Query) :
    applyAt steps q = true ↔ q.ardha = true ∧ q.edit ∈ steps q := by
  simp [applyAt, test_iff]

/-- Only the special optional branch of 2.4.43. Other luṅ positions
remain the province of 2.4.43 itself. -/
def hanOptions (q : Query) : Bool :=
  applyAt (fun x =>
    if x.first == .lung && x.pada == .atmane && x.root == .han
    then [.vadha, .keep] else []) q

def hanSpec (q : Query) : Prop :=
  q.ardha ∧ q.root = .han ∧ q.first = .lung ∧ q.pada = .atmane ∧
  (q.edit = .keep ∨ q.edit = .vadha)

-- coverage: 2.4.44 | exactHan | Both unchanged han and vadha in precisely the middle luṅ exception to compulsory substitution.
-- reading: 2.4.44 | exactHan | Kāśikā on 2.4.42–44 restricts the choice to luṅ and excludes liṅ | Root identity, ārdhadhātuka domain, intended lakāra and pada | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHan : RuleExact "2.4.44" hanOptions hanSpec := by
  constructor
  · intro q
    simp [hanOptions, at_iff, hanSpec, and_assoc, and_left_comm, and_comm, or_comm]
  · exact ⟨⟨.han, .lung, .keep, true, [], .atmane, false, false, false⟩, by decide⟩
  · exact ⟨⟨.han, .lung, .keep, true, [], .parasmai, false, false, false⟩, by decide⟩

/-- Index the replacement table first by the affix being investigated.
2.4.45 renews luṅ so the restriction on pada and optionality both stop.
The ik extension (iṇvad ikaḥ) accompanies iṇ in all three entries. -/
private def motionSteps (target : Affix) (q : Query) : List Edit :=
  if q.first == target && [Root.iN, .ik].contains q.root then
    if target == .lung then [.ga] else if q.bodhana then [] else [.gam]
  else []

def inAorist := applyAt (motionSteps .lung)
def inCausative := applyAt (motionSteps .nic)
def inDesiderative := applyAt (motionSteps .san)

def inAoristSpec (q : Query) : Prop :=
  q.ardha ∧ (q.root = .iN ∨ q.root = .ik) ∧ q.first = .lung ∧ q.edit = .ga

def motionGam (q : Query) (a : Affix) : Prop :=
  q.ardha ∧ (q.root = .iN ∨ q.root = .ik) ∧ q.first = a ∧
    q.bodhana = false ∧ q.edit = .gam

private def basic (r : Root) (a : Affix) (e : Edit) : Query :=
  {root := r, first := a, edit := e, ardha := true}

-- coverage: 2.4.45 | exactMotionAorist | Replace iṇ and equivalent ik with gā before luṅ, with neither a middle restriction nor retention.
-- reading: 2.4.45 | exactMotionAorist | Kāśikā includes iṇvad ikaḥ and explains the renewed luṅ as interrupting both restrictions of 2.4.44 | Lexical entry and ārdhadhātuka context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactMotionAorist : RuleExact "2.4.45" inAorist inAoristSpec := by
  constructor
  · intro q
    simp [inAorist, at_iff, motionSteps, inAoristSpec, List.contains_iff_mem,
      and_assoc, and_left_comm, and_comm]
  · exact ⟨{ basic .ik .lung .ga with pada := .atmane }, by decide⟩
  · exact ⟨basic .iN .lung .keep, by decide⟩

private theorem motion_iff (a : Affix) (ha : a ≠ .lung) (q : Query) :
    applyAt (motionSteps a) q = true ↔ motionGam q a := by
  simp [at_iff, motionSteps, motionGam, ha, List.contains_iff_mem,
    and_assoc, and_left_comm, and_comm]

-- coverage: 2.4.46 | exactMotionNic | Substitute gam for iṇ or ik in the causative ṇic context outside bodhana.
-- reading: 2.4.46 | exactMotionNic | Kāśikā continues the ik extension and excludes conveying understanding | Root identity, intended suffix, ārdhadhātuka context and meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactMotionNic : RuleExact "2.4.46" inCausative (fun q => motionGam q .nic) := by
  exact ⟨motion_iff .nic (by decide), ⟨basic .ik .nic .gam, by decide⟩,
    ⟨{ basic .iN .nic .gam with bodhana := true }, by decide⟩⟩

-- coverage: 2.4.47 | exactMotionSan | Substitute gam for iṇ or ik before san, keeping the semantic exclusion.
-- reading: 2.4.47 | exactMotionSan | Kāśikā continues abodhane and iṇvad ikaḥ but opens a distinct san provision | Root identity, intended suffix, ārdhadhātuka context and meaning | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactMotionSan : RuleExact "2.4.47" inDesiderative (fun q => motionGam q .san) := by
  exact ⟨motion_iff .san (by decide), ⟨basic .iN .san .gam, by decide⟩,
    ⟨{ basic .ik .san .gam with bodhana := true }, by decide⟩⟩

/-- The four clauses with subject iṅ. The two clauses for san must
distinguish iṅ + san from iṅ + ṇic + san. Only the second licenses gāṅ. -/
inductive Branch where
  | san | perfect | aoristOrConditional | causative
  deriving DecidableEq

private def studySteps (b : Branch) (q : Query) : List Edit :=
  if q.root == .iNg then
    match b with
    | .san => if q.first == .san then [.gam] else []
    | .perfect => if q.first == .lit then [.gaNg] else []
    | .aoristOrConditional =>
      if [Affix.lung, .lrng].contains q.first then [.gaNg, .keep] else []
    | .causative =>
      if q.first == .nic &&
          [some Affix.san, some .cang].contains q.following.head?
      then [.gaNg, .keep] else []
  else []

def study (b : Branch) := applyAt (studySteps b)

def studySan (q : Query) : Prop :=
  q.ardha ∧ q.root = .iNg ∧ q.first = .san ∧ q.edit = .gam

-- coverage: 2.4.48 | exactStudySan | iṅ takes gam before san alone, with no carryover of ṇic.
-- reading: 2.4.48 | exactStudySan | Kāśikā on the separation of 2.4.47 from 2.4.46 and the new subject iṅ | Lexical identity and intended ārdhadhātuka trigger | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactStudySan : RuleExact "2.4.48" (study .san) studySan := by
  constructor
  · intro q
    simp [study, at_iff, studySteps, studySan]
  · exact ⟨basic .iNg .san .gam, by decide⟩
  · exact ⟨{ basic .iNg .nic .gam with following := [.san] }, by decide⟩

def studyPerfect (q : Query) : Prop :=
  q.ardha ∧ q.root = .iNg ∧ q.first = .lit ∧ q.edit = .gaNg

-- coverage: 2.4.49 | exactStudyLit | Only marked gāṅ replaces iṅ in the perfect.
-- reading: 2.4.49 | exactStudyLit | Kāśikā distinguishes the marker-bearing substitute required by 1.2.1 | Lexical identity and intended ārdhadhātuka trigger | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactStudyLit : RuleExact "2.4.49" (study .perfect) studyPerfect := by
  constructor
  · intro q
    simp [study, at_iff, studySteps, studyPerfect]
  · exact ⟨basic .iNg .lit .gaNg, by decide⟩
  · exact ⟨basic .iNg .lit .ga, by decide⟩

def studyOptional (q : Query) : Prop :=
  q.ardha ∧ q.root = .iNg ∧ (q.first = .lung ∨ q.first = .lrng) ∧
    (q.edit = .keep ∨ q.edit = .gaNg)

-- coverage: 2.4.50 | exactStudyLungLrng | iṅ may remain or become gāṅ in the aorist and conditional.
-- reading: 2.4.50 | exactStudyLungLrng | Kāśikā gives both readings in each of luṅ and lṛṅ | Lexical identity and intended ārdhadhātuka trigger | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactStudyLungLrng : RuleExact "2.4.50" (study .aoristOrConditional) studyOptional := by
  constructor
  · intro q
    simp [study, at_iff, studySteps, studyOptional, List.contains_iff_mem, or_comm]
  · exact ⟨basic .iNg .lrng .keep, by decide⟩
  · exact ⟨basic .iNg .lit .keep, by decide⟩

def studyDouble (q : Query) : Prop :=
  q.ardha ∧ q.root = .iNg ∧ q.first = .nic ∧
    (∃ rest, q.following = .san :: rest ∨ q.following = .cang :: rest) ∧
    (q.edit = .gaNg ∨ q.edit = .keep)

private theorem immediate (xs : List Affix) :
    (xs.head? = some .san ∨ xs.head? = some .cang) ↔
    ∃ ys, xs = .san :: ys ∨ xs = .cang :: ys := by
  cases xs <;> simp [exists_or]

-- coverage: 2.4.51 | exactStudyNic | Keep iṅ or substitute gāṅ across ṇic followed immediately by san or caṅ, allowing arbitrary further suffixes.
-- reading: 2.4.51 | exactStudyNic | Kāśikā relates the first locative to iṅ and the second to ṇic | Root identity, intended ārdhadhātuka trigger and following affix sequence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactStudyNic : RuleExact "2.4.51" (study .causative) studyDouble := by
  constructor
  · intro q
    simp [study, at_iff, studySteps, studyDouble, List.contains_iff_mem, immediate, and_assoc]
  · exact ⟨{ basic .iNg .nic .gaNg with following := [.cang] }, by decide⟩
  · exact ⟨{ basic .iNg .nic .gaNg with following := [.other, .san] }, by decide⟩

/-- The perfect auxiliary was specifically made available at 3.1.40.
The commentary preserves this use of as, unlike the ordinary perfect. -/
def asti := applyAt (fun q =>
  if q.root == .asBeing then
    if q.auxiliary && q.first == .lit then [] else [.bhu]
  else [])

def astiSpec (q : Query) : Prop :=
  q.ardha ∧ q.root = .asBeing ∧ (q.first = .lit → q.auxiliary = false) ∧ q.edit = .bhu

-- coverage: 2.4.52 | exactAsti | Substitute bhū for as of being throughout the ārdhadhātuka domain except the auxiliary of the ām perfect.
-- reading: 2.4.52 | exactAsti | Kāśikā protects the auxiliary as selected by 3.1.40 | Lexical as, suffix class, lakāra and auxiliary role | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAsti : RuleExact "2.4.52" asti astiSpec := by
  constructor
  · intro q
    by_cases h : q.first = .lit <;> simp [asti, at_iff, astiSpec, h]
  · exact ⟨basic .asBeing .lit .bhu, by decide⟩
  · exact ⟨{ basic .asBeing .lit .bhu with auxiliary := true }, by decide⟩

def bru := applyAt (fun q => if q.root == .bru then [.vac] else [])

def bruSpec (q : Query) : Prop :=
  q.root = .bru ∧ q.ardha ∧ q.edit = .vac

-- coverage: 2.4.53 | exactBru | Replace brū with vac for every intended ārdhadhātuka suffix.
-- reading: 2.4.53 | exactBru | Kāśikā treats i in vaci as a pronunciation aid and imposes no pada guard | Root and intended suffix class | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactBru : RuleExact "2.4.53" bru bruSpec := by
  constructor
  · intro q
    simp [bru, at_iff, bruSpec, and_left_comm]
  · exact ⟨{ basic .bru .lit .vac with pada := .atmane }, by decide⟩
  · exact ⟨{ basic .bru .other .vac with ardha := false }, by decide⟩

/-- 2.4.56 with the gloss's kyap exclusion and val-initial option.
2.4.57 supplies an additional option for lyuṭ. Keep the latter switch
separate so the independent contributions of the two clauses are testable. -/
private def ajSteps (includeLyut : Bool) (q : Query) : List Edit :=
  if q.root == .aj then
    if [Affix.ghan, .ap, .kyap].contains q.first then []
    else if (includeLyut && q.first == .lyut) || q.valInitial
    then [.vi, .keep] else [.vi]
  else []

def ajGeneral := applyAt (ajSteps false)

def ajSpec (q : Query) : Prop :=
  q.ardha ∧ q.root = .aj ∧ q.first ≠ .ghan ∧ q.first ≠ .ap ∧ q.first ≠ .kyap ∧
    (q.edit = .vi ∨ (q.edit = .keep ∧ q.valInitial))

-- coverage: 2.4.56 | exactAj | aj becomes vī outside ghañ, ap and kyap, allowing retention before val-initial affixes, prior to 2.4.57.
-- reading: 2.4.56 | exactAj | Kāśikā includes the kyap supplement and the val option in its account of the general prescription | Lexical entry, intended ārdhadhātuka suffix identity and initial sound class | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAj : RuleExact "2.4.56" ajGeneral ajSpec := by
  constructor
  · intro q
    cases h : q.valInitial <;>
      simp [ajGeneral, at_iff, ajSpec, ajSteps, List.contains_iff_mem, h, not_or, and_assoc]
  · exact ⟨{ basic .aj .other .keep with valInitial := true }, by decide⟩
  · exact ⟨basic .aj .kyap .vi, by decide⟩

def ajLyut (q : Query) : Bool :=
  q.first == .lyut && applyAt (ajSteps true) q

def ajLyutSpec (q : Query) : Prop :=
  q.first = .lyut ∧ q.ardha ∧ q.root = .aj ∧ (q.edit = .vi ∨ q.edit = .keep)

-- coverage: 2.4.57 | exactAjLyut | Both vī and retained aj before lyuṭ under the additional option.
-- reading: 2.4.57 | exactAjLyut | Kāśikā identifies yu with lyuṭ specifically, without generalizing to all yu affixes | Lexical entry and intended ārdhadhātuka suffix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAjLyut : RuleExact "2.4.57" ajLyut ajLyutSpec := by
  constructor
  · intro q
    by_cases h : q.first = .lyut <;>
      simp [ajLyut, ajLyutSpec, at_iff, ajSteps, List.contains_iff_mem, h]
  · exact ⟨basic .aj .lyut .keep, by decide⟩
  · exact ⟨basic .aj .other .keep, by decide⟩

/-! ## Suffix edits
A `luk` or `slu` replaces the entire designated affix by zero and stores
the particular deletion name. This distinction matters e.g. for
reduplication after ślu. A third result retains the same affix.
The grammatical categories supplied here are classes of the actual
entry at this position, never classes of lookalike spellings. -/
inductive Operation where
  | luk | slu | retain | am
  deriving DecidableEq, Repr

inductive GrCase where
  | first | second | third | fourth | fifth | sixth | seventh
  deriving DecidableEq, Repr

inductive Number where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Suffix where
  | sup (v : GrCase) (n : Number)
  | apFeminine | sap | sic | la | other
  deriving DecidableEq, Repr

inductive Container where
  | dhatu | pratipadika | external
  deriving DecidableEq, Repr

structure Internal where
  target : Suffix
  within : Container
  edit : Operation

def internalLuk (q : Internal) : Bool :=
  match q.target with
  | .sup _ _ => q.within != .external && q.edit == .luk
  | _ => false

def internalSpec (q : Internal) : Prop :=
  (q.within = .dhatu ∨ q.within = .pratipadika) ∧
    (∃ v n, q.target = .sup v n) ∧ q.edit = .luk

-- coverage: 2.4.71 | exactInternal | An internal sup of any case and number receives luk in a dhātu or prātipadika.
-- reading: 2.4.71 | exactInternal | Kāśikā includes the sup contained in either constituent and excludes merely external inflection | Structural containment and analyzed affix, before separate aluk prohibitions | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactInternal : RuleExact "2.4.71" internalLuk internalSpec := by
  constructor
  · rintro ⟨t, c, e⟩
    cases t <;> cases c <;> simp [internalLuk, internalSpec]
  · exact ⟨⟨.sup .sixth .sg, .pratipadika, .luk⟩, by decide⟩
  · exact ⟨⟨.sup .sixth .sg, .external, .luk⟩, by decide⟩

/-- Dhātupāṭha class of the preceding lexical entry. The same root
spelling can occur in several classes, so this records the entry used.
2.4.72 and 2.4.75 are the general prescriptions. Vedic bahulam
overrides in 2.4.73 and 2.4.76 are separate rules. -/
inductive Class where
  | adadi | juhotyadi | tanadi | other
  deriving DecidableEq, Repr

structure Theme where
  group : Class
  target : Suffix
  edit : Operation

def sapEdits (q : Theme) : List Operation :=
  if q.target == .sap then
    match q.group with
    | .adadi => [.luk]
    | .juhotyadi => [.slu]
    | _ => []
  else []

def sapBy (k : Operation) (q : Theme) : Bool :=
  test (sapEdits q) k && q.edit == k

def adSpec (q : Theme) : Prop :=
  q.group = .adadi ∧ q.target = .sap ∧ q.edit = .luk

-- coverage: 2.4.72 | exactAd | General luk of śap for the adādi class.
-- reading: 2.4.72 | exactAd | Kāśikā gives the default śap prescription before the distinct Vedic override in 2.4.73 | Class of immediately preceding entry and actual affix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAd : RuleExact "2.4.72" (sapBy .luk) adSpec := by
  constructor
  · rintro ⟨c, t, e⟩
    cases c <;> simp [sapBy, test_iff, sapEdits, adSpec]
  · exact ⟨⟨.adadi, .sap, .luk⟩, by decide⟩
  · exact ⟨⟨.adadi, .sap, .slu⟩, by decide⟩

def huSpec (q : Theme) : Prop :=
  q.group = .juhotyadi ∧ q.target = .sap ∧ q.edit = .slu

-- coverage: 2.4.75 | exactHu | General ślu of śap after juhotyādi, distinguished from luk and from a change to yaṅ.
-- reading: 2.4.75 | exactHu | Kāśikā recovers śap across 2.4.74 and prescribes ślu before the distinct Vedic override in 2.4.76 | Class of immediately preceding entry and actual affix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactHu : RuleExact "2.4.75" (sapBy .slu) huSpec := by
  constructor
  · rintro ⟨c, t, e⟩
    cases c <;> simp [sapBy, test_iff, sapEdits, huSpec]
  · exact ⟨⟨.juhotyadi, .sap, .slu⟩, by decide⟩
  · exact ⟨⟨.juhotyadi, .sic, .slu⟩, by decide⟩

/-! ## Sic
Keep the aorist substitute gā of the iṇ series (including equivalent ik)
separate from the homonym 'sing'. Likewise pā in this list is pibati
'drink', not pāti 'protect'. The ghu class of 1.1.20 is partitioned into
dheṭ and its complement so the inherited and new options can be compared.
The normalized forms śā, chā and sā refer to śo, cho and ṣo respectively.
Cf. Nyāsa on https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.78.htm
-/
inductive SicRoot where
  | gaMotion | gaSing | stha | otherGhu | paDrink | paProtect | bhu
  | ghra | dhet | sha | cha | sa | other
  deriving DecidableEq, Repr

/-- Features of the following tiṅ, indexed by its grammatical position.
ta and thās are the prathama and madhyama middle singulars. The homophonous
parasmaipada ta is the madhyama plural. -/
inductive Person where
  | prathama | madhyama | uttama
  deriving DecidableEq, Repr

structure Tin where
  pada : Pada
  person : Person
  num : Number
  deriving DecidableEq, Repr

structure Sic where
  root : SicRoot
  group : Class
  target : Suffix
  ending : Tin
  edit : Operation
  deriving Repr

inductive SicRule where
  | basic | elective | tanadi

private def sicSteps (b : SicRule) (q : Sic) : List Operation :=
  if q.target == .sic then
    match b with
    | .basic =>
      if q.ending.pada == .parasmai &&
         [SicRoot.gaMotion, .stha, .dhet, .otherGhu, .paDrink, .bhu].contains q.root
      then [.luk] else []
    | .elective =>
      if q.ending.pada == .parasmai &&
         [SicRoot.ghra, .dhet, .sha, .cha, .sa].contains q.root
      then [.luk, .retain] else []
    | .tanadi =>
      if q.group == .tanadi && q.ending.pada == .atmane &&
         q.ending.num == .sg && q.ending.person != .uttama
      then [.luk, .retain] else []
  else []

def sicRun (b : SicRule) (q : Sic) : Bool := test (sicSteps b q) q.edit

def ghu (r : SicRoot) : Prop := r = .dhet ∨ r = .otherGhu

def sicBase (q : Sic) : Prop :=
  q.target = .sic ∧ q.ending.pada = .parasmai ∧
    (q.root = .gaMotion ∨ q.root = .stha ∨ ghu q.root ∨
     q.root = .paDrink ∨ q.root = .bhu) ∧ q.edit = .luk

-- coverage: 2.4.77 | exactSic | General luk of sic after motion gā, sthā, ghu, drinking pā or bhū with parasmaipada.
-- reading: 2.4.77 | exactSic | Kāśikā limits gā and pā by origin and includes dheṭ in ghu before the option in 2.4.78 | Preceding entry with ghu analysis, target suffix and following tiṅ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactSic : RuleExact "2.4.77" (sicRun .basic) sicBase := by
  constructor
  · intro q
    simp [sicRun, test_iff, sicSteps, sicBase, List.contains_iff_mem, ghu,
      and_assoc, or_assoc]
  · exact ⟨⟨.paDrink, .other, .sic, ⟨.parasmai, .prathama, .sg⟩, .luk⟩, by decide⟩
  · exact ⟨⟨.paProtect, .other, .sic, ⟨.parasmai, .prathama, .sg⟩, .luk⟩, by decide⟩

def optionalSic (q : Sic) : Prop :=
  q.target = .sic ∧ q.ending.pada = .parasmai ∧
    (q.root = .ghra ∨ q.root = .dhet ∨ q.root = .sha ∨
     q.root = .cha ∨ q.root = .sa) ∧ (q.edit = .luk ∨ q.edit = .retain)

-- coverage: 2.4.78 | exactSicChoice | Exactly luk and retention of sic after ghrā, dheṭ, śā, chā and sā before parasmaipada.
-- reading: 2.4.78 | exactSicChoice | Kāśikā carries forward sic and parasmaipada, relaxing the previous obligation only for dheṭ | Preceding lexical entry, target suffix and following tiṅ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactSicChoice : RuleExact "2.4.78" (sicRun .elective) optionalSic := by
  constructor
  · intro q
    simp [sicRun, test_iff, sicSteps, optionalSic, List.contains_iff_mem, and_assoc]
  · exact ⟨⟨.dhet, .other, .sic, ⟨.parasmai, .prathama, .sg⟩, .retain⟩, by decide⟩
  · exact ⟨⟨.ghra, .other, .sic, ⟨.atmane, .prathama, .sg⟩, .luk⟩, by decide⟩

/-- Precisely one root changes the obligatory rule into a choice. -/
theorem sharedSic (q : Sic) :
    (sicRun .basic q && sicRun .elective q) = true ↔
      q.root = .dhet ∧ q.target = .sic ∧ q.ending.pada = .parasmai ∧ q.edit = .luk := by
  rw [Bool.and_eq_true, exactSic.iff_spec, exactSicChoice.iff_spec]
  cases h : q.root <;> simp [sicBase, optionalSic, ghu, h, and_assoc, and_left_comm,
    and_comm, and_or_left]
  exact fun he _ hp ht => ⟨he, hp, ht⟩

def tanChoice (q : Sic) : Prop :=
  q.group = .tanadi ∧ q.target = .sic ∧
    (q.ending = ⟨.atmane, .prathama, .sg⟩ ∨ q.ending = ⟨.atmane, .madhyama, .sg⟩) ∧
    (q.edit = .retain ∨ q.edit = .luk)

-- coverage: 2.4.79 | exactTanadi | Optional luk of sic after tanādi before the middle ta or thās alone.
-- reading: 2.4.79 | exactTanadi | Kāśikā resolves ta by its pairing with thās and excludes active ta while continuing the option | Dhātupāṭha class, target suffix and complete tiṅ position | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactTanadi : RuleExact "2.4.79" (sicRun .tanadi) tanChoice := by
  constructor
  · rintro ⟨r, c, s, ⟨p, person, n⟩, e⟩
    cases person <;>
      simp [sicRun, test_iff, sicSteps, tanChoice, and_assoc, and_left_comm, and_comm, or_comm]
  · exact ⟨⟨.other, .tanadi, .sic, ⟨.atmane, .madhyama, .sg⟩, .retain⟩, by decide⟩
  · exact ⟨⟨.other, .tanadi, .sic, ⟨.parasmai, .madhyama, .pl⟩, .luk⟩, by decide⟩

/-! ## The affix immediately following a stem -/
inductive Host where
  | verbalAm
  | avyayibhava
  | otherAvyaya
  | other
  deriving DecidableEq, Repr

structure Boundary where
  host : Host
  shortAFinal : Bool
  target : Suffix
  edit : Operation

/-- ām denotes the verbal affix (including its uses outside liṭ), not
the genitive plural ending. la denotes the following lakāra position. -/
def afterAm (q : Boundary) : Bool :=
  test (if q.target == .la && q.host == .verbalAm then [.luk] else []) q.edit

def amSpec (q : Boundary) : Prop :=
  q.host = .verbalAm ∧ q.target = .la ∧ q.edit = .luk

-- coverage: 2.4.81 | exactAm | Luk of the following lakāra after verbal ām.
-- reading: 2.4.81 | exactAm | Kāśikā carries forward leḥ without the preceding root list or register restriction | Actual immediately preceding affix and target identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAm : RuleExact "2.4.81" afterAm amSpec := by
  constructor
  · intro q
    simp [afterAm, amSpec, test_iff, and_assoc, and_comm, and_left_comm]
  · exact ⟨⟨.verbalAm, false, .la, .luk⟩, by decide⟩
  · exact ⟨⟨.verbalAm, false, .sup .first .sg, .luk⟩, by decide⟩

/-- Āp here denotes the full class of feminine āp affixes. The two
avyaya branches together exhaust the upstream designation. -/
def avyayaBase (q : Boundary) : Bool :=
  match q.target with
  | .sup _ _ | .apFeminine =>
    [Host.avyayibhava, .otherAvyaya].contains q.host && q.edit == .luk
  | _ => false

def avyayaSpec (q : Boundary) : Prop :=
  (q.host = .avyayibhava ∨ q.host = .otherAvyaya) ∧
    (q.target = .apFeminine ∨ ∃ v n, q.target = .sup v n) ∧ q.edit = .luk

-- coverage: 2.4.82 | exactAvyaya | General luk of āp and all sup endings after an indeclinable.
-- reading: 2.4.82 | exactAvyaya | Kāśikā's general provision before the avyayībhāva exception in 2.4.83 | Analyzed preceding host and target affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactAvyaya : RuleExact "2.4.82" avyayaBase avyayaSpec := by
  constructor
  · rintro ⟨h, a, t, e⟩
    cases t <;> simp [avyayaBase, avyayaSpec, List.contains_iff_mem]
  · exact ⟨⟨.otherAvyaya, false, .apFeminine, .luk⟩, by decide⟩
  · exact ⟨⟨.other, true, .sup .second .sg, .luk⟩, by decide⟩

/-- Prohibition and positive substitution form one decision. Retention
means that the ablative ending stays in place for ordinary inflection.
2.4.84 subsequently varies am in the instrumental and locative. -/
def compoundStep (q : Boundary) : Bool :=
  if q.shortAFinal && q.host == .avyayibhava then
    match q.target with
    | .sup v _ => q.edit == (if v == .fifth then .retain else .am)
    | _ => false
  else false

def compoundSpec (q : Boundary) : Prop :=
  q.host = .avyayibhava ∧ q.shortAFinal ∧
    ∃ v n, q.target = .sup v n ∧
      ((v = .fifth ∧ q.edit = .retain) ∨ (v ≠ .fifth ∧ q.edit = .am))

-- coverage: 2.4.83 | exactCompound | Block luk of sup after a short-a-final avyayībhāva, retaining the ablative and replacing every other case by am.
-- reading: 2.4.83 | exactCompound | Kāśikā distinguishes the general prohibition from am with an ablative exception, before 2.4.84 | Compound type, final vowel and underlying case ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactCompound : RuleExact "2.4.83" compoundStep compoundSpec := by
  constructor
  · rintro ⟨h, a, t, e⟩
    cases t <;> simp [compoundStep, compoundSpec, and_assoc, and_left_comm, and_comm]
    split <;> simp_all [and_assoc, and_left_comm, and_comm]
  · exact ⟨⟨.avyayibhava, true, .sup .fifth .sg, .retain⟩, by decide⟩
  · exact ⟨⟨.avyayibhava, true, .sup .fifth .sg, .am⟩, by decide⟩

theorem blocksLuk (q : Boundary) (h : compoundStep q = true) :
    q.edit ≠ .luk ∧ avyayaBase {q with edit := .luk} = true := by
  obtain ⟨hh, _, v, n, ht, hchoice⟩ := exactCompound.iff_spec q |>.mp h
  constructor
  · rcases hchoice with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e]
  · exact (exactAvyaya.iff_spec _).mpr ⟨.inl hh, .inr ⟨v, n, ht⟩, rfl⟩

/-! ## The two parallel luṭ paradigms -/
inductive Lakara where
  | lat | lit | lut | lrt | letVedic | lot | lang | ling | lung | lrng
  deriving DecidableEq, Repr

inductive Replacement where
  | daMarked | rau | ras | unchanged | other
  deriving DecidableEq, Repr

structure Future where
  source : Lakara
  tin : Tin
  proposed : Replacement

private def slot : Number → Nat
  | .sg => 0
  | .du => 1
  | .pl => 2

/-- ḍā retains the initial marker at this step. The list is shared by
both padas. The pada distinction is fully present on the input. -/
def futureEdit (q : Future) : Bool :=
  q.source == .lut && q.tin.person == .prathama &&
    [Replacement.daMarked, .rau, .ras][slot q.tin.num]? == some q.proposed

/-- Read back the ending from the proposed substitute. -/
def futureSpec (q : Future) : Prop :=
  q.source = .lut ∧ ∃ p,
    (q.tin = ⟨p, .prathama, .sg⟩ ∧ q.proposed = .daMarked) ∨
    (q.tin = ⟨p, .prathama, .du⟩ ∧ q.proposed = .rau) ∨
    (q.tin = ⟨p, .prathama, .pl⟩ ∧ q.proposed = .ras)

-- coverage: 2.4.85 | exactLut | In either pada replace exactly the luṭ prathama endings by ḍā, rau and ras in singular, dual and plural order.
-- reading: 2.4.85 | exactLut | Kāśikā applies the ordered correspondence separately to each of the two triples | Underlying lakāra, tiṅ position and proposed replacement before marker deletion | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
theorem exactLut : RuleExact "2.4.85" futureEdit futureSpec := by
  constructor
  · rintro ⟨l, ⟨p, v, n⟩, r⟩
    cases n <;> simp [futureEdit, futureSpec, slot, and_assoc] <;>
      exact fun _ _ => eq_comm
  · exact ⟨⟨.lut, ⟨.atmane, .prathama, .du⟩, .rau⟩, by decide⟩
  · exact ⟨⟨.lut, ⟨.parasmai, .madhyama, .sg⟩, .daMarked⟩, by decide⟩

end Panini.Certified.RootChanges
