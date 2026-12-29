import Panini.RuleExact

/-!
# Marked kṛt affixes in the latter part of 3.2

* [Kāśikā, III.2, including commentaries on 128–188](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
* [Padamañjarī, III.2](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः)

The local step adds a marked affix to the analyzed dhātu, retaining the
actual sequence of preceding elements. The analysis has already identified
the dhātu, meaning, nominal referent and relation of any preverbs. Lexical
keys below refer to entries in this analysis, never arbitrary written
substrings. For example pūṅ and pūñ have distinct keys. A key can stand
for a whole homonymous root family when no finer distinction is made, e.g.
kṣip covers both conjugations in 142. An outer derivational affix is
represented separately, with the full input to that affix as its key.
Its identity is retained even if its later phonological realization is empty.

We test an individual prescription, before resolution against other
prescriptions. A rule prescribing a general affix need not be the eventual
winner. The vetoes below inspect actual matching proposals. Separate
vārttikas adding further lexical items are outside the local sūtra, as are
marker deletion, accent, the ordinary phonological realization of suffixes
and later gender or case affixes. Explicit nipātana operations in the
selected rules are distinguished from ordinary suffixation.
-/
namespace Panini.Certified.Habitual

inductive Stem where
  | root (key : String)
  | derived (input suffix : String)
  deriving DecidableEq

inductive Prior where
  | upa (key : String)
  | word (key : String)
  deriving DecidableEq

inductive Role where
  | agent | objectAsAgent | object | instrument | other
  deriving DecidableEq

inductive Reading where
  | disposition | custom | excellence
  | lifeStage | ability | easyForAgent | enemy | sacrifice | praise
  | motion | sound | anger | adornment | continuity
  | name | guarantor | other
  deriving DecidableEq

inductive Part where
  | prior (p : Prior)
  | base (s : Stem)
  | adjusted (s : Stem) (letters : String)
  | krt (affix : String)
  | perfectOperations
  deriving DecidableEq

inductive Decision where
  | give (form : List Part)
  | block (form : List Part)
  deriving DecidableEq

/-- The closest preverb or accompanying particle comes first in the
analysis. The proposed word instead has its ordinary left-to-right order.
Readings belong to this predication of the verbal action, so e.g.
disposition is a disposition to perform this very action. -/
structure Query where
  stem : Stem
  front : List Prior := []
  present : Bool := true
  role : Role := .agent
  readings : List Reading := []
  vedic : Bool := false
  result : Decision

def assemble (q : Query) (body : Part) (a : String) : List Part :=
  (q.front.map Part.prior).reverse ++ [body,.krt a]

def attach (q : Query) (a : String) := assemble q (.base q.stem) a

def Formation (q : Query) (body : Part) (a : String) (xs : List Part) :=
  xs.reverse = .krt a :: body :: q.front.map Part.prior

def Takes (q : Query) (a : String) :=
  ∃ xs, q.result = .give xs ∧ Formation q (.base q.stem) a xs

theorem formation_iff (q : Query) (body : Part) (a : String) (xs : List Part) :
    Formation q body a xs ↔ xs = assemble q body a := by
  constructor
  · intro h
    unfold Formation at h
    simpa [assemble] using congrArg List.reverse h
  · rintro rfl
    simp [assemble,Formation]

theorem takes_iff (q : Query) (a : String) :
    q.result = .give (attach q a) ↔ Takes q a := by
  simp [Takes,formation_iff,attach]

private def exampleOf (s : Stem) (a : String) (rs : List Reading := [.disposition])
    (ps : List Prior := []) : Query :=
  {stem := s, front := ps, readings := rs,
    result := .give ((ps.map Part.prior).reverse ++ [.base s,.krt a])}

def actor (q : Query) :=
  q.present && [Role.agent,.objectAsAgent].contains q.role

def Actor (q : Query) :=
  q.present = true ∧ (q.role = .agent ∨ q.role = .objectAsAgent)

theorem actor_iff (q : Query) : actor q = true ↔ Actor q := by
  simp [actor,Actor]

def direct (q : Query) (a : String) :=
  actor q && q.result == .give (attach q a)

def Direct (q : Query) (a : String) :=
  Actor q ∧ Takes q a

theorem direct_iff (q : Query) (a : String) : direct q a = true ↔ Direct q a := by
  simp [direct,Direct,actor_iff,takes_iff]

/-!
## Independent present-agent formations

For 128–133 the present context of 123 continues. Padamañjarī at
128 specifically rejects treating these as replacements for laṭ.
Thus a verbal pada requirement from a finite form does not restrict
these affixes. The subject of 132 is a principal sacrificial participant.
A priest who is also a principal, as in a sattra, qualifies in that role.
-/

def purifying (q : Query) :=
  [Stem.root "pūṅ",.root "yaj"].contains q.stem && direct q "śānan"

def Purifying (q : Query) :=
  (q.stem = .root "pūṅ" ∨ q.stem = .root "yaj") ∧ Direct q "śānan"

-- coverage: 3.2.128 | exactPurifying | Affix independent śānan to pūṅ and yaj in present agent reference.
-- reading: 3.2.128 | exactPurifying | Padamañjarī on direct kṛt status without laṭ replacement or a finite pada test. | Resolved verbal stem, preceding elements, time, semantic role and proposed marked word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactPurifying : RuleExact "3.2.128" purifying Purifying := by
  refine ⟨?_,⟨exampleOf (.root "pūṅ") "śānan" [],by decide⟩,
    ⟨exampleOf (.root "pūñ") "śānan" [],by decide⟩⟩
  intro q
  simp [purifying,Purifying,direct_iff]

def character (q : Query) :=
  [Reading.disposition,.lifeStage,.ability].any q.readings.contains && direct q "cānaś"

def Character (q : Query) :=
  (.disposition ∈ q.readings ∨ .lifeStage ∈ q.readings ∨ .ability ∈ q.readings) ∧
  Direct q "cānaś"

-- coverage: 3.2.129 | exactCharacter | Affix cānaś for disposition, bodily stage of life or capacity of a present agent.
-- reading: 3.2.129 | exactCharacter | Kāśikā on all three readings, with Padamañjarī allowing parasmaipadin bases too. | Resolved action, agent role, time, senses in use and proposed affixed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactCharacter : RuleExact "3.2.129" character Character := by
  refine ⟨?_,⟨exampleOf (.root "pac") "cānaś" [.ability],by decide⟩,
    ⟨exampleOf (.root "pac") "cānaś" [.custom],by decide⟩⟩
  intro q
  simp [character,Character,direct_iff,List.any_eq_true,or_and_right,exists_or]

def effortless (q : Query) :=
  [Stem.root "iṅ",.derived "dhṛ" "ṇic"].contains q.stem &&
  q.readings.contains .easyForAgent && direct q "śatṛ"

def Effortless (q : Query) :=
  (q.stem = .root "iṅ" ∨ q.stem = .derived "dhṛ" "ṇic") ∧
  .easyForAgent ∈ q.readings ∧ Direct q "śatṛ"

private def study := exampleOf (.root "iṅ") "śatṛ" [.easyForAgent] [.upa "adhi"]

-- coverage: 3.2.130 | exactEffortless | Affix śatṛ for present iṅ and dhārayati when the action is easy for this agent.
-- reading: 3.2.130 | exactEffortless | Kāśikā assessing ease for the agent and Padamañjarī identifying dhāri as dhārayati. | Lexical root or causative analysis, ease of this act, role, time and proposed word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactEffortless : RuleExact "3.2.130" effortless Effortless := by
  refine ⟨?_,⟨study,by decide⟩,⟨{study with readings := [.ability]},by decide⟩⟩
  intro q
  simp [effortless,Effortless,direct_iff,and_assoc]

def enmity (q : Query) :=
  q.stem == .root "dviṣ" && q.readings.contains .enemy && direct q "śatṛ"

def Enmity (q : Query) :=
  q.stem = .root "dviṣ" ∧ .enemy ∈ q.readings ∧ Direct q "śatṛ"

-- coverage: 3.2.131 | exactEnmity | Affix śatṛ to dviṣ where the present agent is an enemy.
-- reading: 3.2.131 | exactEnmity | Kāśikā interpreting amitra as enemy, distinct from dislike within a relationship. | Lexical entry, reading of the agent in context, role, time and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactEnmity : RuleExact "3.2.131" enmity Enmity := by
  refine ⟨?_,⟨exampleOf (.root "dviṣ") "śatṛ" [.enemy],by decide⟩,
    ⟨exampleOf (.root "dviṣ") "śatṛ" [],by decide⟩⟩
  intro q
  simp [enmity,Enmity,direct_iff,and_assoc]

structure Pressing where
  q : Query
  person : Nat
  principals : List Nat

def sacrifice (s : Pressing) :=
  s.q.stem == .root "suñ" && s.q.readings.contains .sacrifice &&
  s.principals.contains s.person && direct s.q "śatṛ"

def Sacrifice (s : Pressing) :=
  s.q.stem = .root "suñ" ∧ .sacrifice ∈ s.q.readings ∧
  s.person ∈ s.principals ∧ Direct s.q "śatṛ"

private def soma : Pressing := ⟨exampleOf (.root "suñ") "śatṛ" [.sacrifice],2,[1,2]⟩

-- coverage: 3.2.132 | exactSacrifice | Affix śatṛ to sacrificial suñ for a principal participant, including a joint sponsor.
-- reading: 3.2.132 | exactSacrifice | Kāśikā and Padamañjarī on saṃyoga excluding an officiant acting only for someone else. | Verbal analysis, sacrificial use, participant and list of principals, present agent and result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactSacrifice : RuleExact "3.2.132" sacrifice Sacrifice := by
  refine ⟨?_,⟨soma,by decide⟩,⟨{soma with person := 3},by decide⟩⟩
  intro s
  simp [sacrifice,Sacrifice,direct_iff,and_assoc]

def praise (q : Query) :=
  q.stem == .root "arh" && q.readings.contains .praise && direct q "śatṛ"

def Praise (q : Query) :=
  q.stem = .root "arh" ∧ .praise ∈ q.readings ∧ Direct q "śatṛ"

-- coverage: 3.2.133 | exactPraise | Affix śatṛ to present agentive arh in commendation.
-- reading: 3.2.133 | exactPraise | Kāśikā excluding mere desert of punishment from praśaṃsā. | Lexical base, evaluative sense, time, semantic role and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPraise : RuleExact "3.2.133" praise Praise := by
  refine ⟨?_,⟨exampleOf (.root "arh") "śatṛ" [.praise],by decide⟩,
    ⟨exampleOf (.root "arh") "śatṛ" [.other],by decide⟩⟩
  intro q
  simp [praise,Praise,direct_iff,and_assoc]

/-!
## The group governed by 134

The three readings are independent. A disposition is spontaneous conduct
independent of a desired reward. Custom means doing it as one's practice or
duty even without such a disposition. Excellence means performing this act
well, again without requiring the first reading. The inherited qualifier is
about the agent of this action. Present time comes separately from 123.

The instruction acts on a list of prior candidate analyses. Its own range
is the following provisions through the named kvip in 177, inclusive. A
later explicit extension of that kvip is a distinct question.
-/
def typical (q : Query) :=
  [Reading.disposition,.custom,.excellence].any q.readings.contains

def Typical (q : Query) :=
  Reading.disposition ∈ q.readings ∨ .custom ∈ q.readings ∨ .excellence ∈ q.readings

theorem typical_iff (q : Query) : typical q = true ↔ Typical q := by
  simp [typical,Typical,List.any_eq_true,or_and_right,exists_or]

def keep (q : Query) :=
  [Role.agent,.objectAsAgent].contains q.role && typical q

def Relevant (q : Query) :=
  (q.role = .agent ∨ q.role = .objectAsAgent) ∧ Typical q

theorem keep_iff (q : Query) : keep q = true ↔ Relevant q := by
  simp [keep,Relevant,typical_iff]

def Retained : List Query → List Query → Prop
  | [], ys => ys = []
  | x :: xs, ys =>
    (Relevant x ∧ ∃ zs, ys = x :: zs ∧ Retained xs zs) ∨
    (¬ Relevant x ∧ Retained xs ys)

deriving instance DecidableEq for Query

theorem filter_iff (xs ys : List Query) : ys = xs.filter keep ↔ Retained xs ys := by
  induction xs generalizing ys with
  | nil => simp [Retained]
  | cons x xs ih =>
    cases he : keep x
    · have h := mt (keep_iff x).mpr (by simp [he])
      simp [Retained,h,he,ih]
    · have h := (keep_iff x).mp he
      simp only [Retained,h,not_true_eq_false,false_and,or_false,true_and,
        List.filter_cons,he,if_true,← ih]
      simp

structure Scope where
  chapter : Nat
  pada : Nat
  number : Nat
  before : List Query
  after : List Query

def scope (s : Scope) :=
  (s.chapter,s.pada) == (3,2) && decide (135 ≤ s.number ∧ s.number ≤ 177) &&
    s.after == s.before.filter keep

def ScopeSpec (s : Scope) :=
  s.chapter = 3 ∧ s.pada = 2 ∧ 134 < s.number ∧ s.number < 178 ∧
    Retained s.before s.after

private def endScope : Scope :=
  let v := exampleOf (.root "bhās") "kvip"
  ⟨3,2,177,[v,{v with role := .object},v],[v,v]⟩

-- coverage: 3.2.134 | exactScope | Carry the agent qualification through 3.2.177 inclusive, retaining in order the analyses with any of the three readings.
-- reading: 3.2.134 | exactScope | Kāśikā taking ā inclusively and identifying each tat with the action expressed by the dhātu. | Target chapter, pāda and number, prior analyses with agent roles and dispositions, customs or skills and proposed survivors. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactScope : RuleExact "3.2.134" scope ScopeSpec := by
  refine ⟨?_,⟨endScope,by decide⟩,⟨{endScope with number := 178},by decide⟩⟩
  intro s
  have h : 135 ≤ s.number ∧ s.number ≤ 177 ↔ 134 < s.number ∧ s.number < 178 := by omega
  simp [scope,ScopeSpec,h,filter_iff,and_assoc]

def grant (q : Query) (a : String) := actor q && typical q && q.result == .give (attach q a)

def Licensed (q : Query) (a : String) :=
  q.present = true ∧ Relevant q ∧ Takes q a

theorem grant_iff (q : Query) (a : String) : grant q a = true ↔ Licensed q a := by
  simp [grant,Licensed,actor_iff,Actor,Relevant,typical_iff,takes_iff,and_assoc]

def listed (q : Query) (stems : List Stem) (a : String) :=
  stems.contains q.stem && grant q a

theorem listed_iff (q : Query) (stems : List Stem) (a : String) :
    listed q stems a = true ↔ q.stem ∈ stems ∧ Licensed q a := by
  simp [listed,grant_iff]

/- At 135 every base may enter the default rule. The added class of
unprefixed priests outside the three meanings and the further formations
introduced as vārttikas are separate from that general prescription, see
Padamañjarī at 135. Its heading there misprints the pāda number. -/

-- coverage: 3.2.135 | exactGeneral | Supply default tṛn to any verbal base in present agentive use under 134 before more specific rules compete.
-- reading: 3.2.135 | exactGeneral | Kāśikā on sarvadhātubhyaḥ, with Padamañjarī separating the additional vārttika on priests outside the three readings. | Any dhātu and preverbs, present role and readings of its action, proposed marked formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactGeneral : RuleExact "3.2.135" (fun q => grant q "tṛn")
    (fun q => q.present = true ∧ Relevant q ∧ Takes q "tṛn") := by
  refine ⟨?_,⟨exampleOf (.root "kṛñ") "tṛn" [.excellence],by decide⟩,
    ⟨exampleOf (.root "kṛñ") "tṛn" [.ability],by decide⟩⟩
  intro q
  exact grant_iff q "tṛn"

/-!
## Iṣṇuc, gsnu and knu

For 136 the separate citation of ut in each combination excludes
adding sam to ut-pat. The uncombined roots have no such prefix
requirement. See Padamañjarī at 136 on the exact combined forms and
at 141 for unmad. The lexical root kṛñ is karoti, jan is janī, pac
is the cooking root, pat is the motion root and mad is madī in joy.
We use the lexical keys madī, trap and vṛt for these
specific entries, with ut as the underlying preverb also in unmad.
-/
def adorned : List (List Prior × Stem) :=
  [([.word "alam"],.root "kṛñ"),([.upa "ā",.upa "nis"],.root "kṛñ"),
   ([.upa "pra"],.root "jan"),([.upa "ut"],.root "pac"),
   ([.upa "ut"],.root "pat"),([.upa "ut"],.root "madī"),
   ([.upa "apa"],.root "trap")]

def combination (q : Query) (pairs : List (List Prior × Stem)) (free : List Stem) :=
  pairs.contains (q.front,q.stem) || free.contains q.stem

theorem combination_iff (q : Query) (pairs : List (List Prior × Stem)) (free : List Stem) :
    combination q pairs free = true ↔ (q.front,q.stem) ∈ pairs ∨ q.stem ∈ free := by
  simp [combination]

def ishnu (q : Query) :=
  combination q adorned [.root "ruc",.root "vṛt",.root "vṛdh",.root "sah",.root "car"] &&
  grant q "iṣṇuc"

def IshnuRoots (q : Query) :=
  ((q.front = [.word "alam"] ∨ q.front = [.upa "ā",.upa "nis"]) ∧ q.stem = .root "kṛñ") ∨
  (q.front = [.upa "pra"] ∧ q.stem = .root "jan") ∨
  (q.front = [.upa "ut"] ∧
    (q.stem = .root "pac" ∨ q.stem = .root "pat" ∨ q.stem = .root "madī")) ∨
  (q.front = [.upa "apa"] ∧ q.stem = .root "trap") ∨
  q.stem = .root "ruc" ∨ q.stem = .root "vṛt" ∨ q.stem = .root "vṛdh" ∨
  q.stem = .root "sah" ∨ q.stem = .root "car"

-- coverage: 3.2.136 | exactIshnu | Supply iṣṇuc for the twelve named combinations or bases in the present disposition, custom or excellence construction.
-- reading: 3.2.136 | exactIshnu | Padamañjarī on exact prefixed citations, distinguishing pat from the variant pad and madī from the curādi root. | Lexical entries, complete preceding elements, time, agency and readings of the action, proposed result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactIshnu : RuleExact "3.2.136" ishnu
    (fun q => IshnuRoots q ∧ Licensed q "iṣṇuc") := by
  refine ⟨?_,⟨exampleOf (.root "pat") "iṣṇuc" [.custom] [.upa "ut"],by decide⟩,
    ⟨exampleOf (.root "pat") "iṣṇuc" [.custom] [.upa "ut",.upa "sam"],by decide⟩⟩
  intro q
  simp [ishnu,combination_iff,adorned,IshnuRoots,grant_iff,and_or_left,
    or_and_right,or_assoc]

def derivedBy (s : Stem) (as : List String) :=
  match s with
  | .root _ => false
  | .derived _ outer => as.contains outer

theorem derivedBy_iff (s : Stem) (as : List String) :
    derivedBy s as = true ↔ ∃ r a, s = .derived r a ∧ a ∈ as := by
  cases s <;> simp [derivedBy,and_assoc]

/-!
At 137 we take ṇeḥ as a common designation of the two derivational
affixes ṇic and ṇiṅ. Kāśikā 3.2.137 says ṇyanta and illustrates it with
causatives. Its terminology can be checked in [Kāśikā III.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/).
At 3.1.20 it explains ṇ in ṇiṅ by the common reference in 6.4.51.
At 3.1.48 it expressly includes the ṇiṅ branch of kam in the general
ṇyanta provision, reserving the extra instruction for the branch without
ṇiṅ. Thus our input is the actual outer suffix in the analysis. The
optional choice of ṇiṅ in 3.1.30–31 is upstream. The later ay substitution
before iṣṇu belongs to [6.4.55](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/).

The tests with puccha and kam check this extension of the grammatical
class, without asserting attestation of those particular Vedic words.
-/
def vedicIshnu (q : Query) :=
  q.vedic && derivedBy q.stem ["ṇic","ṇiṅ"] && grant q "iṣṇuc"

def VedicIshnuSpec (q : Query) :=
  q.vedic = true ∧
  ((∃ r, q.stem = .derived r "ṇic") ∨ (∃ r, q.stem = .derived r "ṇiṅ")) ∧
  Licensed q "iṣṇuc"

private def holding := {exampleOf (.derived "dhṛ" "ṇic") "iṣṇuc" with vedic := true}

private def tail : Query :=
  {stem := .derived "puccha" "ṇiṅ",front := [.upa "ut"],vedic := true,
   readings := [.custom],result := .give
     [.prior (.upa "ut"),.base (.derived "puccha" "ṇiṅ"),.krt "iṣṇuc"]}

-- coverage: 3.2.137 | exactVedicIshnu | Affix iṣṇuc to ṇic- or ṇiṅ-final dhātus in the Vedic domain of 134.
-- reading: 3.2.137 | exactVedicIshnu | Kāśikā on ṇyanta as a common designation, read with 3.1.20 and 3.1.48 on ṇiṅ. | Register, immediate derivational suffix, its input, present time, qualified agency and proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVedicIshnu : RuleExact "3.2.137" vedicIshnu VedicIshnuSpec := by
  refine ⟨?_,⟨tail,by decide⟩,⟨{tail with vedic := false},by decide⟩⟩
  intro q
  have h : derivedBy q.stem ["ṇic","ṇiṅ"] = true ↔
      (∃ r, q.stem = .derived r "ṇic") ∨ (∃ r, q.stem = .derived r "ṇiṅ") := by
    simp [derivedBy_iff,and_or_left,exists_or]
  simp only [vedicIshnu,VedicIshnuSpec,Bool.and_eq_true,h,grant_iff,and_assoc]

private def vedicBase (s : Stem) :=
  {exampleOf s "iṣṇuc" [.excellence] with vedic := true}

theorem niControls :
    vedicIshnu holding = true ∧
    vedicIshnu tail = true ∧
    vedicIshnu (vedicBase (.derived "kam" "ṇiṅ")) = true ∧
    vedicIshnu (vedicBase (.root "kam")) = false ∧
    vedicIshnu (vedicBase (.derived "kam" "san")) = false ∧
    vedicIshnu {tail with readings := [.ability]} = false ∧
    vedicIshnu {tail with
      result := .give [.prior (.upa "ut"),.base (.derived "puccha" "ṇic"),.krt "iṣṇuc"]} = false := by
  decide

/- The key gsnu records the marker explicitly identified by both
commentaries at 139. The pinned k in ksnu is its devoiced citation.
The Vedic addition for daṃś is separately labelled an upasaṃkhyāna.
At 140 kṣip includes both conjugational entries. -/
def gsnuBases := [Stem.root "glā",.root "ji",.root "sthā",.root "bhū"]

-- coverage: 3.2.139 | exactGsnu | Affix the git suffix gsnu to glā, ji, sthā and inherited bhū, without a Vedic restriction.
-- reading: 3.2.139 | exactGsnu | Kāśikā marking the underlying g of cited ksnu and taking ca to include bhū. | Verbal entry, preverbs, present qualified agent and proposed formation before marker loss. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactGsnu : RuleExact "3.2.139" (fun q => listed q gsnuBases "gsnu")
    (fun q => (q.stem = .root "glā" ∨ q.stem = .root "ji" ∨
      q.stem = .root "sthā" ∨ q.stem = .root "bhū") ∧ Licensed q "gsnu") := by
  refine ⟨?_,⟨exampleOf (.root "bhū") "gsnu",by decide⟩,
    ⟨exampleOf (.root "sthā") "ksnu",by decide⟩⟩
  intro q
  simp [listed_iff,gsnuBases]

def knuBases := [Stem.root "tras",.root "gṛdh",.root "dhṛṣ",.root "kṣip"]

-- coverage: 3.2.140 | exactKnu | Affix knu to tras, gṛdh, dhṛṣ or kṣip under the three qualifying agent readings.
-- reading: 3.2.140 | exactKnu | Kāśikā taking the four root citations with their distinct knu suffix. | Root identity, preceding elements, time, role, meanings and proposed marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKnu : RuleExact "3.2.140" (fun q => listed q knuBases "knu")
    (fun q => (q.stem = .root "tras" ∨ q.stem = .root "gṛdh" ∨
      q.stem = .root "dhṛṣ" ∨ q.stem = .root "kṣip") ∧ Licensed q "knu") := by
  refine ⟨?_,⟨exampleOf (.root "dhṛṣ") "knu",by decide⟩,
    ⟨exampleOf (.root "dhṛṣ") "gsnu",by decide⟩⟩
  intro q
  simp [listed_iff,knuBases]

/-!
## Ghinuṇ

The eight lexical keys below are the specified divādi entries.
Madī and its preverbs give a nontrivial intersection with 136.
The Padamañjarī at 141 explicitly justifies both outputs for unmad.
-/
def eight := [Stem.root "śam",.root "tam",.root "dam",.root "śram",
  .root "bhram",.root "kṣam",.root "klam",.root "madī"]

def EightSpec (q : Query) :=
  (q.stem = .root "śam" ∨ q.stem = .root "tam" ∨ q.stem = .root "dam" ∨
   q.stem = .root "śram" ∨ q.stem = .root "bhram" ∨ q.stem = .root "kṣam" ∨
   q.stem = .root "klam" ∨ q.stem = .root "madī") ∧ Licensed q "ghinuṇ"

private def unmad (a : String) := exampleOf (.root "madī") a [.disposition] [.upa "ut"]

-- coverage: 3.2.141 | exactEight | Affix ghinuṇ to exactly eight divādi entries from śam through madī, including prefixed madī.
-- reading: 3.2.141 | exactEight | Padamañjarī enumerating all eight and explaining overlap with 136. | Resolved divādi keys, preverbs, present agentive use under 134 and proposed result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactEight : RuleExact "3.2.141" (fun q => listed q eight "ghinuṇ") EightSpec := by
  refine ⟨?_,⟨unmad "ghinuṇ",by decide⟩,⟨exampleOf (.root "as.throw") "ghinuṇ",by decide⟩⟩
  intro q
  simp [listed_iff,eight,EightSpec]

theorem twoMadForms :
    ishnu (unmad "iṣṇuc") = true ∧ listed (unmad "ghinuṇ") eight "ghinuṇ" = true ∧
    ishnu (exampleOf (.root "madī") "iṣṇuc") = false := by decide

/-!
The 142 list uses pṛc of rudhādi, rudh in the sense of obstruction
(the first Padamañjarī interpretation), and devṛ of bhvādi. Following
Kāśikā both kṣip entries and both yuj entries, concentration and
joining, are included. The other root keys likewise denote the entries
in the commentary. The exact combinations are tested before prefix
sandhi. In particular abhyāhan has abhi followed by ā.
The supplied spelling of the rañj radical is made explicit on output
to express the nasal loss identified by the Kāśikā.
-/
def sets142 : List (List Prior × Stem) :=
  [([.upa "sam"],.root "pṛc.7"),([.upa "sam"],.root "sṛj"),
   ([.upa "sam"],.root "jvar"),([.upa "anu"],.root "rudh.7"),
   ([.upa "ā"],.root "yam"),([.upa "ā"],.root "yas"),
   ([.upa "ā"],.root "krīḍ"),([.upa "ā"],.root "muṣ"),
   ([.upa "pari"],.root "sṛ"),([.upa "pari"],.root "devṛ.1"),
   ([.upa "pari"],.root "kṣip"),([.upa "pari"],.root "raṭ"),
   ([.upa "pari"],.root "vad"),([.upa "pari"],.root "dah"),
   ([.upa "pari"],.root "muh"),([.upa "vi"],.root "vic"),
   ([.upa "ati"],.root "car"),([.upa "apa"],.root "car"),
   ([.upa "ā",.upa "abhi"],.root "han")]

def free142 := [Stem.root "duṣ",.root "dviṣ",.root "druh",.root "duh",.root "yuj",
    .root "tyaj",.root "rañj",.root "bhaj"]

def Sets142 (q : Query) :=
  (q.front = [.upa "sam"] ∧
     (q.stem = .root "pṛc.7" ∨ q.stem = .root "sṛj" ∨ q.stem = .root "jvar")) ∨
  (q.front = [.upa "anu"] ∧ q.stem = .root "rudh.7") ∨
  (q.front = [.upa "ā"] ∧
     (q.stem = .root "yam" ∨ q.stem = .root "yas" ∨
      q.stem = .root "krīḍ" ∨ q.stem = .root "muṣ")) ∨
  (q.front = [.upa "pari"] ∧
     (q.stem = .root "sṛ" ∨ q.stem = .root "devṛ.1" ∨ q.stem = .root "kṣip" ∨
      q.stem = .root "raṭ" ∨ q.stem = .root "vad" ∨ q.stem = .root "dah" ∨
      q.stem = .root "muh")) ∨
  (q.front = [.upa "vi"] ∧ q.stem = .root "vic") ∨
  ((q.front = [.upa "ati"] ∨ q.front = [.upa "apa"]) ∧ q.stem = .root "car") ∨
  (q.front = [.upa "ā",.upa "abhi"] ∧ q.stem = .root "han") ∨
  q.stem = .root "duṣ" ∨ q.stem = .root "dviṣ" ∨ q.stem = .root "druh" ∨
  q.stem = .root "duh" ∨ q.stem = .root "yuj" ∨ q.stem = .root "tyaj" ∨
  q.stem = .root "rañj" ∨ q.stem = .root "bhaj"

private theorem sets142_iff (q : Query) :
    combination q sets142 free142 = true ↔ Sets142 q := by
  simp only [combination_iff,sets142,free142,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,Sets142,and_or_left,or_and_right,or_assoc]

def change (q : Query) (letters a : String) :=
  actor q && typical q &&
    q.result == .give (assemble q (.adjusted q.stem letters) a)

def Changed (q : Query) (letters a : String) :=
  q.present = true ∧ Relevant q ∧
    ∃ xs, q.result = .give xs ∧ Formation q (.adjusted q.stem letters) a xs

theorem change_iff (q : Query) (letters a : String) :
    change q letters a = true ↔ Changed q letters a := by
  simp [change,Changed,actor_iff,Actor,Relevant,typical_iff,formation_iff,and_assoc]

def extended (q : Query) :=
  combination q sets142 free142 &&
  if q.stem == .root "rañj" then change q (String.mk ("rañj".toList.erase 'ñ')) "ghinuṇ"
  else grant q "ghinuṇ"

def Extended (q : Query) :=
  Sets142 q ∧
  ((q.stem = .root "rañj" ∧ Changed q "raj" "ghinuṇ") ∨
   (q.stem ≠ .root "rañj" ∧ Licensed q "ghinuṇ"))

private def ragi : Query :=
  {stem := .root "rañj",readings := [.custom],
   result := .give [.adjusted (.root "rañj") "raj",.krt "ghinuṇ"]}

-- coverage: 3.2.142 | exactExtended | Add ghinuṇ on the twenty-seven listed combinations and roots, including the special nasal loss in rañj.
-- reading: 3.2.142 | exactExtended | Kāśikā on root distinctions and rañj with Padamañjarī on matching the full named prefix sequences and the rudhādi reading of rudh. | Complete preverbs, lexical entries with kṣip and yuj grouped as specified, agent, time, readings and candidate word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactExtended : RuleExact "3.2.142" extended Extended := by
  refine ⟨?_,⟨ragi,by decide⟩,⟨exampleOf (.root "rañj") "ghinuṇ",by decide⟩⟩
  intro q
  have h : String.mk ("rañj".toList.erase 'ñ') = "raj" := by decide
  by_cases e : q.stem = .root "rañj" <;>
    simp only [extended,Extended,Bool.and_eq_true,sets142_iff,beq_iff_eq,h] <;>
    simp [e,grant_iff,change_iff]

/- In 143–145 the controlling preverb is given separately in the
locative. The closest preverb is the immediate upapada in this analysis.
Kaṣ is in the injury sense, las is the entry for association and play,
katth for praise and srambh for trust. Laṣ expresses desire. At 145
vas is the root of dwelling, excluding the root of covering. -/
def governed (q : Query) (ps : List String) (ss : List Stem) :=
  ps.any (fun p => q.front.head? == some (.upa p)) && listed q ss "ghinuṇ"

def WithPreverb (q : Query) (p : String) :=
  ∃ rest, q.front = .upa p :: rest

theorem governed_iff (q : Query) (ps : List String) (ss : List Stem) :
    governed q ps ss = true ↔
    (∃ p ∈ ps, WithPreverb q p) ∧ q.stem ∈ ss ∧ Licensed q "ghinuṇ" := by
  simp [governed,List.any_eq_true,WithPreverb,listed_iff,List.head?_eq_some_iff]

def viSet := [Stem.root "kaṣ",.root "las",.root "katth",.root "srambh"]

-- coverage: 3.2.143 | exactVi | Affix ghinuṇ to kaṣ, las, katth and srambh with vi as governing preverb.
-- reading: 3.2.143 | exactVi | Kāśikā on vi as upapada for precisely the four cited entries. | Immediate preverb, lexical base, present agentive readings and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVi : RuleExact "3.2.143" (fun q => governed q ["vi"] viSet)
    (fun q => WithPreverb q "vi" ∧ (q.stem = .root "kaṣ" ∨ q.stem = .root "las" ∨
      q.stem = .root "katth" ∨ q.stem = .root "srambh") ∧ Licensed q "ghinuṇ") := by
  refine ⟨?_,⟨exampleOf (.root "las") "ghinuṇ" [.disposition] [.upa "vi"],by decide⟩,
    ⟨exampleOf (.root "las") "ghinuṇ",by decide⟩⟩
  intro q
  simp [governed_iff,viSet]

-- coverage: 3.2.144 | exactDesire | Affix ghinuṇ to laṣ with apa or inherited vi.
-- reading: 3.2.144 | exactDesire | Kāśikā interpreting ca cumulatively, separating laṣ from las at 143. | Root entry, controlling preverb, present agency and readings, proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactDesire : RuleExact "3.2.144" (fun q => governed q ["apa","vi"] [.root "laṣ"])
    (fun q => (WithPreverb q "apa" ∨ WithPreverb q "vi") ∧
      q.stem = .root "laṣ" ∧ Licensed q "ghinuṇ") := by
  refine ⟨?_,⟨exampleOf (.root "laṣ") "ghinuṇ" [.custom] [.upa "vi"],by decide⟩,
    ⟨exampleOf (.root "las") "ghinuṇ" [.custom] [.upa "apa"],by decide⟩⟩
  intro q
  simp [governed_iff,exists_or,or_and_right]

def praSet := [Stem.root "lap",.root "sṛ",.root "dru",.root "math",.root "vad",.root "vas.dwell"]

-- coverage: 3.2.145 | exactPra | Affix ghinuṇ to the six specified verbal entries with pra.
-- reading: 3.2.145 | exactPra | Kāśikā explicitly separating the residential vas from vas of covering. | Preverb structure, resolved root entry, qualifying present use and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactPra : RuleExact "3.2.145" (fun q => governed q ["pra"] praSet)
    (fun q => WithPreverb q "pra" ∧ (q.stem = .root "lap" ∨ q.stem = .root "sṛ" ∨
      q.stem = .root "dru" ∨ q.stem = .root "math" ∨ q.stem = .root "vad" ∨
      q.stem = .root "vas.dwell") ∧ Licensed q "ghinuṇ") := by
  refine ⟨?_,⟨exampleOf (.root "vas.dwell") "ghinuṇ" [.custom] [.upa "pra"],by decide⟩,
    ⟨exampleOf (.root "vas.cover") "ghinuṇ" [.custom] [.upa "pra"],by decide⟩⟩
  intro q
  simp [governed_iff,praSet]

/-!
## Vuñ

Kāśikā's final asūya in 146 corresponds to asūño in the pinned
recitation. We take the kaṇḍvādi derivation described by Padamañjarī,
and both kliś entries described by Kāśikā. The ṇic formations vi-nāś
and pari-vādi are distinct from simple roots. In 147 the two analyses
of devayati are the causative of div in play and the curādi div of
cooing. Either can follow any upasarga.
-/
def vuPairs : List (List Prior × Stem) :=
  [([.upa "vi"],.derived "naś" "ṇic"),
   ([.upa "pari"],.root "kṣip"),([.upa "pari"],.root "raṭ"),
   ([.upa "pari"],.derived "vad" "ṇic"),([.upa "ā",.upa "vi"],.root "bhāṣ")]

def vu (q : Query) :=
  combination q vuPairs [.root "nind",.root "hiṃs",.root "kliś.afflict",
    .root "kliś.obstruct",.root "khād",.derived "asū" "yak"] && grant q "vuñ"

def VuSpec (q : Query) :=
  ((q.front = [.upa "vi"] ∧ q.stem = .derived "naś" "ṇic") ∨
   (q.front = [.upa "pari"] ∧ (q.stem = .root "kṣip" ∨ q.stem = .root "raṭ" ∨
       q.stem = .derived "vad" "ṇic")) ∨
   (q.front = [.upa "ā",.upa "vi"] ∧ q.stem = .root "bhāṣ") ∨
   q.stem = .root "nind" ∨ q.stem = .root "hiṃs" ∨ q.stem = .root "kliś.afflict" ∨
   q.stem = .root "kliś.obstruct" ∨ q.stem = .root "khād" ∨
   q.stem = .derived "asū" "yak") ∧ Licensed q "vuñ"

-- coverage: 3.2.146 | exactVu | Affix vuñ on the ten named citations, including both kliś entries and the specific derived bases.
-- reading: 3.2.146 | exactVu | Kāśikā on both kliś entries, with Padamañjarī on ṇic and the kaṇḍvādi form of asūyati. | Complete prefix sequence, exact verbal entry and derivational layer, agentive time and senses, candidate word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactVu : RuleExact "3.2.146" vu VuSpec := by
  refine ⟨?_,⟨exampleOf (.derived "vad" "ṇic") "vuñ" [.custom] [.upa "pari"],by decide⟩,
    ⟨exampleOf (.root "vad") "vuñ" [.custom] [.upa "pari"],by decide⟩⟩
  intro q
  simp [vu,VuSpec,combination_iff,vuPairs,grant_iff,and_or_left,or_assoc]

def withUpa (q : Query) :=
  q.front.any (fun p => match p with | .upa _ => true | .word _ => false) &&
    listed q [.derived "div.play" "ṇic",.derived "div.coo" "ṇic",.root "kruś"] "vuñ"

def WithUpaSpec (q : Query) :=
  (∃ p, Prior.upa p ∈ q.front) ∧
  (q.stem = .derived "div.play" "ṇic" ∨ q.stem = .derived "div.coo" "ṇic" ∨
   q.stem = .root "kruś") ∧ Licensed q "vuñ"

-- coverage: 3.2.147 | exactWithUpa | Affix vuñ for prefixed devayati or kruś, allowing any upasarga.
-- reading: 3.2.147 | exactWithUpa | Padamañjarī including both the causative and the curādi analysis of devayati. | Upasarga versus other companions, resolved verbal entry, present qualified agent and result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactWithUpa : RuleExact "3.2.147" withUpa WithUpaSpec := by
  refine ⟨?_,⟨exampleOf (.root "kruś") "vuñ" [.disposition] [.upa "ā"],by decide⟩,
    ⟨exampleOf (.root "kruś") "vuñ",by decide⟩⟩
  intro q
  simp [withUpa,WithUpaSpec,List.any_eq_true,listed_iff]
  intro _ _
  constructor
  · rintro ⟨p,hp,h⟩
    cases p with
    | upa x => exact ⟨x,hp⟩
    | word _ => contradiction
  · rintro ⟨p,hp⟩
    exact ⟨.upa p,hp,rfl⟩

/-!
## The positive contributions to yuc and their vetoes

The phonemes are supplied as a sequence of the analyzed dhātu at
this stage, excluding preverbs and deleted markers. The separate
inventory of marker accents belongs to the whole derived dhātu. This
permits the inherited anudātta marker in jugups and mīmāṃs (Padamañjarī
149). Akarmaka is transitivity in the intended use. The check at
150 deliberately admits transitive uses as in Kāśikā's first reading.
-/
inductive Segment where
  | consonant (key : String)
  | vowel (key : String)
  deriving DecidableEq

inductive Accent where
  | low | high | circumflex
  deriving DecidableEq

structure Yuc where
  q : Query
  sounds : List Segment
  markers : List Accent
  transitive : Bool

def motion (s : Yuc) :=
  !s.transitive && [Reading.motion,.sound].any s.q.readings.contains && grant s.q "yuc"

def MotionSpec (s : Yuc) :=
  s.transitive = false ∧ (.motion ∈ s.q.readings ∨ .sound ∈ s.q.readings) ∧
  Licensed s.q "yuc"

private def cal : Yuc :=
  ⟨exampleOf (.root "cal") "yuc" [.custom,.motion],
    [.consonant "c",.vowel "a",.consonant "l"],[],false⟩

-- coverage: 3.2.148 | exactMotion | Affix yuc to intransitive verbs of motion or sound as a positive proposal under 134.
-- reading: 3.2.148 | exactMotion | Kāśikā taking both semantic classes and requiring intransitivity for each, before the following prohibitions. | Analyzed sense and transitivity, present qualifying agent, verbal base and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactMotion : RuleExact "3.2.148" motion MotionSpec := by
  refine ⟨?_,⟨cal,by decide⟩,⟨{cal with transitive := true},by decide⟩⟩
  intro s
  simp [motion,MotionSpec,List.any_eq_true,or_and_right,exists_or,grant_iff,and_assoc]

def startsConsonant : List Segment → Bool
  | .consonant _ :: _ => true
  | _ => false

def marked (s : Yuc) :=
  startsConsonant s.sounds && s.markers.contains .low && !s.transitive && grant s.q "yuc"

def MarkedSpec (s : Yuc) :=
  (∃ c rest, s.sounds = Segment.consonant c :: rest) ∧
  .low ∈ s.markers ∧ s.transitive = false ∧ Licensed s.q "yuc"

private def vrta : Yuc :=
  ⟨exampleOf (.root "vṛt") "yuc", [.consonant "v",.vowel "ṛ",.consonant "t"],[.low],false⟩

-- coverage: 3.2.149 | exactMarked | Propose yuc on an intransitive consonant-initial dhātu bearing an anudātta marker.
-- reading: 3.2.149 | exactMarked | Kāśikā and Padamañjarī on the initial of the whole base and the continued akarmaka requirement. | Base phonemes and marker accents, transitivity, present agency and readings, proposed word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactMarked : RuleExact "3.2.149" marked MarkedSpec := by
  refine ⟨?_,⟨vrta,by decide⟩,⟨{vrta with markers := [.high]},by decide⟩⟩
  intro s
  have h : startsConsonant s.sounds = true ↔
      ∃ c rest, s.sounds = Segment.consonant c :: rest := by
    cases s.sounds with
    | nil => simp [startsConsonant]
    | cons seg tail => cases seg <;> simp [startsConsonant]
  simp [marked,MarkedSpec,h,grant_iff,and_assoc]

def ten := [Stem.root "ju",.derived "kram" "yaṅ",.derived "dram" "yaṅ",.root "sṛ",
  .root "gṛdh",.root "jval",.root "śuc",.root "laṣ",.root "pat",.root "pad"]

def enumerated (s : Yuc) := listed s.q ten "yuc"

def TenSpec (s : Yuc) :=
  (s.q.stem = .root "ju" ∨ s.q.stem = .derived "kram" "yaṅ" ∨
    s.q.stem = .derived "dram" "yaṅ" ∨ s.q.stem = .root "sṛ" ∨
    s.q.stem = .root "gṛdh" ∨ s.q.stem = .root "jval" ∨ s.q.stem = .root "śuc" ∨
    s.q.stem = .root "laṣ" ∨ s.q.stem = .root "pat" ∨ s.q.stem = .root "pad") ∧
  Licensed s.q "yuc"

private def prapad : Yuc :=
  ⟨exampleOf (.root "pad") "yuc" [.custom] [.upa "pra"],
   [.consonant "p",.vowel "a",.consonant "d"],[.low],true⟩

-- coverage: 3.2.150 | exactTen | Supply yuc on the ten cited bases including two intensives and transitive uses.
-- reading: 3.2.150 | exactTen | First Kāśikā reading permitting transitive pad, with Padamañjarī identifying pra-pad and the independent root ju. | Root or yaṅ derivation, preverbs, present agent and senses, proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactTen : RuleExact "3.2.150" enumerated TenSpec := by
  refine ⟨?_,⟨prapad,by decide⟩,⟨cal,by decide⟩⟩
  intro s
  simp [enumerated,TenSpec,listed_iff,ten]

theorem transitiveEntry :
    marked prapad = false ∧ enumerated prapad = true := by decide

def feelings (s : Yuc) :=
  [Reading.anger,.adornment].any s.q.readings.contains && grant s.q "yuc"

def FeelingSpec (s : Yuc) :=
  (.anger ∈ s.q.readings ∨ .adornment ∈ s.q.readings) ∧ Licensed s.q "yuc"

private def ornament : Yuc :=
  ⟨exampleOf (.root "kṛñ") "yuc" [.excellence,.adornment] [.word "alam"],
   [.consonant "k",.vowel "ṛ"],[],true⟩

-- coverage: 3.2.151 | exactFeeling | Propose yuc for any verb used in the sense of anger or adornment before conflict resolution.
-- reading: 3.2.151 | exactFeeling | Kāśikā taking krudh and maṇḍ by meaning, with the separate priority of 136 for alaṃkṛñ illustrated below. | Meaning of the analyzed act, base, preverbs, present agent readings and proposed marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFeeling : RuleExact "3.2.151" feelings FeelingSpec := by
  refine ⟨?_,⟨ornament,by decide⟩,⟨cal,by decide⟩⟩
  intro s
  simp [feelings,FeelingSpec,List.any_eq_true,or_and_right,exists_or,grant_iff]

/-!
The prohibitions operate on a particular proposed yuc formation
reconstructed under 148–151. The attested examples are in the class of
149. We follow the general wording of Kāśikā on final y, examining the
last sound rather than an arbitrary occurrence. For 153 we take the
analysis with the apparently exceptional madhusūdana etc. derived
independently (e.g. lyuṭ), so the stated prohibition remains in force.
The root keys are ṣūd in flowing, dīp in shining and dīkṣ in consecration.
-/
def positive (s : Yuc) := motion s || marked s || enumerated s || feelings s

def propose (s : Yuc) (xs : List Part) : Yuc :=
  {s with q := {s.q with result := .give xs}}

def veto (s : Yuc) :=
  match s.q.result with
  | .block xs => positive (propose s xs)
  | .give _ => false

def Prohibition (s : Yuc) :=
  ∃ xs, s.q.result = .block xs ∧
    (MotionSpec (propose s xs) ∨ MarkedSpec (propose s xs) ∨
     TenSpec (propose s xs) ∨ FeelingSpec (propose s xs))

theorem veto_iff (s : Yuc) : veto s = true ↔ Prohibition s := by
  cases he : s.q.result <;>
    simp [veto,he,Prohibition,positive,exactMotion.iff_spec,exactMarked.iff_spec,
      exactTen.iff_spec,exactFeeling.iff_spec,or_assoc]

def yFinal (s : Yuc) :=
  s.sounds.reverse.head? == some (.consonant "y") && veto s

private def blocking (s : Yuc) : Yuc :=
  {s with q := {s.q with result := .block (attach s.q "yuc")}}

private def knuy : Yuc :=
  ⟨exampleOf (.root "knūy") "yuc" [.disposition,.sound],
   [.consonant "k",.consonant "n",.vowel "ū",.consonant "y"],[.low],false⟩

-- coverage: 3.2.152 | exactYFinal | Veto an actual proposal of yuc from the preceding group when the dhātu ends in y.
-- reading: 3.2.152 | exactYFinal | Kāśikā on a prohibition applying to the final phoneme of the base, with Padamañjarī's examples from 149. | Analyzed base sounds and licensing context of 148–151, role and proposed word to suppress. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactYFinal : RuleExact "3.2.152" yFinal
    (fun s => (∃ xs, s.sounds = xs ++ [.consonant "y"]) ∧ Prohibition s) := by
  refine ⟨?_,⟨blocking knuy,by decide⟩,⟨blocking vrta,by decide⟩⟩
  intro s
  have h : s.sounds.reverse.head? = some (.consonant "y") ↔
      ∃ xs, s.sounds = xs ++ [.consonant "y"] := by
    rw [List.head?_eq_some_iff]
    constructor
    · rintro ⟨xs,hx⟩
      exact ⟨xs.reverse,by simpa using congrArg List.reverse hx⟩
    · rintro ⟨xs,hx⟩
      exact ⟨xs.reverse,by simp [hx]⟩
  simp only [yFinal,Bool.and_eq_true,beq_iff_eq,h,veto_iff]

def excluded (s : Yuc) :=
  [Stem.root "sūd",.root "dīp",.root "dīkṣ"].contains s.q.stem && veto s

def ExcludedSpec (s : Yuc) :=
  (s.q.stem = .root "sūd" ∨ s.q.stem = .root "dīp" ∨ s.q.stem = .root "dīkṣ") ∧
    Prohibition s

private def dip : Yuc :=
  ⟨exampleOf (.root "dīp") "yuc", [.consonant "d",.vowel "ī",.consonant "p"],[.low],false⟩

-- coverage: 3.2.153 | exactExcluded | Suppress the licensed yuc formation on sūd, dīp and dīkṣ.
-- reading: 3.2.153 | exactExcluded | Kāśikā treating apparent exceptions by a different affix, with Padamañjarī on the three lexical entries. | Entry, positive yuc context including sounds and accent, complete formation under veto. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactExcluded : RuleExact "3.2.153" excluded ExcludedSpec := by
  refine ⟨?_,⟨blocking dip,by decide⟩,⟨blocking {dip with markers := []},by decide⟩⟩
  intro s
  simp [excluded,ExcludedSpec,veto_iff]

def allowYuc (s : Yuc) :=
  let b := blocking s
  let a := {s.q with result := .give (attach s.q "iṣṇuc")}
  positive s && !yFinal b && !excluded b &&
    !(a.front == [.word "alam"] && a.stem == .root "kṛñ" &&
      a.readings.contains .adornment && ishnu a)

theorem priorityAndVetos :
    feelings ornament = true ∧ allowYuc ornament = false ∧
    marked knuy = true ∧ allowYuc knuy = false ∧
    marked dip = true ∧ allowYuc dip = false ∧ allowYuc prapad = true := by decide

/-!
## Ukañ, ṣākan and ini

Vṛṣ here is the root of sprinkling, kam of desire and śṝ of injury.
For 155 the Nyāsa explicitly identifies kuṭṭ and luṇṭ as curādi forms
and compares the Vedic ṇic prescription.
-/
def ukaSet := [Stem.root "laṣ",.root "pat",.root "pad",.root "sthā",.root "bhū",
  .root "vṛṣ",.root "han",.root "kam",.root "gam",.root "śṝ"]

def UkaSpec (q : Query) :=
  (q.stem = .root "laṣ" ∨ q.stem = .root "pat" ∨ q.stem = .root "pad" ∨
   q.stem = .root "sthā" ∨ q.stem = .root "bhū" ∨ q.stem = .root "vṛṣ" ∨
   q.stem = .root "han" ∨ q.stem = .root "kam" ∨ q.stem = .root "gam" ∨
   q.stem = .root "śṝ") ∧ Licensed q "ukañ"

private def desire (a : String) := exampleOf (.root "laṣ") a [.disposition] [.upa "apa"]

-- coverage: 3.2.154 | exactUka | Supply ukañ on the ten named bases from laṣ through śṝ including prefixed examples.
-- reading: 3.2.154 | exactUka | Kāśikā and Padamañjarī admitting overlap with 144 in apa-laṣ. | Lexical root, complete preverbs, present agent and readings, proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactUka : RuleExact "3.2.154" (fun q => listed q ukaSet "ukañ") UkaSpec := by
  refine ⟨?_,⟨desire "ukañ",by decide⟩,⟨desire "ghinuṇ",by decide⟩⟩
  intro q
  simp [listed_iff,ukaSet,UkaSpec]

theorem twoDesireForms :
    listed (desire "ukañ") ukaSet "ukañ" = true ∧
    governed (desire "ghinuṇ") ["apa","vi"] [.root "laṣ"] = true := by decide

def shakanSet := [Stem.root "jalp",.root "bhikṣ",.derived "kuṭṭ" "ṇic",
  .derived "luṇṭ" "ṇic",.root "vṛṅ"]

def ShakanSpec (q : Query) :=
  (q.stem = .root "jalp" ∨ q.stem = .root "bhikṣ" ∨
   q.stem = .derived "kuṭṭ" "ṇic" ∨ q.stem = .derived "luṇṭ" "ṇic" ∨
   q.stem = .root "vṛṅ") ∧ Licensed q "ṣākan"

-- coverage: 3.2.155 | exactShakan | Affix ṣākan after jalp, bhikṣ, the two curādi entries and vṛṅ under 134.
-- reading: 3.2.155 | exactShakan | Kāśikā and Nyāsa on both curādi bases, preserving the initial marker for later feminine derivation. | Root and derivational layer, time, role, action readings and proposed formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.155.htm
theorem exactShakan : RuleExact "3.2.155" (fun q => listed q shakanSet "ṣākan")
    ShakanSpec := by
  refine ⟨?_,⟨exampleOf (.derived "kuṭṭ" "ṇic") "ṣākan",by decide⟩,
    ⟨exampleOf (.root "vṛṅ") "ākan",by decide⟩⟩
  intro q
  simp [listed_iff,shakanSet,ShakanSpec]

def swift (q : Query) :=
  (q.front,q.stem) == ([Prior.upa "pra"],Stem.root "ju") && grant q "ini"

-- coverage: 3.2.156 | exactSwift | Affix ini to the named combination of pra with ju.
-- reading: 3.2.156 | exactSwift | Kāśikā on pra-pūrva javati in the agent construction of 134. | Underlying verbal entry and prefix sequence, present agent and readings, proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSwift : RuleExact "3.2.156" swift
    (fun q => q.front = [.upa "pra"] ∧ q.stem = .root "ju" ∧ Licensed q "ini") := by
  refine ⟨?_,⟨exampleOf (.root "ju") "ini" [.custom] [.upa "pra"],by decide⟩,
    ⟨exampleOf (.root "ju") "ini",by decide⟩⟩
  intro q
  simp [swift,grant_iff,and_assoc]

/-!
In 157 ji covers both entries for victory and overcoming. There are two
kṣi entries but no kṣiṣ of injury. We take the Padamañjarī's am of
illness in abhyam and the ṣū of impelling in prasū. The isolated iṇ
is unrestricted as to preverb, hence e.g. atyayin. In avyatha we use
the reading with the negative particle, showing its contracted member
inside the base before adding ini. In 158 the lexical word tad becomes
tan in the formation of tandrālu. The śīṅ supplement is separate.
-/
def iniPairs : List (List Prior × Stem) :=
  [([.upa "vi"],.root "śri"),([.word "nañ"],.root "vyath"),
   ([.upa "abhi"],.root "am.ill"),([.upa "pari"],.root "bhū"),
   ([.upa "pra"],.root "sū.impel")]

def iniFree := [Stem.root "ji",.root "dṛṅ",.root "kṣi.loss",.root "kṣi.dwell",
  .root "iṇ",.root "vam"]

def IniBases (q : Query) :=
  (q.front = [.upa "vi"] ∧ q.stem = .root "śri") ∨
  (q.front = [.word "nañ"] ∧ q.stem = .root "vyath") ∨
  (q.front = [.upa "abhi"] ∧ q.stem = .root "am.ill") ∨
  (q.front = [.upa "pari"] ∧ q.stem = .root "bhū") ∨
  (q.front = [.upa "pra"] ∧ q.stem = .root "sū.impel") ∨
  q.stem = .root "ji" ∨ q.stem = .root "dṛṅ" ∨ q.stem = .root "kṣi.loss" ∨
  q.stem = .root "kṣi.dwell" ∨ q.stem = .root "iṇ" ∨ q.stem = .root "vam"

def replaceMember (q : Query) (r w a : String) :=
  if q.stem == .root r then grant {q with front := [.word w]} a else grant q a

def MemberSpec (q : Query) (r w a : String) :=
  (q.stem = .root r ∧ q.present = true ∧ Relevant q ∧
    q.result = .give [.prior (.word w),.base q.stem,.krt a]) ∨
  (q.stem ≠ .root r ∧ Licensed q a)

theorem replaceMember_iff (q : Query) (r w a : String) :
    replaceMember q r w a = true ↔ MemberSpec q r w a := by
  by_cases e : q.stem = .root r
  · simp [replaceMember,e,MemberSpec,grant_iff,Licensed,Takes,formation_iff,
      attach,assemble,Relevant,Typical]
  · simp [replaceMember,e,MemberSpec,grant_iff]

def ini (q : Query) :=
  combination q iniPairs iniFree && replaceMember q "vyath" "a" "ini"

private def avyatha : Query :=
  {stem := .root "vyath",front := [.word "nañ"],readings := [.disposition],
   result := .give [.prior (.word "a"),.base (.root "vyath"),.krt "ini"]}

-- coverage: 3.2.157 | exactIni | Affix ini on the ten citations, showing the negative member as a in avyatha.
-- reading: 3.2.157 | exactIni | Padamañjarī on lexical distinctions, with the Kāśikā's vi-śri and separate iṇ as shown by viśrayī and atyayī. | Preceding elements, root and homonym group, present agent readings, proposed first member and whole word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactIni : RuleExact "3.2.157" ini
    (fun q => IniBases q ∧ MemberSpec q "vyath" "a" "ini") := by
  refine ⟨?_,⟨avyatha,by decide⟩,⟨{avyatha with front := []},by decide⟩⟩
  intro q
  simp [ini,combination_iff,iniPairs,iniFree,IniBases,replaceMember_iff,or_assoc]

def alu (q : Query) :=
  combination q [([.upa "ni"],.root "drā"),([.word "tad"],.root "drā"),
    ([.word "śrat"],.root "dhāñ")]
    [.derived "spṛha" "ṇic",.derived "gṛha" "ṇic",.derived "pata" "ṇic",.root "day"] &&
  if q.front == [.word "tad"] then replaceMember q "drā" "tan" "āluc" else grant q "āluc"

def AluSpec (q : Query) :=
  (((q.front = [.upa "ni"] ∨ q.front = [.word "tad"]) ∧ q.stem = .root "drā") ∨
   (q.front = [.word "śrat"] ∧ q.stem = .root "dhāñ") ∨
   q.stem = .derived "spṛha" "ṇic" ∨ q.stem = .derived "gṛha" "ṇic" ∨
   q.stem = .derived "pata" "ṇic" ∨ q.stem = .root "day") ∧
  ((q.front = [.word "tad"] ∧ MemberSpec q "drā" "tan" "āluc") ∨
    (q.front ≠ [.word "tad"] ∧ Licensed q "āluc"))

private def tandra : Query :=
  {stem := .root "drā",front := [.word "tad"],readings := [.disposition],
   result := .give [.prior (.word "tan"),.base (.root "drā"),.krt "āluc"]}

-- coverage: 3.2.158 | exactAlu | Add āluc to the seven bases and check the special tan member in tandrālu.
-- reading: 3.2.158 | exactAlu | Kāśikā with three a-final curādi sources, day, two drā combinations and śrat with dhāñ. | Full lexical and derivational base, companions, present agent readings, proposed member and affixed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAlu : RuleExact "3.2.158" alu AluSpec := by
  refine ⟨?_,⟨tandra,by decide⟩,⟨{tandra with front := [.upa "ni"]},by decide⟩⟩
  intro q
  by_cases h : q.front = [.word "tad"] <;>
    simp [alu,AluSpec,combination_iff,replaceMember_iff,grant_iff,h,or_and_right,or_assoc]

/-!
## Ru through ūka

At 159 the Nyāsa and Tattvabodhinī distinguish three dā sources.
The remaining keys here mean dheṭ of drinking, ṣiñ of binding,
śadḷ of falling and ṣadḷ. At 160 ghas is an independent entry.
For 161–162 objectAsAgent represents karmakartṛ, as in wood that
breaks readily. We follow the Kāśikā's restriction even though
Padamañjarī mentions a poetic extension.
-/
def ruSet := [Stem.root "dāñ",.root "do",.root "deṅ",.root "dheṭ",.root "ṣiñ",
  .root "śad",.root "sad"]

def RuSpec (q : Query) :=
  ((q.stem = .root "dāñ" ∨ q.stem = .root "do" ∨ q.stem = .root "deṅ") ∨
   q.stem = .root "dheṭ" ∨ q.stem = .root "ṣiñ" ∨ q.stem = .root "śad" ∨
   q.stem = .root "sad") ∧ Licensed q "ru"

-- coverage: 3.2.159 | exactRu | Add ru after the three dā entries, dheṭ, ṣiñ, śad and sad under 134.
-- reading: 3.2.159 | exactRu | Nyāsa and Tattvabodhinī on ḍudāñ, do and deṅ to the exclusion of dāṇ and dāp. | Resolved homonym, leading material, present agent readings and complete candidate. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.159.htm
theorem exactRu : RuleExact "3.2.159" (fun q => listed q ruSet "ru") RuSpec := by
  refine ⟨?_,⟨exampleOf (.root "deṅ") "ru",by decide⟩,⟨exampleOf (.root "dāp") "ru",by decide⟩⟩
  intro q
  simp [listed_iff,ruSet,RuSpec,or_assoc]

-- coverage: 3.2.160 | exactKmarac | Add kmarac after sṛ, ghas and ad in the three present agent uses.
-- reading: 3.2.160 | exactKmarac | Kāśikā enumeration with Padamañjarī recognizing an independent ghas. | Root entry, preceding material, present agency, qualifying reading and result. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactKmarac : RuleExact "3.2.160"
    (fun q => listed q [.root "sṛ",.root "ghas",.root "ad"] "kmarac")
    (fun q => (q.stem = .root "sṛ" ∨ q.stem = .root "ghas" ∨ q.stem = .root "ad") ∧
     Licensed q "kmarac") := by
  refine ⟨?_,⟨exampleOf (.root "ghas") "kmarac",by decide⟩,
    ⟨exampleOf (.root "gam") "kmarac",by decide⟩⟩
  intro q
  simp [listed_iff]

def controlled (q : Query) (ordinary middle : List Stem) (a : String) :=
  (ordinary.contains q.stem || (middle.contains q.stem && q.role == .objectAsAgent)) &&
  grant q a

theorem controlled_iff (q : Query) (xs ys : List Stem) (a : String) :
    controlled q xs ys a = true ↔ (q.stem ∈ xs ∨ (q.stem ∈ ys ∧ q.role = .objectAsAgent)) ∧
      Licensed q a := by
  simp [controlled,grant_iff]

def brittle (q : Query) := controlled q [.root "bhās",.root "mid"] [.root "bhañj"] "ghurac"

def BrittleSpec (q : Query) :=
  (q.stem = .root "bhās" ∨ q.stem = .root "mid" ∨
    (q.stem = .root "bhañj" ∧ q.role = .objectAsAgent)) ∧ Licensed q "ghurac"

private def wood (r a : String) :=
  {exampleOf (.root r) a with role := Role.objectAsAgent}

-- coverage: 3.2.161 | exactBrittle | Give ghurac to bhās, mid and specifically object-as-agent bhañj.
-- reading: 3.2.161 | exactBrittle | Kāśikā on the karmakartṛ use of bhañj, with bhās of shining and ñimidā of moisture. | Root, preverbs, agent role including a promoted object, present meanings and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactBrittle : RuleExact "3.2.161" brittle BrittleSpec := by
  refine ⟨?_,⟨wood "bhañj" "ghurac",by decide⟩,
    ⟨exampleOf (.root "bhañj") "ghurac",by decide⟩⟩
  intro q
  simp [brittle,BrittleSpec,controlled_iff,or_assoc]

def split (q : Query) := controlled q [.root "vid.know"] [.root "bhid",.root "chid"] "kurac"

def SplitSpec (q : Query) :=
  (q.stem = .root "vid.know" ∨ (q.stem = .root "bhid" ∧ q.role = .objectAsAgent) ∨
    (q.stem = .root "chid" ∧ q.role = .objectAsAgent)) ∧ Licensed q "kurac"

-- coverage: 3.2.162 | exactSplit | Give kurac to cognitive vid or to bhid and chid in the object-as-agent use.
-- reading: 3.2.162 | exactSplit | Kāśikā excluding acquisitive vid and requiring karmakartṛ for the other two entries. The vyadh supplement is separate. | Lexical senses, preverbs, present agent subtype, readings and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSplit : RuleExact "3.2.162" split SplitSpec := by
  refine ⟨?_,⟨wood "bhid" "kurac",by decide⟩,
    ⟨exampleOf (.root "vid.acquire") "kurac",by decide⟩⟩
  intro q
  simp [split,SplitSpec,controlled_iff,or_and_right]

def kvarapSet := [Stem.root "iṇ",.root "naś",.root "ji",.root "sṛ"]

-- coverage: 3.2.163 | exactKvarap | Supply kvarap after iṇ, naś, ji and sṛ under 134.
-- reading: 3.2.163 | exactKvarap | Kāśikā identifying sarti and retaining p for the later tuk operation. | Verbal entry, preverbs, present qualifying agent and marked word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKvarap : RuleExact "3.2.163" (fun q => listed q kvarapSet "kvarap")
    (fun q => (q.stem = .root "iṇ" ∨ q.stem = .root "naś" ∨
      q.stem = .root "ji" ∨ q.stem = .root "sṛ") ∧ Licensed q "kvarap") := by
  refine ⟨?_,⟨exampleOf (.root "iṇ") "kvarap",by decide⟩,
    ⟨exampleOf (.root "gam") "kvarap",by decide⟩⟩
  intro q
  simp [listed_iff,kvarapSet]

def gatvara (q : Query) :=
  q.stem == .root "gam" && change q (String.mk ("gam".toList.dropLast)) "kvarap"

private def going : Query :=
  {stem := .root "gam",readings := [.disposition],
   result := .give [.adjusted (.root "gam") "ga",.krt "kvarap"]}

-- coverage: 3.2.164 | exactGatvara | Remove the nasal of gam and give kvarap, the marked input to gatvara.
-- reading: 3.2.164 | exactGatvara | Kāśikā identifying both exceptional nasal loss and addition of kvarap. The ordinary pit-triggered tuk is later. | Resolved verb, preverbs, time, qualifying role and candidate radical plus affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactGatvara : RuleExact "3.2.164" gatvara
    (fun q => q.stem = .root "gam" ∧ Changed q "ga" "kvarap") := by
  refine ⟨?_,⟨going,by decide⟩,⟨exampleOf (.root "gam") "kvarap",by decide⟩⟩
  intro q
  have h : String.mk ("gam".toList.dropLast) = "ga" := by decide
  simp only [gatvara,Bool.and_eq_true,beq_iff_eq,h,change_iff]

-- coverage: 3.2.165 | exactWake | Affix ūka to jāgṛ in the present construction of 134.
-- reading: 3.2.165 | exactWake | Kāśikā parsing the citation as an affix prescription with ordinary later guṇa, permitting ūka to carry into 166. | Verbal identity, preceding elements, present agent, qualifying readings and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWake : RuleExact "3.2.165" (fun q => listed q [.root "jāgṛ"] "ūka")
    (fun q => q.stem = .root "jāgṛ" ∧ Licensed q "ūka") := by
  refine ⟨?_,⟨exampleOf (.root "jāgṛ") "ūka",by decide⟩,
    ⟨exampleOf (.root "svap") "ūka",by decide⟩⟩
  intro q
  simp [listed_iff]

def intensive (q : Query) :=
  listed q (["yaj","jap","daṃś"].map (fun r => .derived r "yaṅ")) "ūka"

def IntensiveSpec (q : Query) :=
  (q.stem = .derived "yaj" "yaṅ" ∨ q.stem = .derived "jap" "yaṅ" ∨
   q.stem = .derived "daṃś" "yaṅ") ∧ Licensed q "ūka"

-- coverage: 3.2.166 | exactIntensive | Add the preceding ūka only to the yaṅ derivatives of yaj, jap and daṃś.
-- reading: 3.2.166 | exactIntensive | Kāśikā on the three intensives and the Nyāsa on daś as a citation of the biting root. | Root, outer derivational layer, preverbs, present agency and senses, proposed word. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.166.htm
theorem exactIntensive : RuleExact "3.2.166" intensive IntensiveSpec := by
  refine ⟨?_,⟨exampleOf (.derived "daṃś" "yaṅ") "ūka",by decide⟩,
    ⟨exampleOf (.root "daṃś") "ūka",by decide⟩⟩
  intro q
  simp [intensive,IntensiveSpec,listed_iff]

/-!
## U and the Vedic ki and kin

In 168 san is the suffix and ā-śaṃs is desiderative in sense,
distinct from praising. In 169 num and the replacement of ṣ by ch
are local. The later tuk before ch and its assimilation are outside
this step. Padamañjarī at 169 restricts the readings to knowing and
wishing. Its separate discussion of Vedic consonant variation concerns
the subsequent realization of the initial sound.

At 170 we adopt the wider Padamañjarī reading of the kya designation.
The key yak here denotes the kaṇḍvādi affix forming a dhātu, distinct
from an identically written passive marker. The analysis records an
outer derivational affix separately even on a complex inner stem.
-/
def want (q : Query) :=
  (derivedBy q.stem ["san"] ||
    combination q [([.upa "ā"],.root "śaṃs.wish")] [.root "bhikṣ"]) && grant q "u"

def WantSpec (q : Query) :=
  ((∃ r, q.stem = .derived r "san") ∨
    (q.front = [.upa "ā"] ∧ q.stem = .root "śaṃs.wish") ∨
    q.stem = .root "bhikṣ") ∧ Licensed q "u"

-- coverage: 3.2.168 | exactWant | Give u to san-final dhātus, desiderative ā-śaṃs and bhikṣ.
-- reading: 3.2.168 | exactWant | Kāśikā distinguishing the affix san from a homonymous root and excluding śaṃs of praise. | Source and outer derivation or lexical root with preverbs, time, qualified agent and candidate word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWant : RuleExact "3.2.168" want WantSpec := by
  refine ⟨?_,⟨exampleOf (.derived "kṛñ" "san") "u",by decide⟩,
    ⟨exampleOf (.root "san") "u",by decide⟩⟩
  intro q
  simp [want,WantSpec,derivedBy_iff,combination_iff,grant_iff]

def insertion (q : Query) :=
  (q.stem == .root "vid.know" &&
   change q (String.mk ("vid".toList.take 2 ++ ['n'] ++ "vid".toList.drop 2)) "u") ||
  (q.stem == .root "iṣ.wish" &&
   change q (String.mk ("iṣ".toList.dropLast ++ "ch".toList)) "u")

def InsertionSpec (q : Query) :=
  (q.stem = .root "vid.know" ∧ Changed q "vind" "u") ∨
  (q.stem = .root "iṣ.wish" ∧ Changed q "ich" "u")

private def vindu : Query :=
  {stem := .root "vid.know",readings := [.disposition],
   result := .give [.adjusted (.root "vid.know") "vind",.krt "u"]}

-- coverage: 3.2.169 | exactInsertion | Add u with the internal nasal of vind or substitution of ch for final ṣ of desiderative iṣ.
-- reading: 3.2.169 | exactInsertion | Kāśikā nipātana and Padamañjarī distinguishing the knowing and wishing entries before independent tuk. | Lexical root and sense, preceding elements, present agent reading, proposed changed radical and suffix. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactInsertion : RuleExact "3.2.169" insertion InsertionSpec := by
  refine ⟨?_,⟨vindu,by decide⟩,⟨exampleOf (.root "vid.know") "u",by decide⟩⟩
  intro q
  have h : String.mk ("vid".toList.take 2 ++ ['n'] ++ "vid".toList.drop 2) = "vind" := by decide
  have k : String.mk ("iṣ".toList.dropLast ++ "ch".toList) = "ich" := by decide
  simp only [insertion,InsertionSpec,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    h,k,change_iff]

def denominative (q : Query) :=
  q.vedic && derivedBy q.stem ["kyac","kyaṅ","kyaṣ","yak"] && grant q "u"

def DenominativeSpec (q : Query) :=
  q.vedic = true ∧ ((∃ r, q.stem = .derived r "kyac") ∨
    (∃ r, q.stem = .derived r "kyaṅ") ∨ (∃ r, q.stem = .derived r "kyaṣ") ∨
    (∃ r, q.stem = .derived r "yak")) ∧ Licensed q "u"

private def mitra := {exampleOf (.derived "mitra" "kyac") "u" with vedic := true}

-- coverage: 3.2.170 | exactDenominative | Supply u in Vedic usage on kyac, kyaṅ, kyaṣ and kaṇḍvādi yak formations.
-- reading: 3.2.170 | exactDenominative | Padamañjarī extending the three kya affixes of Kāśikā to dhātu-forming yak. | Vedic register, input to the derivative, specific outer affix, present qualified agent and proposed word. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactDenominative : RuleExact "3.2.170" denominative DenominativeSpec := by
  refine ⟨?_,⟨mitra,by decide⟩,⟨{mitra with vedic := false},by decide⟩⟩
  intro q
  by_cases h : q.vedic = true <;>
    simp [denominative,DenominativeSpec,derivedBy_iff,and_or_left,exists_or,
      grant_iff,and_assoc,h]

/-!
In 171 liṭ is an atideśa of operations to the two affixes *after*
selection, as Padamañjarī explicitly argues. The output therefore
retains ki or kin and carries the directive to use the perfect rules.
No finite liṭ or past interpretation is licensed. Ṛ-varṇa includes
long ṝ. The independent vārttikas proposing wider Vedic and ordinary
domains are not the prescription tested here.
-/
structure Perfect where
  q : Query
  sounds : List Segment

def imitate (s : Perfect) :=
  s.q.vedic && actor s.q && typical s.q &&
  ([Segment.vowel "ā",.vowel "ṛ",.vowel "ṝ"].any (fun x => s.sounds.getLast? == some x) ||
   [Stem.root "gam",.root "han",.root "jan"].contains s.q.stem) &&
  ["ki","kin"].any (fun a =>
    s.q.result == .give (attach s.q a ++ [.perfectOperations]))

def AsPerfect (q : Query) (a : String) :=
  ∃ xs, q.result = .give (xs ++ [.perfectOperations]) ∧ Formation q (.base q.stem) a xs

def PerfectSpec (s : Perfect) :=
  s.q.vedic = true ∧ s.q.present = true ∧ Relevant s.q ∧
  ((∃ xs, s.sounds = xs ++ [.vowel "ā"]) ∨
   (∃ xs, s.sounds = xs ++ [.vowel "ṛ"]) ∨
   (∃ xs, s.sounds = xs ++ [.vowel "ṝ"]) ∨
     s.q.stem = .root "gam" ∨ s.q.stem = .root "han" ∨ s.q.stem = .root "jan") ∧
  (AsPerfect s.q "ki" ∨ AsPerfect s.q "kin")

private def dadi : Perfect :=
  ⟨{stem := .root "dāñ",readings := [.custom],vedic := true,
    result := .give [.base (.root "dāñ"),.krt "ki",.perfectOperations]},
    [.consonant "d",.vowel "ā"]⟩

private theorem last_iff (xs : List Segment) (c : Segment) :
    xs.getLast? = some c ↔ ∃ ys, xs = ys ++ [c] := by
  rw [← List.head?_reverse,List.head?_eq_some_iff]
  constructor
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by simpa using congrArg List.reverse h⟩
  · rintro ⟨ys,h⟩
    exact ⟨ys.reverse,by simp [h]⟩

-- coverage: 3.2.171 | exactImitate | Give Vedic ki or kin with liṭ operations to ā-, ṛ-, ṝ-final bases or gam, han, jan.
-- reading: 3.2.171 | exactImitate | Kāśikā taking both lengths of ṛ and Padamañjarī transferring liṭ operations to the chosen kṛt without a change of time or role. | Base phonemes, root, register, present qualifying agent and proposed formation with operational directive. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः
theorem exactImitate : RuleExact "3.2.171" imitate PerfectSpec := by
  refine ⟨?_,⟨dadi,by decide⟩,
    ⟨{dadi with q := {dadi.q with result := .give (attach dadi.q "ki")}},by decide⟩⟩
  intro s
  simp [imitate,PerfectSpec,AsPerfect,formation_iff,attach,actor_iff,Actor,Relevant,
    typical_iff,List.any_eq_true,or_and_right,exists_or,last_iff,and_assoc,or_assoc]

/-!
## Back to unrestricted register

In 172 and 174 the additional dhṛṣ and krukan proposals are separately
marked supplements in Kāśikā. At 173 śṝ is the injury root. At 175
pis and kas refer to the entries of motion, īś to mastery and bhās to
shining. The following yaṅ derivative is based on yā of attaining.
-/

-- coverage: 3.2.172 | exactSleep | Affix najiṅ on svap and tṛṣ without inheriting the Vedic condition.
-- reading: 3.2.172 | exactSleep | Kāśikā on ending the Vedic restriction, separating the further vārttika on dhṛṣ. | Root, preverbs, present agent readings and proposed suffix chain. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactSleep : RuleExact "3.2.172" (fun q => listed q [.root "svap",.root "tṛṣ"] "najiṅ")
    (fun q => (q.stem = .root "svap" ∨ q.stem = .root "tṛṣ") ∧ Licensed q "najiṅ") := by
  refine ⟨?_,⟨exampleOf (.root "svap") "najiṅ",by decide⟩,
    ⟨exampleOf (.root "svap") "u",by decide⟩⟩
  intro q
  simp [listed_iff]

-- coverage: 3.2.173 | exactAru | Give āru to śṝ or vand under the three qualified agent readings.
-- reading: 3.2.173 | exactAru | Kāśikā identifying the root of injury and the root of salutation or praise. | Lexical entries, preverbs, present role and senses, proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactAru : RuleExact "3.2.173" (fun q => listed q [.root "śṝ",.root "vand"] "āru")
    (fun q => (q.stem = .root "śṝ" ∨ q.stem = .root "vand") ∧ Licensed q "āru") := by
  refine ⟨?_,⟨exampleOf (.root "vand") "āru",by decide⟩,
    ⟨exampleOf (.root "vand") "ru",by decide⟩⟩
  intro q
  simp [listed_iff]

def fearful (q : Query) :=
  q.stem == .root "bhī" && ["kru","klukan"].any (grant q)

def FearfulSpec (q : Query) :=
  q.stem = .root "bhī" ∧ q.present = true ∧ Relevant q ∧
    (Takes q "kru" ∨ Takes q "klukan")

-- coverage: 3.2.174 | exactFearful | Give either kru or klukan to bhī in the present qualified agent construction.
-- reading: 3.2.174 | exactFearful | Kāśikā on both affixes of the sūtra, distinguishing the separate supplement krukan. | Root of fear, preverbs, role, time, agentive readings and proposed word. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFearful : RuleExact "3.2.174" fearful FearfulSpec := by
  refine ⟨?_,⟨exampleOf (.root "bhī") "klukan",by decide⟩,
    ⟨exampleOf (.root "bhī") "ru",by decide⟩⟩
  intro q
  simp [fearful,FearfulSpec,List.any_eq_true,grant_iff,Licensed,or_and_right,exists_or,and_or_left]

def varacSet := [Stem.root "sthā",.root "īś",.root "bhās",.root "pis",.root "kas"]

-- coverage: 3.2.175 | exactVarac | Give varac to sthā, īś, bhās, pis or kas in the present construction of 134.
-- reading: 3.2.175 | exactVarac | Kāśikā's five citations, permitting prefixed entries such as vi-kas. | Verbal entry, preverbs, present agency and readings, candidate suffix chain. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactVarac : RuleExact "3.2.175" (fun q => listed q varacSet "varac")
    (fun q => (q.stem = .root "sthā" ∨ q.stem = .root "īś" ∨
      q.stem = .root "bhās" ∨ q.stem = .root "pis" ∨ q.stem = .root "kas") ∧
      Licensed q "varac") := by
  refine ⟨?_,⟨exampleOf (.root "kas") "varac" [.custom] [.upa "vi"],by decide⟩,
    ⟨exampleOf (.root "yā") "varac",by decide⟩⟩
  intro q
  simp [listed_iff,varacSet]

-- coverage: 3.2.176 | exactWander | Carry varac to intensive yā with its yaṅ layer.
-- reading: 3.2.176 | exactWander | Kāśikā identifying yā in the sense of attaining and requiring its yaṅ derivative. | Verbal root and outer derivational layer, preverbs, present qualifying agency and result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactWander : RuleExact "3.2.176"
    (fun q => listed q [.derived "yā" "yaṅ"] "varac")
    (fun q => q.stem = .derived "yā" "yaṅ" ∧ Licensed q "varac") := by
  refine ⟨?_,⟨exampleOf (.derived "yā" "yaṅ") "varac",by decide⟩,
    ⟨exampleOf (.root "yā") "varac",by decide⟩⟩
  intro q
  simp [listed_iff]

end Panini.Certified.Habitual
