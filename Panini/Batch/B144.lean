import Std

/-!
# Two accents of saktha and the opening aluk rules

The numbering follows the pinned sūtrapāṭha. Some editions' headings are
offset by one, so the Kāśikā passages are identified by their wording too.

* Kāśikāvṛtti and Nyāsa, *sakthaṃ cākrāntāt* and *parādiś chandasi bahulam*
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.198.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.199.htm
* Kāśikāvṛtti 6.3.1–18, including the examples with and without retention
  https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/तृतीयः_पादः
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.13.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.17.htm
* Siddhāntakaumudī, aluksamāsa, with the examples organized by case
  https://www.premabase.com/siddhanta-kaumudi/p24/textbook/index.html

The input to the second part is an already licensed construction with a
singular internal sup. The caller supplies its sense and compound analysis.
We test the disposition of that slot before sandhi, with a small IAST lexicon.
This standalone fragment excludes later restrictions from 6.3.19 onwards,
supplementary vārttikas and free creation of new compounds. Unlisted words
do not establish counterexamples to Sanskrit usage.
-/

namespace Panini.Batch.B144

/-! ## Bahuvrīhis with saktha after ṣac

Input syllables are already segmented. Accent positions count from zero in
the whole compound. The final two syllables are sa and ktha. The competing
accent is the first member's own accent, as in 6.2.1. For a first member
ending in *kra*, the ṣac accent is obligatory according to the Kāśikā.
-/

def endsKra (first : List String) : Bool :=
  (String.join first).toList.reverse.take 3 == ['a', 'r', 'k']

def sakthaAccents (first : List String) (lexical : Nat) : List Nat :=
  if endsKra first then [first.length + 1]
  else [lexical, first.length + 1]

-- coverage: 6.2.198 | saktha_preservation | Among ṣac bahuvrīhis a first-member accent survives as an option exactly outside final kra.
theorem saktha_preservation (first : List String) (i : Nat) (hi : i < first.length) :
    i ∈ sakthaAccents first i ↔ endsKra first = false := by
  have hn : i ≠ first.length + 1 := by omega
  cases h : endsKra first <;> simp [sakthaAccents, h, hn]

theorem saktha_examples :
    sakthaAccents ["gau", "ra"] 1 = [1, 3] ∧
    sakthaAccents ["ślak", "ṣṇa"] 1 = [1, 3] ∧
    sakthaAccents ["ca", "kra"] 0 = [3] := by decide

/-- Only the additional, attested Vedic pattern. A missing witness says
nothing about other possible accents or other Vedic compounds. -/
def vedicSaktha (vedic : Bool) (first : List String) : Option Nat :=
  if vedic && ["añji", "lomaśa"].contains (String.join first) then some first.length
  else none

-- coverage: 6.2.199 | vedic_initial | Vedic añji and lomaśa attest accent on the first vowel of saktha, at two distinct offsets.
theorem vedic_initial :
    vedicSaktha true ["añ", "ji"] = some 2 ∧
    vedicSaktha true ["lo", "ma", "śa"] = some 3 ∧
    vedicSaktha false ["añ", "ji"] = none ∧
    2 ∉ sakthaAccents ["añ", "ji"] 1 ∧
    3 ∉ sakthaAccents ["lo", "ma", "śa"] 2 := by decide

/-- The extra Vedic placement is distinct both from the inherited accent
and from final accent, independently of the length of the first member. -/
theorem vedic_distinct (first : List String) (i k : Nat) (hi : i < first.length)
    (hw : vedicSaktha true first = some k) :
    k ∉ sakthaAccents first i := by
  have hk : first.length = k := by
    unfold vedicSaktha at hw
    split at hw
    · exact Option.some.inj hw
    · contradiction
  subst k
  have hn : first.length ≠ i := Nat.ne_of_gt hi
  unfold sakthaAccents
  split <;> simp [hn]

/-! ## The internal case ending

The default is luk under 2.4.71. The heading 6.3.1 supplies the condition
of a following member to every exception. A final position here is still
internal to a compound. A grammatical term is a kind of name. In the
special field of dues, 6.3.10 restricts the general name provision.
-/

inductive Sup where
  | instrumental | dative | ablative | locative
  deriving DecidableEq, Repr

inductive Usage where
  | ordinary | name | grammar | due (east tax : Bool)
  deriving DecidableEq, Repr

structure Context where
  use : Usage := .ordinary
  /-- The construction is a tatpuruṣa and the following member a kṛdanta. -/
  krtTatpurusa : Bool := false
  deriving Repr

def Usage.isName : Usage → Bool
  | .ordinary => false
  | _ => true

inductive Treatment where
  | luk | aluk | optional | unclassified
  deriving DecidableEq, Repr

def obligatoryIf (b : Bool) : Treatment := if b then .aluk else .luk

/-- An output of none deletes just the slot. An empty list abstains on a
bahulam case outside the attested sample. -/
def Treatment.outputs (s : Sup) : Treatment → List (Option Sup)
  | .luk => [none]
  | .aluk => [some s]
  | .optional => [some s, none]
  | .unclassified => []

def stokaGroup : List String :=
  ["stoka", "alpa", "antika", "abhyāśa", "dūra", "viprakṛṣṭa", "kṛcchra"]

def instrumental (l r : String) (u : Usage) : Treatment :=
  obligatoryIf (["ojas", "sahas", "ambhas", "tamas"].contains l ||
    (l == "manas" && (u.isName || r == "ājñāyin")) ||
    (l == "ātman" && ["pañcama", "ṣaṣṭha"].contains r))

/-- IAST boundary tests on normalized stems. A digraph such as kh has
consonantal letters at both edges. -/
def hal (c : Char) : Bool :=
  "kgṅcjñṭḍṇtdnpbmyrlvśṣsh".toList.contains c

def halOrShortA (s : String) : Bool :=
  match s.toList.getLast? with
  | some c => c == 'a' || hal c
  | none => false

def startsHal (s : String) : Bool :=
  match s.toList.head? with
  | some c => hal c
  | none => false

def timeWord (s : String) : Bool :=
  ["pūrvāhṇa", "aparāhṇa", "rātri", "kāla", "śarad", "prāvṛṣ", "varṣa"].contains s

def bodyPart (s : String) : Bool :=
  ["kaṇṭha", "uras", "udara", "mūrdhan", "mastaka", "mukha", "hasta",
    "karṇa", "aṅguli", "jaṅghā"].contains s

/-- The Kāśikā gives positive and negative kṛt witnesses. Bahulam does
not independently license both outputs for each witness. -/
def krtSample (l r : String) : Treatment :=
  if (l == "stamba" && r == "rama") || (l == "karṇa" && r == "japa") then .aluk
  else if ["kuru", "madra"].contains l && r == "cara" then .luk
  else .unclassified

/-- The two ja lists use literal kāla in 6.3.15. In 6.3.17 we illustrate
gha by tara and tama, and the time-denoting second member by kāla. -/
def locative (l r : String) (x : Context) : Treatment :=
  if !halOrShortA l then .luk
  else if r == "bandha" then .optional
  else if r == "ja" && ["prāvṛṣ", "śarad", "kāla", "div"].contains l then .aluk
  else if r == "ja" && ["varṣa", "kṣara", "śara", "vara"].contains l then .optional
  else if timeWord l && ["tara", "tama", "kāla", "tana"].contains r then .optional
  else if ["śaya", "vāsa", "vāsin"].contains r then
    if timeWord l then .luk else .optional
  else if x.krtTatpurusa then krtSample l r
  else if l == "madhya" && r == "guru" then .aluk
  else if bodyPart l then
    obligatoryIf (!["mūrdhan", "mastaka"].contains l && r != "kāma")
  else match x.use with
    | .due east tax => obligatoryIf (east && tax && startsHal r)
    | u => obligatoryIf u.isName

def treatment (s : Sup) (l r : String) (x : Context) : Treatment :=
  match s with
  | .instrumental => instrumental l r x.use
  | .dative => obligatoryIf ((l == "ātman" || l == "para") && decide (x.use = .grammar))
  | .ablative => obligatoryIf (stokaGroup.contains l)
  | .locative => locative l r x

def slots (s : Sup) (l : String) (following : Option String) (x : Context := {}) :
    List (Option Sup) :=
  match following with
  | none => [none]
  | some r => (treatment s l r x).outputs s

-- coverage: 6.3.1 | retention_scope | Across all four cases any overt slot preserves its input case and requires a following member.
theorem retention_scope (s t : Sup) (l : String) (n : Option String) (x : Context)
    (h : some t ∈ slots s l n x) :
    t = s ∧ ∃ r, n = some r := by
  cases n with
  | none => simp [slots] at h
  | some r =>
    refine ⟨?_, r, rfl⟩
    cases e : treatment s l r x <;> simp [slots, e, Treatment.outputs] at h
    all_goals exact h

theorem optional_only_locative (s : Sup) (l r : String) (x : Context)
    (ho : some s ∈ slots s l (some r) x) (hd : none ∈ slots s l (some r) x) :
    s = .locative := by
  have h : treatment s l r x = .optional := by
    cases e : treatment s l r x <;> simp_all [slots, Treatment.outputs]
  cases s <;> simp [treatment, instrumental, obligatoryIf] at h ⊢ <;>
    split at h <;> contradiction

/-! The printer below is only for the example stems. It supplies the
singular forms in ā, e/smai, āt and e/i. A bare stem still awaits any
stem changes, junction rules and external inflection. -/

def readFirst (l : String) : Option Sup → String
  | none => l
  | some .instrumental => l ++ "ā"
  | some .dative => l ++ (if l == "para" then "smai" else "e")
  | some .ablative => l.dropRight 1 ++ "āt"
  | some .locative => if l.toList.getLast? == some 'a' then l.dropRight 1 ++ "e" else l ++ "i"

def firstForms (s : Sup) (l r : String) (x : Context := {}) : List String :=
  (slots s l (some r) x).map (readFirst l)

-- coverage: 6.3.2 | ablative_stoka | Seven singular stoka-group stems preserve the ablative only in the nonfinal position of this fragment.
theorem ablative_stoka (l : String) (n : Option String) (x : Context) :
    some Sup.ablative ∈ slots .ablative l n x ↔ l ∈ stokaGroup ∧ n.isSome = true := by
  cases n with
  | none => simp [slots]
  | some r =>
    by_cases h : l ∈ stokaGroup <;>
      simp [slots, treatment, obligatoryIf, h, Treatment.outputs]

theorem ablative_examples :
    firstForms .ablative "stoka" "mukta" = ["stokāt"] ∧
    firstForms .ablative "dūra" "āgata" = ["dūrāt"] ∧
    slots .ablative "stoka" none = [none] ∧
    slots .instrumental "stoka" (some "mukta") = [none] := by decide

-- coverage: 6.3.3 | four_instrumentals | Each of ojas, sahas, ambhas and tamas keeps the instrumental before any supplied second member.
theorem four_instrumentals (r : String) (x : Context) :
    (["ojas", "sahas", "ambhas", "tamas"].map fun l => firstForms .instrumental l r x) =
      [["ojasā"], ["sahasā"], ["ambhasā"], ["tamasā"]] := by rfl

-- coverage: 6.3.4 | manas_name | Instrumental manas before guptā contrasts a name with a descriptive compound.
theorem manas_name :
    firstForms .instrumental "manas" "guptā" {use := .name} = ["manasā"] ∧
    firstForms .instrumental "manas" "guptā" = ["manas"] := by decide

-- coverage: 6.3.5 | manas_plain | In the non-name branch ājñāyin precisely licenses retention of the instrumental of manas.
theorem manas_plain (r : String) :
    some Sup.instrumental ∈ slots .instrumental "manas" (some r) ↔ r = "ājñāyin" := by
  change some Sup.instrumental ∈ (obligatoryIf ((r == "ājñāyin") || false)).outputs .instrumental ↔ _
  by_cases h : r = "ājñāyin" <;> simp [obligatoryIf, h, Treatment.outputs]

-- coverage: 6.3.6 | atman_ordinals | Instrumental ātman with the two ordinal examples compared with kṛta.
theorem atman_ordinals :
    firstForms .instrumental "ātman" "pañcama" = ["ātmanā"] ∧
    firstForms .instrumental "ātman" "ṣaṣṭha" = ["ātmanā"] ∧
    firstForms .instrumental "ātman" "kṛta" = ["ātman"] := by decide

-- coverage: 6.3.7 | dative_grammar | In this fragment the dative is retained exactly for the two first members in grammarians' terms.
theorem dative_grammar (l r : String) (x : Context) :
    some Sup.dative ∈ slots .dative l (some r) x ↔
      (l = "ātman" ∨ l = "para") ∧ x.use = .grammar := by
  simp only [slots, treatment, obligatoryIf]
  split <;> simp_all [Treatment.outputs]

-- coverage: 6.3.8 | para_extension | The para extension shares the technical-term condition with ātman and yields parasmai before pada or bhāṣā.
theorem para_extension :
    firstForms .dative "ātman" "pada" {use := .grammar} = ["ātmane"] ∧
    firstForms .dative "para" "pada" {use := .grammar} = ["parasmai"] ∧
    firstForms .dative "para" "bhāṣā" {use := .grammar} = ["parasmai"] ∧
    firstForms .dative "para" "pada" {use := .name} = ["para"] := by decide

/-! ## The locative constraints and their interactions -/

-- coverage: 6.3.9 | locative_boundary | The consonant or short-a condition is necessary throughout the locative sample.
theorem locative_boundary (l r : String) (x : Context)
    (h : some Sup.locative ∈ slots .locative l (some r) x) :
    halOrShortA l = true := by
  cases he : halOrShortA l with
  | true => rfl
  | false => simp [slots, treatment, locative, he, Treatment.outputs] at h

theorem locative_names :
    firstForms .locative "tvac" "sāra" {use := .name} = ["tvaci"] ∧
    firstForms .locative "araṇya" "tilaka" {use := .name} = ["araṇye"] ∧
    firstForms .locative "nadī" "kukkuṭikā" {use := .name} = ["nadī"] ∧
    firstForms .locative "akṣa" "śauṇḍa" = ["akṣa"] := by decide

-- coverage: 6.3.10 | eastern_dues | In the levy domain the name rule is restricted by region, tax sense and consonantal onset.
theorem eastern_dues :
    firstForms .locative "dṛṣad" "māṣaka" {use := .due true true} = ["dṛṣadi"] ∧
    firstForms .locative "mukuṭa" "kārṣāpaṇa" {use := .due true true} = ["mukuṭe"] ∧
    firstForms .locative "abhyāhita" "paśu" {use := .due true false} = ["abhyāhita"] ∧
    firstForms .locative "yūtha" "paśu" {use := .due false true} = ["yūtha"] ∧
    firstForms .locative "avikaṭa" "uraṇa" {use := .due true true} = ["avikaṭa"] ∧
    firstForms .locative "nadī" "doha" {use := .due true true} = ["nadī"] := by decide

-- coverage: 6.3.11 | middle_heavy | A non-name madhya keeps the locative before guru, without extending this to arbitrary non-names.
theorem middle_heavy :
    firstForms .locative "madhya" "guru" = ["madhye"] ∧
    firstForms .locative "madhya" "laghu" = ["madhya"] := by decide

-- coverage: 6.3.12 | body_restrictions | Two positive body parts, both head exclusions, kāma, and an i-final control.
theorem body_restrictions :
    firstForms .locative "kaṇṭha" "kāla" {use := .name} = ["kaṇṭhe"] ∧
    firstForms .locative "uras" "loman" {use := .name} = ["urasi"] ∧
    firstForms .locative "mūrdhan" "śikha" {use := .name} = ["mūrdhan"] ∧
    firstForms .locative "mastaka" "śikha" {use := .name} = ["mastaka"] ∧
    firstForms .locative "mukha" "kāma" {use := .name} = ["mukha"] ∧
    firstForms .locative "aṅguli" "trāṇa" = ["aṅguli"] := by decide

-- coverage: 6.3.13 | bandha_choice | Before the ghañ noun bandha every eligible first member gets exactly both outcomes, including body parts.
theorem bandha_choice (l : String) (x : Context) :
    slots .locative l (some "bandha") x =
      if halOrShortA l then [some Sup.locative, none] else [none] := by
  cases h : halOrShortA l <;> simp [slots, treatment, locative, h, Treatment.outputs]

theorem bandha_examples :
    firstForms .locative "hasta" "bandha" = ["haste", "hasta"] ∧
    firstForms .locative "cakra" "bandha" = ["cakre", "cakra"] ∧
    firstForms .locative "gupti" "bandha" = ["gupti"] := by decide

def krtContext : Context := {use := .name, krtTatpurusa := true}

-- coverage: 6.3.14 | krt_variation | Two retained and two elided kṛt tatpuruṣa witnesses, with abstention outside the sample.
theorem krt_variation :
    firstForms .locative "stamba" "rama" krtContext = ["stambe"] ∧
    firstForms .locative "karṇa" "japa" krtContext = ["karṇe"] ∧
    firstForms .locative "kuru" "cara" krtContext = ["kuru"] ∧
    firstForms .locative "madra" "cara" krtContext = ["madra"] ∧
    slots .locative "vana" (some "cara") krtContext = [] := by decide

-- coverage: 6.3.15 | ja_obligatory | The four specified stems before ja give only the retained locative.
theorem ja_obligatory :
    (["prāvṛṣ", "śarad", "kāla", "div"].map fun l => firstForms .locative l "ja" krtContext) =
      [["prāvṛṣi"], ["śaradi"], ["kāle"], ["divi"]] := by decide

-- coverage: 6.3.16 | ja_optional | The second four-member list before ja gives both retained and bare forms.
theorem ja_optional :
    (["varṣa", "kṣara", "śara", "vara"].map fun l => firstForms .locative l "ja" krtContext) =
      [["varṣe", "varṣa"], ["kṣare", "kṣara"], ["śare", "śara"], ["vare", "vara"]] := by decide

-- coverage: 6.3.17 | forenoon_options | A time name before both gha examples, kāla and tana, with non-time and i-final controls.
theorem forenoon_options :
    (["tara", "tama", "kāla", "tana"].map fun r => firstForms .locative "pūrvāhṇa" r) =
      List.replicate 4 ["pūrvāhṇe", "pūrvāhṇa"] ∧
    firstForms .locative "śukla" "tara" = ["śukla"] ∧
    firstForms .locative "rātri" "tara" = ["rātri"] := by decide

-- coverage: 6.3.18 | dwelling_options | Optional śaya, vāsa and vāsin after eligible non-time words, with time and i-final exclusions.
theorem dwelling_options :
    firstForms .locative "kha" "śaya" = ["khe", "kha"] ∧
    firstForms .locative "grāma" "vāsa" = ["grāme", "grāma"] ∧
    firstForms .locative "grāma" "vāsin" = ["grāme", "grāma"] ∧
    firstForms .locative "pūrvāhṇa" "śaya" = ["pūrvāhṇa"] ∧
    firstForms .locative "bhūmi" "śaya" = ["bhūmi"] := by decide

/-- In the absence of competing body-part and name readings, the time
classification exchanges the two outcomes before tara and śaya. -/
theorem temporal_split (l : String) (he : halOrShortA l = true) (hb : bodyPart l = false) :
    (slots .locative l (some "tara"), slots .locative l (some "śaya")) =
      if timeWord l then ([some Sup.locative, none], [none])
      else ([none], [some Sup.locative, none]) := by
  cases ht : timeWord l <;>
    simp [slots, treatment, locative, he, ht, hb, Usage.isName, obligatoryIf, Treatment.outputs]

end Panini.Batch.B144
