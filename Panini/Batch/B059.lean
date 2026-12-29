import Std

/-!
# Aṣṭādhyāyī 3.4.28–47 · ṇamul

Sūtra text from ashtadhyayi-com/data, revision 1ad4bfdf66bf73763e4be689d37382e46288bfe4,
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Interpretation and examples follow the Kāśikāvṛtti, ad 3.4.28–47,
https://ashtadhyayi.com/kashika/13 and the Sanskrit Documents edition, e.g.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.33.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.40.htm .
For the contrast of 3.4.41 and 42, and the link of the instrumental of 47
to the main verb, see also the Padamañjarī ad loc., https://ashtadhyayi.com/padamanjari/13 .

The input has one upapada (an IAST combining form), a parsed relation, a
disambiguated verbal base, the following predicate's root and a reading.
Shared agency and a suitable event relation are presumed. This fragment
generates ṇamul candidates only. An empty list excludes this route locally.
It does not decide grammaticality, the availability of ktvā, or blocking
elsewhere. The semantic classes have small representative vocabularies.
Stem grades are supplied lexically. Output ends in -am before external sandhi.
The two yāvat junctions and the a + u junctions in 47 are handled locally.
-/
namespace Panini.Batch.B059

inductive Verb where
  | kr | drs | vidKnow | vidObtain | jiv | puray | knopay
  | kas | pis | han | grah | vartay | pus | bandh | nas | vah | sus | pur | niDha
  | dams (preverb : String)
  | other (lemma : String)
  deriving DecidableEq, Repr

/-- The first four are kāraka readings of the accompanying word. The last
case records a word in the instrumental of the main action (3.4.47). -/
inductive Slot where
  | object | instrument | locus | agent | adverb | extent | other | mainThird
  deriving DecidableEq, Repr

/-- In a response the two numbers identify meanings with and without kṛ.
For distributive readings the lists contain referent identifiers before
and after selection by the main action. -/
inductive Reading where
  | ordinary
  | response (indignant : Bool) (overt omitted : Nat)
  | distribution (encountered selected : List Nat)
  | rainMeasure | name | comparison
  deriving Repr

def coversAll (xs ys : List Nat) : Bool :=
  !xs.isEmpty && xs.all (fun x => ys.contains x)

def joinForm (w base : String) : String := w ++ base ++ "am"

/-- The ū of the *verbal* constituent is the deletion site. -/
def rainForms (w : String) : List String :=
  [joinForm w "pūr", joinForm w "pr"]

/-- Licensed alternatives outside the scope of the repeated-root constraint.
The separate instrumental and compound in 47 use the option of 2.2.21.
The instrumental singular input is represented by its a-stem plus mainThird. -/
def independent (w : String) (s : Slot) (v : Verb) (m : Reading) : List String :=
  match s, v, m with
  | .adverb, .kr, .response true x y =>
      if (w == "yathā" || w == "tathā") && x == y then [joinForm w "kār"] else []
  | .object, .drs, .distribution xs ys =>
      if coversAll xs ys then [joinForm w "darś"] else []
  | .object, .vidKnow, .distribution xs ys
  | .object, .vidObtain, .distribution xs ys =>
      if coversAll xs ys then [joinForm w "ved"] else []
  | .extent, .vidObtain, .ordinary => if w == "yāvat" then [joinForm "yāvad" "ved"] else []
  | .extent, .jiv, .ordinary => if w == "yāvat" then [joinForm "yāvaj" "jīv"] else []
  | .object, .puray, .ordinary =>
      if w == "carma" || w == "udara" then [joinForm w "pūr"] else []
  | .object, .puray, .rainMeasure => rainForms w
  | .object, .knopay, .rainMeasure =>
      if ["cela", "vastra", "vasana"].contains w then [joinForm w "knop"] else []
  | .mainThird, .dams "upa", .ordinary =>
      if ["mūlaka", "ārdraka"].contains w then
        let trunk := w.dropRight 1
        -- ṇatva in the second instrumental, before external sandhi.
        -- https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.47.htm
        let tail := if w = "ārdraka" then "eṇa" else "ena"
        [trunk ++ "opadaṃśam", trunk ++ tail ++ " upadaṃśam"]
      else []
  | _, _, _ => []

/-- 3.4.34–45. The common output is a graded verbal stem, pending
anuprayoga. The ordered correspondences in 36 and 43 are kept pointwise.
The examples of 42 are lexical names of bonds, independent of a locus.
For comparison in 45 only the two verbal bases illustrated are included. -/
def pairedBase (w : String) (s : Slot) (v : Verb) (m : Reading) : Option String :=
  match s, v, m with
  | .object, .kas, .ordinary =>
      if w == "nimūla" || w == "samūla" then some "kāṣ" else none
  | .object, .pis, .ordinary =>
      if ["śuṣka", "cūrṇa", "rūkṣa"].contains w then some "peṣ" else none
  | .object, .han, .ordinary => if w == "samūla" then some "ghāt" else none
  | .object, .kr, .ordinary => if w == "akṛta" then some "kār" else none
  | .object, .grah, .ordinary => if w == "jīva" then some "grāh" else none
  | .instrument, .han, .ordinary => some "ghāt"
  | .instrument, .pis, .ordinary =>
      if ["uda", "taila"].contains w then some "peṣ" else none
  | .instrument, .vartay, .ordinary | .instrument, .grah, .ordinary =>
      if ["hasta", "kara", "pāṇi"].contains w then
        some (if v = .vartay then "vart" else "grāh")
      else none
  | .instrument, .pus, .ordinary =>
      if ["sva", "ātma", "go", "pitṛ", "mātṛ", "dhana", "rai"].contains w then
        some "poṣ"
      else none
  | .locus, .bandh, .ordinary => some "bandh"
  | _, .bandh, .name =>
      if ["krauñca", "mayūrikā", "aṭṭālikā"].contains w then some "bandh" else none
  | .agent, .nas, .ordinary => if w == "jīva" then some "nāś" else none
  | .agent, .vah, .ordinary => if w == "puruṣa" then some "vāh" else none
  | .agent, .sus, .ordinary => if w == "ūrdhva" then some "śoṣ" else none
  | .agent, .pur, .ordinary => if w == "ūrdhva" then some "pūr" else none
  | .object, .niDha, .comparison => some "nidhāy"
  | .agent, .nas, .comparison => some "nāś"
  | _, _, _ => none

/-- A missing predicate is represented by none. -/
def forms (w : String) (s : Slot) (v : Verb) (next : Option Verb)
    (m : Reading := .ordinary) : List String :=
  match pairedBase w s v m with
  | some base => if next = some v then [joinForm w base] else []
  | none => independent w s v m

-- coverage: 3.4.28 | retort | Indignant replies with yathā or tathā and kṛ, requiring the same meaning on omission.
theorem retort (x y : Nat) (angry : Bool) :
    forms "yathā" .adverb .kr none (.response angry x y) = ["yathākāram"] ↔
      angry = true ∧ x = y := by
  cases angry <;> by_cases h : x = y <;> simp [forms, pairedBase, independent, h, joinForm]

example : forms "tathā" .adverb .kr (some (.other "bhuj")) (.response true 3 3) =
    ["tathākāram"] := by decide

theorem coversAll_iff (xs ys : List Nat) :
    coversAll xs ys = true ↔ xs ≠ [] ∧ ∀ x ∈ xs, x ∈ ys := by
  cases xs <;> simp [coversAll]

-- coverage: 3.4.29 | distributiveObject | Nonempty finite domain, every encountered object is selected with dṛś and vid.
theorem distributiveObject (w : String) (xs ys : List Nat) (next : Option Verb) :
    (forms w .object .drs next (.distribution xs ys) = [joinForm w "darś"] ∧
     forms w .object .vidKnow next (.distribution xs ys) = [joinForm w "ved"]) ↔
     xs ≠ [] ∧ ∀ x ∈ xs, x ∈ ys := by
  rw [← coversAll_iff]
  cases h : coversAll xs ys <;> simp [forms, pairedBase, independent, h]

example : forms "kanyā" .object .drs none (.distribution [1, 2] [2]) = [] := by decide

-- coverage: 3.4.30 | extent | Yāvat licenses obtain and live, distinguished from vid in the knowledge sense.
theorem extent :
    forms "yāvat" .extent .vidObtain (some (.other "bhuj")) = ["yāvadvedam"] ∧
    forms "yāvat" .extent .jiv (some (.other "adhi-i")) = ["yāvajjīvam"] ∧
    forms "yāvat" .extent .vidKnow none = [] := by decide

-- coverage: 3.4.31 | ordinaryFilling | The two ordinary filling objects allow the long stem, without rainfall alternation.
theorem ordinaryFilling :
    forms "carma" .object .puray none = ["carmapūram"] ∧
    forms "udara" .object .puray none = ["udarapūram"] ∧
    forms "udara" .instrument .puray none = [] ∧
    forms "goṣpada" .object .puray none = [] := by decide

-- coverage: 3.4.32 | rainfall | Both filling stems preserve the whole object string, including any ū it contains.
theorem rainfall (w : String) (n : Option Verb) :
    forms w .object .puray n .rainMeasure = [w ++ "pūram", w ++ "pram"] := by
  simp [forms, pairedBase, independent, rainForms, joinForm, String.append_assoc]

example : forms "mūṣikābila" .object .puray none .rainMeasure =
    ["mūṣikābilapūram", "mūṣikābilapram"] := by decide

-- coverage: 3.4.33 | clothMeasure | Rainfall and a cloth object license causative knop, with three synonyms and no ū loss.
theorem clothMeasure :
    forms "cela" .object .knopay none .rainMeasure = ["celaknopam"] ∧
    forms "vastra" .object .knopay none .rainMeasure = ["vastraknopam"] ∧
    forms "vasana" .object .knopay none .rainMeasure = ["vasanaknopam"] ∧
    forms "cela" .object .knopay none = [] ∧
    forms "goṣpada" .object .knopay none .rainMeasure = [] := by decide

-- coverage: 3.4.34 | scraping | Two object qualifiers with kaṣ require a subsequent kaṣ.
theorem scraping :
    forms "nimūla" .object .kas (some .kas) = ["nimūlakāṣam"] ∧
    forms "samūla" .object .kas (some .kas) = ["samūlakāṣam"] ∧
    forms "samūla" .object .kas (some .han) = [] := by decide

-- coverage: 3.4.35 | dryGrinding | Three object qualifiers license piṣ, without transfer to instruments.
theorem dryGrinding :
    forms "śuṣka" .object .pis (some .pis) = ["śuṣkapeṣam"] ∧
    forms "cūrṇa" .object .pis (some .pis) = ["cūrṇapeṣam"] ∧
    forms "rūkṣa" .object .pis (some .pis) = ["rūkṣapeṣam"] ∧
    forms "śuṣka" .instrument .pis (some .pis) = [] := by decide

-- coverage: 3.4.36 | objectAlignment | All nine combinations of three object qualifiers and three roots tested for the ordered mapping.
theorem objectAlignment :
    ["samūla", "akṛta", "jīva"].map (fun w =>
      [Verb.han, .kr, .grah].map (fun v => forms w .object v (some v))) =
    [[["samūlaghātam"], [], []], [[], ["akṛtakāram"], []], [[], [], ["jīvagrāham"]]] := by
  decide

-- coverage: 3.4.37 | striking | For an instrumental upapada han gives ghātam exactly with a matching subsequent root.
theorem striking (w : String) (n : Option Verb) :
    forms w .instrument .han n = [joinForm w "ghāt"] ↔ n = some .han := by
  by_cases h : n = some .han <;> simp [forms, pairedBase, h]

-- coverage: 3.4.38 | wetGrinding | Two moistening instruments with piṣ contrasted with the object condition.
theorem wetGrinding :
    forms "uda" .instrument .pis (some .pis) = ["udapeṣam"] ∧
    forms "taila" .instrument .pis (some .pis) = ["tailapeṣam"] ∧
    forms "taila" .object .pis (some .pis) = [] := by decide

-- coverage: 3.4.39 | handInstrument | Three hand terms are instruments for both causative vart and grah.
theorem handInstrument :
    ["hasta", "kara", "pāṇi"].map (fun w =>
      (forms w .instrument .vartay (some .vartay), forms w .instrument .grah (some .grah))) =
    [(["hastavartam"], ["hastagrāham"]), (["karavartam"], ["karagrāham"]),
     (["pāṇivartam"], ["pāṇigrāham"])] ∧
    forms "hasta" .object .grah (some .grah) = [] := by decide

-- coverage: 3.4.40 | nourishment | Instrumental self, possession, kin and wealth examples license puṣ.
theorem nourishment :
    ["sva", "go", "pitṛ", "dhana"].map (fun w => forms w .instrument .pus (some .pus)) =
      [["svapoṣam"], ["gopoṣam"], ["pitṛpoṣam"], ["dhanapoṣam"]] ∧
    forms "sva" .object .pus (some .pus) = [] := by decide

-- coverage: 3.4.41 | bindingLocus | An ordinary locus licenses bandh for arbitrary combining forms.
theorem bindingLocus (w : String) :
    forms w .locus .bandh (some .bandh) = [joinForm w "bandh"] ∧
    forms w .other .bandh (some .bandh) = [] := by
  simp [forms, pairedBase, independent]

-- coverage: 3.4.42 | namedBindings | Three lexical names of knots allow bandh without a locus.
theorem namedBindings :
    ["krauñca", "mayūrikā", "aṭṭālikā"].map (fun w => forms w .other .bandh (some .bandh) .name) =
      [["krauñcabandham"], ["mayūrikābandham"], ["aṭṭālikābandham"]] ∧
    forms "mayūrikā" .other .bandh (some .bandh) = [] := by decide

-- coverage: 3.4.43 | agentsAligned | Jīva and puruṣa in agent role pair pointwise with naś and vah.
theorem agentsAligned :
    forms "jīva" .agent .nas (some .nas) = ["jīvanāśam"] ∧
    forms "puruṣa" .agent .vah (some .vah) = ["puruṣavāham"] ∧
    forms "jīva" .agent .vah (some .vah) = [] ∧
    forms "puruṣa" .agent .nas (some .nas) = [] ∧
    forms "jīva" .instrument .nas (some .nas) = [] := by decide

-- coverage: 3.4.44 | upright | Agent ūrdhva with śuṣ or pūr contrasted with object and causative filling.
theorem upright :
    forms "ūrdhva" .agent .sus (some .sus) = ["ūrdhvaśoṣam"] ∧
    forms "ūrdhva" .agent .pur (some .pur) = ["ūrdhvapūram"] ∧
    forms "ūrdhva" .object .pur (some .pur) = [] ∧
    forms "ūrdhva" .agent .puray (some .puray) = [] := by decide

-- coverage: 3.4.45 | comparisons | Object comparison with ni-dhā and agent comparison with naś.
theorem comparisons :
    forms "ghṛta" .object .niDha (some .niDha) .comparison = ["ghṛtanidhāyam"] ∧
    forms "ajaka" .agent .nas (some .nas) .comparison = ["ajakanāśam"] ∧
    forms "ajaka" .agent .nas (some .nas) = [] ∧
    forms "ghṛta" .instrument .niDha (some .niDha) .comparison = [] := by decide

-- coverage: 3.4.46 | yathavidhi | Every lexically eligible 34–45 stem yields a candidate iff the following predicate repeats its root.
theorem yathavidhi (w : String) (s : Slot) (v : Verb) (n : Option Verb) (m : Reading)
    (b : String) (lexical : pairedBase w s v m = some b) :
    forms w s v n m ≠ [] ↔ n = some v := by
  by_cases h : n = some v <;> simp [forms, lexical, h]

-- coverage: 3.4.47 | accompaniment | Two instrumental singulars with upa-daṃś yield separated and compound options before bhuj.
theorem accompaniment :
    forms "mūlaka" .mainThird (.dams "upa") (some (.other "bhuj")) =
      ["mūlakopadaṃśam", "mūlakena upadaṃśam"] ∧
    forms "ārdraka" .mainThird (.dams "upa") (some (.other "bhuj")) =
      ["ārdrakopadaṃśam", "ārdrakeṇa upadaṃśam"] ∧
    forms "mūlaka" .mainThird (.dams "") (some (.other "bhuj")) = [] ∧
    forms "mūlaka" .object (.dams "upa") (some (.other "bhuj")) = [] := by decide

end Panini.Batch.B059
