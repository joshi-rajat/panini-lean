import Panini.Derivation.PronounPractice
import Panini.Grammar.VowelJunction
import Panini.Grammar.Paradigm
import Panini.Batch.B023
import Panini.Batch.B024
import Panini.Batch.B060
import Panini.Batch.B118
import Panini.Batch.B121
import Panini.Batch.B126
import Panini.Batch.B148
import Panini.Batch.B158

/-!
# The consequences of choosing a compound reading

A selection of the constructions in 2.2.21–29. The inputs supply lexical
senses, reference and grammatical links, before compounding. The tests
keep track of which conditions belong to compound formation, which to a
subsequent operation, and which earlier choices can be recovered from
the results. Non-generation throughout means no license by the selected
route. The text numbering follows the project's pinned edition.
-/

namespace Panini.Derivation.CompoundReadings

open Batch Grammar

/-! ## Two choices of construction for each of two affixes

In 3.4.59 a report is delivered at a volume contrary to expectation. The
model uses uccais and nīcais. We return segmented forms, with the printed
visarga before k fixed as in the examples, without external sandhi or
accent. The left member in both cases is an overt non-negative avyaya.
We use the ordinary lyap rule directly, since these two first members
are outside B161's small inventory. Kṛtvā and kāram are supplied head
allomorphs. The inserted t in kṛtya is computed.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

inductive Structure where
  | compound | free
  deriving DecidableEq, Repr

def structures (q : B023.Request) : List Structure :=
  match B023.analyze q with
  | some (.tatpurusa, .optional) => [.compound, .free]
  | some (.tatpurusa, .required) => [.compound]
  | _ => []

def upapadaEnding : B060.Affix → B023.Ending
  | .ktva => .ktva | .namul => .namul | .tumun => .tumun

def volumeWord : B060.Volume → String
  | .high => "uccaiḥ" | .low => "nīcaiḥ"

def lyap : B126.Affix := ⟨.krt, [.l, .p], [.p .y, .p .a]⟩

def krtya : String :=
  let before := B126.beforeKrt [.p .k] (.p .«ṛ») lyap
  String.join ((before ++ lyap.body).map fun
    | .p .k => "k" | .p .«ṛ» => "ṛ" | .p .t => "t"
    | .p .y => "y" | .p .a => "a" | _ => "")

structure Report where
  source : B060.Affix
  mode : Structure
  modifier : String
  headWord : String
  deriving DecidableEq, Repr

def realizeReport (v : B060.Volume) (e : B060.Affix) (m : Structure) : Report :=
  let w := match e with
    | .ktva => if m = .compound then krtya else "kṛtvā"
    | .namul => "kāram"
    | .tumun => "kartum"
  ⟨e, m, volumeWord v, w⟩

def reports (r : B060.Root) (actual expected : B060.Volume) : List Report :=
  let choices := B060.paired r (.voice actual) (.announcement expected)
  choices.flatMap fun e =>
    let q := B023.Request.upapada
      (.indecl 59 (choices.map upapadaEnding) (upapadaEnding e))
    (structures q).map (realizeReport actual e)

-- coverage: 2.2.21 | reports_exact | The jointly prescribed ṇamul gives separate and compounded readings with the same segmented head.
-- coverage: 2.2.22 | reports_exact | Both ktvā options survive, with different heads after lyap substitution.
-- coverage: 3.4.59 | reports_exact | The four paths require kṛ and an announcement at the unexpected volume. Independent temporal ktvā is outside this query.
-- coverage: 7.1.37 | reports_exact | Joined ktvā after these two non-negative adverbs changes to lyap in ordinary speech.
-- coverage: 6.1.71 | reports_exact | Short ṛ receives tuk before pit lyap on the compound route.
-- connects: Panini.Batch.B060 | Panini.Batch.B023 | reports_exact | The actual paired prescription supplies both the available list and each selected upapada head.
-- connects: Panini.Batch.B023 | Panini.Batch.B126 | reports_exact | Only one of the four structures feeds the tuk operation.
theorem reports_exact (r : B060.Root) (actual expected : B060.Volume) :
    reports r actual expected =
      if r = .kr ∧ actual ≠ expected then
        [⟨.ktva, .compound, volumeWord actual, "kṛtya"⟩,
         ⟨.ktva, .free, volumeWord actual, "kṛtvā"⟩,
         ⟨.namul, .compound, volumeWord actual, "kāram"⟩,
         ⟨.namul, .free, volumeWord actual, "kāram"⟩]
      else [] := by
  simp only [reports, B060.paired, B060.pairEnabled, decide_eq_true_eq]
  split <;> rfl

theorem recovered_structure (r : B060.Root) (a b : B060.Volume) (word : String) :
    ((∃ x ∈ reports r a b, x.mode = .free ∧ x.headWord = word) ∧
     (∃ x ∈ reports r a b, x.mode = .compound ∧ x.headWord = word)) ↔
       r = .kr ∧ a ≠ b ∧ word = "kāram" := by
  rw [reports_exact]
  by_cases h : r = .kr ∧ a ≠ b
  · rw [if_pos h]
    simp [h.1, h.2, eq_comm]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h₁ with rfl | rfl <;> simp_all
    · rintro rfl
      simp
  · rw [if_neg h]
    simp only [List.not_mem_nil, false_and, exists_false, false_iff]
    exact fun hw => h ⟨hw.1, hw.2.1⟩

example : reports .kr .high .high = [] ∧ reports .bhu .low .high = [] := ⟨rfl, rfl⟩

/-! ## Two layers of compounding and the nominative plural

Nyāsa on 1.1.29 distinguishes vasana 'dwelling' from vasana 'garment'.
The latter is a synonym of vastra in the example and would not support
these two distinct groups. We take a genitive possessor paraphrase,
with the two internal attributes co-referential, and stipulate two
different groups containing more than two individuals in total. The
inner first words are vastra and vasana. Only the prescribed order is
tested in the flat katara + katama control. Samāhāra is not the intended
plural of separately coordinated groups.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
-/

structure Possessor where
  item : Nat
  owner : Nat
  deriving DecidableEq, Repr

inductive Vasana where
  | dwelling | garment
  deriving DecidableEq, Repr

structure Member where
  stem : String
  layers : List B002.Layer
  deriving DecidableEq, Repr

/-- The first word minus its final a. Only vastr- and vasan- below.
Use the pada boundary within the compound to obtain long ā. -/
private def describe (base : String) (x : Possessor) : List Member :=
  let req := B023.Request.description [x.item, x.item] x.owner .gen
  match B023.analyze req with
  | some (.bahuvrihi, _) =>
    (VowelJunction.primary .word .a .a).map fun op =>
      ⟨op.surface base "ntara", [.bahuvrihi]⟩
  | _ => []

private theorem description_eq (base : String) (x : Possessor) :
    describe base x =
      if x.owner ≠ x.item then [⟨base ++ "ā" ++ "ntara", [.bahuvrihi]⟩] else [] := by
  by_cases h : x.owner = x.item <;>
    simp [describe, B023.analyze, B023.license, B023.separatelyNamed, h]
  exact ⟨⟨.lengthen, "ā"⟩, rfl, rfl⟩

/-- Test this order before sending the history of the final member to
the pronominal endings. Both examples are masculine short-a plurals. -/
def coordinate (c : B023.Ca) (left : String) (right : Member) (w : B002.Lexeme) :
    List String :=
  if c = .itaretara ∧ (left, right.stem) ∈ B023.dvandvaOrders c left right.stem then
    PronounPractice.coordinateJas (left ++ String.mk right.stem.toList.dropLast) w right.layers
  else []

def nested (c : B023.Ca) (reading : Vasana) (x y : Possessor) : List String :=
  if reading = .dwelling ∧ x.owner ≠ y.owner then
    (describe "vastr" x).flatMap fun first =>
      (describe "vasan" y).flatMap fun last =>
        coordinate c first.stem last (.antara .external)
  else []

-- coverage: 2.2.23 | nested_exact | The residual bahuvrīhi designation in a licensed genitive description survives inside a dvandva.
-- coverage: 2.2.24 | nested_exact | Each co-referential pair must describe an external possessor before the two resulting groups can be coordinated.
-- coverage: 2.2.29 | nested_exact | A plural itaretara reading of two distinct groups, excluding mere accumulation, ancillary action and an aggregate reading for this plural.
-- coverage: 1.1.29 | nested_exact | The inner bahuvrīhi blocks the pronominal jas treatment after outer coordination.
-- connects: Panini.Batch.B023 | Panini.Derivation.PronounPractice | nested_exact | Compute the embedded stems and their histories before applying the outer nominative plural choice.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B023 | nested_exact | Inner a plus a produces the actual stems tested for vowel-count order in the outer compound.
theorem nested_exact (c : B023.Ca) (reading : Vasana) (x y : Possessor) :
    nested c reading x y =
      if reading = .dwelling ∧ x.owner ≠ y.owner ∧ x.owner ≠ x.item ∧
        y.owner ≠ y.item ∧ c = .itaretara then ["vastrāntaravasanāntarāḥ"]
      else [] := by
  unfold nested
  by_cases hw : reading = .dwelling ∧ x.owner ≠ y.owner
  · rw [if_pos hw, description_eq "vastr" x]
    by_cases hx : x.owner = x.item
    · simp [hx]
    · by_cases hy : y.owner = y.item
      · simp [description_eq, hy]
      · simp only [description_eq, if_pos hx, if_pos hy, hw.1, hw.2,
          hx, hy, ne_eq, not_false_eq_true, true_and]
        cases c <;> rfl
  · rw [if_neg hw, if_neg (fun h => hw ⟨h.1, h.2.1⟩)]

-- coverage: 1.1.32 | erased_history | Jas permits both forms for flat katara plus katama. Erasing the embedded description would spuriously give two forms in the other example.
theorem erased_history :
    coordinate .itaretara "katara" ⟨"katama", []⟩ .katama =
      ["katarakatame", "katarakatamāḥ"] ∧
    coordinate .itaretara "vastrāntara" ⟨"vasanāntara", []⟩ (.antara .external) =
      ["vastrāntaravasanāntare", "vastrāntaravasanāntarāḥ"] ∧
    "vastrāntaravasanāntare" ∉ nested .itaretara .dwelling ⟨1,2⟩ ⟨3,4⟩ := by
  exact ⟨rfl, rfl, by decide⟩

/-! ## Counted objects near ten or twenty

Ten has the key daśa in the licensing lexicon, and underlying daśan
for the ḍac operation. We restrict the modifiers to the four non-numerals
shared by B023 and B118 and a control noun. These are masculine plural
counted objects, not the abstract numbers. The two short-a stems arise
by different operations. The exceptional loss of ti leaves a vowel that
coalesces with the suffix vowel at an internal boundary.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
-/

inductive Scale where
  | ten | twenty
  deriving DecidableEq, Repr

inductive Modifier where
  | upa | near | notFar | over | noun
  deriving DecidableEq, Repr

def Modifier.text : Modifier → String
  | .upa => "upa" | .near => "āsanna" | .notFar => "adūra"
  | .over => "adhika" | .noun => "brāhmaṇa"

def Scale.key : Scale → String
  | .ten => "daśa" | .twenty => "viṃśati"

def Scale.full : Scale → String
  | .ten => "daśan" | .twenty => "viṃśati"

def endings (p : Modifier) (n : Scale) (objects : Bool) : List (Option B118.Suffix) :=
  match B023.analyze (.estimate p.text n.key objects) with
  | some (.bahuvrihi, _) =>
    B118.choices ⟨p.text, n.full, .bahuvrihi, .countedObjects, .neutral⟩
  | _ => []

/-- The two stem spellings need only the M and S conversions to SLP1. -/
def withDac (n : Scale) : List String :=
  let src := n.full.toList.map fun
    | 'ṃ' => 'M' | 'ś' => 'S' | c => c
  let edited := (B158.ditEdit true src).map fun
    | 'M' => 'ṃ' | 'S' => 'ś' | c => c
  if edited.getLast? = some 'a' then
    (VowelJunction.primary .internal .a .a).map (·.surface (String.mk edited.dropLast) "")
  else [String.mk (edited ++ ['a'])]

def estimates (p : Modifier) (n : Scale) (objects : Bool) : List String :=
  (endings p n objects).flatMap fun
    | some .dac => (withDac n).flatMap fun tail =>
      Paradigm.forms (p.text ++ String.mk tail.toList.dropLast) .masc .nom .pl
    | _ => []

-- coverage: 2.2.25 | estimate_exact | The four modifiers and the counted-object sense are necessary in the selected ten and twenty families.
-- coverage: 5.4.73 | estimate_exact | From these licensed bahuvrīhis, select ḍac before deriving the masculine nominative plural.
-- coverage: 6.4.142 | estimate_exact | Viṃśati loses ti and the remaining a coalesces with suffixal a.
-- coverage: 6.4.143 | estimate_exact | Daśan loses its final vowel and n before the ḍit suffix.
-- connects: Panini.Batch.B023 | Panini.Batch.B118 | estimate_exact | Pass the licensed category and numeral identity from the counted-object rule to suffix selection.
-- connects: Panini.Batch.B118 | Panini.Batch.B158 | estimate_exact | Only the selected ḍac triggers the numeral truncation in this path.
-- connects: Panini.Batch.B158 | Panini.Grammar.VowelJunction | estimate_exact | The final sound surviving truncation determines the need for internal a plus a.
theorem estimate_exact (p : Modifier) (n : Scale) (objects : Bool) :
    endings p n objects = (if objects ∧ p ≠ .noun then [some .dac] else []) ∧
    withDac n = [if n = .ten then "daśa" else "viṃśa"] ∧
    estimates p n objects = (if objects ∧ p ≠ .noun then
      [p.text ++ (if n = .ten then "daśāḥ" else "viṃśāḥ")] else []) := by
  cases p <;> cases n <;> cases objects <;> exact ⟨rfl, rfl, rfl⟩

example : estimates .over .twenty true = ["adhikaviṃśāḥ"] ∧
    estimates .over .twenty false = [] ∧
    estimates .noun .ten true = [] := ⟨rfl, rfl, rfl⟩

/-! ## The exceptional directional bahuvrīhi

Use the two names ending in pūrva cited under 1.1.28. The second
direction is east, the other must be north or south. We require ordinary
direction names rather than adjectives derived from associated deities,
following Kāśikā on 2.2.26. Inputs are the intended direction vector and
the name analysis. We form the feminine singular dative of the resulting
direction name. This is a single directional layer, not the ordinary
bahuvrīhi ban followed by a second, ineffective exception.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.28.htm
-/

def cardinalText : B023.Cardinal → String
  | .north => "uttara" | .south => "dakṣiṇa"
  | .east => "pūrva" | .west => "paścima"

def direction (first : B023.Cardinal) (ordinaryNames : Bool) (target : Int × Int) :
    List String :=
  if ordinaryNames then
    match B023.analyze (.between first .east target) with
    | some (.bahuvrihi, _) =>
      let tags := B002.through (.purva .fixedByLimit) .feminineDative [.directionalCompound]
      (PronounPractice.flags tags).flatMap
        (PronounPractice.feminine (cardinalText first ++ "pūrv") .dat)
    | _ => []
  else []

-- coverage: 2.2.26 | direction_exact | With east second, only conventional north or south and the matching bisector admit this compound.
-- coverage: 1.1.28 | direction_exact | Both pronominal and ordinary feminine datives result from each successful intercardinal analysis.
-- connects: Panini.Batch.B023 | Panini.Batch.B002 | direction_exact | The geometrical and lexical conditions determine entry into the special pronominal layer.
-- connects: Panini.Batch.B023 | Panini.Derivation.PronounPractice | direction_exact | The licensed direction selects both actual feminine case forms.
theorem direction_exact (first : B023.Cardinal) (names : Bool) (target : Int × Int) :
    direction first names target =
      if names ∧ B023.vertical first ∧ target = B023.bisector first .east
      then [cardinalText first ++ "pūrvasyai", cardinalText first ++ "pūrvāyai"]
      else [] := by
  have h : B023.analyze (.between first .east target) =
      (if B023.vertical first ∧ target = B023.bisector first .east
       then some (.bahuvrihi, .optional) else none) := by
    cases first <;> simp [B023.vertical, B023.analyze, B023.separatelyNamed, B023.license,
      B023.bisector, B023.unit, apply_ite Option.map]
  unfold direction
  rw [h]
  cases names
  · rfl
  · simp only [true_and, ↓reduceIte]
    by_cases hd : B023.vertical first ∧ target = B023.bisector first .east
    · rw [if_pos hd, if_pos hd]
      cases first <;> rfl
    · rw [if_neg hd, if_neg hd]

example : direction .south true (1, -1) = ["dakṣiṇapūrvasyai", "dakṣiṇapūrvāyai"] ∧
    direction .south true (1, 1) = [] ∧
    direction .north false (1, 1) = [] := ⟨rfl, rfl, rfl⟩

/-! ## A reciprocal fight, not just repeated words

The Kāśikā associates grasping with the locative and blows with the
instrumental. Two directed actions must reverse the participants in
one fight. Assume a single action kind for this pair. We restrict the
second nominal to the four attested members in B121. The first can be
arbitrary. Equality of case, form and number is checked before internal
case loss. The lengthening of a on the first member is the observed
extension under anyeṣām api dṛśyate in these examples alone.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.127.htm
-/

structure Act where
  episode : Nat
  agent : Nat
  opponent : Nat
  deriving DecidableEq, Repr

def reversePair (a b : Act) : Bool :=
  decide (a.episode = b.episode ∧ a.agent ≠ a.opponent ∧
    b.agent = a.opponent ∧ b.opponent = a.agent)

inductive Action where
  | grasp | strike
  deriving DecidableEq, Repr

def Action.form : Action → B023.Vibhakti
  | .grasp => .loc | .strike => .ins

def Action.mutual : Action → B121.Action
  | .grasp => .mutualGrasp | .strike => .mutualBlows

inductive Focus where
  | kesha | kaca | danda | musala
  deriving DecidableEq, Repr

def Focus.last : Focus → B121.Last
  | .kesha => .kesha | .kaca => .kaca | .danda => .danda | .musala => .musala

def Focus.use : Focus → Action
  | .kesha | .kaca => .grasp | .danda | .musala => .strike

def Focus.word : Focus → String
  | .kesha => "keśākeśi" | .kaca => "kacākaci"
  | .danda => "daṇḍādaṇḍi" | .musala => "musalāmusali"

def duel (a b : Act) (k : Action) (x : B023.Nominal) (t : Focus)
    (v : B023.Vibhakti) (n : B023.Vacana) : List String :=
  let y : B023.Nominal := ⟨t.last.stem, v, n⟩
  if reversePair a b ∧ v = k.form ∧
      B023.analyze (.reciprocal x y) = some (.bahuvrihi, .optional) then
    let context : B121.Context := {action := k.mutual}
    if B121.binary x.stem t.last context = .only .ic then
      (B121.endings [x.stem] t.last context).map (B121.changeEnd x.stem "ā" ++ ·)
    else []
  else []

private theorem same_nominal (x : B023.Nominal) (t : Focus)
    (v : B023.Vibhakti) (n : B023.Vacana) (k : Action) (h : v = k.form) :
    B023.analyze (.reciprocal x ⟨t.last.stem, v, n⟩) = some (.bahuvrihi, .optional) ↔
      x = ⟨t.last.stem, v, n⟩ := by
  rcases x with ⟨s,c,m⟩
  rw [B023.reciprocal_forms]
  subst v
  cases k <;> simp [Action.form] <;> intro _ h _ <;> simp [h]

-- coverage: 2.2.27 | duel_exact | Reverse participants in one fight, matching forms and the correct case for each action, before deleting the internal endings.
-- coverage: 5.4.127 | duel_exact | The ic suffix requires mutual grasping with keśa or kaca, or blows with daṇḍa or musala, in this lexicon.
-- coverage: 6.3.137 | duel_exact | First-member lengthening limited to the four cited reciprocal formations.
-- connects: Panini.Batch.B023 | Panini.Batch.B121 | duel_exact | Case and number are checked before the repeated stem and action are passed to the ic rule.
theorem duel_exact (a b : Act) (k : Action) (x : B023.Nominal) (t : Focus)
    (v : B023.Vibhakti) (n : B023.Vacana) :
    duel a b k x t v n =
      if (a.episode = b.episode ∧ a.agent ≠ a.opponent ∧
          b.agent = a.opponent ∧ b.opponent = a.agent) ∧
         v = k.form ∧ x = ⟨t.last.stem, v, n⟩ ∧ k = t.use then [t.word] else [] := by
  simp only [duel, reversePair, decide_eq_true_eq]
  by_cases hr : a.episode = b.episode ∧ a.agent ≠ a.opponent ∧
      b.agent = a.opponent ∧ b.opponent = a.agent
  · by_cases h : v = k.form
    · simp only [hr, h, true_and, same_nominal x t _ n k rfl]
      by_cases hx : x = ⟨t.last.stem, k.form, n⟩
      · subst x
        simp only [ne_eq, hr.2.1, not_false_eq_true, and_true, true_and, ↓reduceIte]
        cases t <;> cases k <;> rfl
      · simp [hx]
    · simp [h]
  · simp [hr]

example : duel ⟨9,1,2⟩ ⟨9,2,1⟩ .grasp ⟨"keśa", .loc, .many⟩ .kesha .loc .many =
    ["keśākeśi"] ∧
    duel ⟨9,1,2⟩ ⟨9,2,1⟩ .strike ⟨"hala", .ins, .many⟩ .musala .ins .many = [] ∧
    duel ⟨9,1,2⟩ ⟨9,1,2⟩ .strike ⟨"daṇḍa", .ins, .many⟩ .danda .ins .many = [] :=
  ⟨rfl, rfl, rfl⟩

/-! ## A companion in the same event

The free case test presupposes a supplied association with saha or
sārdham. A role in the predicate can be shared even when the companion
is syntactically secondary. The compound requires actual saha and, for
this reading, the shared event and role. We exclude special compounds
denoting mere existence. The example declension covers the masculine
singular, resolving either an ordinary nominative or the dative of
a blessing with svasti. A free result reports just the companion
phrase, without the separately mentioned principal.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.83.htm
-/

inductive Particle where
  | saha | sardham
  deriving DecidableEq, Repr

def Particle.form : Particle → String
  | .saha => "saha" | .sardham => "sārdham"

def Particle.key : Particle → String
  | .saha => "सह" | .sardham => "सार्धम्"

structure Participant where
  token : Nat
  link : B023.Link
  deriving DecidableEq

def instrumental (p : Particle) (x y : Participant) (query : Nat) : Bool :=
  decide (B024.Vibhakti.ins ∈ B024.govern (.companion p.key x.token) y.token query)

def sameUse (p : Particle) (x y : Participant) (query : Nat) : Bool :=
  instrumental p x y query &&
    decide (B023.analyze (.companion p.form .ins x.link y.link) =
      some (.bahuvrihi, .optional))

-- coverage: 2.3.19 | free_iff | Both saha and sārdham give an instrumental for the selected nonprincipal companion.
theorem free_iff (p : Particle) (x y : Participant) (i : Nat) :
    instrumental p x y i = true ↔ y.token = i ∧ y.token ≠ x.token := by
  cases p <;> simp [instrumental, B024.companion_iff, Particle.key]

-- coverage: 2.2.28 | companion_iff | The strict joint-participation reading requires both a licensed instrumental and actual saha with a shared event and role.
-- connects: Panini.Batch.B024 | Panini.Batch.B023 | companion_iff | The companion case can license saha compounding only after the independent predicate links agree.
theorem companion_iff (p : Particle) (x y : Participant) (i : Nat) :
    sameUse p x y i = true ↔
      (y.token = i ∧ y.token ≠ x.token) ∧ p = .saha ∧
      x.link.event = y.link.event ∧ x.link.role = y.link.role := by
  rcases x with ⟨a,e,u⟩
  rcases y with ⟨b,f,v⟩
  cases p <;> simp [sameUse, free_iff, B023.same_participation, Particle.form]

inductive Companion where
  | son | calf
  deriving DecidableEq, Repr

def Companion.base : Companion → String
  | .son => "putr" | .calf => "vats"

def separated (p : Particle) (n : Companion) : List String :=
  (Paradigm.forms n.base .masc .instr .sg).map (· ++ " " ++ p.form)

def accompanied (n : Companion) (wish : Bool) : List String :=
  let w := n.base ++ "a"
  let mode := if wish then B148.Accompaniment.blessing else .overt
  let casesHere :=
    if wish then
      (B024.govern (.lexical "स्वस्ति" false) 0 0).filterMap fun
        | .dat => some B063.Case.dat
        | _ => none
    else [.nom]
  (B148.sahaLeft (.bahuvrihi mode) w).flatMap fun l =>
    casesHere.flatMap (fun c => Paradigm.forms (l ++ n.base) .masc c .sg)

def alternatives (p : Particle) (x y : Participant) (i : Nat)
    (n : Companion) (wish : Bool) : List (Structure × String) :=
  let independent :=
    if instrumental p x y i then (separated p n).map (Structure.free, ·) else []
  let joined :=
    if sameUse p x y i then (accompanied n wish).map (Structure.compound, ·) else []
  independent ++ joined

-- coverage: 6.3.82 | companion_forms | When the immediate bahuvrīhi is licensed, overt accompaniment has both sa and saha in the ordinary reading.
-- coverage: 6.3.83 | companion_forms | A blessing has only saha before putra, while vatsa retains both options.
-- connects: Panini.Batch.B148 | Panini.Grammar.Paradigm | companion_forms | Select and inflect the actual masculine singular bases for both readings.
-- connects: Panini.Batch.B024 | Panini.Batch.B148 | companion_forms | Svasti selects dative on the same branch where the shortening restriction is tested.
theorem companion_forms (p : Particle) :
    separated p .son = ["putreṇa " ++ p.form] ∧
    separated p .calf = ["vatsena " ++ p.form] ∧
    accompanied .son false = ["saputraḥ", "sahaputraḥ"] ∧
    accompanied .calf false = ["savatsaḥ", "sahavatsaḥ"] ∧
    accompanied .son true = ["sahaputrāya"] ∧
    accompanied .calf true = ["savatsāya", "sahavatsāya"] := by
  cases p <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The free case alone does not guarantee a compound. Every compound
at this site also admits a free phrase. The number of additional forms
detects the blessing restriction only for putra. -/
-- connects: Panini.Batch.B023 | Panini.Batch.B148 | alternatives_count | Optional compounding and optional shortening are separate decisions, with up to three realizations.
theorem alternatives_count (p : Particle) (x y : Participant) (i : Nat)
    (n : Companion) (wish : Bool) :
    (alternatives p x y i n wish).length =
      if y.token = i ∧ y.token ≠ x.token then
        if p = .saha ∧ x.link.event = y.link.event ∧ x.link.role = y.link.role then
          if wish ∧ n = .son then 2 else 3
        else 1
      else 0 := by
  have single : (separated p n).length = 1 := by cases n <;> rfl
  have count : (accompanied n wish).length =
      if wish ∧ n = .son then 1 else 2 := by cases wish <;> cases n <;> rfl
  simp only [alternatives, List.length_append, free_iff, companion_iff]
  by_cases h : y.token = i ∧ y.token ≠ x.token
  · simp only [if_pos h, and_iff_right h]
    split <;> simp [single, count]
    split <;> rfl
  · simp [h]

theorem distinct_spellings (p : Particle) (x y : Participant) (i : Nat)
    (n : Companion) (wish : Bool) :
    ((alternatives p x y i n wish).map Prod.snd).Nodup := by
  unfold alternatives
  generalize instrumental p x y i = freeOK
  generalize sameUse p x y i = joinOK
  cases p <;> cases n <;> cases wish <;> cases freeOK <;> cases joinOK <;> decide

example : alternatives .saha ⟨1,4,.agent⟩ ⟨2,4,.agent⟩ 2 .son false =
    [(.free, "putreṇa saha"), (.compound, "saputraḥ"), (.compound, "sahaputraḥ")] ∧
    alternatives .sardham ⟨1,4,.agent⟩ ⟨2,4,.agent⟩ 2 .son false =
      [(.free, "putreṇa sārdham")] ∧
    alternatives .saha ⟨1,4,.agent⟩ ⟨2,4,.patient⟩ 2 .son false =
      [(.free, "putreṇa saha")] := ⟨rfl, rfl, rfl⟩

end Panini.Derivation.CompoundReadings
