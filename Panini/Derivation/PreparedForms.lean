import Panini.Batch.B064
import Panini.Batch.B072
import Panini.Batch.B073
import Panini.Batch.B088
import Panini.Batch.B089
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Derivation.Feminine
import Panini.Derivation.Possessor

/-!
# Recovering a taddhita relation from an inflected form

A connected paraphrase and the choice to use a derivative are supplied.
Each item pairs a cited support with its role. Flags describe the event
independently, including an arbitrary number of prior husbands. The case
of the support is checked independently of the nominative of the result.
The closed inventory includes failures on a hand and on water.

A central contrast in the Kāśikā on 4.2.18 is between curd as the locus of
preparation, with something else such as salt improving the food, and
curd itself as the means of improvement (4.4.3). Two further instrumental
roles are mixture and dressing. All four occur with dādhikam.

We follow the Kāśikā's common bhakṣa condition for preparation in a locus
through 4.2.20, including the gruel example. The interpretation dropping
that restriction at 4.2.20 is outside this model. We give ordinary pause
forms without accent. Dvaipa and vaiyāghra denote skins already derived
from the animal names. Pāṇḍukambala is the specified royal covering.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.20.htm
* https://sanskritvidya.com/panini/4/2/20
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.3.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.26.htm
-/

namespace Panini.Derivation.PreparedForms

open Batch Grammar
open B073 (Case Spouse)
open B063 (Count)

inductive Receptacle where
  | dish | bowl | hand
  deriving Repr, DecidableEq

inductive Locus where
  | oven | jar | pot | spit | pan | curd | udasvit | milk
  deriving Repr, DecidableEq

inductive Ingredient where
  | curd | kulattha
  deriving Repr, DecidableEq

inductive Dressing where
  | curd | soup | water
  deriving Repr, DecidableEq

inductive Item where
  | covered (m : B072.Cover)
  | spouse (s : Spouse)
  | portion (v : Receptacle)
  | sleeper
  | preparedIn (x : Locus)
  | improvedBy (x : Ingredient)
  | mixedWithCurd
  | dressedWith (x : Dressing)
  deriving Repr, DecidableEq

def Item.slp : Item → String
  | .covered .vastra => "vastra" | .covered .kambala => "kambala"
  | .covered .pandukambala => "pARqukambala"
  | .covered .dvaipa => "dvEpa" | .covered .vaiyaghra => "vEyAGra"
  | .spouse _ => "kumArI"
  | .portion .dish => "SarAva" | .portion .bowl => "mallikA" | .portion .hand => "pARi"
  | .sleeper => "sTaRqila"
  | .preparedIn .oven => "BrAzwra" | .preparedIn .jar => "kalaSa"
  | .preparedIn .pot => "kumBa" | .preparedIn .spit => "SUla"
  | .preparedIn .pan => "uKA" | .preparedIn .udasvit => "udaSvit"
  | .preparedIn .milk => "kzIra"
  | .improvedBy .kulattha => "kulatTa"
  | .preparedIn .curd | .improvedBy .curd | .mixedWithCurd | .dressedWith .curd => "daDi"
  | .dressedWith .soup => "sUpa" | .dressedWith .water => "udaka"

/-- One SLP1 character per sound until the final rendering. -/
def iast (w : List Char) : String :=
  String.join (w.map fun z => match z with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'K' => "kh" | 'G' => "gh" | 'w' => "ṭ" | 'q' => "ḍ" | 'R' => "ṇ"
    | 'T' => "th" | 'D' => "dh" | 'B' => "bh" | 'S' => "ś" | 'z' => "ṣ"
    | _ => String.singleton z)

def Item.key (x : Item) : String := iast x.slp.data

structure Frame where
  support : Case
  target : B072.Enclosed := .chariot
  extent : B072.Extent := .entire
  prior : Nat := 0
  prescribed : Bool := true
  food : Bool := true
  deriving Repr, DecidableEq

def required : Item → Case
  | .spouse .husband => .acc
  | .spouse .wife => .nom
  | .portion _ | .sleeper | .preparedIn _ => .loc
  | _ => .instr

def qualified (f : Frame) : Item → Bool
  | .covered _ => f.target == .chariot && f.extent == .entire
  | .spouse _ => f.prior == 0
  | .sleeper => f.prescribed
  | .preparedIn _ => f.food
  | _ => true

inductive Suffix where
  | an | any | ini | yat | thak | dhany
  deriving Repr, DecidableEq

def from72 : B072.Result → Option Suffix
  | .keep .«aṇ» => some .an | .keep .«añ» => some .any
  | .keep .ini => some .ini | _ => none

def from73 : B073.Affix → Option Suffix
  | .«aṇ» => some .an | .yat => some .yat
  | .«ṭhak» => some .thak | .«ḍhañ» => some .dhany | _ => none

def from88 : B088.Affix → Option Suffix
  | .Wak => some .thak | .aR => some .an | _ => none

def from89 : B089.Step → Option Suffix
  | .keep .thak => some .thak | _ => none

def relation (f : Frame) : Item → Option B073.Reading
  | .spouse s => some (.wedding s f.prior)
  | .portion _ => some .portioned
  | .sleeper => some (.sleeper f.prescribed)
  | .preparedIn _ => some (.prepared f.food)
  | _ => none

def select (x : Item) (f : Frame) : List Suffix :=
  let src := if f.support = .instr then B089.Source.instr else .other
  match x with
  | .covered m =>
    let c := if f.support = .instr then B072.CaseForm.instrumental else .ablative
    (B072.derive c (.cover m) (.surrounded f.target f.extent) .masculine).filterMap from72
  | .improvedBy _ =>
    if f.support = .instr then (B088.select .prepared x.slp).filterMap from88 else []
  | .mixedWithCurd => (B089.mixed src x.key).filterMap from89
  | .dressedWith _ => (B089.dressed src ["dadhi", "sūpa"] x.key).filterMap from89
  | _ => (relation f x).toList.flatMap fun r => (B073.select x.key f.support r).filterMap from73

/-- Independent priority specification with the default aṇ or ṭhak
determined by the semantic domain. The order of optional results follows B073. -/
def expected : Item → List Suffix
  | .covered .pandukambala => [.ini]
  | .covered .dvaipa | .covered .vaiyaghra => [.any]
  | .portion .hand | .dressedWith .water => []
  | .preparedIn .spit | .preparedIn .pan => [.yat]
  | .preparedIn .curd => [.thak]
  | .preparedIn .udasvit => [.an, .thak]
  | .preparedIn .milk => [.dhany]
  | .improvedBy .kulattha => [.an]
  | .improvedBy _ | .mixedWithCurd | .dressedWith _ => [.thak]
  | _ => [.an]

-- coverage: 4.2.10 | selection | All five coverings require an instrumental support and complete enclosure of a chariot.
-- coverage: 4.2.11 | selection | Pāṇḍukambala replaces aṇ with ini under the same conditions.
-- coverage: 4.2.13 | selection | Both marriage readings require zero prior husbands of the bride, with opposite case requirements.
-- coverage: 4.2.14 | selection | Two locative vessels permit aṇ for the portioned rice, excluding the hand.
-- coverage: 4.2.15 | selection | Locative sthaṇḍila requires the prescribed vow for the sleeper.
-- coverage: 4.2.16 | selection | The food and locative conditions govern all eight sampled preparation loci.
-- coverage: 4.2.17 | selection | Śūla and ukhā exclusively take yat for food prepared there.
-- coverage: 4.2.18 | selection | The locative curd medium selects ṭhak. A separate instrumental improvement reading is possible.
-- coverage: 4.2.19 | selection | Only udaśvit retains the aṇ alternative alongside ṭhak.
-- coverage: 4.2.20 | selection | Locative milk replaces aṇ by ḍhañ under the shared bhakṣa reading.
-- coverage: 4.4.3 | selection | With curd as the means of improvement, instrumental ṭhak is licensed independently of preparation in a locus.
-- coverage: 4.4.4 | selection | Instrumental kulattha selects aṇ in the same improvement frame.
-- coverage: 4.4.22 | selection | Mixture with curd has instrumental ṭhak.
-- coverage: 4.4.26 | selection | Dressing with curd or soup gives ṭhak, with water excluded.
theorem selection (x : Item) (f : Frame) :
    select x f =
      if f.support = required x ∧ qualified f x then expected x else [] := by
  rcases f with ⟨c,t,e,n,v,b⟩
  cases x with
  | covered m => cases m <;> cases c <;> cases t <;> cases e <;> rfl
  | spouse s =>
    cases s <;> simp [select, relation, B073.select, B073.supportingCase, B073.fits,
      B073.permit, required, qualified, expected] <;> split <;> rfl
  | portion z => cases z <;> cases c <;> rfl
  | sleeper => cases v <;> cases c <;> rfl
  | preparedIn z => cases z <;> cases c <;> cases b <;> rfl
  | improvedBy z => cases z <;> cases c <;> rfl
  | mixedWithCurd => cases c <;> rfl
  | dressedWith z => cases z <;> cases c <;> rfl


def standard (x : Item) : Frame := {support := required x}

theorem ordinary_selection (x : Item) : select x (standard x) = expected x := by
  rw [selection, if_pos]
  exact ⟨rfl, by cases x <;> rfl⟩

theorem unique_optionality (x : Item) (f : Frame) :
    (select x f).length = 2 ↔
      x = .preparedIn .udasvit ∧ f.support = .loc ∧ f.food = true := by
  rw [selection]
  by_cases h : x = .preparedIn .udasvit
  · subst x
    simp [expected, required, qualified]
    split <;> simp_all
  · have he : (expected x).length ≠ 2 := by
      cases x with
      | covered m => cases m <;> decide
      | portion v => cases v <;> decide
      | preparedIn z => cases z <;> first | decide | contradiction
      | dressedWith z => cases z <;> decide
      | improvedBy z => cases z <;> decide
      | _ => exact (by decide : 1 ≠ 2)
    split <;> simp [he,h]

/-! ### Common spelling operations

The technical suffixes are supplied with their conventional marker analysis.
First-vowel grade is computed on the original SLP1 string. The visible
replacement for ṭh reads the end of that stem before final-vowel loss.
The two feminine examples use 4.1.15 with the aṇ and ḍha classes. The
ḍha key here denotes the class containing ḍhañ, as in the Nyāsa on 4.2.20.
We reconstruct the explicitly given kaumāra spelling, without extending
the nipātana to an arbitrary wedding noun.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
-/

def marker : Suffix → B170.Marker
  | .an => .nit | .any | .dhany => .nyit | .thak => .kit | _ => .plain

def visible : Suffix → List Char
  | .an | .any => ['a'] | .ini => ['i','n'] | .yat => ['y','a']
  | .thak => ['W','a'] | .dhany => ['Q','a']

def graded (x : Item) (a : Suffix) :=
  B170.strengthen (.taddhita (marker a) false) x.slp.data

def exponent (x : Item) (a : Suffix) :=
  B173.thaSuffix (String.mk (graded x a)) "" (B159.expandInitial (visible a))

def stem (x : Item) (a : Suffix) :=
  B158.aiEdit (.tad .other) (graded x a) ++ exponent x a

def feminine : Item → Bool
  | .spouse .wife | .preparedIn .milk => true
  | _ => false

def suffixKey : Suffix → String
  | .an => "aṇ" | .any => "añ" | .dhany => "ḍha" | .thak => "ṭhak"
  | .ini => "ini" | .yat => "yat"

def asFeminine (x : Item) (a : Suffix) :=
  B064.aChoice false .general .ordinary {stem := iast (stem x a), suffixName := suffixKey a}

def finalStem (x : Item) (a : Suffix) :=
  if feminine x && asFeminine x a == .ngip then
    B158.aiEdit .feminineI (stem x a) ++ ['I']
  else stem x a

def stems (x : Item) (f : Frame) :=
  (select x f).map fun a => iast (finalStem x a)

def inventory : Item → List String
  | .covered .vastra => ["vāstra"] | .covered .kambala => ["kāmbala"]
  | .covered .pandukambala => ["pāṇḍukambalin"]
  | .covered .dvaipa => ["dvaipa"] | .covered .vaiyaghra => ["vaiyāghra"]
  | .spouse .husband => ["kaumāra"] | .spouse .wife => ["kaumārī"]
  | .portion .dish => ["śārāva"] | .portion .bowl => ["māllika"]
  | .portion .hand | .dressedWith .water => []
  | .sleeper => ["sthāṇḍila"]
  | .preparedIn .oven => ["bhrāṣṭra"] | .preparedIn .jar => ["kālaśa"]
  | .preparedIn .pot => ["kaumbha"] | .preparedIn .spit => ["śūlya"]
  | .preparedIn .pan => ["ukhya"] | .preparedIn .udasvit => ["audaśvita", "audaśvitka"]
  | .preparedIn .milk => ["kṣaireyī"] | .improvedBy .kulattha => ["kaulattha"]
  | .dressedWith .soup => ["saupika"]
  | .preparedIn .curd | .improvedBy .curd | .mixedWithCurd | .dressedWith .curd => ["dādhika"]

-- connects: Panini.Batch.B072 | Panini.Batch.B170 | stem_table | Aṇ and añ both strengthen the initial vowel, with the skin names already strong. Ini introduces no grade.
-- connects: Panini.Batch.B073 | Panini.Batch.B173 | stem_table | The curd and udaśvit ṭhak options follow different suffix substitutions.
-- connects: Panini.Batch.B073 | Panini.Batch.B064 | stem_table | The wife and milk gruel readings undergo the respective feminine extensions.
-- connects: Panini.Batch.B073 | Panini.Batch.B159 | stem_table | Milk triggers affix-initial ḍh replacement before feminine formation.
-- coverage: 4.1.15 | stem_table | Aṇ of kaumāra and ḍhañ of kṣaireya feed ṅīp for the two feminine examples.
-- coverage: 7.2.117 | stem_table | First-vowel vṛddhi in the sampled aṇ, añ and ḍhañ routes.
-- coverage: 7.2.118 | stem_table | The k-marked ṭhak routes have first-vowel grade including the option for udaśvit.
-- coverage: 7.1.2 | stem_table | The initial ḍh of ḍhañ supplies ey in kṣaireyī.
-- coverage: 7.3.50 | stem_table | Non-t-final curd and soup get ika.
-- coverage: 7.3.51 | stem_table | Udaśvit preserves t and takes ka in the ṭhak option.
-- coverage: 6.4.148 | stem_table | The sampled final a and i series disappear before taddhita and the new a drops again before feminine ī.
theorem stem_table (x : Item) (f : Frame) :
    stems x f = if f.support = required x ∧ qualified f x then inventory x else [] := by
  unfold stems
  rw [selection]
  split
  · cases x with
    | covered m => cases m <;> rfl
    | spouse s => cases s <;> rfl
    | portion v => cases v <;> rfl
    | preparedIn z => cases z <;> rfl
    | improvedBy z => cases z <;> rfl
    | dressedWith z => cases z <;> rfl
    | _ => rfl
  · rfl

def beforeGender (x : Item) (f : Frame) :=
  (select x f).map fun a => iast (stem x a)

-- connects: Panini.Batch.B073 | Panini.Batch.B170 | locus_agreement | The independently segmented SLP1 operations reproduce B073's whole IAST list before further gender marking.
-- connects: Panini.Batch.B073 | Panini.Batch.B158 | locus_agreement | Agreement includes the t-final options with no deletion alongside the vowel-final bases.
theorem locus_agreement (z : Locus) (f : Frame) :
    beforeGender (.preparedIn z) f =
      B073.forms (Item.preparedIn z).key f.support (.prepared f.food) := by
  rcases f with ⟨c,_,_,_,_,b⟩
  cases b <;> cases c <;> cases z <;> rfl

-- connects: Panini.Batch.B088 | Panini.Batch.B173 | improvement_agreement | Both regular instrumental stems agree with the graded suffix transducer, including replacement of ṭhak by aṇ on kulattha.
theorem improvement_agreement (z : Ingredient) :
    let x := Item.improvedBy z
    B088.regularStems .prepared x.slp =
      some ((select x (standard x)).map (fun a => String.mk (stem x a))) := by
  cases z <;> rfl

-- connects: Panini.Batch.B089 | Panini.Batch.B173 | dressing_agreement | Actual kept ṭhak in the two licensed dressings agrees with the post-grade ṭh replacement.
theorem dressing_agreement (z : Dressing) :
    let x := Item.dressedWith z
    B089.forms x.key (B089.dressed .instr ["dadhi", "sūpa"] x.key) =
      (stems x (standard x)).map some := by
  cases z <;> rfl

/-- An unaccented skin form by itself does not distinguish aṇ from añ.
The semantic selection rules out aṇ even when the spellings coincide. -/
-- coverage: 4.2.12 | lost_distinction | Both prepared skins require añ despite segmental identity with the corresponding aṇ projection.
theorem lost_distinction (m : B072.Cover) (f : Frame) (a : Suffix)
    (h : a ∈ select (.covered m) f) :
    stem (.covered m) .an = stem (.covered m) .any ∧
    (a = .any ↔ m = .dvaipa ∨ m = .vaiyaghra) ∧
    (a = .ini ↔ m = .pandukambala) := by
  rw [selection] at h
  split at h
  · cases m <;> simp [expected] at h <;> subst a <;> decide
  · contradiction

theorem milk_history :
    let x := Item.preparedIn .milk
    graded x .dhany = "kzEra".data ∧ exponent x .dhany = "eya".data ∧
    beforeGender x (standard x) = ["kṣaireya"] ∧
    asFeminine x .dhany = .ngip ∧ stems x (standard x) = ["kṣaireyī"] := by decide

/-! ### Agreement and inverse readings

Gender is supplied by the example referent. We use masculine ratha,
pati, odana and the sleeper, feminine bhāryā and yavāgū, and neuter
food elsewhere. The ordinary thematic tables and the -in nominatives
are applied to the post-taddhita base. The feminine table receives the
body of the ṅī stem after verification of its surviving ī.
-/

/-- Used only on final-a stems. Feminine ī and masculine in branch separately. -/
def thematicGender : Item → Paradigm.Gender
  | .covered _ | .spouse .husband | .portion _ | .sleeper => .masc
  | _ => .neuter

def toNumber : Count → B160.Count
  | .sg => .sg | .du => .du | .pl => .pl

def nominatives (x : Item) (a : Suffix) (n : Count) : List String :=
  match (finalStem x a).reverse with
  | 'n' :: 'i' :: tail => (Possessor.Stem.ini (iast tail.reverse)).nominatives n
  | 'I' :: tail => Feminine.inflect (iast tail.reverse) .ngip .nom (toNumber n)
  | 'a' :: tail => Paradigm.forms (iast tail.reverse) (thematicGender x) .nom n
  | _ => []

def generate (x : Item) (f : Frame) (n : Count) : List (Suffix × String) :=
  (select x f).flatMap fun a => (nominatives x a n).map (a, ·)

theorem generate_iff (x : Item) (f : Frame) (n : Count) (a : Suffix) (w : String) :
    (a,w) ∈ generate x f n ↔
    f.support = required x ∧ qualified f x ∧ a ∈ expected x ∧ w ∈ nominatives x a n := by
  unfold generate
  rw [selection]
  split
  · rename_i h
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, h.1, h.2, true_and]
    constructor
    · rintro ⟨_, ha, _, hw, rfl, rfl⟩
      exact ⟨ha,hw⟩
    · exact fun ⟨ha,hw⟩ => ⟨a,ha,w,hw,rfl,rfl⟩
  · rename_i h
    simp [← and_assoc, h]

-- connects: Panini.Batch.B072 | Panini.Derivation.Possessor | royal_blanket | The wrapping rule supplies the same -in inflection as the possessor study without requiring a possession reading.
-- coverage: 6.4.13 | royal_blanket | The nonvocative singular alone lengthens i in pāṇḍukambalin.
-- coverage: 8.2.7 | royal_blanket | After loss of su, the royal covering derivative loses its nasal at the word edge.
theorem royal_blanket (f : Frame) (n : Count) :
    generate (.covered .pandukambala) f n =
      if f.support = .instr ∧ f.target = .chariot ∧ f.extent = .entire then
        [(.ini, match n with
          | .sg => "pāṇḍukambalī" | .du => "pāṇḍukambalinau" | .pl => "pāṇḍukambalinaḥ")]
      else [] := by
  unfold generate
  rw [selection]
  simp only [required, qualified, Bool.and_eq_true, beq_iff_eq]
  split <;> cases n <;> rfl

-- connects: Panini.Batch.B073 | Panini.Derivation.Feminine | marriage | The wife reading yields the ī nominatives while the husband's nominatives use the common thematic table.
-- connects: Panini.Batch.B073 | Panini.Grammar.Paradigm | marriage | The accusative support of the husband reading feeds masculine kaumāra in all three nominatives.
theorem marriage (s : Spouse) (f : Frame) (n : Count) :
    generate (.spouse s) f n =
      if f.support = (if s = .wife then .nom else .acc) ∧ f.prior = 0 then
        [(.an, match s,n with
          | .wife, .sg => "kaumārī" | .wife, .du => "kaumāryau" | .wife, .pl => "kaumāryaḥ"
          | .husband, .sg => "kaumāraḥ" | .husband, .du => "kaumārau" | .husband, .pl => "kaumārāḥ")]
      else [] := by
  unfold generate
  rw [selection]
  cases s <;> simp only [required, qualified, beq_iff_eq, reduceCtorEq, if_false, if_true] <;>
    split <;> cases n <;> rfl

-- connects: Panini.Batch.B173 | Panini.Grammar.Paradigm | buttermilk | The two technical choices on udaśvit yield distinct neuter nominatives at every number.
theorem buttermilk (n : Count) :
    generate (.preparedIn .udasvit) { support := .loc } n =
      [(.an, "audaśvit" ++ (match n with | .sg => "am" | .du => "e" | .pl => "āni")),
       (.thak, "audaśvitk" ++ (match n with | .sg => "am" | .du => "e" | .pl => "āni"))] := by
  cases n <;> rfl

/-! ### Inverse with no case, affix or number supplied

Recover only the conditions tested by the relation. For example, a word
about a vessel provides no evidence about a vow. The standard frame
supplies a canonical witness whenever any frame permits the derivation.
-/

def items : List Item :=
  [.covered .vastra, .covered .kambala, .covered .pandukambala, .covered .dvaipa,
   .covered .vaiyaghra, .spouse .husband, .spouse .wife, .portion .dish, .portion .bowl,
   .portion .hand, .sleeper, .preparedIn .oven, .preparedIn .jar, .preparedIn .pot,
   .preparedIn .spit, .preparedIn .pan, .preparedIn .curd, .preparedIn .udasvit,
   .preparedIn .milk, .improvedBy .curd, .improvedBy .kulattha, .mixedWithCurd,
   .dressedWith .curd, .dressedWith .soup, .dressedWith .water]

theorem items_complete (x : Item) : x ∈ items := by
  cases x with
  | covered m => cases m <;> decide
  | spouse s => cases s <;> decide
  | portion v => cases v <;> decide
  | preparedIn z => cases z <;> decide
  | improvedBy z => cases z <;> decide
  | dressedWith z => cases z <;> decide
  | _ => decide

structure Reading where
  item : Item
  number : Count
  suffix : Suffix
  deriving Repr, DecidableEq

def Reading.support (r : Reading) := required r.item

def rows : List (Reading × String) :=
  items.flatMap fun x => [Count.sg, .du, .pl].flatMap fun n =>
    (generate x (standard x) n).map fun p => (⟨x,n,p.1⟩,p.2)

theorem rows_iff (x : Item) (n : Count) (a : Suffix) (w : String) :
    (⟨x,n,a⟩,w) ∈ rows ↔ (a,w) ∈ generate x (standard x) n := by
  simp only [rows, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, _, _, _, ⟨_,_⟩, h, e⟩
    cases e
    exact h
  · exact fun h => ⟨x,items_complete x,n,by cases n <;> decide,(a,w),h,rfl⟩

def analyze (w : String) : List Reading :=
  (rows.filter fun p => p.2 == w).map Prod.fst

theorem analyze_iff (x : Item) (n : Count) (a : Suffix) (w : String) :
    ⟨x,n,a⟩ ∈ analyze w ↔ (a,w) ∈ generate x (standard x) n := by
  rw [← rows_iff]
  simp only [analyze, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨r,z⟩, ⟨h,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨h,rfl⟩,rfl⟩

theorem recover (x : Item) (f : Frame) (n : Count) (a : Suffix) (w : String) :
    (a,w) ∈ generate x f n ↔
      ⟨x,n,a⟩ ∈ analyze w ∧ f.support = required x ∧ qualified f x := by
  have h : qualified (standard x) x = true := by cases x <;> rfl
  rw [analyze_iff, generate_iff, generate_iff, h]
  simp only [standard, true_and]
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨h₃,h₁,h₂⟩, fun ⟨h₃,h₁,h₂⟩ => ⟨h₁,h₂,h₃⟩⟩

/-- Forget the four distinct roles of curd while retaining the two
different spouse readings of the same kumārī support. -/
def normalize (x : Item) : Item :=
  if x.key = "dadhi" then .preparedIn .curd else x

def signature (r : Reading) := (normalize r.item, r.number, r.suffix)

theorem normalize_key (x : Item) : (normalize x).key = x.key := by
  unfold normalize
  split
  · rename_i h
    exact h.symm
  · rfl

theorem normalize_output (x : Item) (n : Count) :
    generate (normalize x) (standard (normalize x)) n = generate x (standard x) n := by
  cases x with
  | covered m => cases m <;> rfl
  | spouse s => cases s <;> rfl
  | portion v => cases v <;> rfl
  | preparedIn z => cases z <;> rfl
  | improvedBy z => cases z <;> rfl
  | dressedWith z => cases z <;> rfl
  | _ => rfl

def decode (w : String) := (analyze w).head?.map signature

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem certificate :
    rows.all (fun p => decode p.2 == some (signature p.1)) = true := by decide +kernel

/-- All surviving readings agree on the lexical support, number and
technical suffix, without a uniqueness assumption on the relation. -/
theorem identifiable (x : Item) (f : Frame) (n : Count) (a : Suffix) (w : String)
    (h : (a,w) ∈ generate x f n) :
    decode w = some (normalize x, n, a) := by
  have hr := (recover x f n a w).mp h |>.1
  have hm := (rows_iff x n a w).mpr ((analyze_iff x n a w).mp hr)
  exact eq_of_beq (List.all_eq_true.mp certificate _ hm)

-- connects: Panini.Batch.B073 | Panini.Batch.B088 | curd_inverse | The locative support and the instrumental means of improvement yield the same dādhikam.
-- connects: Panini.Batch.B073 | Panini.Batch.B089 | curd_inverse | Mixture and dressing provide two more instrumental readings of that very spelling.
theorem curd_inverse :
    analyze "dādhikam" =
      [⟨.preparedIn .curd,.sg,.thak⟩, ⟨.improvedBy .curd,.sg,.thak⟩,
       ⟨.mixedWithCurd,.sg,.thak⟩, ⟨.dressedWith .curd,.sg,.thak⟩] := by decide +kernel

/-- On this closed lexicon the four senses of dadhi account for all
ambiguity. The theorem also excludes accidental collisions between
different numbers and between the two optional udaśvit paths. -/
-- connects: Panini.Batch.B073 | Panini.Batch.B088 | complete_class | The inverse retains the improvement relation alongside the locus reading exactly in the shared curd class.
theorem complete_class (w : String) (r t : Reading) (hr : r ∈ analyze w) :
    t ∈ analyze w ↔ signature t = signature r := by
  rcases r with ⟨x,n,a⟩
  rcases t with ⟨y,m,b⟩
  rw [analyze_iff] at hr ⊢
  constructor
  · intro ht
    exact Option.some.inj ((identifiable _ _ _ _ _ ht).symm.trans
      (identifiable _ _ _ _ _ hr))
  · simp only [signature, Prod.mk.injEq]
    rintro ⟨he,rfl,rfl⟩
    rw [← normalize_output, he, normalize_output]
    exact hr

theorem support_contrast :
    (analyze "dādhikam").map Reading.support = [.loc, .instr, .instr, .instr] ∧
    generate (.preparedIn .curd) { support := .instr } .sg = [] ∧
    generate (.improvedBy .curd) { support := .loc } .sg = [] := by
  rw [curd_inverse]
  decide

theorem controls :
    generate (.covered .vastra) { support := .instr, extent := .incomplete } .sg = [] ∧
    generate (.spouse .wife) { support := .nom, prior := 1 } .sg = [] ∧
    generate (.portion .hand) { support := .loc } .sg = [] ∧
    generate .sleeper { support := .loc, prescribed := false } .sg = [] ∧
    generate (.preparedIn .spit) { support := .loc, food := false } .sg = [] ∧
    generate (.preparedIn .milk) { support := .loc } .sg = [(.dhany,"kṣaireyī")] ∧
    generate (.preparedIn .pan) { support := .loc } .sg = [(.yat,"ukhyam")] ∧
    generate (.improvedBy .kulattha) { support := .instr } .sg = [(.an,"kaulattham")] ∧
    generate (.dressedWith .water) { support := .instr } .sg = [] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem count_check :
    items.all (fun x => [Count.sg,.du,.pl].all fun n =>
      (generate x (standard x) n).map Prod.fst == expected x) = true := by decide +kernel

/-- Every licensed choice survives exactly once, at its original position.
In particular a missing output cannot come from failure of a later join. -/
-- connects: Panini.Derivation.Possessor | Panini.Derivation.Feminine | retention | Both specialized inflection tables preserve the full list of licensed choices, as do the thematic endings.
theorem retention (x : Item) (f : Frame) (n : Count) :
    (generate x f n).map Prod.fst = select x f := by
  have hn : n ∈ [Count.sg, .du, .pl] := by cases n <;> decide
  have h : (generate x (standard x) n).map Prod.fst = expected x :=
    eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp count_check x (items_complete x)) n hn)
  unfold generate at h ⊢
  rw [ordinary_selection] at h
  rw [selection]
  split
  · exact h
  · rfl

end Panini.Derivation.PreparedForms
