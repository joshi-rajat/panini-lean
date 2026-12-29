import Panini.Integration.NumberCase
import Panini.Integration.Direct
import Panini.Conflict
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B151
import Panini.Batch.B162
import Panini.Batch.B163
import Panini.Batch.B175
import Panini.Batch.B176
import Panini.Batch.B187
import Panini.Batch.B188
import Panini.Batch.B191
import Panini.Batch.B194
import Panini.Batch.B200

/-!
# The five oblique rows of an ordinary neuter short-a noun

The caller supplies a common noun and the case. We use unaccented
precomposed lower-case IAST, with no external sandhi. We assume that the
stem is already formed, its consonants do not change, and n stays dental.
As in Direct, `base` omits the final a. Whole-stem requests use Fruit's
conservative guard against possible ṇatva triggers, also excluding some
valid stems. No vocative, numeral, pronominal, exceptional or Vedic rules.

The table at https://arshabodha.org/wp-content/uploads/abc/teachings/sanskrit/Declensions-1.pdf#page=2
gives all the forms of phala used as controls. Cases three through seven
use the corresponding masculine a-stem operations, apart from any ṇatva
specific to a particular base. Compare the worked derivations at
https://egyankosh.ac.in/bitstream/123456789/66343/1/Unit-1.pdf#page=18
https://mdu.ac.in/UpFiles/UpPdfFiles/2020/Jan/Sanskrit_Vyakaran.pdf#page=104
https://akshara.ru/sutraani/7/3/104
For final voicing and optional devoicing at pause, see
https://ashtadhyayi.github.io/suutra/8.4/8.4.56/?transliteration_target=iast .
We print final t first, as in the table, and retain the d variant.
-/

namespace Panini.Grammar.Obliques

open Batch Integration
open B063 (Case Count sup allCells)

inductive Row where
  | instr | dat | abl | gen | loc
  deriving DecidableEq, Repr

def Row.toCase : Row → Case
  | .instr => .instr | .dat => .dat | .abl => .abl | .gen => .gen | .loc => .loc

/-- Each stage retains its result even when no rule changes it. -/
structure Stage (α : Type) where
  rule : Option String
  value : α
  deriving DecidableEq, Repr

def replace (x : String) : Stage String :=
  match x with
  | "ṭā" => ⟨some "7.1.12", "ina"⟩
  | "ṅasi" => ⟨some "7.1.12", "āt"⟩
  | "ṅas" => ⟨some "7.1.12", "sya"⟩
  | "ṅe" => ⟨some "7.1.13", "ya"⟩
  | "bhis" => ⟨some "7.1.9", "ais"⟩
  | _ => ⟨none, x⟩

/-- Expose the remaining markers in ṅi and sup. The n of genitive plural
nām belongs to the affix (nuṭ), distinct from direct plural stem num.
Citation labels abstract away earlier marker analysis of replaced endings. -/
def expose (x : String) : Stage String :=
  match x with
  | "ṅi" => ⟨some "1.3.8, 1.3.9", ⟨x.data.tail⟩⟩
  | "sup" => ⟨some "1.3.3, 1.3.9", ⟨x.data.dropLast⟩⟩
  | "ām" => ⟨some "7.1.54", "n" ++ x⟩
  | _ => ⟨none, x⟩

def number : Count → B175.Number
  | .sg => .sg | .du => .du | .pl => .pl

/-- B175 only inspects the first phoneme and the grammatical number in
its nominal a-replacement. Supply that initial in its SLP1 encoding.
The generated endings are nonempty. -/
def onset (n : Count) (x : String) : B175.Affix :=
  let first := match x.data with
    | 'b' :: 'h' :: _ => 'B'
    | 'a' :: 'i' :: _ => 'E'
    | 'ā' :: _ => 'A'
    | c :: _ => c
    | [] => ' '
  { kind := .sup (number n), first }

/-- Handle os and augmented nām at their own loci. Else use the visible
initial after substitution. In particular ais no longer starts with bh.
B175 gives the plural jhaL operation priority over the yaÑ operation. -/
def grade (n : Count) (x : String) : Stage Char :=
  if x == "os" then ⟨some "7.3.104", 'e'⟩
  else if x == "nām" then ⟨some "6.4.3", 'ā'⟩
  else match B175.aReplacement (onset n x) with
    | 'e' => ⟨some "7.3.103", 'e'⟩
    | 'A' => ⟨some "7.3.102", 'ā'⟩
    | _ => ⟨none, 'a'⟩

/-- Join the two sides at this one boundary. In IAST ai denotes one
vowel. The right-hand remainder is carried along with no further change. -/
def join (v : Char) (x : String) : Stage String :=
  match v, x.data with
  | 'a', 'a' :: 'i' :: rest => ⟨some "6.1.88", ⟨'a' :: 'i' :: rest⟩⟩
  | 'a', 'i' :: rest => ⟨some "6.1.87", ⟨'e' :: rest⟩⟩
  | 'a', 'ā' :: rest => ⟨some "6.1.101", ⟨'ā' :: rest⟩⟩
  | 'e', 'o' :: rest => ⟨some "6.1.78", ⟨'a' :: 'y' :: 'o' :: rest⟩⟩
  | 'e', 's' :: u :: rest => ⟨some "8.3.59", ⟨'e' :: 'ṣ' :: u :: rest⟩⟩
  | _, rest => ⟨none, ⟨v :: rest⟩⟩

/-- Tag the origin of a changed final sound until the pause operation. -/
inductive Edge where
  | plain (text : String)
  | ru (before : String)
  | dentalD (before : String)
  deriving DecidableEq, Repr

def edge (text : String) : Edge :=
  match text.data.reverse with
  | 's' :: xs => .ru ⟨xs.reverse⟩
  | 't' :: xs => .dentalD ⟨xs.reverse⟩
  | _ => .plain text

def Edge.citation : Edge → String
  | .plain x => x
  | .ru x => x ++ "ḥ"
  | .dentalD x => x ++ "t"

def Edge.variants : Edge → List String
  | .dentalD x => [x ++ "d"]
  | _ => []

structure Trace where
  attached : String
  substitution : Stage String
  suffix : Stage String
  stem : Stage Char
  junction : Stage String
  finalSound : Edge
  deriving DecidableEq, Repr

def trace (r : Row) (n : Count) : Trace :=
  let x := sup r.toCase n
  let sub := replace x
  let ending := expose sub.value
  let stem := grade n ending.value
  let junction := join stem.value ending.value
  ⟨x, sub, ending, stem, junction, edge junction.value⟩

def Trace.tail (t : Trace) : String := t.finalSound.citation

def Trace.explain (base : String) (t : Trace) : List (String × String) :=
  let left := base ++ "a + "
  let records := [(some "4.1.2", left ++ t.attached),
    (t.substitution.rule, left ++ t.substitution.value),
    (t.suffix.rule, left ++ t.suffix.value),
    (t.stem.rule, base ++ String.singleton t.stem.value ++ " + " ++ t.suffix.value),
    (t.junction.rule, base ++ t.junction.value)]
  let finish := match t.finalSound with
    | .ru x => [("8.2.66", base ++ x ++ "r"), ("8.3.15", base ++ t.tail)]
    | .dentalD x => [("8.2.39", base ++ x ++ "d"), ("8.4.56", base ++ t.tail)]
    | .plain _ => []
  (records.filterMap fun (rule, text) => rule.map fun id => (id, text)) ++ finish ++
    [("surface", base ++ t.tail)]

theorem explanation_surface (b : String) (t : Trace) :
    (t.explain b).getLast? = some ("surface", b ++ t.tail) := by
  unfold Trace.explain
  exact List.getLast?_concat

/-- Verify each intermediate result, including rule choices, against
the state directly before it. The first check fixes the requested slot. -/
def check (r : Row) (n : Count) (t : Trace) : Bool :=
  t.attached == sup r.toCase n &&
  t.substitution == replace t.attached &&
  t.suffix == expose t.substitution.value &&
  t.stem == grade n t.suffix.value &&
  t.junction == join t.stem.value t.suffix.value &&
  t.finalSound == edge t.junction.value

theorem check_iff (r : Row) (n : Count) (t : Trace) :
    check r n t = true ↔ t = trace r n := by
  constructor
  · rcases t with ⟨a,b,c,d,e,f⟩
    simp only [check, Bool.and_eq_true, beq_iff_eq]
    rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    simp [check, trace]

theorem trace_eq_iff (r s : Row) (n m : Count) :
    trace r n = trace s m ↔ sup r.toCase n = sup s.toCase m := by
  constructor
  · exact fun h => congrArg Trace.attached h
  · intro h
    have hn : n = m := by
      revert h
      cases r <;> cases s <;> cases n <;> cases m <;> decide
    subst m
    simp only [trace, h]

/-! ## Whole words and the seven-row interface -/

def directNumber : Count → Fruit.Number
  | .sg => .singular | .du => .dual | .pl => .plural

/-- Compute the direct endings with the existing direct-case engine on
an empty prefix. The prefix theorem below verifies this factoring. -/
def ending (c : Case) (n : Count) : Edge :=
  match c with
  | .nom => .plain (Direct.form "" .nom (directNumber n))
  | .acc => .plain (Direct.form "" .acc (directNumber n))
  | .instr => (trace .instr n).finalSound
  | .dat => (trace .dat n).finalSound
  | .abl => (trace .abl n).finalSound
  | .gen => (trace .gen n).finalSound
  | .loc => (trace .loc n).finalSound

def form (base : String) (c : Case) (n : Count) : String :=
  base ++ (ending c n).citation

def forms (base : String) (c : Case) (n : Count) : List String :=
  form base c n :: (ending c n).variants.map (base ++ ·)

def derive? (stem : String) (c : Case) (k : Nat) : Option String := do
  return form (← Fruit.base? stem) c (← NumberCase.number? k)

def deriveAll? (stem : String) (c : Case) (k : Nat) : Option (List String) := do
  return forms (← Fruit.base? stem) c (← NumberCase.number? k)

def trace? (stem : String) (r : Row) (k : Nat) : Option (String × Trace) := do
  return (← Fruit.base? stem, trace r (← NumberCase.number? k))

def explain? (stem : String) (r : Row) (k : Nat) : Option (List (String × String)) :=
  (trace? stem r k).map fun (base, t) => t.explain base

def paradigm (base : String) : List String :=
  allCells.map fun (c, n) => form base c n

theorem oblique_form (base : String) (r : Row) (n : Count) :
    form base r.toCase n = base ++ (trace r n).tail := by cases r <;> rfl

-- connects: Panini.Integration.Direct | Panini.Batch.B063 | direct_form | Both direct rows in the seven-row paradigm preserve the existing direct engine on every prefix and column.
theorem direct_form (base : String) (d : B160.Direct) (n : Count) :
    form base (NumberCase.directCase d) n = Direct.form base d (directNumber n) := by
  cases d <;> simp only [form, NumberCase.directCase, ending, Edge.citation,
    Direct.form_eq_fruit] <;> rfl

-- connects: Panini.Integration.Direct | Panini.Integration.NumberCase | direct_derive | Count and spelling rejection agree with the direct-case engine on all whole-stem requests.
theorem direct_derive (stem : String) (d : B160.Direct) (k : Nat) :
    derive? stem (NumberCase.directCase d) k = Direct.derive? stem d k := by
  rw [Direct.derive_eq_fruit, derive?, Fruit.derive?, NumberCase.number_eq_fruit]
  cases Fruit.base? stem with
  | none => rfl
  | some b =>
    cases Fruit.number? k with
    | none => rfl
    | some n =>
      change some (form b _ (NumberCase.toCount n)) = some (Fruit.form b n)
      rw [direct_form, Direct.form_eq_fruit]
      cases n <;> rfl

theorem trace_surface (stem : String) (r : Row) (k : Nat) :
    (trace? stem r k).map (fun p => p.1 ++ p.2.tail) = derive? stem r.toCase k := by
  unfold trace? derive?
  cases Fruit.base? stem <;> cases NumberCase.number? k <;> simp [oblique_form]

theorem explanation_matches (stem : String) (r : Row) (k : Nat) :
    ((explain? stem r k).bind List.getLast?).map Prod.snd = derive? stem r.toCase k := by
  rw [← trace_surface, explain?]
  cases trace? stem r k <;> simp [explanation_surface]

-- coverage: 4.1.2 | trace_attachment | All five oblique rows retain the count-selected technical citation before replacement or marker deletion.
-- connects: Panini.Integration.NumberCase | Panini.Batch.B063 | trace_attachment | Each successful request retains the count-selected original case affix.
theorem trace_attachment {stem b : String} {r : Row} {k : Nat} {t : Trace}
    (h : trace? stem r k = some (b, t)) :
    NumberCase.predict? r.toCase k = some t.attached := by
  rw [NumberCase.predict_eq]
  unfold trace? at h
  cases hb : Fruit.base? stem <;> cases hk : NumberCase.number? k <;> simp [hb, hk] at h
  rw [← h.2]
  rfl

theorem general_paradigm (b : String) :
    paradigm b = ["am", "e", "āni", "am", "e", "āni",
      "ena", "ābhyām", "aiḥ", "āya", "ābhyām", "ebhyaḥ",
      "āt", "ābhyām", "ebhyaḥ", "asya", "ayoḥ", "ānām", "e", "ayoḥ", "eṣu"].map
      (b ++ ·) := by rfl

theorem phala :
    paradigm "phal" = ["phalam", "phale", "phalāni", "phalam", "phale", "phalāni",
      "phalena", "phalābhyām", "phalaiḥ", "phalāya", "phalābhyām", "phalebhyaḥ",
      "phalāt", "phalābhyām", "phalebhyaḥ", "phalasya", "phalayoḥ", "phalānām",
      "phale", "phalayoḥ", "phaleṣu"] := by
  rw [general_paradigm]
  decide

theorem variant_iff (b : String) (c : Case) (n : Count) :
    forms b c n = form b c n :: (if c = .abl ∧ n = .sg then [b ++ "ād"] else []) := by
  cases c <;> cases n <;> rfl

theorem input_controls :
    deriveAll? "phala" .abl 1 = some ["phalāt", "phalād"] ∧
    derive? "phala" .loc 9 = some "phaleṣu" ∧
    derive? "vana" .gen 2 = some "vanayoḥ" ∧
    derive? "phala" .dat 0 = none ∧ derive? "patra" .gen 4 = none ∧
    derive? "vāri" .instr 1 = none ∧
    check .loc .du (trace .gen .du) = true ∧
    check .instr .pl (trace .dat .pl) = false ∧
    check .gen .pl { trace .gen .pl with stem := ⟨none, 'a'⟩ } = false := by decide

/-! ## Independent checks of the intermediate states -/

def decision (t : Trace) (s : B160.Sup) : B160.Ending :=
  if t.substitution.rule.isSome then .replace t.substitution.value else .keep s

-- coverage: 7.1.9 | substitution_agreement | Instrumental plural bhis has been replaced by ais before the stem operation.
-- coverage: 7.1.12 | substitution_agreement | The short-a instrumental, ablative and genitive singulars select ina, āt and sya respectively.
-- coverage: 7.1.13 | substitution_agreement | Dative singular ṅe becomes ya for common nouns outside the pronominal class.
-- connects: Panini.Batch.B160 | Panini.Integration.NumberCase | substitution_agreement | All six supported oblique positions have the same decision, including retention of locative ṅi, before marker deletion.
theorem substitution_agreement (w : B160.Word) (ha : w.getLast? = some 'a')
    (r : Row) (n : Count) :
    (NumberCase.coordinate r.toCase n).map (B160.rewriteSup .ordinary (NumberCase.common w)) =
    (NumberCase.coordinate r.toCase n).map (fun s => [decision (trace r n) s]) := by
  cases r <;> cases n <;> try rfl
  all_goals
    simp only [NumberCase.coordinate, Row.toCase, Option.map, NumberCase.common,
      B160.rewriteSup, B160.bhisChoices, ha, ↓reduceIte]
    rfl

/-- B163 includes five distinct oblique citations. This is a partial
translation because the other citations have no constructor there. -/
def nasalSlot : String → Option B163.Ending
  | "ṭā" => some .taa | "bhyām" => some .bhyaam | "bhis" => some .bhis
  | "ṅe" => some .ne | "os" => some .os | _ => none

-- connects: Panini.Batch.B063 | Panini.Batch.B163 | no_stem_num | The overlapping ordinary oblique endings never insert stem num on short a, even before an overt vowel.
theorem no_stem_num (xs : B163.Stem) (r : Row) (n : Count) :
    let stem := xs ++ [B163.Phone.listed .a]
    (nasalSlot (trace r n).attached).map (fun e => B163.neuterBase stem e) =
      (nasalSlot (trace r n).attached).map (fun _ => B163.one stem) := by
  simp only [B163.neuterBase, List.getLast?_concat]
  cases r <;> cases n <;> rfl

/-- Conversion on the three possible stem vowels. We relate arbitrary
unchanged prefixes in the other modules' encodings, without treating
IAST digraphs as strings of SLP1 phones. -/
def slp (v : Char) : Char := if v == 'ā' then 'A' else v

/-- Compare the resulting stem vowel. For nām the local yaÑ test would
also yield a long vowel. The trace attributes this step to 6.4.3.
The separate os rule is essential even to match the vowel itself. -/
-- coverage: 7.3.102 | grade_agreement | After substitution the y of ya and bh of dual bhyām trigger lengthening in the short-a paradigm.
-- coverage: 7.3.103 | grade_agreement | A plural bhyas or su gives e while the substituted instrumental ais no longer meets the initial test.
-- connects: Panini.Batch.B063 | Panini.Batch.B175 | grade_agreement | Test the nominal initial rule at all 15 generated boundaries and isolate os as exactly the missing stem edit.
theorem grade_agreement (xs : B175.Phones) (r : Row) (n : Count) :
    let t := trace r n
    B175.aStem (xs ++ ['a']) (onset n t.suffix.value) = xs ++ [slp t.stem.value] ↔
    t.suffix.value ≠ "os" := by
  have law (a : B175.Affix) :
      B175.aStem (xs ++ ['a']) a = xs ++ [B175.aReplacement a] := by
    simp [B175.aStem]
  simp only [law, List.append_cancel_left_eq]
  cases r <;> cases n <;> decide

/-- The spelling from the four-ending priority model also follows
from decomposed stem, junction and pause operations. Genitive-locative
os and the other unrepresented citations lie outside this comparison. -/
-- connects: Panini.Conflict | Panini.Batch.B063 | fitting_policy | All fitting policies in the four-ending model give the same isolated words as the corresponding oblique cells across arbitrary unchanged prefixes.
theorem fitting_policy (b : String) {p : Conflict.Priority} (hp : Conflict.Fits p) :
    Conflict.forms b p .bhis = [some (form b .instr .pl)] ∧
    Conflict.forms b p .bhyam = [some (form b .instr .du)] ∧
    Conflict.forms b p .bhyas = [some (form b .dat .pl)] ∧
    Conflict.forms b p .su = [some (form b .loc .pl)] := by
  simp only [Conflict.forms, hp.1, hp.2, (Conflict.controls p).1, (Conflict.controls p).2,
    List.map_cons, List.map_nil, Conflict.display, Conflict.Vowel.text, String.append_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem affix_order_matters :
    let t := trace .instr .pl
    B175.aReplacement (onset .pl t.attached) = 'e' ∧
    B175.aReplacement (onset .pl t.suffix.value) = 'a' ∧
    t.stem.value = 'a' ∧ t.suffix.value = "ais" ∧ t.tail = "aiḥ" := by decide

-- coverage: 7.3.104 | os_agreement | Both dual os slots change stem-final a to e before vowel sandhi.
-- coverage: 6.1.78 | os_agreement | The e just obtained becomes ay before the o of os.
-- connects: Panini.Batch.B063 | Panini.Batch.B176 | os_agreement | Match both thematic os boundaries to their independent declension and compute the subsequent ay before o.
theorem os_agreement (b : String) (slot : B176.Os) :
    let r : Row := match slot with | .gen => .gen | .loc => .loc
    let t := trace r .du
    B176.decline (.thematic b) (.os slot) =
      [⟨b, String.singleton t.stem.value, "", t.suffix.value⟩] ∧
    t.junction.value = "ayos" ∧ t.tail = "ayoḥ" := by
  cases slot <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.1.54 | genitive_agreement | Prefix n to genitive plural ām after short a. The stem is still short at this stage.
-- coverage: 6.4.3 | genitive_agreement | The resulting nām triggers lengthening of the final short a.
-- connects: Panini.Batch.B162 | Panini.Batch.B151 | genitive_agreement | Compare the n-augmented suffix and the following stem lengthening on the same arbitrary SLP1 prefix in the two storage orders.
theorem genitive_agreement (xs : List Char) :
    let t := trace .gen .pl
    B162.amStep .speech .genPlural .ordinary .basic (xs ++ ['a']) =
      [(xs ++ ['a'], t.suffix.value.data.map slp)] ∧
    B151.nominal .ordinary .nAm .lexical ('a' :: xs.reverse) =
      [slp t.stem.value :: xs.reverse] ∧ t.tail = "ānām" :=
  ⟨(B162.shortAndFeminine .speech xs 'a' (by decide)).1,
   (B151.namFinals .ordinary .lexical xs.reverse).1, rfl⟩

/-! ## The vowel junctions and the final sounds -/

-- coverage: 1.3.3 | locative_markers | Recognize final marker p on the locative plural sup in the combined marker operation.
-- coverage: 1.3.8 | locative_markers | Recognize the initial ṅ of locative singular ṅi.
-- coverage: 1.3.9 | locative_markers | Deleting these two markers exposes i and su, leaving dual os intact.
theorem locative_markers :
    (trace .loc .sg).substitution.value = "ṅi" ∧ (trace .loc .sg).suffix.value = "i" ∧
    (trace .loc .du).suffix.value = "os" ∧
    (trace .loc .pl).substitution.value = "sup" ∧ (trace .loc .pl).suffix.value = "su" := by
  decide

-- coverage: 6.1.87 | guna_contacts | Instrumental ina and locative i share the a plus i merger, preserving only the former's na.
-- coverage: 6.1.88 | guna_contacts | Instrumental ais has initial ai, yielding a single ai by vṛddhi before the remaining s.
-- connects: Panini.Batch.B063 | Panini.Batch.B127 | guna_contacts | Compare the internal short-a alternative sets to the three actual junctions after exposing i or ai.
theorem guna_contacts :
    B127.realize "" (.internal .short) (.plain .i) "na" =
      [(trace .instr .sg).junction.value] ∧
    B127.realize "" (.internal .short) (.plain .i) "" =
      [(trace .loc .sg).junction.value] ∧
    B127.realize "" (.internal .short) (.plain .ai) "s" =
      [(trace .instr .pl).junction.value] ∧
    (trace .instr .sg).suffix.value = "ina" ∧ (trace .instr .pl).suffix.value = "ais" := by
  decide

-- coverage: 8.3.59 | locative_chain | After the stem changes to e, the nonfinal affixal s of su becomes ṣ.
-- connects: Panini.Batch.B175 | Panini.Batch.B194 | locative_chain | The computed plural grade supplies the e trigger for ṣatva in the locative, unlike the original short a.
theorem locative_chain :
    let t := trace .loc .pl
    let v := B175.aReplacement (onset .pl t.suffix.value)
    let left : Sound := if v == 'e' then .e else .a
    v = t.stem.value ∧ left = .e ∧ t.suffix.value = "su" ∧
    B194.inflect .affix [.sound left] [.sound .u] =
      [.sound .e, .sound .«ṣ», .sound .u] ∧
    B194.inflect .affix [.sound .a] [.sound .u] =
      [.sound .a, .sound .s, .sound .u] ∧ t.tail = "eṣu" := by decide

private def pausalRu : B188.Final → Option Char
  | .ru => if B191.replaceLast .ru .pause = [.visarga] then some 'ḥ' else none
  | .plain _ => none

-- coverage: 8.2.66 | s_at_pause | Final s is tagged as ru for an isolated ordinary nominal.
-- coverage: 8.3.15 | s_at_pause | Realize that ru as visarga at a pause.
-- connects: Panini.Batch.B188 | Panini.Batch.B191 | s_at_pause | The generic ru operation followed by pausal visarga matches the oblique edge operation for any preceding text.
theorem s_at_pause (x : String) :
    edge (x ++ "s") = .ru x ∧
    (pausalRu (B188.ruAt true x.data 's')).map (fun c => x ++ String.singleton c) =
      some (edge (x ++ "s")).citation := by
  have h : edge (x ++ "s") = .ru x := by
    unfold edge
    rw [String.data_append, List.reverse_append]
    change Edge.ru ⟨x.data.reverse.reverse⟩ = Edge.ru x
    rw [List.reverse_reverse]
  rw [h, (B188.ruBoundary x.data).1]
  exact ⟨rfl, rfl⟩

/-- The dental stop translation is intentionally partial. -/
private def pauseDental? (c : Char) : Option (List String) := do
  if c != 'd' then none
  else (B200.finalStop .dental none).reverse.mapM fun sound =>
    match sound with
    | .d => some "d" | .t => some "t" | _ => none

-- coverage: 6.1.101 | ablative_chain | The initial ā of substituted āt merges with the final a of the base.
-- coverage: 8.2.39 | ablative_chain | The dental stop of the isolated ablative singular voices to d before the optional pause step.
-- coverage: 8.4.56 | ablative_chain | Both unaspirated dental stops survive as pause options for the ablative singular.
-- connects: Panini.Batch.B128 | Panini.Batch.B187 | ablative_chain | Feed the homogeneous a and ā merger into the word-edge voicing operation.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | ablative_chain | Finishing the voiced dental at pause gives exactly the two modeled spellings in citation-first order.
theorem ablative_chain (b : String) :
    let x := B128.homogeneous [] .a .short .a .long ['t']
    let d := B187.wordVoice { padaEnd := true } ⟨x.dropLast, x.getLast?.getD ' ', []⟩
    x = (trace .abl .sg).junction.value.data.map slp ∧ d.lead = ['A'] ∧ d.last = 'd' ∧
    (pauseDental? d.last).map (fun xs => xs.map (fun stop => b ++ ("ā" ++ stop))) =
      some (forms b .abl .sg) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Inverting the paradigm with the stem fixed -/

/-- Name each group of identical spellings by its first cell in table
order. In particular the locative singular joins the two direct duals. -/
def representative : Case → Count → Case × Count
  | .acc, n => (.nom, n)
  | .loc, .sg => (.nom, .du)
  | .dat, .du | .abl, .du => (.instr, .du)
  | .loc, .du => (.gen, .du)
  | .abl, .pl => (.dat, .pl)
  | c, n => (c, n)

private theorem cancel (b x y : String) : b ++ x = b ++ y ↔ x = y := by
  constructor
  · intro h
    exact String.ext (List.append_cancel_left (congrArg String.data h))
  · rintro rfl
    rfl

private theorem cell_mem (c : Case) (n : Count) : (c, n) ∈ allCells := by
  cases c <;> cases n <;> decide

private theorem partition :
    ∀ p ∈ allCells, ∀ q ∈ allCells,
      (ending p.1 p.2).citation = (ending q.1 q.2).citation ↔
        representative p.1 p.2 = representative q.1 q.2 := by decide

/-- Exact ambiguity result for all 21 cells. The same prefix is important.
No assumption is made that a word determines its lexical stem. -/
theorem form_eq_iff (b : String) (c d : Case) (n m : Count) :
    form b c n = form b d m ↔ representative c n = representative d m := by
  rw [form, form, cancel]
  exact partition _ (cell_mem c n) _ (cell_mem d m)

def leaders := allCells.filter fun p => representative p.1 p.2 == p

def spellings (b : String) : List String :=
  leaders.map fun p => form b p.1 p.2

/-- Thirteen distinct citation spellings suffice and include every
cell. The optional voiced stop is outside this citation count. -/
theorem thirteen (b : String) :
    (spellings b).length = 13 ∧ (spellings b).Nodup ∧
    ∀ word, word ∈ spellings b ↔ word ∈ paradigm b := by
  unfold spellings paradigm
  refine ⟨by rw [List.length_map]; decide, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    have h : leaders.Pairwise (fun p q =>
        representative p.1 p.2 ≠ representative q.1 q.2) := by decide
    exact h.imp fun {p q} hne e => hne ((form_eq_iff b p.1 q.1 p.2 q.2).mp e)
  · intro word
    rw [List.mem_map, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, (List.mem_filter.mp hp).1, rfl⟩
    · rintro ⟨⟨c, n⟩, _, rfl⟩
      have h : representative c n ∈ leaders := by cases c <;> cases n <;> decide
      refine ⟨representative c n, h, ?_⟩
      exact (form_eq_iff b _ c _ n).mpr (beq_iff_eq.mp (List.mem_filter.mp h).2)

theorem alternate_distinct (b : String) (c : Case) (n : Count) :
    b ++ "ād" ≠ form b c n := by
  rw [form, Ne, cancel]
  cases c <;> cases n <;> decide

def analyze (stem word : String) : List (Case × Count) :=
  match Fruit.base? stem with
  | none => []
  | some b => allCells.filter fun (c, n) => (forms b c n).contains word

-- connects: Panini.Integration.NumberCase | Panini.Batch.B063 | round_trip | Inverting all case rows and filtering by the independently selected count recovers exactly the outputs including the optional voiced stop.
theorem round_trip (stem word : String) (c : Case) (k : Nat) :
    (deriveAll? stem c k).any (fun ws => ws.contains word) = true ↔
      ∃ n, NumberCase.number? k = some n ∧ (c, n) ∈ analyze stem word := by
  cases hb : Fruit.base? stem <;> cases hn : NumberCase.number? k <;>
    simp [deriveAll?, analyze, hb, hn, cell_mem]

theorem mem_analyze_iff {stem b : String} (h : Fruit.base? stem = some b)
    (word : String) (c : Case) (n : Count) :
    (c, n) ∈ analyze stem word ↔
      word = form b c n ∨ (c = .abl ∧ n = .sg ∧ word = b ++ "ād") := by
  simp only [analyze, h, List.mem_filter, cell_mem, true_and, List.contains_iff, variant_iff]
  split <;> simp_all

theorem analyze_form {stem b : String} (h : Fruit.base? stem = some b) (c : Case) (n : Count) :
    analyze stem (form b c n) =
      allCells.filter (fun p => representative c n == representative p.1 p.2) := by
  unfold analyze
  rw [h]
  apply List.filter_congr
  rintro ⟨d, m⟩ _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff, beq_iff_eq, ← form_eq_iff b, variant_iff, List.mem_cons]
  split <;> simp [Ne.symm (alternate_distinct b c n)]

theorem analyze_alternate {stem b : String} (h : Fruit.base? stem = some b) :
    analyze stem (b ++ "ād") = [(.abl, .sg)] := by
  have hf : analyze stem (b ++ "ād") =
      allCells.filter (fun p => p == (.abl, .sg)) := by
    unfold analyze
    rw [h]
    apply List.filter_congr
    rintro ⟨c, n⟩ _
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff, beq_iff_eq, variant_iff, List.mem_cons,
      Prod.mk.injEq, alternate_distinct b c n, false_or]
    split <;> simp_all
  rw [hf]
  decide

/-- No extra ambiguous readings beyond those generated by the two direct
rows, locative singular, bhyām, bhyas and os. -/
theorem ambiguity_iff {stem b : String} (h : Fruit.base? stem = some b)
    (c : Case) (n : Count) :
    1 < (analyze stem (form b c n)).length ↔
      c = .nom ∨ c = .acc ∨ n = .du ∨ (c = .loc ∧ n = .sg) ∨
        ((c = .dat ∨ c = .abl) ∧ n = .pl) := by
  rw [analyze_form h]
  cases c <;> cases n <;> decide

theorem analysis_controls :
    analyze "phala" "phale" = [(.nom, .du), (.acc, .du), (.loc, .sg)] ∧
    analyze "phala" "phalābhyām" = [(.instr, .du), (.dat, .du), (.abl, .du)] ∧
    analyze "phala" "phalād" = [(.abl, .sg)] ∧
    analyze "phala" "phalebhiḥ" = [] ∧ analyze "phala" "phalesu" = [] := by decide

end Panini.Grammar.Obliques
