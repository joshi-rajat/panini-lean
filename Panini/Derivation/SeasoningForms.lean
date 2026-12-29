import Panini.Elision
import Panini.Batch.B065
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Batch.B151
import Panini.Batch.B165
import Panini.Derivation.PreparedForms
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# The two case frames of 4.4.22–32

An instrumental mixture or dressing, a mode of conduct, the censured
advance of 4.4.30–31 and gleaning of fallen items are distinct readings.
Keep the reading, lexical analysis, source case and evidence separate.
Compute the base junction, affix visibility, first-vowel grade and
suffix exponent before inflection. A query identifies the derivative
branch only. The absence of a reading is local to this sample.

Kāśikā ad loc. Use substance-denoting lavaṇa for the mixing construction
following Nyāsa on 24. We treat paripārśva as the extension on 29.
For the triple return use the graded traiguṇika of the Mahābhāṣya ad 30
as against the ungraded spelling in one electronic Kāśikā transcription.
No assessment of contemporary transactions is intended.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.23.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.24.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.26.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.30.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/4.4.30/
* https://akshara.ru/sutraani/4/4/30
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.31.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.32.htm
-/

namespace Panini.Derivation.SeasoningForms

open Panini.Batch Panini.Grammar Panini.Elision
open B089 (Source Step Affix)

inductive Ingredient where
  | curd | pepper | powder | salt | bean
  deriving DecidableEq, Repr

inductive Power where
  | ojas | sahas | ambhas
  deriving DecidableEq, Repr

inductive First where
  | prati | anu | pari
  deriving DecidableEq, Repr

inductive Last where
  | ipa | loma | kula | mukha | parsva
  deriving DecidableEq, Repr

inductive Advance where
  | double | triple | interest | tenForEleven
  deriving DecidableEq, Repr

inductive Piece where
  | berry | millet | particle
  deriving DecidableEq, Repr

inductive Reading where
  | mix (m : Ingredient)
  | dress (m : PreparedForms.Dressing)
  | simple (x : Power)
  | direction (x : First) (y : Last)
  | lender (x : Advance)
  | glean (x : Piece)
  deriving DecidableEq, Repr

structure Context where
  source : Source
  role : B089.Role := .creditor
  fallen : Bool := true
  atOnce : Nat := 1
  deriving DecidableEq, Repr

def First.name : First → String
  | .prati => "prati" | .anu => "anu" | .pari => "pari"

def Last.name : Last → String
  | .ipa => "īpa" | .loma => "loma" | .kula => "kūla"
  | .mukha => "mukha" | .parsva => "pārśva"

def Reading.base : Reading → String
  | .mix .curd => "dadhi" | .mix .pepper => "marica" | .mix .powder => "cūrṇa"
  | .mix .salt => "lavaṇa" | .mix .bean => "mudga"
  | .dress d => (PreparedForms.Item.dressedWith d).key
  | .simple .ojas => "ojas" | .simple .sahas => "sahas" | .simple .ambhas => "ambhas"
  | .direction .prati .ipa => (VowelJunction.surfaces "prat" .internal false .i .ii "pa").headD ""
  | .direction .anu .ipa => (VowelJunction.surfaces "an" .internal false .u .ii "pa").headD ""
  | .direction x y => x.name ++ y.name
  | .lender .double => "dviguṇa" | .lender .triple => "triguṇa"
  | .lender .interest => "kusīda"
  | .lender .tenForEleven =>
      -- The left nominal is a pada, so the non-pada 6.1.97 exception is inapplicable.
      "daś" ++ (B127.alternatives (.pada .short) (.plain .e)).headD "" ++ "kādaśa"
  | .glean .berry => "badara" | .glean .millet => "śyāmāka" | .glean .particle => "kaṇa"

/-- The direction selector needs members before sandhi even though the
subsequent stem computation uses the compound after sandhi. -/
def select (q : Context) (r : Reading) : List Step :=
  match r with
  | .mix _ => B089.mixed q.source r.base
  | .dress _ => B089.dressed q.source ["dadhi", "sūpa"] r.base
  | .simple _ => B089.vartate q.source (.simple r.base)
  | .direction x y => B089.vartate q.source (.compound x.name y.name)
  | .lender _ => B089.give q.source q.role r.base
  | .glean _ => B089.action q.source r.base (.pick q.fallen q.atOnce)

def required : Reading → Source
  | .mix _ | .dress _ | .simple _ => .instr
  | _ => .acc

def eligible (q : Context) : Reading → Bool
  | .dress d => d != .water
  | .direction x y => (x == .pari) == (y == .mukha || y == .parsva)
  | .lender _ => q.role == .creditor
  | .glean _ => q.fallen && q.atOnce == 1
  | _ => true

abbrev Licensed (q : Context) (r : Reading) := q.source = required r ∧ eligible q r = true

def expected : Reading → Step
  | .mix .salt => .luk .thak
  | .mix .powder => .keep .ini
  | .mix .bean => .keep .an
  | .lender .interest => .keep .shthan
  | .lender .tenForEleven => .keep .shthac
  | _ => .keep .thak

-- coverage: 4.4.22 | select_eq | Material curd and pepper take ṭhak with an instrumental source.
-- coverage: 4.4.23 | select_eq | Powder replaces ṭhak with ini under the same mixture gate.
-- coverage: 4.4.24 | select_eq | Salt as an ingredient has an introduced ṭhak followed by luk.
-- coverage: 4.4.25 | select_eq | Mung bean replaces the ordinary affix with aṇ.
-- coverage: 4.4.26 | select_eq | Dressing with curd or soup requires the instrumental and excludes water.
-- coverage: 4.4.27 | select_eq | The three simple vartate expressions belong to the instrumental branch.
-- coverage: 4.4.28 | select_eq | Six prati and anu pairs take the accusative and exclude the two pari members.
-- coverage: 4.4.29 | select_eq | Pari requires mukha or the commentary extension pārśva, again in the accusative.
-- coverage: 4.4.30 | select_eq | The double and triple advances take accusative ṭhak on the creditor reading alone.
-- coverage: 4.4.31 | select_eq | Kusīda and daśaikādaśa retain the case and role gates but select ṣṭhan and ṣṭhac in order.
-- coverage: 4.4.32 | select_eq | The three gleaning terms require accusative, fallen items, and one at a time.
-- connects: Panini.Batch.B089 | Panini.Batch.B127 | select_eq | The pada-final a before e in daśa plus ekādaśa determines the lexical key for the exceptional lender branch.
theorem select_eq (q : Context) (r : Reading) :
    select q r = if Licensed q r then [expected r] else [] := by
  rcases q with ⟨src, role, fallen, n⟩
  cases r with
  | mix m => cases m <;> cases src <;> rfl
  | dress d => cases d <;> cases src <;> rfl
  | simple x => cases x <;> cases src <;> rfl
  | direction x y => cases x <;> cases y <;> cases src <;> rfl
  | lender x => cases x <;> cases role <;> cases src <;> rfl
  | glean x =>
    simp [select, B089.action, B089.regular, Licensed, required, eligible, expected]

/-- Local IAST → SLP1 conversion. The only input diphthong is ai.
This is used for segmented lexical keys after any compound junction. -/
def encode : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: xs => 'E' :: encode xs
  | 'd' :: 'h' :: xs => 'D' :: encode xs
  | 'b' :: 'h' :: xs => 'B' :: encode xs
  | 'k' :: 'h' :: xs => 'K' :: encode xs
  | c :: xs =>
    let d := match c with
      | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ś' => 'S' | 'ṇ' => 'R'
      | 'ṣ' => 'z' | x => x
    d :: encode xs

theorem roundtrip (r : Reading) : PreparedForms.iast (encode r.base.data) = r.base := by
  cases r with
  | direction x y => cases x <;> cases y <;> decide
  | _ x => cases x <;> decide

/-- The label preserves marker information separately from the sounds
that survive it-deletion. Only the suffixes in `expected` occur below. -/
def term (a : Affix) : Term Affix :=
  ⟨a, match a with
    | .an => ⟨.a, []⟩
    | .ini => ⟨.i, [.n]⟩
    | .thak | .shthan | .shthac | .thanj => ⟨.«ṭh», [.a]⟩
    | .kak | .kan => ⟨.k, [.a]⟩
    | .map => ⟨.m, [.a]⟩⟩

def slot : Step → Slot Affix
  | .keep a => .overt (term a)
  | .luk a => .elided (.named .luk) (term a)

def marker : Option Affix → B170.Marker
  | some .an => .nit
  | some .thak | some .kak => .kit
  | some .thanj => .nyit
  | _ => .plain

/-- Consult the label for vṛddhi, the surviving sounds for 7.3.50 and
the resulting vowel contact for 6.4.148. All overt outputs of the
selector have an initial vowel after the ṭh substitution. -/
def realize (s : String) (x : Slot Affix) : List Char :=
  let graded := B170.strengthen (.taddhita (marker (x.condition .anga)) false) (encode s.data)
  let aff := B173.thaSuffix (String.mk graded) "" (x.surface.map B165.letter)
  if aff.isEmpty then graded else B158.aiEdit (.tad .other) graded ++ aff

def stem (r : Reading) (step : Step) : String :=
  PreparedForms.iast (realize r.base (slot step))

def stems (q : Context) (r : Reading) : List String := (select q r).map (stem r)

theorem stems_eq (q : Context) (r : Reading) :
    stems q r = if Licensed q r then [stem r (expected r)] else [] := by
  rw [stems, select_eq]
  split <;> rfl

set_option maxHeartbeats 800000 in
-- connects: Panini.Batch.B089 | Panini.Batch.B170 | agreement | Independent direct IAST projection agrees with grade computed from the visible suffix label.
-- connects: Panini.Elision | Panini.Batch.B173 | agreement | The surviving ṭh or its absence is passed to the ika replacement before final vowel loss.
theorem agreement (r : Reading) :
    B089.render r.base (expected r) = some (stem r (expected r)) := by
  cases r with
  | direction x y => cases x <;> cases y <;> decide
  | _ x => cases x <;> decide

theorem projection (q : Context) (r : Reading) :
    B089.forms r.base (select q r) = (stems q r).map some := by
  rw [stems_eq, select_eq]
  split <;> simp [B089.forms, agreement]

/-- Compare the inherited affix after ordinary deletion with the actual
luk prescription. The first is a diagnostic counterfactual only. -/
-- coverage: 1.1.63 | salt | ṭhak lost by luk leaves the lexical vowel unchanged, contrasting ordinary disappearance.
-- connects: Panini.Elision | Panini.Batch.B170 | salt | The aṅga condition blocks the otherwise expected first-vowel vṛddhi even though the original affix remains in the history.
theorem salt :
    let a := term .thak
    let lost := slot (expected (.mix .salt))
    lost.original = some a ∧ lost.condition .anga = none ∧ lost.surface = [] ∧
    realize "lavaṇa" lost = "lavaRa".data ∧
    realize "lavaṇa" (.elided .plain a) = "lAvaRa".data ∧
    realize "lavaṇa" (.overt a) = "lAvaRika".data ∧
    stems { source := .instr } (.mix .salt) = ["lavaṇa"] ∧
    B089.mixElision "lavaṇa" .quality .thak = .keep .thak := by decide

-- connects: Panini.Derivation.PreparedForms | Panini.Batch.B089 | dressing | The phonological derivation and prior preparation model agree even on rejection of water.
theorem dressing (d : PreparedForms.Dressing) :
    let x := PreparedForms.Item.dressedWith d
    stems {source := .instr} (.dress d) = PreparedForms.stems x (PreparedForms.standard x) := by
  cases d <;> decide

/-!
### Agreement with a supplied masculine or feminine referent

Use ordinary adjectives, without special collective or proper-name
readings. This is a morphological projection conditional on the intended
referent, not a claim that every gender is cited in the passage.
Only the long-vowel family matters for direct endings. Preserve the
difference between ṅīp and ṅīṣ through the earlier derivation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
-/

open B063 (Count)

def withoutA (s : String) := String.mk s.data.dropLast

def thematic (s : String) (label : Option Affix) : List B065.Form :=
  match label with
  | some .shthan | some .shthac => B065.markedOrGaura (withoutA s) (some 'ṣ')
  | _ =>
    let aff := match label with
      | some .thak => "ṭhak" | some .an => "aṇ" | _ => ""
    match B064.aChoice false .general .ordinary {stem := s, suffixName := aff} with
    | .ngip => [B065.nip (withoutA s)]
    | .tap => [B065.tap (withoutA s)]
    | _ => []

def deriveFem (r : Reading) (a : Step) : List B065.Form :=
  let s := stem r a
  if s.data.reverse.take 2 == ['n','i'] then
    (B064.nBase false s).filterMap fun f => if f == .ngip then some (B065.nip s) else none
  else thematic s ((slot a).condition .anga)

def feminineTag : Reading → B065.Affix
  | .mix .salt => .tap
  | .lender .interest | .lender .tenForEleven => .nis
  | _ => .nip

def bare (r : Reading) : String :=
  let s := stem r (expected r)
  if r = .mix .powder then s else withoutA s

set_option maxHeartbeats 800000 in
-- coverage: 4.1.5 | feminine_eq | The ini derivative in this sample follows the n-stem ṅīp route.
-- coverage: 4.1.15 | feminine_eq | Overt aṇ and ṭhak license ṅīp while salt with luk falls back to ṭāp.
-- coverage: 4.1.41 | feminine_eq | Both ṣ-marked replacement suffixes give ṅīṣ independently of the ordinary ika spelling.
-- connects: Panini.Batch.B064 | Panini.Batch.B065 | feminine_eq | Identify the two distinct ī-forming prescriptions and the sole ṭāp result from the original step.
theorem feminine_eq (r : Reading) :
    deriveFem r (expected r) = [⟨bare r, feminineTag r, false⟩] := by
  cases r with
  | direction x y => cases x <;> cases y <;> decide
  | _ x => cases x <;> decide

def genderStem (r : Reading) (a : Step) : Possessor.Stem :=
  let s := stem r a
  if s.data.reverse.take 2 == ['n','i'] then .ini (withoutA (withoutA s)) else .thematic (withoutA s)

set_option maxHeartbeats 800000 in
theorem genderStem_eq (r : Reading) :
    (genderStem r (expected r)).text = stem r (expected r) ∧
    genderStem r (expected r) =
      if r = .mix .powder then .ini "cūrṇ" else .thematic (bare r) := by
  cases r with
  | direction x y => cases x <;> cases y <;> decide
  | _ x => cases x <;> decide

inductive Gender where
  | masc | fem
  deriving DecidableEq, Repr

def female (n : Count) (x : B065.Form) : List String :=
  match x.suffix with
  | .tap => Feminine.inflect x.base .tap .nom (PreparedForms.toNumber n)
  | .nip | .nis => Feminine.inflect x.base .ngip .nom (PreparedForms.toNumber n)
  | .none => []

def nominatives (r : Reading) (a : Step) (n : Count) : Gender → List String
  | .masc => (genderStem r a).nominatives n
  | .fem => (deriveFem r a).flatMap (female n)

def forms (q : Context) (r : Reading) (g : Gender) (n : Count) :=
  (select q r).flatMap fun a => nominatives r a n g

def word (r : Reading) (g : Gender) (n : Count) : String :=
  match g with
  | .masc =>
    if r = .mix .powder then
      match n with | .sg => "cūrṇī" | .du => "cūrṇinau" | .pl => "cūrṇinaḥ"
    else bare r ++ match n with | .sg => "aḥ" | .du => "au" | .pl => "āḥ"
  | .fem =>
    bare r ++ if r = .mix .salt then
      match n with | .sg => "ā" | .du => "e" | .pl => "āḥ"
    else match n with | .sg => "ī" | .du => "yau" | .pl => "yaḥ"

theorem classifyFem (r : Reading) :
    feminineTag r = (if r = .mix .salt then .tap
      else if r = .lender .interest ∨ r = .lender .tenForEleven then .nis else .nip) := by
  cases r with
  | mix x => cases x <;> rfl
  | lender x => cases x <;> rfl
  | _ => rfl

theorem mascEndings (b : String) (n : Count) :
    Paradigm.forms b .masc .nom n =
      [b ++ match n with | .sg => "aḥ" | .du => "au" | .pl => "āḥ"] := by
  unfold Paradigm.forms
  cases n <;> cases (Integration.Retroflex.nasalAfter b == 'R') <;> rfl

-- coverage: 6.4.13 | nominatives_eq | Among the three masculine nominatives of cūrṇin, only the singular lengthens the i.
-- connects: Panini.Derivation.Possessor | Panini.Derivation.Feminine | nominatives_eq | Contrast masculine ini endings and feminine ṅī inflection for the very same mixture derivative.
theorem nominatives_eq (r : Reading) (g : Gender) (n : Count) :
    nominatives r (expected r) n g = [word r g n] := by
  cases g with
  | masc =>
    rw [nominatives, (genderStem_eq r).2]
    unfold word
    by_cases h : r = .mix .powder
    · subst r
      cases n <;> rfl
    · simp [h, Possessor.Stem.nominatives, mascEndings]
  | fem =>
    rw [nominatives, feminine_eq, classifyFem]
    simp only [word, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    split
    case isFalse => split <;> simp only [female, Feminine.inflect_eq] <;> cases n <;> rfl
    all_goals simp only [female, Feminine.inflect_eq]
    all_goals cases n <;> rfl

theorem forms_eq (q : Context) (r : Reading) (g : Gender) (n : Count) :
    forms q r g n = if Licensed q r then [word r g n] else [] := by
  rw [forms, select_eq]
  split <;> simp [nominatives_eq]

theorem exists_iff (q : Context) (r : Reading) (g : Gender) (n : Count) :
    forms q r g n ≠ [] ↔ Licensed q r := by
  rw [forms_eq]
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => List.cons_ne_nil _ _⟩
  · rename_i h
    exact ⟨fun hn => (hn rfl).elim, fun hl => (h hl).elim⟩

/-! ### Inverse search over analyses, referent gender and number -/

def directions : List Reading :=
  [First.prati, .anu, .pari].flatMap fun x =>
    [Last.ipa, .loma, .kula, .mukha, .parsva].map (Reading.direction x)

def inventory : List Reading :=
  [.mix .curd, .mix .pepper, .mix .powder, .mix .salt, .mix .bean,
   .dress .curd, .dress .soup, .dress .water, .simple .ojas, .simple .sahas, .simple .ambhas,
   .lender .double, .lender .triple, .lender .interest, .lender .tenForEleven,
   .glean .berry, .glean .millet, .glean .particle] ++ directions

theorem all_readings (r : Reading) : r ∈ inventory := by
  cases r with
  | direction x y => cases x <;> cases y <;> decide
  | _ x => cases x <;> decide

abbrev Analysis := Reading × Gender × Count

def candidates (pool : List Reading) : List Analysis :=
  pool.flatMap fun r =>
    [Gender.masc, .fem].flatMap fun g => [Count.sg, .du, .pl].map fun n => (r,g,n)

theorem mem_candidates (pool : List Reading) (r : Reading) (g : Gender) (n : Count) :
    (r,g,n) ∈ candidates pool ↔ r ∈ pool := by
  cases g <;> cases n <;> simp [candidates]

def recover (q : Context) (w : String) (pool : List Reading := inventory) : List Analysis :=
  (candidates pool).filter fun (r,g,n) => w ∈ forms q r g n

theorem recover_iff (q : Context) (w : String) (pool : List Reading)
    (r : Reading) (g : Gender) (n : Count) :
    (r,g,n) ∈ recover q w pool ↔ r ∈ pool ∧ Licensed q r ∧ w = word r g n := by
  simp only [recover, List.mem_filter, mem_candidates, decide_eq_true_eq, forms_eq]
  by_cases h : Licensed q r <;> simp [h]

theorem recover_all (q : Context) (w : String) (r : Reading) (g : Gender) (n : Count) :
    (r,g,n) ∈ recover q w ↔
      q.source = required r ∧ eligible q r ∧ w = word r g n := by
  simp [recover_iff, all_readings, Licensed, and_assoc]

theorem glean_iff (q : Context) (x : Piece) (g : Gender) (n : Count) (w : String) :
    (.glean x,g,n) ∈ recover q w ↔
      q.source = .acc ∧ q.fallen ∧ q.atOnce = 1 ∧ w = word (.glean x) g n := by
  simp [recover_all, required, eligible, and_assoc]

theorem repayment (q : Context) (x : Advance) (g : Gender) (n : Count) (w : String)
    (h : q.role = .debtor) : (.lender x,g,n) ∉ recover q w := by
  simp [recover_all, eligible, h]

theorem curd_ambiguity (q : Context) (w : String) (g : Gender) (n : Count) :
    ((.mix .curd,g,n) ∈ recover q w ↔ (.dress .curd,g,n) ∈ recover q w) ∧
    ((.dress .curd,g,n) ∈ recover q w ↔ q.source = .instr ∧
      w = "dādhik" ++ match g,n with
        | .masc, .sg => "aḥ" | .masc, .du => "au" | .masc, .pl => "āḥ"
        | .fem, .sg => "ī" | .fem, .du => "yau" | .fem, .pl => "yaḥ") := by
  simp only [recover_all, required, eligible]
  have h : (PreparedForms.Dressing.curd != .water) = true := rfl
  rw [h]
  simp only [and_self, true_and]
  cases g <;> cases n <;> exact ⟨Iff.rfl, Iff.rfl⟩

theorem salt_ambiguity (q : Context) (g : Gender) (n : Count) :
    (.mix .salt,g,n) ∈ recover q "lavaṇāḥ" ↔ q.source = .instr ∧ n = .pl := by
  rw [recover_all]
  have e : eligible q (.mix .salt) = true := rfl
  rw [e, and_iff_right rfl]
  apply and_congr_right
  intro _
  cases g <;> cases n <;> decide

theorem foods :
    forms {source := .instr} (.mix .salt) .fem .sg = ["lavaṇā"] ∧
    forms {source := .instr} (.mix .bean) .fem .sg = ["maudgī"] ∧
    forms {source := .instr} (.mix .powder) .masc .pl = ["cūrṇinaḥ"] ∧
    forms {source := .instr} (.mix .pepper) .masc .sg = ["māricikaḥ"] ∧
    forms {source := .instr} (.dress .soup) .masc .sg = ["saupikaḥ"] ∧
    forms {source := .instr} (.dress .water) .masc .sg = [] := by
  simp only [forms_eq]
  decide

set_option maxHeartbeats 600000 in
theorem paired :
    directions.flatMap (fun r => forms {source := .acc} r .masc .sg) =
      ["prātīpikaḥ", "prātilomikaḥ", "prātikūlikaḥ",
       "ānvīpikaḥ", "ānulomikaḥ", "ānukūlikaḥ", "pārimukhikaḥ", "pāripārśvikaḥ"] ∧
    directions.flatMap (fun r => forms {source := .instr} r .masc .sg) = [] := by
  simp only [forms_eq]
  decide

theorem instrumental_and_accusative :
    [Power.ojas, .sahas, .ambhas].flatMap (fun x =>
      forms {source := .instr} (.simple x) .masc .sg) =
        ["aujasikaḥ", "sāhasikaḥ", "āmbhasikaḥ"] ∧
    [Piece.berry, .millet, .particle].flatMap (fun x =>
      forms {source := .acc} (.glean x) .masc .sg) =
        ["bādarikaḥ", "śyāmākikaḥ", "kāṇikaḥ"] := by
  simp only [forms_eq]
  decide

/-!
### The contrast concealed by the shared spelling ika

Bālamanoramā on 4.4.31 explicitly assigns the ṣ markers to the
feminine prescription and the n/c contrast to accent. Count vowels
after the actual vowel deletion. Only the local udatta of the derived
stem is marked, before any feminine suffix or inflection.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.164.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.165.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
-/

def tone (x : Char × Bool) : B132.Tone := if x.2 then .udatta else .low

def pitch (x : Advance) (a : Step) : Option B132.Pattern :=
  let v := B131.nuclei (String.mk (realize (Reading.lender x).base (slot a)))
  let body := v.dropLast.dropLast
  let ika := v.drop body.length
  match a with
  | .keep .shthan => some (B132.byMarker (body.length - 1) ika.length "zWan")
  | .keep .shthac => (B131.marked .taddhita [.c] body ika).map (List.map tone)
  | .keep .thak => (B131.marked .taddhita [.k] body ika).map (List.map tone)
  | _ => none

def loanPitch (q : Context) (x : Advance) :=
  (select q (.lender x)).filterMap (pitch x)

def peaks : Advance → B132.Pattern
  | .interest => B132.acute 0 3
  | .tenForEleven => B132.acute 5 0
  | _ => B132.acute 3 0

-- coverage: 6.1.164 | pitch_eq | The ṣṭhac term has final high pitch on the sixth surviving vowel.
-- coverage: 6.1.165 | pitch_eq | The two ordinary ṭhak loan terms have final high pitch on their fourth vowel.
-- coverage: 6.1.197 | pitch_eq | The dental n of ṣṭhan yields initial high pitch on kusīdika.
-- connects: Panini.Batch.B131 | Panini.Batch.B132 | pitch_eq | Project k and c final and n initial marker decisions to one common tone sequence under the loan conditions.
theorem pitch_eq (q : Context) (x : Advance) :
    loanPitch q x =
      if q.source = .acc ∧ q.role = .creditor then [peaks x] else [] := by
  have hc : Licensed q (.lender x) ↔ q.source = .acc ∧ q.role = .creditor := by
    simp [Licensed, required, eligible]
  simp only [loanPitch, select_eq, hc]
  split
  · cases x <;> decide
  · rfl

theorem initial_iff (q : Context) (x : Advance) :
    B132.acute 0 3 ∈ loanPitch q x ↔
      q.source = .acc ∧ q.role = .creditor ∧ x = .interest := by
  rw [pitch_eq]
  have h : B132.acute 0 3 = peaks x ↔ x = .interest := by cases x <;> decide
  split
  · rename_i hq
    simp [hq.1, hq.2, h]
  · rename_i hq
    simp [← and_assoc, hq]

theorem lender_forms :
    let q : Context := {source := .acc}
    forms q (.lender .interest) .fem .sg = ["kusīdikī"] ∧
    forms q (.lender .tenForEleven) .fem .sg = ["daśaikādaśikī"] ∧
    forms q (.lender .double) .masc .sg = ["dvaiguṇikaḥ"] ∧
    forms q (.lender .triple) .masc .sg = ["traiguṇikaḥ"] ∧
    stems q (.lender .interest) ≠ ["kausīdika"] ∧
    stems q (.lender .tenForEleven) ≠ ["dāśaikādaśika"] := by
  simp only [forms_eq, stems_eq]
  decide

end Panini.Derivation.SeasoningForms
