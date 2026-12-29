import Panini.Integration.Direct
import Panini.Integration.NumberCase
import Panini.Integration.Retroflex
import Panini.Batch.B126
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B151
import Panini.Batch.B162
import Panini.Batch.B175
import Panini.Batch.B176
import Panini.Batch.B187
import Panini.Batch.B188
import Panini.Batch.B191
import Panini.Batch.B194
import Panini.Batch.B200

/-!
# Ordinary masculine and neuter short-a paradigms

The input is a single ordinary common noun, already a correct nominal
stem, with its lexical gender supplied. We take the seven non-address
case rows, an ordinary count reading, internal saṃhitā and a word at
pause. We exclude pronouns, numerals, lexical exceptions, Vedic options,
accent, compounds and external sandhi. The parser checks a restricted
lower-case precomposed IAST alphabet and final short a. It cannot certify
those grammatical assumptions.

The unchanged prefix is called the base. Only the final a and its suffix
enter the local rewrites. We supply marker-stripped identities to the
sandhi functions and assume the same oblique endings for both genders.
This last convention includes B176's thematic os edits. We use the full
prefix for the ṇatva scan. For the ablative singular we display -āt first
as in the teaching paradigm, and also accept -ād under B200's optional
pause treatment. No other recitation variants are included.

* https://www.learnsanskrit.org/vyakarana/subanta/sup/ (technical endings)
* https://learnsanskrit.org/guide/nominals/a-stems/ (both paradigms and ṇatva)
* https://docs.filologi.no/sanskrit/Bucknell_Sanskrit_Manual.pdf#page=14 (deva)
* https://www.bhagavadgita.org.in/panini/8/4/56 (optional pause treatment)

The imported modules document the individual rule readings.
-/

namespace Panini.Grammar.Paradigm

open Batch B063 Integration

inductive Gender where
  | masc | neuter
  deriving DecidableEq, Repr

abbrev Cell := Case × Count

/-- A missing B160 entry leaves the original citation for the other
rules. Distinguish that situation from a decision to retain an affix. -/
inductive Choice where
  | handled (ending : B160.Ending)
  | other (citation : String)
  deriving DecidableEq, Repr

def nominal (g : Gender) (prefixChars : List Char) : B160.Nominal :=
  ⟨prefixChars ++ ['a'], .common, decide (g = .neuter)⟩

def choices (g : Gender) (c : Case) (n : Count) : List Choice :=
  match NumberCase.coordinate c n with
  | some s => (B160.rewriteSup .ordinary (nominal g []) s).map Choice.handled
  | none => [.other (sup c n)]

/-- For these ordinary stems it is safe to leave the prefix outside the
substitution step, even though this need not hold for lexical overrides. -/
-- connects: Panini.Integration.NumberCase | Panini.Batch.B160 | choices_on_stem | The twelve typed slots use exactly the full-stem ordinary affix decision.
theorem choices_on_stem (g : Gender) (p : List Char) (c : Case) (n : Count) :
    choices g c n =
      match NumberCase.coordinate c n with
      | some s => (B160.rewriteSup .ordinary (nominal g p) s).map Choice.handled
      | none => [.other (sup c n)] := by
  unfold choices
  cases NumberCase.coordinate c n with
  | none => rfl
  | some s =>
    cases s with
    | direct d m =>
      cases d <;> cases m <;> cases g <;>
        simp [B160.rewriteSup, B160.directEnding, nominal, B160.numeralPlural]
    | _ => simp [B160.rewriteSup, B160.bhisChoices, B160.Kind.blocksAis,
        B160.Kind.pronominal, nominal]

-- coverage: 4.1.2 | choices_from_count | The count-selected underlying citation is preserved whenever the B160 translation has no slot.
-- connects: Panini.Batch.B063 | Panini.Integration.NumberCase | choices_from_count | Each selected citation is routed to the matching rewrite slot or passed on by name.
-- connects: Panini.Integration.NumberCase | Panini.Batch.B160 | choices_from_count | Positive count and complete stem give the same alternatives as the local short-a computation.
theorem choices_from_count (g : Gender) (p : List Char) (c : Case) (k : Nat) (n : Count)
    (hk : NumberCase.number? k = some n) :
    NumberCase.predict? c k = some (sup c n) ∧
    choices g c n =
      match NumberCase.rewrite? (nominal g p) c k with
      | some es => es.map Choice.handled
      | none => [.other (sup c n)] := by
  rw [NumberCase.predict_eq, hk, choices_on_stem g p, NumberCase.rewrite?, NumberCase.slot?, hk, Option.some_bind]
  cases NumberCase.coordinate c n <;> exact ⟨rfl, rfl⟩

def directSup : B160.Direct → B160.Count → B128.Sup
  | .nom, .sg => .su | .nom, .du => .au | .nom, .pl => .jas
  | .acc, .sg => .am | .acc, .du => .aut | .acc, .pl => .shas

def directContact (d : B160.Direct) (n : B160.Count) : List (List Char) :=
  B128.nominal .a .short (directSup d n) .masc .ordinary

/-- Transliterate only the SLP1 codes in the active short-a windows.
The base itself is never transliterated by this function. -/
private def spell (xs : List Char) : String :=
  String.join (xs.map fun x => match x with
    | 'A' => "ā" | 'B' => "bh" | 'O' => "au" | 'E' => "ai" | _ => String.singleton x)

private def contact (v : B127.V) (rest : String) : List String :=
  B127.realize "" (.internal .short) (.plain v) rest

def masculineDirect (d : B160.Direct) (n : B160.Count) : List String :=
  (directContact d n).flatMap fun xs =>
    if xs = ['a', 'O'] then contact .au "" else [spell xs]

/-- Feed the explicit substitute into the same four-step continuation as
Direct. This function returns no spelling for an unsupported substitution. -/
def neuterDirect (e : B160.Ending) : List String :=
  match Direct.resume? e with
  | some s => [(((Fruit.run 4 s).getLast?.map Prod.snd).getD s).tail]
  | none => []

/-- The dative singular and the bh- and s-initial obliques use the
already visible first segment of the suffix. -/
def grade (n : B175.Number) (first : Char) (rest : List Char) : List Char :=
  B175.withEnding ['a'] {kind := .sup n, first := first, rest := rest}

def locPlural : List String :=
  match grade .pl 's' ['u'] with
  | ['e', 's', 'u'] =>
    match B194.inflect .affix [.sound .e] [.sound .u] with
    | [.sound .e, .sound .«ṣ», .sound .u] => ["eṣu"]
    | [.sound .e, .sound .s, .sound .u] => ["esu"]
    | _ => []
  | _ => []

/-- 7.3.104 gives e in place of a. The e precedes o, which makes the
eC expansion applicable. -/
def osDual (slot : B176.Os) : List String :=
  (B176.decline (.thematic "") (.os slot)).flatMap fun f =>
    if f.last = "e" ∧ f.aug = "" ∧ f.ending = "os" then
      (B126.junction true ⟨.internal, .nominal, some 1⟩ [] (.p .e) (.p .o) [.p .s]).map
        fun xs => spell (xs.map fun x => B175.code x.radical)
    else []

/-- Nuṭ changes the input to the lengthening rule. B151 keeps its stem
in reverse order, whereas B162 reads the original order. -/
def genPlural : List String :=
  (B162.amStep .speech .genPlural .ordinary .basic ['a']).flatMap fun pair =>
    let ending := if pair.2 = 'n' :: B162.am then B151.Ending.nAm else .bareAm
    (B151.nominal .ordinary ending .lexical pair.1.reverse).map
      fun stem => spell (stem.reverse ++ pair.2)

/-- Route the affix decision to the appropriate local computation.
Empty lists reject decisions outside the combinations modeled here. -/
def join (c : Case) : Choice → List String
  | .handled (.keep (.direct d n)) => masculineDirect d n
  | .handled (.keep .Ni) => contact .i ""
  | .handled (.replace "ina") => contact .i "na"
  | .handled (.replace "āt") =>
    [spell (B128.homogeneous [] .a .short .a .long ['t'])]
  | .handled (.replace "sya") => ["a" ++ "sya"]
  | .handled (.replace "ya") => [spell (grade .sg 'y' ['a'])]
  | .handled (.replace "ais") => contact .ai "s"
  | .handled e => neuterDirect e
  | .other "bhyām" => [spell (grade .du 'B' ['y','A','m'])]
  | .other "bhyas" => [spell (grade .pl 'B' ['y','a','s'])]
  | .other "os" => osDual (if c = .gen then .gen else .loc)
  | .other "ām" => genPlural
  | .other "sup" => locPlural
  | .other _ => []

def joined (g : Gender) (c : Case) (n : Count) : List String :=
  (choices g c n).flatMap (join c)

/-- Handle just the word-final s and dental t that arise here. A voiced
d is preserved as a second option at pause. -/
def pause (x : String) : List String :=
  match x.data.reverse with
  | 's' :: rest =>
    match B188.ruAt true rest.reverse 's' with
    | .ru =>
      if B191.replaceLast .ru .pause = [.visarga] then [String.mk (rest.reverse ++ ['ḥ'])]
      else []
    | _ => []
  | 't' :: rest =>
    let voiced := B187.wordVoice {padaEnd := true} ⟨[], 't', []⟩
    if voiced.last = 'd' then
      (B200.finalStop .dental none).reverse.map
        (fun stop => String.mk (rest.reverse ++ [B175.code stop]))
    else []
  | _ => [x]

def endings (g : Gender) (c : Case) (n : Count) : List String :=
  (joined g c n).flatMap pause

-- coverage: 6.1.102 | masculine_contacts | Short a plus the vowel of jas merges to ā before residual s.
-- coverage: 6.1.103 | masculine_contacts | The masculine śas result ends in n and differs from the jas result.
-- coverage: 6.1.104 | masculine_contacts | Neither au nor auṭ takes the first-vowel lengthening after short a.
-- coverage: 6.1.107 | masculine_contacts | Accusative singular keeps short a and the final m.
-- connects: Panini.Batch.B160 | Panini.Batch.B128 | masculine_contacts | Retained direct affixes reach the masculine contact step with their original identities.
theorem masculine_contacts (d : B160.Direct) (n : Fruit.Number) :
    choices .masc (NumberCase.directCase d) (NumberCase.toCount n) =
      [.handled (.keep (Direct.initial d n))] ∧
    directContact d (Direct.column n) = [match d, n with
      | .nom, .singular => ['a','s'] | .acc, .singular => ['a','m']
      | _, .dual => ['a','O']
      | .nom, .plural => ['A','s'] | .acc, .plural => ['A','n']] := by
  cases d <;> cases n <;> decide

-- coverage: 6.1.88 | direct_duals | The preserved short a plus au undergoes vṛddhi in either masculine dual.
-- connects: Panini.Batch.B128 | Panini.Batch.B127 | direct_duals | After the blocked long merger the two direct duals both enter internal a plus au.
theorem direct_duals (d : B160.Direct) :
    directContact d .du = [['a','O']] ∧
    B127.alternatives (.internal .short) (.plain .au) = ["au"] ∧
    joined .masc (NumberCase.directCase d) .du = ["au"] := by
  cases d <;> decide

-- coverage: 7.1.9 | instrumental | In ordinary usage bhis is replaced by ais in both short-a paradigms.
-- coverage: 6.1.87 | instrumental | The i of instrumental ina gives e with the final short a.
-- connects: Panini.Batch.B160 | Panini.Batch.B127 | instrumental | Substitution supplies ina and ais before the two different vowel contacts.
theorem instrumental (g : Gender) :
    choices g .instr .sg = [.handled (.replace "ina")] ∧
    joined g .instr .sg = ["ena"] ∧ choices g .instr .pl = [.handled (.replace "ais")] ∧
    joined g .instr .pl = ["ais"] ∧ endings g .instr .pl = ["aiḥ"] := by
  cases g <;> decide

-- coverage: 7.1.12 | singular_obliques | Instrumental, ablative and genitive singular receive ina, āt and sya.
-- coverage: 7.1.13 | singular_obliques | Dative singular supplies ya as the input to nominal lengthening.
-- coverage: 7.3.102 | singular_obliques | The ya-initial dative lengthens the final short a.
-- coverage: 6.1.101 | singular_obliques | Short a and the initial long ā of the ablative substitute coalesce.
-- connects: Panini.Batch.B160 | Panini.Batch.B175 | singular_obliques | Dative ya feeds the yañ lengthening rule after substitution.
-- connects: Panini.Batch.B160 | Panini.Batch.B128 | singular_obliques | Ablative āt feeds contraction of the two a vowels.
theorem singular_obliques (g : Gender) :
    [Case.instr, .dat, .abl, .gen, .loc].map (fun c => choices g c .sg) =
      [[.handled (.replace "ina")], [.handled (.replace "ya")], [.handled (.replace "āt")],
       [.handled (.replace "sya")], [.handled (.keep .Ni)]] ∧
    [Case.instr, .dat, .abl, .gen, .loc].map (fun c => joined g c .sg) =
      [["ena"], ["āya"], ["āt"], ["asya"], ["e"]] := by
  cases g <;> decide

-- coverage: 7.3.102 | bh_contrast | The three oblique bhyām duals lengthen short a.
-- coverage: 7.3.103 | bh_contrast | Dative and ablative bhyas take e in the plural instead.
-- connects: Panini.Batch.B063 | Panini.Batch.B175 | bh_contrast | Shared dual and plural citations are passed to separate nominal grades.
theorem bh_contrast (g : Gender) :
    [Case.instr, .dat, .abl].map (fun c => joined g c .du) =
      [["ābhyām"], ["ābhyām"], ["ābhyām"]] ∧
    [Case.dat, .abl].map (fun c => joined g c .pl) = [["ebhyas"], ["ebhyas"]] := by
  cases g <;> decide

-- coverage: 7.3.104 | os_path | Both oblique os duals supply e in place of thematic a.
-- coverage: 6.1.78 | os_path | The resulting e before o expands to ay in each of these duals.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | os_path | The thematic os edit creates the vowel contact that produces ayos.
theorem os_path (g : Gender) (slot : B176.Os) :
    B176.decline (.thematic "") (.os slot) = [⟨"", "e", "", "os"⟩] ∧
    osDual slot = ["ayos"] ∧ endings g .gen .du = ["ayoḥ"] ∧
    endings g .loc .du = ["ayoḥ"] := by
  cases slot <;> cases g <;> decide

-- coverage: 7.1.54 | genitive_path | The ordinary short-a genitive plural has the n augment before ām.
-- coverage: 6.4.3 | genitive_path | The resulting nām triggers stem lengthening, absent before unaugmented ām.
-- connects: Panini.Batch.B162 | Panini.Batch.B151 | genitive_path | The computed genitive plural augment feeds the stem-lengthening decision.
theorem genitive_path (g : Gender) :
    B162.amStep .speech .genPlural .ordinary .basic ['a'] = [(['a'], ['n','A','m'])] ∧
    B151.nominal .ordinary .bareAm .lexical ['a'] = [['a']] ∧
    B151.nominal .ordinary .nAm .lexical ['a'] = [['A']] ∧
    endings g .gen .pl = ["ānām"] := by
  cases g <;> decide

-- coverage: 8.3.57 | locative_path | The e produced by plural grading is an immediate trigger for the following s.
-- coverage: 8.3.59 | locative_path | The internal s of locative su becomes ṣ after that e.
-- connects: Panini.Batch.B175 | Panini.Batch.B194 | locative_path | Plural grading produces the left environment for ṣatva.
theorem locative_path (g : Gender) :
    grade .pl 's' ['u'] = ['e','s','u'] ∧
    B194.inflect .affix [.sound .e] [.sound .u] = [.sound .e, .sound .«ṣ», .sound .u] ∧
    endings g .loc .pl = ["eṣu"] := by
  cases g <;> decide

-- coverage: 8.2.66 | final_s | A final s enters the ru stage at the word boundary.
-- coverage: 8.3.15 | final_s | The ru from final s is displayed as visarga at pause.
-- connects: Panini.Batch.B188 | Panini.Batch.B191 | final_s | Every s-final string receives the composite ru and pause treatment.
theorem final_s (p : List Char) :
    B188.ruAt true p 's' = .ru ∧ B191.replaceLast .ru .pause = [.visarga] ∧
    pause ⟨p ++ ['s']⟩ = [⟨p ++ ['ḥ']⟩] := by
  refine ⟨(B188.ruBoundary p).1, rfl, ?_⟩
  simp [pause, (B188.ruBoundary p).1, show B191.replaceLast .ru .pause = [.visarga] from rfl]

-- coverage: 8.2.39 | ablative_pause | The final t resulting from the ablative rewrite is voiced at a pada end.
-- coverage: 8.4.56 | ablative_pause | Both t and d are retained as alternative outputs for the ablative at pause.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | ablative_pause | Final voicing supplies the dental stop to the pause alternatives.
theorem ablative_pause (g : Gender) :
    (B187.wordVoice {padaEnd := true} ⟨[], 't', []⟩).last = 'd' ∧
    B200.finalStop .dental none = [.d, .t] ∧ endings g .abl .sg = ["āt", "ād"] := by
  cases g <;> decide

/-!
## The lexical prefix and the complete words

The only nonfinal n in the generated endings is between vowels in ena,
ānām and āni. A preceding e or ā leaves the trigger scan unchanged.
The final n of masculine accusative plural stays dental.
-/

def nasal (live : Bool) (x : String) : String :=
  match live, x.data with
  | true, v :: 'n' :: next :: rest => ⟨v :: 'ṇ' :: next :: rest⟩
  | _, _ => x

def tails (g : Gender) (live : Bool) (c : Case) (n : Count) : List String :=
  (endings g c n).map (nasal live)

def forms (base : String) (g : Gender) (c : Case) (n : Count) : List String :=
  (tails g (Retroflex.nasalAfter base == 'R') c n).map (base ++ ·)

/-- All 21 cells succeed. Only the ablative singular has a second spelling. -/
theorem alternatives (base : String) (g : Gender) (c : Case) (n : Count) :
    (forms base g c n).length = if c = .abl ∧ n = .sg then 2 else 1 := by
  rw [forms, tails, List.length_map, List.length_map]
  cases g <;> cases c <;> cases n <;> decide

theorem forms_ne_nil (base : String) (g : Gender) (c : Case) (n : Count) :
    forms base g c n ≠ [] := by
  rw [← List.length_pos_iff, alternatives]
  split <;> decide

/-- The teaching spelling, with the unvoiced ablative ending at pause. -/
def form (base : String) (g : Gender) (c : Case) (n : Count) : String :=
  (forms base g c n).head (forms_ne_nil base g c n)

theorem form_mem (base : String) (g : Gender) (c : Case) (n : Count) :
    form base g c n ∈ forms base g c n := List.head_mem (forms_ne_nil base g c n)

def table (base : String) (g : Gender) : List String :=
  allCells.map fun cn => form base g cn.1 cn.2

def paradigm? (stem : String) (g : Gender) : Option (List String) :=
  (Retroflex.base? stem).map fun base => table base g

def derive? (stem : String) (g : Gender) (c : Case) (count : Nat) : Option (List String) := do
  return forms (← Retroflex.base? stem) g c (← NumberCase.number? count)

theorem derive_none_iff (stem : String) (g : Gender) (c : Case) (count : Nat) :
    derive? stem g c count = none ↔ Retroflex.base? stem = none ∨ count = 0 := by
  rw [← (NumberCase.count_iff count).1]
  cases hb : Retroflex.base? stem <;> cases hn : NumberCase.number? count <;> simp [derive?, hb, hn]

-- coverage: 1.4.21 | count_forms | In every case the count-based generator uses the plural column for counts at least three.
-- coverage: 1.4.22 | count_forms | Counts one and two select the singular and dual columns, respectively.
-- connects: Panini.Integration.NumberCase | Panini.Integration.Retroflex | count_forms | The general count selector and whole-stem parser give the generated column, including every pause alternative.
theorem count_forms {stem base : String} (hb : Retroflex.base? stem = some base)
    (g : Gender) (c : Case) (k : Nat) :
    derive? stem g c k =
      if k = 0 then none else if k = 1 then some (forms base g c .sg)
      else if k = 2 then some (forms base g c .du) else some (forms base g c .pl) := by
  obtain ⟨h0, h1, h2, _⟩ := NumberCase.count_iff k
  simp only [← h0, ← h1, ← h2]
  cases hn : NumberCase.number? k with
  | none => simp [derive?, hb, hn]
  | some n => cases n <;> simp [derive?, hb, hn]

theorem transparent_e (base : String) :
    Retroflex.nasalAfter (base ++ "e") = Retroflex.nasalAfter base := by
  have he : "e".data = ['e'] := rfl
  have ht : B197.trigger (Retroflex.project 'e') = false := by decide
  have hc : B197.transparent false (Retroflex.project 'e') = true := by decide
  simp [Retroflex.nasalAfter, String.data_append, he, B197.inPada, B197.scan, ht, hc]

-- coverage: 8.4.1 | oblique_nasals | In the two oblique cells with nonfinal n a live trigger changes the nasal to ṇ.
-- coverage: 8.4.2 | oblique_nasals | Intervening e and ā leave the same-pada scan unchanged in the instrumental singular and genitive plural.
-- connects: Panini.Integration.Retroflex | Panini.Batch.B197 | oblique_nasals | Reusing the prefix scan gives exactly the result of scanning through the newly joined vowel.
theorem oblique_nasals (base : String) (g : Gender) :
    forms base g .instr .sg =
      [base ++ (if Retroflex.nasalAfter (base ++ "e") = 'R' then "eṇa" else "ena")] ∧
    forms base g .gen .pl =
      [base ++ (if Retroflex.nasalAfter (base ++ "ā") = 'R' then "āṇām" else "ānām")] ∧
    forms base .masc .acc .pl = [base ++ "ān"] := by
  rw [transparent_e, Retroflex.across_long_a]
  unfold forms
  by_cases h : Retroflex.nasalAfter base = 'R'
  · simp only [h, beq_self_eq_true, if_true]
    cases g <;> exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg h, if_neg h, show (Retroflex.nasalAfter base == 'R') = false from by simp [h]]
    cases g <;> exact ⟨rfl, rfl, rfl⟩

/-- The two direct cases port their entire continuation from Direct.
The additional spelling scan matters only for a plural with a live trigger. -/
-- connects: Panini.Integration.Direct | Panini.Integration.NumberCase | neuter_direct | Both direct case slots feed exactly the previously checked substitute and continuation.
-- connects: Panini.Integration.Direct | Panini.Integration.Retroflex | neuter_direct | Apply the same-pada scan only to the nonfinal plural nasal of the shared direct-case output.
theorem neuter_direct (base : String) (d : B160.Direct) (n : Fruit.Number) :
    choices .neuter (NumberCase.directCase d) (NumberCase.toCount n) =
      [.handled (Direct.substitute base d n)] ∧
    forms base .neuter (NumberCase.directCase d) (NumberCase.toCount n) =
      [Retroflex.surface base n] := by
  constructor
  · rw [(Direct.substitution base d n).1]
    cases d <;> cases n <;> decide
  · cases n with
    | singular =>
      rw [(Retroflex.unchanged base).1]
      unfold forms
      cases d <;> cases (Retroflex.nasalAfter base == 'R') <;> rfl
    | dual =>
      rw [(Retroflex.unchanged base).2]
      unfold forms
      cases d <;> cases (Retroflex.nasalAfter base == 'R') <;> rfl
    | plural =>
      rw [Retroflex.plural, forms]
      by_cases h : Retroflex.nasalAfter base = 'R'
      · simp only [h, beq_self_eq_true, if_true]
        cases d <;> rfl
      · rw [if_neg h, show (Retroflex.nasalAfter base == 'R') = false from by simp [h]]
        cases d <;> rfl

-- connects: Panini.Integration.Direct | Panini.Integration.Retroflex | direct_agreement | On every accepted Direct stem in the supported alphabet, generation agrees at the surface for both direct cases and every count.
theorem direct_agreement {stem base : String} (hb : Fruit.base? stem = some base)
    (hs : Retroflex.supported base = true) (d : B160.Direct) (k : Nat) :
    derive? stem .neuter (NumberCase.directCase d) k =
      (Direct.derive? stem d k).map (fun word => [word]) := by
  rw [Direct.derive_eq_fruit, ← Retroflex.agreement hb hs k]
  have h := (Retroflex.fruit_guard hb).2 hs
  unfold derive? Retroflex.derive?
  rw [NumberCase.number_eq_fruit, h]
  cases Fruit.number? k with
  | none => rfl
  | some n => exact congrArg some (neuter_direct base d n).2

/-!
## Recovering a cell from a word

The stem and its gender are known. The inverse searches every generated
spelling, including both ablative alternatives. The description below is
independent of the spelling algorithm. It lists exactly the indistinguishable
cells in the original row order.
-/

def readings : Gender → Case → Count → List Cell
  | .neuter, .nom, .sg | .neuter, .acc, .sg => [(.nom, .sg), (.acc, .sg)]
  | .neuter, .nom, .du | .neuter, .acc, .du | .neuter, .loc, .sg =>
    [(.nom, .du), (.acc, .du), (.loc, .sg)]
  | .neuter, .nom, .pl | .neuter, .acc, .pl => [(.nom, .pl), (.acc, .pl)]
  | .masc, .nom, .du | .masc, .acc, .du => [(.nom, .du), (.acc, .du)]
  | _, .instr, .du | _, .dat, .du | _, .abl, .du =>
    [(.instr, .du), (.dat, .du), (.abl, .du)]
  | _, .gen, .du | _, .loc, .du => [(.gen, .du), (.loc, .du)]
  | _, .dat, .pl | _, .abl, .pl => [(.dat, .pl), (.abl, .pl)]
  | _, c, n => [(c, n)]

def search (base : String) (g : Gender) (word : String) : List Cell :=
  allCells.filter fun cn => decide (word ∈ forms base g cn.1 cn.2)

def analyze (stem : String) (g : Gender) (word : String) : List Cell :=
  match Retroflex.base? stem with
  | none => []
  | some base => search base g word

theorem mem_search_iff (base : String) (g : Gender) (word : String) (c : Case) (n : Count) :
    (c, n) ∈ search base g word ↔ word ∈ forms base g c n := by
  have h : (c, n) ∈ allCells := by cases c <;> cases n <;> decide
  simp [search, h]

private def readTail (g : Gender) (live : Bool) (t : String) : List Cell :=
  allCells.filter fun cn => decide (t ∈ tails g live cn.1 cn.2)

private theorem read_generated (g : Gender) (live : Bool) :
    ∀ cn ∈ allCells, ∀ t ∈ tails g live cn.1 cn.2,
      readTail g live t = readings g cn.1 cn.2 := by
  cases g <;> cases live <;> decide +kernel

private theorem prefix_eq (base x y : String) : base ++ x = base ++ y ↔ x = y := by
  constructor
  · intro h
    have hd := congrArg String.data h
    simp only [String.data_append] at hd
    exact congrArg String.mk (List.append_inj_right hd rfl)
  · rintro rfl
    rfl

private theorem search_prefixed (base : String) (g : Gender) (x : String) :
    search base g (base ++ x) = readTail g (Retroflex.nasalAfter base == 'R') x := by
  unfold search readTail
  apply congrArg (fun f => allCells.filter f)
  funext cn
  simp [forms, prefix_eq]

/-- The table of readings classifies every generated word, at either
pause variant and for either status of the nasal trigger. -/
theorem search_exact {base word : String} {g : Gender} {c : Case} {n : Count}
    (h : word ∈ forms base g c n) : search base g word = readings g c n := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  rw [search_prefixed]
  have hn : (c, n) ∈ allCells := by cases c <;> cases n <;> decide
  exact read_generated _ _ _ hn _ hx

theorem analyze_exact {stem base word : String} {g : Gender} {c : Case} {n : Count}
    (hb : Retroflex.base? stem = some base) (hw : word ∈ forms base g c n) :
    analyze stem g word = readings g c n := by
  simp only [analyze, hb, search_exact hw]

/-- Exact inversion of the count-based generator, including both kinds
of rejected input and both ablative spellings. -/
-- connects: Panini.Integration.NumberCase | Panini.Integration.Retroflex | derive_inverse_iff | Recover the selected case and number from a generated form after parsing the complete stem.
theorem derive_inverse_iff (stem word : String) (g : Gender) (c : Case) (k : Nat) :
    (∃ ws, derive? stem g c k = some ws ∧ word ∈ ws) ↔
      ∃ n, NumberCase.number? k = some n ∧ (c, n) ∈ analyze stem g word := by
  cases hb : Retroflex.base? stem <;> cases hk : NumberCase.number? k <;>
    simp [derive?, analyze, hb, hk, mem_search_iff]

/-- Two cells share at least one spelling exactly when the second occurs
in the first cell's list of readings. -/
theorem syncretism_iff (base : String) (g : Gender) (c c' : Case) (n n' : Count) :
    (∃ word ∈ forms base g c n, word ∈ forms base g c' n') ↔ (c', n') ∈ readings g c n := by
  constructor
  · rintro ⟨word, h, h'⟩
    rw [← search_exact h, mem_search_iff]
    exact h'
  · intro h
    have first := form_mem base g c n
    refine ⟨_, first, ?_⟩
    rw [← mem_search_iff, search_exact first]
    exact h

/-- A direct neuter dual and the neuter locative singular are the only
source of number ambiguity in these seven rows. -/
theorem number_identifiable_iff {base word : String} {g : Gender} {c : Case} {n : Count}
    (h : word ∈ forms base g c n) :
    (∀ cn ∈ search base g word, cn.2 = n) ↔
      ¬ (g = .neuter ∧ (((c = .nom ∨ c = .acc) ∧ n = .du) ∨ (c = .loc ∧ n = .sg))) := by
  rw [search_exact h]
  cases g <;> cases c <;> cases n <;> decide

/-- The masculine surface alone fixes the number for the supplied stem. -/
theorem masculine_number {base word : String} {c c' : Case} {n n' : Count}
    (h : word ∈ forms base .masc c n) (h' : word ∈ forms base .masc c' n') :
    n = n' := by
  have hm := (mem_search_iff _ _ _ _ _).mpr h'
  exact ((number_identifiable_iff h).mpr (by simp) _ hm).symm

/-- Every dual is case-ambiguous. In the masculine the only further
ambiguity is the dative/ablative plural. -/
theorem case_identifiable_iff {base word : String} {g : Gender} {c : Case} {n : Count}
    (h : word ∈ forms base g c n) :
    (∀ cn ∈ search base g word, cn.1 = c) ↔
      ¬ (n = .du ∨ ((c = .dat ∨ c = .abl) ∧ n = .pl) ∨
        (g = .neuter ∧ (c = .nom ∨ c = .acc ∨ (c = .loc ∧ n = .sg)))) := by
  rw [search_exact h]
  cases g <;> cases c <;> cases n <;> decide

/-- For the same base the direct cases agree across genders in exactly
one cell. In the oblique cases all alternatives agree. -/
theorem gender_agreement_iff (base : String) (c : Case) (n : Count) :
    forms base .masc c n = forms base .neuter c n ↔
    (c ≠ .nom ∧ c ≠ .acc) ∨ (c = .acc ∧ n = .sg) := by
  have inj (xs ys : List String) :
      xs.map (base ++ ·) = ys.map (base ++ ·) ↔ xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp
    | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys => simp [prefix_eq, ih]
  rw [forms, forms, inj]
  cases (Retroflex.nasalAfter base == 'R') <;> cases c <;> cases n <;> decide

/-! ## The distinct vocabulary for a fixed stem, including alternatives -/

private def raw (g : Gender) (live : Bool) : List String :=
  allCells.flatMap (fun cn => tails g live cn.1 cn.2)

private theorem unique_raw (g : Gender) (live : Bool) :
    let all := raw g live
    all.eraseDups.Nodup ∧ all.eraseDups.length = (if g = .masc then 17 else 14) ∧
      (∀ x ∈ all, x ∈ all.eraseDups) ∧ (∀ x ∈ all.eraseDups, x ∈ all) := by
  cases g <;> cases live <;> decide +kernel

def vocabulary (base : String) (g : Gender) : List String :=
  (raw g (Retroflex.nasalAfter base == 'R')).eraseDups.map (base ++ ·)

/-- Count spellings, including the extra voiced ablative form. -/
theorem vocabulary_size (base : String) (g : Gender) :
    (vocabulary base g).Nodup ∧ (vocabulary base g).length = if g = .masc then 17 else 14 := by
  obtain ⟨nd, len, _⟩ := unique_raw g (Retroflex.nasalAfter base == 'R')
  unfold vocabulary
  rw [List.length_map]
  refine ⟨?_, len⟩
  exact List.Pairwise.map _ (fun x y ne eq => ne ((prefix_eq base x y).mp eq)) nd

theorem mem_vocabulary_iff (base : String) (g : Gender) (word : String) :
    word ∈ vocabulary base g ↔ ∃ c n, word ∈ forms base g c n := by
  obtain ⟨_, _, toUnique, fromUnique⟩ := unique_raw g (Retroflex.nasalAfter base == 'R')
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨c,n⟩, _, he⟩ := List.mem_flatMap.mp (fromUnique x hx)
    exact ⟨c, n, List.mem_map.mpr ⟨x, he, rfl⟩⟩
  · rintro ⟨c,n,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have hn : (c,n) ∈ allCells := by cases c <;> cases n <;> decide
    exact List.mem_map.mpr ⟨x, toUnique x (List.mem_flatMap.mpr ⟨_, hn, hx⟩), rfl⟩

/-! ## End-to-end checks, in the order of the seven case triplets -/

theorem deva :
    paradigm? "deva" .masc = some [
      "devaḥ", "devau", "devāḥ",
      "devam", "devau", "devān",
      "devena", "devābhyām", "devaiḥ",
      "devāya", "devābhyām", "devebhyaḥ",
      "devāt", "devābhyām", "devebhyaḥ",
      "devasya", "devayoḥ", "devānām",
      "deve", "devayoḥ", "deveṣu"] := by decide +kernel

theorem phala :
    paradigm? "phala" .neuter = some [
      "phalam", "phale", "phalāni",
      "phalam", "phale", "phalāni",
      "phalena", "phalābhyām", "phalaiḥ",
      "phalāya", "phalābhyām", "phalebhyaḥ",
      "phalāt", "phalābhyām", "phalebhyaḥ",
      "phalasya", "phalayoḥ", "phalānām",
      "phale", "phalayoḥ", "phaleṣu"] := by decide +kernel

theorem deva_readings :
    analyze "deva" .masc "devau" = [(.nom, .du), (.acc, .du)] ∧
    analyze "deva" .masc "devābhyām" = [(.instr, .du), (.dat, .du), (.abl, .du)] ∧
    analyze "deva" .masc "devebhyaḥ" = [(.dat, .pl), (.abl, .pl)] ∧
    analyze "deva" .masc "devayoḥ" = [(.gen, .du), (.loc, .du)] ∧
    analyze "deva" .masc "devād" = [(.abl, .sg)] := by decide +kernel

/-- Enlarging the search space adds a singular reading of phale. -/
-- connects: Panini.Integration.Direct | Panini.Batch.B063 | phale_readings | Searching all seven rows adds the locative singular to the two direct duals.
theorem phale_readings :
    Direct.analyze "phala" "phale" = [(.nom, .dual), (.acc, .dual)] ∧
    analyze "phala" .neuter "phale" = [(.nom, .du), (.acc, .du), (.loc, .sg)] ∧
    derive? "phala" .neuter .loc 1 = some ["phale"] ∧
    derive? "phala" .neuter .acc 2 = some ["phale"] := by decide +kernel

theorem nasal_controls :
    derive? "rāma" .masc .instr 1 = some ["rāmeṇa"] ∧
    derive? "rāma" .masc .gen 6 = some ["rāmāṇām"] ∧
    derive? "rāma" .masc .acc 6 = some ["rāmān"] ∧
    derive? "patra" .neuter .nom 3 = some ["patrāṇi"] ∧
    derive? "kāraṇa" .neuter .nom 3 = some ["kāraṇāni"] := by decide +kernel

theorem rejection_controls :
    derive? "deva" .masc .nom 0 = none ∧
    paradigm? "a" .masc = none ∧ paradigm? "hari" .masc = none ∧
    paradigm? "devā" .masc = none ∧ paradigm? "DEVa" .masc = none ∧
    analyze "deva" .masc "devāni" = [] ∧ analyze "rāma" .masc "rāmena" = [] ∧
    analyze "deva" .masc "devābhiḥ" = [] ∧ analyze "deva" .masc "gajau" = [] := by
  decide +kernel

end Panini.Grammar.Paradigm
