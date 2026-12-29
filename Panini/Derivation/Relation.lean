import Panini.Batch.B088
import Panini.Batch.B089
import Panini.Batch.B090
import Panini.Batch.B091
import Panini.Batch.B092
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B197

/-!
# Transport and equipment in 4.4

The input is an analysed paraphrase. Its case belongs to the base in
the paraphrase. The head index encodes semantic attachment. The
caller has identified the intended relation and the possible first
arguments of that relation. The free paraphrase is retained as a plan.

In the equipment sample, distinguish carrying a load, guarding it,
having it as merchandise, and the genitive ploughing relation. Applying
the general protection and merchandise prescriptions to these six
objects is conditional on the corresponding reading. These are constructed
comparisons. The two spellings of vivadha in the transport reading
represent an instrument.
Only the cited equipment, instruments and three dhur analyses are in
scope. No additional compounds, accents, gender selection or inflection.

Kāśikā and Nyāsa on the first eligible role and the relevant case frames
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.82.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.17.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.33.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.76.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.77.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.78.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.79.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.80.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.81.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.97.htm
-/
namespace Panini.Derivation.Relation

open Batch

inductive Gear where
  | ratha | yuga | prasanga | sakata | hala | sira
  deriving Repr, DecidableEq

inductive Item where
  | gear (x : Gear)
  | vivadha (long : Bool)
  | dhur | sarva | eka
  deriving Repr, DecidableEq

def slp : Item → String
  | .gear .ratha => "raTa"
  | .gear .yuga => "yuga"
  | .gear .prasanga => "prAsaNga"
  | .gear .sakata => "Sakawa"
  | .gear .hala => "hala"
  | .gear .sira => "sIra"
  | .vivadha false => "vivaDa"
  | .vivadha true => "vIvaDa"
  | .dhur => "Dur"
  | .sarva => "sarvaDurA"
  | .eka => "ekaDurA"

/-- SLP1 to IAST on the input and output inventories of this file. -/
def iast (xs : List Char) : String :=
  String.mk (xs.flatMap fun c => match c with
    | 'A' => ['ā'] | 'I' => ['ī'] | 'E' => ['a','i'] | 'O' => ['a','u']
    | 'T' => ['t','h'] | 'D' => ['d','h'] | 'N' => ['ṅ'] | 'S' => ['ś']
    | 'w' => ['ṭ'] | 'R' => ['ṇ'] | _ => [c])

def word (x : Item) : String := iast (slp x).toList

def members : Item → B091.Base
  | .sarva => .compound "sarva" "dhurā"
  | .eka => .compound "eka" "dhurā"
  | x => .simple (word x)

inductive Sense where
  | transport (instrument : Bool)
  | guard
  | merchandise (owner : B090.Support)
  | carry (physical : Bool)
  | plough
  deriving Repr, DecidableEq

abbrev Case := B092.Case

def required : Sense → Case
  | .transport _ => .ins
  | .guard | .carry _ => .acc
  | .merchandise _ => .nom
  | .plough => .gen

inductive Choice where
  | thak | shthan | yat | an | dhak | kha | lukKha
  deriving Repr, DecidableEq

def earlyCarry (x : Item) (c : Case) (physical : Bool) : List Choice :=
  let k : B091.Case := if c = .acc then .acc else .other
  (B091.derive k (members x) (.carries physical)).filterMap fun
    | .overt .yat => some .yat
    | .overt .«ḍhak» => some .dhak
    | .overt .kha => some .kha
    | .luk .kha => some .lukKha
    | _ => none

def late (x : Item) (c : Case) (s : B092.Sense) : List Choice :=
  (B092.suffixes (word x) c s).filterMap fun
    | .aN => some .an
    | .Thak => some .thak
    | .yat => some .yat
    | _ => none

def lateCarry (x : Item) (c : Case) (physical : Bool) : List Choice :=
  if physical then late x c (.carries .ox) else []

/-- 4.4.76's sense continues across the batch boundary. The second
branch has no explicit physical flag, so it inherits the same guard. -/
def choose (x : Item) (c : Case) : Sense → List Choice
  | .carry p => earlyCarry x c p ++ lateCarry x c p
  | .plough => late x c (.genitive .ploughing)
  | .transport instr =>
    let link := if c ≠ .ins then B088.Link.otherCase
      else if instr then .instrument else .instrumentalAgent
    (B088.select .transports (slp x) link).filterMap fun
      | .Wak => some .thak
      | .zWan => some .shthan
      | _ => none
  | .guard =>
    match x with
    | .gear _ =>
      let src := if c = .acc then B089.Source.acc else .other
      (B089.action src (word x) .guard).filterMap fun
        | .keep .thak => some .thak
        | _ => none
    | _ => []
  | .merchandise owner =>
    match x with
    | .gear _ =>
      let k := if c = .nom then B090.Support.nom else .other
      (B090.affixes (word x) k (.possession .merchandise owner)).filterMap fun
        | .«ṭhak» => some .thak
        | _ => none
    | _ => []

def loads : Item → List Choice
  | .gear .ratha | .gear .yuga | .gear .prasanga => [.yat]
  | .dhur => [.yat, .dhak]
  | .sarva => [.kha]
  | .eka => [.kha, .lukKha]
  | .gear .sakata => [.an]
  | .gear .hala | .gear .sira => [.thak]
  | .vivadha _ => []

-- coverage: 4.4.76 | carry_eq | Physical accusative equipment ratha, yuga and prāsaṅga alone in the ordinary yat group.
-- coverage: 4.4.77 | carry_eq | Bare dhur retains both yat and ḍhak.
-- coverage: 4.4.78 | carry_eq | The two-member sarva plus dhurā has only overt kha.
-- coverage: 4.4.79 | carry_eq | The eka compound offers overt kha and its separately labelled luk.
-- coverage: 4.4.80 | carry_eq | The śakaṭa exception returns aṇ in the shared carrying frame.
-- coverage: 4.4.81 | carry_eq | Hala and sīra take ṭhak despite the earlier yat group.
-- connects: Panini.Batch.B091 | Panini.Batch.B092 | carry_eq | The two parts of the physical carrying domain are disjoint and give exactly the stated options with accusative support.
theorem carry_eq (x : Item) (c : Case) (p : Bool) :
    (earlyCarry x c p = [] ∨ lateCarry x c p = []) ∧
    choose x c (.carry p) = if c = .acc ∧ p then loads x else [] := by
  by_cases h : c = .acc
  · subst c
    cases p <;> cases x with
    | gear g => cases g <;> decide
    | vivadha v => cases v <;> decide
    | _ => decide
  · simp [choose, earlyCarry, lateCarry, late, h, B091.derive, B091.sourceCase,
      B092.suffixes, B092.source]

/-- Independent finite inventory, before checking the support case. -/
def allowed (x : Item) : Sense → List Choice
  | .transport true => match x with
    | .vivadha _ => [.shthan, .thak]
    | _ => []
  | .guard | .merchandise .gen => match x with
    | .gear _ => [.thak]
    | _ => []
  | .carry true => loads x
  | .plough => if x = .gear .hala then [.yat] else []
  | _ => []

-- coverage: 4.4.17 | choose_eq | The two vivadha variants permit ṣṭhan and ṭhak together only as instruments of transport.
-- coverage: 4.4.33 | choose_eq | Guarding takes the six example objects as accusatives with ṭhak.
-- coverage: 4.4.51 | choose_eq | Merchandise requires a nominative base and a genitive possessor on the same equipment sample.
-- coverage: 4.4.97 | choose_eq | Of the equipment, genitive hala alone selects yat in the ploughing sense.
-- connects: Panini.Batch.B089 | Panini.Batch.B090 | choose_eq | The same implement supports ṭhak for guarding in the accusative and for merchandise in a separate nominative and genitive construction.
-- connects: Panini.Batch.B088 | Panini.Batch.B091 | choose_eq | Instrumental carrying by a means and accusative carrying of equipment have disjoint case requirements on the same input lexicon.
theorem choose_eq (x : Item) (c : Case) (s : Sense) :
    choose x c s = if c = required s then allowed x s else [] := by
  cases s with
  | carry p => rw [(carry_eq x c p).2]; cases p <;> simp [required, allowed]
  | transport i =>
    by_cases h : c = .ins
    · subst c
      cases i <;> cases x with
      | gear g => cases g <;> decide
      | vivadha v => cases v <;> decide
      | _ => decide
    · simp [choose, required, h, B088.select]
  | guard =>
    by_cases h : c = .acc <;> cases x <;>
      simp [choose, required, allowed, h, B089.action, B089.regular]
  | merchandise owner =>
    by_cases h : c = .nom
    · subst c
      cases x with
      | gear g => cases owner <;> cases g <;> decide
      | _ => cases owner <;> rfl
    · cases x <;> simp [choose, required, h, B090.affixes, B090.support]
  | plough =>
    by_cases h : c = .gen
    · subst c
      cases x with
      | gear g => cases g <;> decide
      | vivadha v => cases v <;> decide
      | _ => decide
    · simp [choose, required, late, h, B092.suffixes, B092.source]

structure Argument where
  item : Item
  support : Case
  governor : Nat
  deriving DecidableEq

inductive Plan where
  | phrase
  | derived (fromArg : Argument) (affix : Choice)
  deriving DecidableEq

def plans (head : Nat) (args : List Argument) (s : Sense) : List Plan :=
  .phrase :: (args.filter fun a => decide (a.governor = head)).flatMap fun a =>
    (choose a.item a.support s).map (Plan.derived a)

-- coverage: 4.1.82 | plans_iff | Preserve the phrase and admit any linked first-role argument in the licensed case, regardless of surface order.
theorem plans_iff (head : Nat) (args : List Argument) (s : Sense)
    (a : Argument) (k : Choice) :
    .phrase ∈ plans head args s ∧
    (.derived a k ∈ plans head args s ↔
      a ∈ args ∧ a.governor = head ∧ a.support = required s ∧ k ∈ allowed a.item s) := by
  simp only [plans, List.mem_cons, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, List.mem_map]
  refine ⟨.inl trivial, ?_⟩
  constructor
  · rintro (h | ⟨x, ⟨ha, hg⟩, y, hy, eq⟩)
    · contradiction
    cases eq
    rw [choose_eq] at hy
    split at hy
    · exact ⟨ha, hg, by assumption, hy⟩
    · contradiction
  · rintro ⟨ha, hg, hc, hk⟩
    exact .inr ⟨a, ⟨ha, hg⟩, k, by rw [choose_eq, if_pos hc]; exact hk, rfl⟩

/-! ## From the selected proposal to a stem

Use the SLP1 sound procedures on the licensed pairs only. The marker
analysis and the residues of marker deletion are supplied. The ṭh test
sees the untrimmed base. Only the kha branch has a suffix n. That n is
inside the same pada and separated from r by ī. For luk the masculine
counterpart ekadhura of the cited feminine input is fixed lexically, as
in the example ad 79. No loss of the feminine ending is inferred from
the silent affix. We omit competing operations outside these examples.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

def marker : Choice → B170.Marker
  | .thak | .dhak => .kit
  | .an => .nit
  | _ => .plain

def trunk (x : Item) (k : Choice) : List Char :=
  let strong := B170.strengthen (.taddhita (marker k) false) (slp x).toList
  B158.aiEdit (.tad (if k = .kha then .kha else .other)) strong

def ending (x : Item) : Choice → List Char
  | .thak | .shthan => B173.thaSuffix (slp x) "" ['W', 'a']
  | .an => ['a']
  | .yat => ['y', 'a']
  | .dhak => B159.expandInitial ['Q', 'a']
  | .kha =>
    match B159.expandInitial ['K', 'a'] with
    | 'I' :: 'n' :: rest =>
      'I' :: B197.inPada (trunk x .kha ++ ['I']) :: rest
    | xs => xs
  | .lukKha => []

def stem (x : Item) (k : Choice) : String :=
  if k = .lukKha then "ekadhura" else iast (trunk x k ++ ending x k)

def derive (x : Item) (c : Case) (s : Sense) : List (Choice × String) :=
  (choose x c s).map fun k => (k, stem x k)

theorem derive_iff (x : Item) (c : Case) (s : Sense) (k : Choice) (w : String) :
    (k, w) ∈ derive x c s ↔
      c = required s ∧ k ∈ allowed x s ∧ stem x k = w := by
  by_cases h : c = required s <;> simp [derive, choose_eq, h]
  exact ⟨fun ⟨a, ha, eq, hw⟩ => eq ▸ And.intro ha hw,
    fun ⟨ha, hw⟩ => ⟨k, ha, rfl, hw⟩⟩

-- coverage: 7.2.118 | equipment_agreement | The kit grade in ṭhak gives the same vowel as the two independent IAST renderers on six equipment bases.
-- coverage: 7.3.50 | equipment_agreement | Ṭh gives ik before a on each of the six equipment stems, using the base before vowel loss.
-- coverage: 6.4.148 | equipment_agreement | The graded equipment loses final a before ika in all six ṭhak examples.
-- connects: Panini.Batch.B089 | Panini.Batch.B090 | equipment_agreement | Independent guard and seller renderers agree on each supported equipment stem.
-- connects: Panini.Batch.B170 | Panini.Batch.B158 | equipment_agreement | First-vowel strengthening followed by final a loss recovers the equipment spelling.
-- connects: Panini.Batch.B173 | Panini.Batch.B089 | equipment_agreement | The actual ik substitution gives the same final form as the ṭhak action renderer.
theorem equipment_agreement (g : Gear) :
    let x := Item.gear g
    let w := word x
    let t := stem x .thak
    ending x .thak = ['i','k','a'] ∧
    B089.forms w (B089.action .acc w .guard) = [some t] ∧
    B090.derive w .nom (.possession .merchandise .gen) = [(.«ṭhak», t)] ∧
    derive x .acc .guard = [(.thak, t)] ∧
    derive x .nom (.merchandise .gen) = [(.thak, t)] := by
  cases g <;> decide

-- connects: Panini.Batch.B088 | Panini.Batch.B170 | transport_agreement | Grading only the marked proposal merges the two lexical variants on ṭhak and keeps their distinction on ṣṭhan.
theorem transport_agreement (v : Bool) :
    let x := Item.vivadha v
    let results := derive x .ins (.transport true)
    results = [(.shthan, if v then "vīvadhika" else "vivadhika"),
               (.thak, "vaivadhika")] ∧
    ((B088.regularStems .transports (slp x)).map fun ws =>
      ws.map fun w => iast w.toList) = some (results.map Prod.snd) := by
  cases v <;> decide

-- coverage: 7.2.117 | cart_and_ploughs | Aṇ gives the strengthened śākaṭa while hala and sīra follow the kit branch.
-- connects: Panini.Batch.B092 | Panini.Batch.B170 | cart_and_ploughs | The aṇ and ṭhak grades of B092's three load exceptions are obtained from the shared marker analysis.
theorem cart_and_ploughs (g : Gear) (h : g = .sakata ∨ g = .hala ∨ g = .sira) :
    let x := Item.gear g
    let pairs := derive x .acc (.carry true)
    pairs.map Prod.snd = B092.forms (word x) .acc (.carries .ox) ∧
    pairs = match g with
      | .sakata => [(.an, "śākaṭa")]
      | .hala => [(.thak, "hālika")]
      | _ => [(.thak, "sairika")] := by
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 7.1.2 | dhur_stems | Ḍhak gives eya after grade on dhur. The overt kha of both compounds gives īna before retroflexion.
-- coverage: 8.4.2 | dhur_stems | The n supplied by kha becomes ṇ across ī after the r of both dhurā compounds.
-- connects: Panini.Batch.B091 | Panini.Batch.B159 | dhur_stems | The alternatives chosen after dhur and the two compounds select different expansions or leave kha silent.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | dhur_stems | The expanded suffix's n is the target of the same-pada scan following the new long vowel.
theorem dhur_stems :
    derive .dhur .acc (.carry true) = [(.yat, "dhurya"), (.dhak, "dhaureya")] ∧
    derive .sarva .acc (.carry true) = [(.kha, "sarvadhurīṇa")] ∧
    derive .eka .acc (.carry true) = [(.kha, "ekadhurīṇa"), (.lukKha, "ekadhura")] := by
  decide

/-! ## Inverting the spelling

The search has no need to enumerate arbitrary head identifiers or
failed case assignments. Return the required supporting case with
each analysis, then reconnect to actual arguments by `replay_iff`. -/

def items : List Item :=
  [.gear .ratha, .gear .yuga, .gear .prasanga, .gear .sakata, .gear .hala,
   .gear .sira, .vivadha false, .vivadha true, .dhur, .sarva, .eka]

theorem items_cover (x : Item) : x ∈ items := by
  cases x with
  | gear g => cases g <;> decide
  | vivadha v => cases v <;> decide
  | _ => decide

def senses : List Sense :=
  [.guard, .merchandise .gen, .transport true, .carry true, .plough]

theorem senses_cover (x : Item) (s : Sense) (k : Choice)
    (h : k ∈ allowed x s) : s ∈ senses := by
  cases s with
  | transport i | carry i => cases i <;> first | decide | contradiction
  | merchandise o => cases o <;> first | decide | contradiction
  | _ => decide

structure Analysis where
  item : Item
  support : Case
  sense : Sense
  affix : Choice
  deriving DecidableEq

def analyze (w : String) : List Analysis :=
  items.flatMap fun x => senses.flatMap fun s =>
    ((derive x (required s) s).filter fun p => decide (p.2 = w)).map
      fun p => ⟨x, required s, s, p.1⟩

theorem analyze_iff (w : String) (x : Item) (c : Case) (s : Sense) (k : Choice) :
    ⟨x, c, s, k⟩ ∈ analyze w ↔ (k, w) ∈ derive x c s := by
  simp only [analyze, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨y, _, r, _, ⟨a, b⟩, ⟨hp, hw⟩, eq⟩
    cases eq
    exact hw ▸ hp
  · intro h
    obtain ⟨hc, ha, _⟩ := (derive_iff x c s k w).mp h
    subst c
    exact ⟨x, items_cover x, s, senses_cover x s k ha, (k, w), ⟨h, rfl⟩, rfl⟩

theorem replay_iff (head : Nat) (args : List Argument) (a : Argument)
    (s : Sense) (k : Choice) (w : String) :
    (.derived a k ∈ plans head args s ∧ stem a.item k = w) ↔
    (a ∈ args ∧ a.governor = head ∧
     ⟨a.item, a.support, s, k⟩ ∈ analyze w) := by
  rw [(plans_iff head args s a k).2, analyze_iff, derive_iff]
  simp only [and_assoc]

-- connects: Panini.Batch.B089 | Panini.Batch.B092 | carry_ambiguity | Exactly the two ploughs give the same proposals and spellings for the two accusative relations.
-- connects: Panini.Batch.B090 | Panini.Batch.B092 | carry_ambiguity | On equipment, the merchandise reading agrees with guarding and collides with carrying only for hala or sīra.
theorem carry_ambiguity (g : Gear) :
    let x := Item.gear g
    derive x .nom (.merchandise .gen) = derive x .acc .guard ∧
    ((derive x .acc (.carry true)).map Prod.snd =
       (derive x .acc .guard).map Prod.snd ↔ g = .hala ∨ g = .sira) ∧
    (derive x .acc (.carry true) = derive x .acc .guard ↔
       g = .hala ∨ g = .sira) := by
  cases g <;> decide

example :
    derive (.gear .ratha) .acc (.carry true) = [(.yat, "rathya")] ∧
    derive (.gear .yuga) .acc (.carry true) = [(.yat, "yugya")] ∧
    derive (.gear .prasanga) .acc (.carry true) = [(.yat, "prāsaṅgya")] ∧
    derive (.gear .yuga) .acc (.carry false) = [] ∧
    derive (.gear .hala) .acc .plough = [] ∧
    derive (.gear .sira) .gen .plough = [] ∧
    derive (.gear .sira) .nom (.merchandise .acc) = [] ∧
    derive (.vivadha false) .ins (.transport false) = [] := by decide

example :
    let arg : Argument := ⟨.eka, .acc, 2⟩
    plans 2 [{arg with governor := 3}, {arg with support := .gen}, arg] (.carry true) =
      [.phrase, .derived arg .kha, .derived arg .lukKha] := by decide

theorem plough_readings :
    analyze "hālika" = [⟨.gear .hala, .acc, .guard, .thak⟩,
      ⟨.gear .hala, .nom, .merchandise .gen, .thak⟩,
      ⟨.gear .hala, .acc, .carry true, .thak⟩] ∧
    analyze "halya" = [⟨.gear .hala, .gen, .plough, .yat⟩] := by decide

example :
    analyze "vaivadhika" = [⟨.vivadha false, .ins, .transport true, .thak⟩,
      ⟨.vivadha true, .ins, .transport true, .thak⟩] ∧
    analyze "ekadhura" = [⟨.eka, .acc, .carry true, .lukKha⟩] ∧
    analyze "halika" = [] := by decide

end Panini.Derivation.Relation
