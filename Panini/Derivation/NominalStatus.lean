import Panini.Derivation.Tatpurusha
import Panini.Derivation.AngaChange
import Panini.Batch.B007
import Panini.Batch.B021
import Panini.Batch.B065
import Panini.Batch.B081
import Panini.Batch.B096
import Panini.Batch.B097
import Panini.Integration.Nasal

/-!
# From a nominal analysis to an inflected result

The basic test uses a sense lexicon, with a separate key for each
homonym. Labelled kṛt and taddhita operations presuppose the relevant
construction except where we generate it below. A compound constructor
takes the *members* after any internal ending operations. Juxtaposition
and external inflection are separate, deliberately terminal operations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
-/

namespace Panini.Derivation.NominalStatus

open Batch Grammar

inductive Source where
  | basic (f : B006.Form)
  | krt (root : Nat)
  | taddhita (base : Source)
  | compound (left right : Source)
  | phrase (left right : Source)
  | inflected (base : Source)

/-- Keep lexical failure distinct from a parsed but non-nominal whole. -/
def parse (lex : B006.Lexicon) : Source → Option B007.Formation
  | .basic f => if B006.basicStem lex f then some .simple else none
  | .krt r => if r ∈ lex.rootKeys then some (.krt .root) else none
  | .taddhita x => (parse lex x).map .taddhita
  | .compound x y => return .compound (← parse lex x) (← parse lex y)
  | .phrase x y => return .phrase (← parse lex x) (← parse lex y)
  | .inflected x => (parse lex x).map .inflected

def nominal (lex : B006.Lexicon) (x : Source) :=
  (parse lex x).any B007.isStem

def Admitted (l : B006.Lexicon) : Source → Prop
  | .basic f => ∃ k s, f = .simple k ∧ (k, s) ∈ l.senses ∧ k ∉ l.rootKeys
  | .krt r => r ∈ l.rootKeys
  | .taddhita x => Admitted l x
  | .compound x y => Admitted l x ∧ Admitted l y
  | .inflected _ | .phrase _ _ => False

-- coverage: 1.2.45 | nominal_iff | A basic leaf requires a nonroot lexeme and a denotation. Neither an affix nor an unanalysed suffix-final form suffices.
-- coverage: 1.2.46 | nominal_iff | Closure under licensed kṛt on known roots, taddhita and compound formation throughout the tree, excluding phrases and inflections.
-- connects: Panini.Batch.B006 | Panini.Batch.B007 | nominal_iff | Exact lexical and structural conditions for the designation at any nesting depth.
theorem nominal_iff (l : B006.Lexicon) (x : Source) : nominal l x = true ↔ Admitted l x := by
  induction x with
  | basic f =>
    rw [Admitted, ← B006.basicStem_iff]
    unfold nominal
    rw [parse]
    cases B006.basicStem l f <;> simp [B007.isStem]
  | krt r =>
    by_cases h : r ∈ l.rootKeys <;> simp [nominal, parse, Admitted, h, B007.isStem]
  | taddhita y ih =>
    rw [Admitted, ← ih]
    unfold nominal
    rw [parse]
    cases parse l y <;> rfl
  | compound y z hy hz =>
    rw [Admitted, ← hy, ← hz]
    unfold nominal
    rw [parse]
    cases parse l y <;> cases parse l z <;> simp [B007.isStem]
  | phrase y z =>
    simp only [nominal, parse, Admitted]
    cases parse l y <;> cases parse l z <;> simp [B007.isStem]
  | inflected y =>
    simp only [nominal, parse, Admitted]
    cases parse l y <;> simp [B007.isStem]

/-- Retain the resolved vowel as a grammatical component so that a
subsequent operation can inspect it without reanalysing the spelling. -/
structure Stem where
  front : String
  last : B007.Vowel
  deriving Repr, DecidableEq

def Stem.text (s : Stem) := s.front ++ s.last.text

def finish (l : B006.Lexicon) (x : Source) (g : B007.Gender) (sub : Bool)
    (e : B007.Loss) (initial : String) (m : B007.FinalMember) : Option Stem := do
  let d ← parse l x
  if B007.isStem d then
    some ⟨initial ++ m.body, B007.resolveFinal d g sub e m⟩
  else none

theorem finish_domain (l : B006.Lexicon) (x : Source) (g : B007.Gender) (sub : Bool)
    (e : B007.Loss) (p : String) (m : B007.FinalMember) :
    (finish l x g sub e p m).isSome = true ↔ Admitted l x := by
  rw [← nominal_iff]
  unfold finish nominal
  cases parse l x with
  | none => rfl
  | some d => cases h : B007.isStem d <;> simp [h]

/-- The surfaces displayed below are non-address nominatives at pause.
These two masculine classes are the entire scope of this projection. -/
def nominatives (s : Stem) (n : B063.Count) : List String :=
  match s.last with
  | .a => Paradigm.forms s.front .masc .nom n
  | .i => AngaChange.decline s.front .masc n
  | _ => []

def lexicon : B006.Lexicon := ⟨[0], [(0, 10), (1, 11), (2, 12)]⟩

def pair := Source.compound (.basic (.simple 1)) (.basic (.simple 2))

theorem lexical_controls :
    nominal lexicon (.basic (.simple 0)) = false ∧
    nominal lexicon (.basic (.suffixed (.simple 0) [.audible .t])) = false ∧
    nominal lexicon (.taddhita (.compound (.basic (.simple 1)) (.krt 0))) = true ∧
    nominal lexicon (.taddhita (.compound (.basic (.simple 3)) (.krt 0))) = false ∧
    nominal lexicon (.taddhita (.inflected pair)) = false ∧
    nominal lexicon (.phrase (.krt 0) pair) = false := by decide

/-!
## An invariant case without inversion

For each construction the two simple lexical keys 1 and 2 refer to
its analysed members. The third key 0 is a root control. We take the
members and their relevant feminine suffix analysis as supplied. In
particular the pre-final material already includes niṣ- or nir- before
these towns and rāja- in the genitive compound.

Kāśikā and Nyāsa on 1.2.44 and 48 give the contrast. Use B006's
nominative citation for the left member as the ordering cue. We make
no independent decision about the different analyses of nis discussed
in the Nyāsa. The town is cited by pañcamyā, an instrumental, while its
expansion has ablative. Exclude the special cases such as ardhapippalī
and the īyas bahuvrīhi prohibition.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.48.htm
-/

abbrev Expansion := B006.Vibhakti → B006.Vibhakti

def left (f : Expansion) : B006.Member := ⟨[1], .nom, f⟩
def right (f : Expansion) : B006.Member := ⟨[2], .instr, f⟩

def first (l r : B006.Member) (a b : String) : Option B023.Pair :=
  match B006.upasarjana .priorPlacement l r, B006.upasarjana .priorPlacement r l with
  | true, false => some (B023.dependentOrder a b .left)
  | false, true => some (B023.dependentOrder a b .right)
  | _, _ => none

def subordinate (f g : Expansion) := B006.upasarjana .other (right g) (left f)

-- coverage: 1.2.44 | fixed_iff | A non-nominatively cited second member qualifies for non-ordering effects exactly when its expansion is invariant and its partner varies.
theorem fixed_iff (f g : Expansion) :
    subordinate f g = true ↔
      (∀ i j, g i = g j) ∧ ¬ (∀ i j, f i = f j) := by
  simp [subordinate, B006.upasarjana, left, right, B006.fixedCase_iff,
    ← Bool.not_eq_true]

inductive Town where
  | kausambi | varanasi
  deriving DecidableEq

def Town.pre : Town → String
  | .kausambi => "niṣ"
  | .varanasi => "nir"

def Town.body : Town → String
  | .kausambi => "kauśāmb"
  | .varanasi => "vārāṇas"

def townStem (t : Town) (f g : Expansion) : Option Stem := do
  let (a, b) ← first (left f) (right g) t.pre t.body
  finish lexicon pair .masculine (subordinate f g) .none a (.femI b)

-- coverage: 1.2.48 | town_rule | The fixed-case test changes the final feminine ī to i in the two departure compounds, without fronting the town.
-- connects: Panini.Batch.B006 | Panini.Batch.B007 | town_rule | Order and final shortening read distinct uses of the same member analysis.
-- connects: Panini.Batch.B006 | Panini.Batch.B023 | town_rule | Citation determines placement even when the other member has invariant expansion case.
theorem town_rule (t : Town) (f g : Expansion) :
    first (left f) (right g) t.pre t.body = some (t.pre, t.body) ∧
    (townStem t f g = some ⟨t.pre ++ t.body, .i⟩ ↔
      (∀ i j, g i = g j) ∧ ¬ (∀ i j, f i = f j)) := by
  have ho : first (left f) (right g) t.pre t.body = some (t.pre, t.body) := by
    cases t <;> rfl
  refine ⟨ho, ?_⟩
  rw [← fixed_iff, townStem, ho]
  cases subordinate f g <;> simp [finish, lexicon, pair, parse, B006.basicStem,
    B007.isStem, B007.resolveFinal, B007.FinalMember.body, B007.FinalMember.vowel,
    B007.Vowel.short]

def depart (t : Town) (n : B063.Count) :=
  (townStem t id (fun _ => .abl)).toList.flatMap (fun s => nominatives s n)

-- connects: Panini.Batch.B007 | Panini.Derivation.AngaChange | town_declension | Shortening routes the town compound into short-i inflection, including the plural guṇa branch.
theorem town_declension (t : Town) (n : B063.Count) :
    depart t n = [t.pre ++ t.body ++ AngaChange.surfaceEnding n] := by
  have ht := (town_rule t id (fun _ => .abl)).2.mpr
    ⟨fun _ _ => rfl, fun h => by have := h .nom .acc; contradiction⟩
  rw [depart, ht]
  simp [nominatives, (AngaChange.nominatives _ .masc n).2.2.2.2.2]

/-- For the control, take the two actual branches of the genitive
analysis. Report a *single nominal stem* only on the joined branch. -/
def princess :=
  (Tatpurusha.derive (Tatpurusha.sample "rājan" "kumārī") .possessor).map fun r =>
    let tree := if r.members.isSome then pair
      else Source.phrase (.basic (.simple 1)) (.basic (.simple 2))
    let sub := B006.upasarjana .other Tatpurusha.headMember (Tatpurusha.dependentMember .gen)
    (finish lexicon tree .feminine sub .none "rāja" (.femI "kumār")).map Stem.text

-- connects: Panini.Derivation.Tatpurusha | Panini.Batch.B007 | town_controls | The ordinary possessive head varies in case and keeps ī. The separate phrase fails the single-stem test.
theorem town_controls :
    depart .kausambi .sg = ["niṣkauśāmbiḥ"] ∧
    depart .varanasi .pl = ["nirvārāṇasayaḥ"] ∧
    princess = [none, some "rājakumārī"] ∧
    townStem .kausambi (fun _ => .nom) (fun _ => .abl) =
      some ⟨"niṣkauśāmb", .longI⟩ := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-!
## What neuter shortening feeds

Project just the num operation of an ordinary vowel-final neuter
without competing stem or ending rules. We stop before lengthening,
retroflexion and the realization of the ending. The ai and au of
ati-rai and ati-nau are single segments. The examples in the Kāśikā
contrast these compounds with an already inflected kāṇḍe.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.73.htm
-/

def phone : B007.Vowel → B163.Phone
  | .a => .listed .a | .i => .listed .i | .u => .listed .u
  | .longA => .aa | .longI => .ii | .longU => .uu
  | .e => .listed .e | .ai => .listed .ai | .o => .listed .o | .au => .listed .au

def neuter (l : B006.Lexicon) (x : Source) (front : B163.Stem) (v : B007.Vowel) :=
  finish l x .neuter false .none "" (.bare (Integration.Nasal.spell front) v)

def nasal (l : B006.Lexicon) (x : Source) (front : B163.Stem) (v : B007.Vowel)
    (e : B163.Ending) : List B163.Form :=
  (neuter l x front v).toList.flatMap fun s => B163.neuterBase (front ++ [phone s.last]) e

-- coverage: 1.2.47 | neuter_iff | Final shortening is total on lexically admitted ordinary vowel-final neuter stems in the stated inventory.
theorem neuter_iff (l : B006.Lexicon) (x : Source) (front : B163.Stem)
    (v : B007.Vowel) (s : Stem) :
    neuter l x front v = some s ↔ Admitted l x ∧
      s = ⟨Integration.Nasal.spell front, v.short⟩ := by
  rw [← nominal_iff]
  unfold neuter finish nominal
  cases parse l x with
  | none => simp
  | some d =>
    cases h : B007.isStem d <;> simp [h, B007.resolveFinal, B007.FinalMember.body,
      B007.FinalMember.vowel] <;> exact eq_comm

-- coverage: 7.1.73 | feeds_num | Both ai and au, and the other represented non-a vowels, supply ik after shortening. Recover all triggering positions of the B163 sample.
-- connects: Panini.Batch.B007 | Panini.Batch.B163 | feeds_num | The resolved vowel determines the neuter num output.
theorem feeds_num (l : B006.Lexicon) (x : Source) (front : B163.Stem) (v : B007.Vowel)
    (e : B163.Ending) (hv : v ≠ .a) (ha : v ≠ .longA) (h : Admitted l x) :
    nasal l x front v e =
      if e ∈ [B163.Ending.au, .auT, .jas, .shas, .taa, .ne, .os] then
        B163.one (front ++ [phone v.short, .listed .n])
      else B163.one (front ++ [phone v.short]) := by
  have hi : (phone v.short).base ∈ decode .i 2 := by
    cases v <;> first | contradiction | decide
  rw [nasal, (neuter_iff l x front v _).mpr ⟨h, rfl⟩]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact B163.ik_paradigm front _ hi e

theorem no_early_test :
    let r : B163.Stem := [.listed .a, .listed .t, .listed .i, .listed .r]
    let n : B163.Stem := [.listed .a, .listed .t, .listed .i, .listed .n]
    (neuter lexicon pair r .ai).map Stem.text = some "atiri" ∧
    (neuter lexicon pair n .au).map Stem.text = some "atinu" ∧
    B163.neuterBase (r ++ [phone .ai]) .au = B163.one (r ++ [phone .ai]) ∧
    nasal lexicon pair r .ai .au = B163.one (r ++ [.listed .i, .listed .n]) ∧
    nasal lexicon pair n .au .bhis = B163.one (n ++ [.listed .u]) ∧
    finish lexicon (.inflected (.basic (.simple 1))) .neuter false .none ""
      (.bare "kāṇḍ" .e) = none := by decide

/-!
## Bought with a specified number of items

The supplied numeral is the compound stem, e.g. pañca. The two loci
identify the referent of the numeral and that of the price noun. We
consider fresh taddhita-meaning compounds only. The purchase price
denotes ordinary items, not measuring units or the bare numeral itself.
Nyāsa on 1.2.49–50 identifies the lost affix as ṭhak. In these examples
subordination for 1.2.49 is *semantic*. The price qualifies the object
bought. Both price members have instrumental in the expansion. Applying
the fixed-case test against one another would miss this operation.

Use the Kāśikā's pañcaśaṣkula with final a. For goṇī take the receptacle
of 4.1.42. For sūcī we explicitly adopt the Kāśikā's limited yogavibhāga,
beyond the scope of B007. No further word is added by analogy. A named
result is recorded at the blocking test only, without attempting to
form or interpret such a name. No general blocked alternative is licensed.
The pages for 2.1.51–52 are indexed one lower on this site.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.28.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.37.htm
-/

inductive UnitWord where
  | cake | bag (sense : B065.Sense) | needle
  deriving DecidableEq

def UnitWord.body : UnitWord → String
  | .cake => "śaṣkul" | .bag _ => "goṇ" | .needle => "sūc"

/-- Supply the feminine analysis of the two fixed lexical entries.
For the ambiguous noun obtain its ṅīṣ from the actual sense pairing. -/
def UnitWord.readable : UnitWord → Bool
  | .cake | .needle => true
  | .bag s => "goṇī" ∈ B065.stems (B065.lexical42 "goṇ" s)

-- coverage: 4.1.42 | price_lexeme | Only the receptacle analysis of goṇa in the paired ṅīṣ list supplies the bag used as price here.
theorem price_lexeme (u : UnitWord) :
    u.readable = true ↔ u = .cake ∨ u = .bag .receptacle ∨ u = .needle := by
  cases u with
  | bag s => cases s <;> decide
  | _ => decide

structure Purchase where
  numeral : String
  unit : UnitWord
  firstRef : Nat := 1
  lastRef : Nat := 1
  source : B097.Vibhakti := .ins
  role : B097.PurchaseRole := .price
  name : Bool := false

def pricePair (q : Purchase) :=
  B021.directionNumber .taddhita (B021.word q.numeral q.firstRef)
    (B021.word (q.unit.body ++ "ī") q.lastRef)

def candidates (q : Purchase) : List B096.Affix :=
  if (pricePair q).map B021.Analysis.dvigu = some true ∧
      q.unit.readable ∧ q.source = B097.governed (.purchase q.role) ∧
      q.role = .price then B096.heading 37 .ordinary else []

def Licensed (q : Purchase) : Prop :=
  (q.numeral ∈ B021.numerals ∧ q.firstRef = q.lastRef) ∧
  (q.unit = .cake ∨ q.unit = .bag .receptacle ∨ q.unit = .needle) ∧
  q.source = .ins ∧ q.role = .price

-- coverage: 2.1.51 | candidate_iff | For taddhita-meaning numeral compounds the two internal terms must share their referent.
-- coverage: 2.1.52 | candidate_iff | Only a dvigu reaches the prices here, excluding a direction word even when the pair can be formed.
-- coverage: 5.1.19 | candidate_iff | In the three ordinary item readings the proposed price suffix is ṭhak before deletion.
-- coverage: 5.1.37 | candidate_iff | Only an instrumental price licenses the purchase, excluding the buyer and the implement.
-- connects: Panini.Batch.B021 | Panini.Batch.B096 | candidate_iff | The dvigu result gates the inherited price proposal.
-- connects: Panini.Batch.B065 | Panini.Batch.B097 | candidate_iff | Combine the feminine receptacle reading with the case and role of the price.
theorem candidate_iff (q : Purchase) (a : B096.Affix) :
    a ∈ candidates q ↔ Licensed q ∧ a = .thak := by
  have hh : B096.heading 37 .ordinary = [.thak] := rfl
  simp only [candidates, pricePair, B021.dvigu_iff, B021.word, price_lexeme,
    B097.governed, Licensed, hh]
  simp

/-- General 5.1.28 for a newly formed dvigu without the lexical
exceptions of 5.1.29ff. Keep the original affix for each path. -/
def fresh (named : Bool) (prior : List B096.Affix) :=
  prior.map fun a => (a, if named then B007.Loss.none else B007.Loss.taddhitaLuk)

def visible (p : B096.Affix × B007.Loss) :=
  if p.2 = .taddhitaLuk then none else some p.1

/-- B096 coalesces identical zero outcomes. Compare visible choices
by membership so the loss of two different inputs is handled too. -/
-- coverage: 5.1.28 | zero_agrees | Extension of the non-name deletion to ordinary items agrees on the two plain deletion environments of B096 for arbitrary proposals.
-- connects: Panini.Batch.B096 | Panini.Batch.B007 | zero_agrees | Recover the projected visible choices from records retaining each original affix and type of loss.
theorem zero_agrees (p : B096.First) (named : Bool) (prior : List B096.Affix)
    (m : B096.FinalMember) (h : m = .kamsa ∨ m = .surpa) (a : Option B096.Affix) :
    a ∈ (fresh named prior).map visible ↔
      a ∈ B096.compound (.fresh p) named m prior := by
  rcases h with rfl | rfl <;> cases named <;> cases prior <;>
    simp [fresh, visible, B096.compound, Function.comp_def] <;>
    exact fun _ _ h => h.symm

def plans (q : Purchase) := fresh q.name (candidates q)

/-- The needle is explicitly the extra case of short i in this
reading. For every other word inspect the actual B007 result. -/
def unitStem (u : UnitWord) (p : String) : Option Stem := do
  let s ← finish lexicon (.taddhita pair) .masculine true .taddhitaLuk p (.femI u.body)
  return if u = .needle then {s with last := .i} else s

def purchases (q : Purchase) : List Stem :=
  (plans q).filterMap fun plan =>
    if plan.2 = .taddhitaLuk then unitStem q.unit q.numeral else none

def ending : UnitWord → B007.Vowel
  | .cake => .a
  | .bag _ | .needle => .i

theorem plan_iff (q : Purchase) (a : B096.Affix) (e : B007.Loss) :
    (a, e) ∈ plans q ↔ Licensed q ∧ a = .thak ∧
      e = (if q.name then .none else .taddhitaLuk) := by
  simp [plans, fresh, candidate_iff, and_assoc]
  exact fun _ => and_congr eq_comm eq_comm

theorem unit_rule (u : UnitWord) (p : String) :
    unitStem u p = some ⟨p ++ u.body, ending u⟩ := by
  cases u <;> rfl

-- coverage: 1.2.49 | purchase_iff | Under the computed price luk the subordinate śaṣkulī loses its feminine suffix and exposes thematic a.
-- coverage: 1.2.50 | purchase_iff | Goṇī keeps short i instead. Include only sūcī by the stated yogavibhāga, with no extension to the cake.
-- connects: Panini.Batch.B021 | Panini.Batch.B007 | purchase_iff | Invert the dvigu, purchase proposal, name restriction, taddhita loss and final resolution in one statement.
theorem purchase_iff (q : Purchase) (s : Stem) :
    s ∈ purchases q ↔ Licensed q ∧ q.name = false ∧
      s = ⟨q.numeral ++ q.unit.body, ending q.unit⟩ := by
  rw [purchases, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, e⟩, hp, hs⟩
    obtain ⟨hq, rfl, rfl⟩ := (plan_iff q a e).mp hp
    cases hn : q.name <;> simp [hn, unit_rule] at hs
    exact ⟨hq, rfl, hs.symm⟩
  · rintro ⟨hq, hn, rfl⟩
    exact ⟨(.thak, .taddhitaLuk), (plan_iff q _ _).mpr ⟨hq, rfl, by simp [hn]⟩,
      unit_rule q.unit q.numeral⟩

def sale (q : Purchase) (n : B063.Count) :=
  (purchases q).flatMap (fun s => nominatives s n)

def aTail : B063.Count → String
  | .sg => "aḥ" | .du => "au" | .pl => "āḥ"

def tail (u : UnitWord) (n : B063.Count) : String :=
  match u with
  | .cake => aTail n
  | _ => AngaChange.surfaceEnding n

theorem nominative_unit (p : String) (u : UnitWord) (n : B063.Count) :
    nominatives ⟨p, ending u⟩ n = [p ++ tail u n] := by
  cases u with
  | cake =>
    unfold nominatives
    simp only [ending, Paradigm.forms]
    cases Integration.Retroflex.nasalAfter p == 'R' <;> cases n <;> rfl
  | bag _ | needle => exact (AngaChange.nominatives p .masc n).2.2.2.2.2

-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | sale_iff | The exposed short a selects the masculine a-stem nominative endings after purchase derivation.
-- connects: Panini.Batch.B007 | Panini.Derivation.AngaChange | sale_iff | The exceptional short i selects iḥ, ī or ayaḥ on the same three nominative requests.
theorem sale_iff (q : Purchase) (n : B063.Count) (w : String) :
    w ∈ sale q n ↔ Licensed q ∧ q.name = false ∧
      w = q.numeral ++ q.unit.body ++ tail q.unit n := by
  rw [sale, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hw⟩
    obtain ⟨hq, hn, rfl⟩ := (purchase_iff q s).mp hs
    rw [nominative_unit, List.mem_singleton] at hw
    exact ⟨hq, hn, hw⟩
  · rintro ⟨hq, hn, rfl⟩
    refine ⟨_, (purchase_iff q _).mpr ⟨hq, hn, rfl⟩, ?_⟩
    rw [nominative_unit]
    exact List.mem_singleton_self _

def quote (w : String) (u : UnitWord) : Purchase := {numeral := w, unit := u}

/-- Recover only the expressed price, its item and the number of the
object purchased. Referential indices are deliberately omitted. -/
abbrev Reading := String × UnitWord × B063.Count

def catalog : List (Reading × String) :=
  B021.numerals.flatMap fun a =>
    [UnitWord.cake, .bag .receptacle, .needle].flatMap fun u =>
      [B063.Count.sg, .du, .pl].flatMap fun n =>
        (sale (quote a u) n).map (fun w => ((a, u, n), w))

def analyze (w : String) : Option Reading :=
  (catalog.find? fun r => r.2 == w).map Prod.fst

theorem unambiguous :
    catalog.length = 27 ∧ (catalog.map Prod.snd).Nodup ∧
    ∀ r ∈ catalog, analyze r.2 = some r.1 := by decide

theorem analyze_iff (w a : String) (u : UnitWord) (n : B063.Count) :
    analyze w = some (a, u, n) ↔ w ∈ sale (quote a u) n := by
  constructor
  · intro h
    unfold analyze at h
    obtain ⟨⟨⟨b, v, m⟩, z⟩, hx, he⟩ := Option.map_eq_some'.mp h
    have hw := List.find?_some hx
    have hm := List.mem_of_find?_eq_some hx
    obtain ⟨a', _, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨u', _, hu⟩ := List.mem_flatMap.mp hr
    obtain ⟨n', _, hn⟩ := List.mem_flatMap.mp hu
    obtain ⟨w', hit, eq⟩ := List.mem_map.mp hn
    simp only [Prod.mk.injEq, beq_iff_eq] at he hw eq
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := eq
    exact hw ▸ hit
  · intro h
    have ha := (sale_iff _ _ _ |>.mp h).1
    apply unambiguous.2.2 ((a, u, n), w)
    refine List.mem_flatMap.mpr ⟨a, ha.1.1, List.mem_flatMap.mpr ⟨u, ?_,
      List.mem_flatMap.mpr ⟨n, ?_, List.mem_map.mpr ⟨w, h, rfl⟩⟩⟩⟩
    · simpa using ha.2.1
    · cases n <;> decide

theorem analysis_controls :
    analyze "pañcagoṇayaḥ" = some ("pañca", .bag .receptacle, .pl) ∧
    analyze "pañcagoṇaḥ" = none ∧ analyze "pañcaśaṣkuliḥ" = none := by decide

theorem purchase_controls :
    let bag := quote "pañca" (.bag .receptacle)
    sale bag .sg = ["pañcagoṇiḥ"] ∧
    sale bag .pl = ["pañcagoṇayaḥ"] ∧
    sale (quote "pañca" .cake) .sg = ["pañcaśaṣkulaḥ"] ∧
    sale (quote "daśa" .needle) .du = ["daśasūcī"] ∧
    plans {bag with name := true} = [(.thak, .none)] ∧
    purchases {bag with name := true} = [] ∧
    plans {bag with firstRef := 3} = [] ∧ plans {bag with numeral := "pūrva"} = [] ∧
    plans {bag with unit := .bag .vessel} = [] ∧ plans {bag with role := .buyer} = [] ∧
    plans {bag with source := .gen} = [] := by decide

/-!
## An independent optional taddhita deletion

Use the masculine 'born under' reading at the indicated star time.
Phalgunī and Anurādhā exemplify obligatory luk. For Rohiṇī the
Kāśikā explicitly has both rohiṇa and rauhiṇa. A fresh feminine
suffix on the person born, other star readings, and accent are outside
this projection. Preserve the identity of the original aṇ in the plan.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.37.htm
-/

inductive Star where
  | phalguni | anuradha | rohini
  deriving DecidableEq

def Star.finalMember : Star → B007.FinalMember
  | .phalguni => .femI "phalgun"
  | .anuradha => .femA "anurādh"
  | .rohini => .femI "rohiṇ"

def Star.key (s : Star) := s.finalMember.body ++ s.finalMember.vowel.text

def birthTree := Source.taddhita (.basic (.simple 1))

/-- On the erased path rederive the final from the feminine suffix.
Only the overt path uses the already graded B081 realization. -/
def bornStem (s : Star) (p : B081.Plan) : Option Stem := do
  if p.base ≠ s.key ∨ p.suffix ≠ .«aṇ» then none else
  match B081.visible p with
  | none => finish lexicon birthTree .masculine true .taddhitaLuk "" s.finalMember
  | some _ =>
    let w ← B081.stem? p
    let b ← Integration.Retroflex.base? w
    finish lexicon birthTree .masculine false .none "" (.bare b .a)

def births (c : B081.SupportingCase) (s : Star) : List (B081.Plan × Stem) :=
  (B081.derive c (.born false) s.key).filterMap fun p => (bornStem s p).map (p, ·)

-- coverage: 4.3.34 | birth_agreement | Phalgunī and Anurādhā supply only the erased aṇ plan and a masculine a-stem.
-- coverage: 4.3.37 | birth_agreement | The two Rohiṇī plans survive separately, preserving the ungraded and graded branches.
-- connects: Panini.Batch.B081 | Panini.Batch.B007 | birth_agreement | Recomputing the elided path by the subordinate feminine rule gives exactly the earlier birth stems in order.
theorem birth_agreement (s : Star) :
    (births .locative s).map (fun r => some r.2.text) = B081.stems (.born false) s.key ∧
    (births .locative s).map Prod.fst = B081.derive .locative (.born false) s.key ∧
    births .other s = [] := by
  cases s <;> decide

def birthForms (c : B081.SupportingCase) (s : Star) (n : B063.Count) :=
  (births c s).flatMap fun r => (nominatives r.2 n).map (r.1.luk, ·)

theorem birth_iff (c : B081.SupportingCase) (s : Star) (n : B063.Count)
    (erased : Bool) (w : String) :
    (erased, w) ∈ birthForms c s n ↔ c = .locative ∧
      ((erased = true ∧ w = s.finalMember.body ++ aTail n) ∨
       (s = .rohini ∧ erased = false ∧ w = "rauhiṇ" ++ aTail n)) := by
  have cells : birthForms c s n =
      if c = .locative then
        [(true, s.finalMember.body ++ aTail n)] ++
          (if s = .rohini then [(false, "rauhiṇ" ++ aTail n)] else [])
      else [] := by
    cases c <;> cases s <;> cases n <;> decide
  rw [cells]
  cases c <;> cases s <;> simp

theorem alternative_controls :
    birthForms .locative .rohini .sg = [(true, "rohiṇaḥ"), (false, "rauhiṇaḥ")] ∧
    birthForms .locative .phalguni .sg = [(true, "phalgunaḥ")] ∧
    birthForms .locative .anuradha .sg = [(true, "anurādhaḥ")] ∧
    B007.resolveFinal (.taddhita .simple) .masculine true .taddhitaLup
      (.femI "phalgun") ≠ .a := by decide

end Panini.Derivation.NominalStatus
