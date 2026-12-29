import Panini.Batch.B006
import Panini.Batch.B023
import Panini.Batch.B024
import Panini.Batch.B028
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Grammar.VowelJunction
import Panini.Grammar.Paradigm

/-!
# Recovering compound order from the nominative

Two-member compounds in the ordinary register. The caller supplies stem
keys (precomposed IAST), the intended reading and any internal analyses.
Only the compound alternatives are generated. Assume loss of both inner
sup endings, no special stem edits, no accent, and short a, i, u stems
with a nonempty base before the last vowel. A stem-final diphthong is
not a short i or u. Use the ordinary masculine endings for the resulting
compound unless explicitly computing a neuter collective. The number of
an external referent is independent of the two internal members.

The Kāśikā on 2.2.30–38, including the supplementary both-orders reading
under 31 for śabda, dharma, kāma with artha. The ordinary dvandva fragment
retains B023's interpretation of conflicts and ties. Other fixed orders,
additional priority tests for chronology, weight or honour, and exceptional
ghi stems are outside this model.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.31.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.32.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.34.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.36.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.38.htm

The internal vowel outcomes and the masculine dual contacts follow
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.88.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.104.htm
The Indra–Vāyu test assumes the Vāyu exclusion from the first-member
substitution in the Kāśikā on 6.3.26. The other deity pairs are excluded.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.26.htm
-/

namespace Panini.Derivation.MemberPrecedence

open Batch
open B023 (Pair)
open Grammar

inductive Theme where
  | a | i | u
  deriving DecidableEq, Repr

def Theme.vowel : Theme → B127.V
  | .a => .a | .i => .i | .u => .u

def Theme.series : Theme → B128.Series
  | .a => .a | .i => .i | .u => .u

structure Stem where
  base : String
  theme : Theme
  deriving DecidableEq, Repr

def split? (s : String) : Option Stem :=
  match s.toList.reverse with
  | 'i' :: 'a' :: _ | 'u' :: 'a' :: _ => none
  | c :: d :: rest =>
    let base := String.mk (d :: rest).reverse
    match c with
    | 'a' => some ⟨base, .a⟩
    | 'i' => some ⟨base, .i⟩
    | 'u' => some ⟨base, .u⟩
    | _ => none
  | _ => none

/-- Only primary contact. The first member is pada-final, so a + a
gives ā here. Use only the primary branch of VowelJunction at a seam.
Opaque initial consonants concatenate directly. -/
def onset : List Char → Option (B127.V × List Char)
  | 'a' :: 'i' :: cs => some (.ai, cs) | 'a' :: 'u' :: cs => some (.au, cs)
  | 'a' :: cs => some (.a, cs) | 'ā' :: cs => some (.aa, cs)
  | 'i' :: cs => some (.i, cs) | 'ī' :: cs => some (.ii, cs)
  | 'u' :: cs => some (.u, cs) | 'ū' :: cs => some (.uu, cs)
  | 'ṛ' :: cs => some (.r, cs) | 'ṝ' :: cs => some (.rr, cs)
  | 'ḷ' :: cs => some (.l, cs)
  | 'e' :: cs => some (.e, cs) | 'o' :: cs => some (.o, cs)
  | _ => none

def stitch (x : Stem) (core : String) : String :=
  match onset core.toList with
  | none => x.base ++ x.theme.vowel.text ++ core
  | some (v, cs) => (VowelJunction.target .word x.theme.vowel v).surface x.base (String.mk cs)

theorem stitch_primary (x : Stem) (core : String) (v : B127.V) (cs : List Char)
    (h : onset core.toList = some (v, cs)) :
    (VowelJunction.primary .word x.theme.vowel v).map
      (fun r => r.surface x.base (String.mk cs)) = [stitch x core] := by
  rw [VowelJunction.primary_eq, stitch, h]
  rfl

def join? (p : Pair) : Option Stem := do
  let x ← split? p.1
  let y ← split? p.2
  return ⟨stitch x y.base, y.theme⟩

inductive Count where
  | sg | du
  deriving DecidableEq, Repr

/-- Translate just the contact strings produced by B128 in these two
masculine slots. The uncontracted a + au still requires vṛddhi. -/
def ending : List Char → List String
  | ['a','O'] => B127.alternatives (.internal .short) (.plain .au)
  | ['I'] => ["ī"] | ['U'] => ["ū"]
  | [v,'s'] => Paradigm.pause (String.mk [v,'s'])
  | _ => []

def tails (n : Count) (v : Theme) : List String :=
  let affix : B128.Sup := if n = .sg then .su else .au
  (B128.nominal v.series .short affix .masc .ordinary).flatMap ending

def tail : Count → Theme → String
  | .sg, .a => "aḥ" | .sg, .i => "iḥ" | .sg, .u => "uḥ"
  | .du, .a => "au" | .du, .i => "ī" | .du, .u => "ū"

-- coverage: 6.1.102 | realized_tail | Masculine dual au after short i or u gives the long vowel of that series.
-- coverage: 6.1.104 | realized_tail | Short a blocks the homogeneous-style dual merger before au.
-- coverage: 6.1.88 | realized_tail | Uncontracted a and au then give au in the nominative dual.
-- connects: Panini.Batch.B128 | Panini.Batch.B127 | realized_tail | Only the unmerged dual in this domain needs the second operation.
theorem realized_tail (n : Count) (v : Theme) : tails n v = [tail n v] := by
  cases n <;> cases v <;> decide

def spell (n : Count) (p : Pair) : List String :=
  (join? p).toList.flatMap fun s => (tails n s.theme).map (s.base ++ ·)

def words (n : Count) (orders : List Pair) := orders.flatMap (spell n)

theorem spell_pair (n : Count) (x y : String) (l r : Stem)
    (hx : split? x = some l) (hy : split? y = some r) :
    spell n (x,y) = [stitch l r.base ++ tail n r.theme] := by
  simp [spell, join?, hx, hy, realized_tail]

/-- Neither the input list nor a dictionary is needed to read off the
number and final stem class. -/
def readTail (w : String) : Option (Count × Theme) :=
  match w.data.reverse with
  | 'ḥ' :: 'a' :: _ => some (.sg, .a)
  | 'ḥ' :: 'i' :: _ => some (.sg, .i)
  | 'ḥ' :: 'u' :: _ => some (.sg, .u)
  | 'u' :: 'a' :: _ => some (.du, .a)
  | 'ī' :: _ => some (.du, .i)
  | 'ū' :: _ => some (.du, .u)
  | _ => none

theorem read_append (n : Count) (v : Theme) (b : String) :
    readTail (b ++ tail n v) = some (n, v) := by
  simp only [readTail, String.data_append, List.reverse_append]
  cases n <;> cases v <;> rfl

theorem read_final (n : Count) (p : Pair) (w : String) (h : w ∈ spell n p) :
    ∃ y, split? p.2 = some y ∧ readTail w = some (n, y.theme) := by
  cases hx : split? p.1 <;> cases hy : split? p.2 <;>
    simp [spell, join?, hx, hy, realized_tail] at h
  rw [h, read_append]
  simp

/-- Two different stem classes make reversal audible even if two
boundaries might be spelled the same way. -/
theorem reversal_disjoint (m n : Count) (x y w : String) (l r : Stem)
    (hx : split? x = some l) (hy : split? y = some r)
    (different : l.theme ≠ r.theme) (hw : w ∈ spell m (x,y)) :
    w ∉ spell n (y,x) := by
  intro h
  obtain ⟨u, hu, hu'⟩ := read_final _ _ _ hw
  obtain ⟨v, hv, hv'⟩ := read_final _ _ _ h
  simp [hy] at hu
  simp [hx] at hv
  subst u v
  rw [hu'] at hv'
  exact different (congrArg Prod.snd (Option.some.inj hv')).symm

/-! ## Dvandvas

Here take two masculine individuals with the distributive ca reading.
The aggregate requires separate number and gender selection below. We
use B023 for all regular orders, then add exactly the licensed orders
it would miss in the three artha pairs of 2.2.31.
-/

def extra (x y : String) : Bool :=
  decide (x ∈ ["śabda", "dharma", "kāma"] ∧ y = "artha")

def orders (c : B023.Ca) (x y : String) : List Pair :=
  if c = .itaretara then
    B023.dvandvaOrders c x y ++ [(x,y),(y,x)].filter (fun p => extra p.1 p.2)
  else []

private theorem guarded (p q : Pair) (b : Bool) :
    p ∈ (if b then [q] else []) ↔ p = q ∧ b = true := by
  cases b <;> simp

private theorem regular (x y : String) (p : Pair) :
    p ∈ B023.alternatives x y ↔
      (p = (x,y) ∨ p = (y,x)) ∧ B023.canLead p.1 p.2 = true := by
  rw [B023.alternatives, List.mem_append, guarded, guarded]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr rfl, h⟩
  · rintro ⟨rfl | rfl, h⟩
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr ⟨rfl,h⟩

-- coverage: 2.2.29 | orders_iff | Only the itaretara reading enters the two-individual masculine dual branch.
theorem orders_iff (c : B023.Ca) (x y : String) (p : Pair) :
    p ∈ orders c x y ↔ c = .itaretara ∧ (p = (x,y) ∨ p = (y,x)) ∧
      (B023.canLead p.1 p.2 = true ∨ extra p.1 p.2 = true) := by
  by_cases h : c = .itaretara
  · rw [orders, if_pos h, B023.orders_of_coordination _ _ _ (.inl h)]
    simp [regular, h, and_or_left]
  · simp [orders, h]

/-- No duplication of an already available order. Each additional
license conflicts with the ordinary computed direction. -/
theorem extra_defeats_regular (x y : String) (h : extra x y = true) :
    B023.canLead x y = false ∧ B023.canLead y x = true := by
  simp [extra] at h
  rcases h with ⟨rfl | rfl | rfl, rfl⟩ <;> decide

theorem presentation_independent (c : B023.Ca) (x y w : String) :
    w ∈ words .du (orders c x y) ↔ w ∈ words .du (orders c y x) := by
  simp only [words, List.mem_flatMap, orders_iff]
  simp only [or_comm]

/-- Given two different final classes, the sound of a proposed dual
itself selects the ordering test that has to succeed. -/
-- coverage: 2.2.32 | dual_parse | At equal count ordinary short i and u stems outrank unmarked stems in the computed precedence.
-- coverage: 2.2.33 | dual_parse | The equal-count test ranks a vowel-initial short-a stem above a ghi competitor.
-- coverage: 2.2.34 | dual_parse | Fewer vowels override the two class preferences for a regular pair.
-- connects: Panini.Batch.B023 | Panini.Batch.B128 | dual_parse | A witnessed dual with unlike final classes needs the correct orientation, independently of presentation.
theorem dual_parse (c : B023.Ca) (x y w : String) (l r : Stem)
    (hx : split? x = some l) (hy : split? y = some r) (hne : l.theme ≠ r.theme)
    (hw : w ∈ spell .du (x,y)) :
    w ∈ words .du (orders c x y) ↔
      c = .itaretara ∧
        (B023.ac x < B023.ac y ∨
         B023.ac x = B023.ac y ∧ B023.precedence y ≤ B023.precedence x) := by
  have noextra : extra x y = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    unfold extra at he
    have keys := of_decide_eq_true he
    have allA : ∀ z ∈ ["śabda", "dharma", "kāma"],
        (split? z).map Stem.theme = some .a := by decide
    have left := allA x keys.1
    have right : (split? y).map Stem.theme = some .a := by rw [keys.2]; decide
    rw [hx] at left
    rw [hy] at right
    exact hne (Option.some.inj (left.trans right.symm))
  have back := reversal_disjoint .du .du x y w l r hx hy hne hw
  have equivalent : w ∈ words .du (orders c x y) ↔ (x,y) ∈ orders c x y := by
    constructor
    · intro h
      obtain ⟨p, hp, hs⟩ := List.mem_flatMap.mp h
      rcases ((orders_iff _ _ _ _).mp hp).2.1 with rfl | rfl
      · exact hp
      · exact (back hs).elim
    · exact fun h => List.mem_flatMap.mpr ⟨(x,y), h, hw⟩
  rw [equivalent, orders_iff]
  simp [noextra, B023.canLead]

-- coverage: 2.2.31 | artha_pair | In three cited pairs both the ordinary artha-first and the exceptional artha-last dual are realized.
-- coverage: 6.1.101 | artha_pair | Only the artha-last order places the two short a vowels together, producing ā at the seam.
-- connects: Panini.Batch.B023 | Panini.Grammar.VowelJunction | artha_pair | Adding the lexical reverse order exposes a homogeneous contact absent from the sole regular order.
theorem artha_pair (x : String) (h : x ∈ ["śabda", "dharma", "kāma"]) :
    B023.dvandvaOrders .itaretara x "artha" = [("artha", x)] ∧
    orders .itaretara x "artha" = [("artha", x), (x, "artha")] ∧
    words .du (orders .itaretara x "artha") =
      ["artha" ++ String.mk x.data.dropLast ++ "au", String.mk x.data.dropLast ++ "ārthau"] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> decide

theorem priority_tests :
    words .du (orders .itaretara "gupta" "paṭu") = ["paṭuguptau"] ∧
    words .du (orders .itaretara "mṛdu" "gupta") = ["mṛduguptau"] ∧
    words .du (orders .itaretara "vāyu" "indra") = ["indravāyū"] ∧
    words .du (orders .itaretara "nyagrodha" "plakṣa") = ["plakṣanyagrodhau"] ∧
    words .du (orders .itaretara "gupta" "artha") = ["arthaguptau"] ∧
    words .du (orders .samuccaya "artha" "dharma") = [] ∧
    words .du (orders .samahara "artha" "śabda") = [] := by decide

/-! ## Why order must be computed before testing an ordered lexicon

Supply a pair of distinct masculine short-a domestic-animal terms, one
of each. B028 decides between an aggregate and an enumeration. The
former uses the ordinary neuter singular. There is no avaṅ here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
-/

def agreement (p : Pair) : List B028.Agreement :=
  B028.dvandva ⟨p.1, .domesticAnimal, .masc⟩ ⟨p.2, .domesticAnimal, .masc⟩ .oneEach

def animalsAt (c : B023.Ca) (p : Pair) : List String :=
  (agreement p).flatMap fun plan =>
    match c, plan.number, plan.gender with
    | .samahara, .singular, .neuter =>
      (join? p).toList.flatMap fun s =>
        if s.theme = .a then Paradigm.forms s.base .neuter .nom .sg else []
    | .itaretara, .dual, .masc => spell .du p
    | _, _, _ => []

def animals (c : B023.Ca) (x y : String) : List String :=
  (B023.dvandvaOrders c x y).flatMap (animalsAt c)

-- coverage: 2.4.11 | camel_donkey | Both presentations of uṣṭra and khara meet the recited collective entry after ordering.
-- coverage: 2.4.17 | camel_donkey | The forced collective gives singular neuter uṣṭrakharam, excluding the masculine dual.
-- connects: Panini.Batch.B023 | Panini.Batch.B028 | camel_donkey | Putting the vowel-initial a stem first exposes the directional agreement entry.
-- connects: Panini.Batch.B028 | Panini.Grammar.Paradigm | camel_donkey | The collective decision selects the actual neuter nominative.
theorem camel_donkey (c : B023.Ca) :
    let result := if c = .samahara then ["uṣṭrakharam"] else []
    animals c "khara" "uṣṭra" = result ∧ animals c "uṣṭra" "khara" = result := by
  cases c <;> decide

/-- A diagnostic counterfactual. Running the agreement test on the
presentation instead would admit a dual plan for the very same pair. -/
theorem premature_lookup :
    agreement ("khara","uṣṭra") = [B028.collective, ⟨.dual,.masc⟩] ∧
    (B023.dvandvaOrders .itaretara "khara" "uṣṭra").flatMap agreement =
      [B028.collective] ∧ animals .itaretara "khara" "uṣṭra" = [] := by decide

/-! ## A qualifying adjective applied to Jaimini

Supply a semantically suitable modifier and a masculine personal name
as candidates. The nominative is the citation in the licensing rule.
The two denotation lists describe possible co-reference, independently
of presentation. The seven kaḍāra members are B024's sample, with kṛṣṇa
as an ordinary control. This tests only order and inflection given the
modifier reading, without claiming a lexical survey of usage under
bahulam. The Devanāgarī keys perform the group lookup. IAST keys feed
the phonology.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.43.htm
-/

inductive Quality where
  | kadara | kana | khanja | gaura | vrddha | pingala | tanu | krsna
  deriving DecidableEq, Repr

def Quality.key : Quality → String
  | .kadara => "कडार" | .kana => "काण" | .khanja => "खञ्ज"
  | .gaura => "गौर" | .vrddha => "वृद्ध" | .pingala => "पिङ्गल"
  | .tanu => "तनु" | .krsna => "कृष्ण"

def Quality.stem : Quality → String
  | .kadara => "kaḍāra" | .kana => "kāṇa" | .khanja => "khañja"
  | .gaura => "gaura" | .vrddha => "vṛddha" | .pingala => "piṅgala"
  | .tanu => "tanu" | .krsna => "kṛṣṇa"

def ready (x y : B006.Member) : Prop :=
  x.citation = .nom ∧ y.citation ≠ .nom ∧ ∃ z, z ∈ x.referents ∧ z ∈ y.referents

def qualifier (x y : B006.Member) : Bool :=
  B006.upasarjana .priorPlacement x y && !B006.upasarjana .priorPlacement y x &&
    B006.possibleKarmadharaya .tatpurusa x y

-- coverage: 1.2.42 | ready_iff | A shared referent is necessary even when exactly the adjective claims first place.
-- coverage: 1.2.43 | ready_iff | The unique ordering claim uses the rule citation, independently of case in expansion.
theorem ready_iff (x y : B006.Member) : qualifier x y = true ↔ ready x y := by
  simp [qualifier, B006.upasarjana, B006.sharedReferent, ready, and_assoc]

def nameOrders (q : Quality) (x y : B006.Member) : List Pair :=
  if qualifier x y then
    let base := B023.dependentOrder "jaimini" q.stem .right
    let kd := B006.possibleKarmadharaya .tatpurusa x y
    (B024.compoundOrders kd q.key "जैमिनि").map
      fun p => if p.1 = "जैमिनि" then base.swap else base
  else []

-- coverage: 2.2.30 | name_orders | Even with the name presented first the sole qualifying subordinate gets the regular first position.
-- coverage: 2.2.38 | name_orders | A licensed qualifier takes a second order exactly inside the seven-member kaḍāra sample.
-- connects: Panini.Batch.B006 | Panini.Batch.B024 | name_orders | Co-reference and the unique ordering claim gate the kaḍāra lookup.
-- connects: Panini.Batch.B023 | Panini.Batch.B024 | name_orders | Apply the optional exchange to the subordinate-first pair.
theorem name_orders (q : Quality) (x y : B006.Member) (h : ready x y) :
    nameOrders q x y = (q.stem, "jaimini") ::
      (if q ∈ [.kadara,.kana,.khanja,.gaura,.vrddha,.pingala,.tanu]
       then [("jaimini", q.stem)] else []) := by
  have hk : B006.possibleKarmadharaya .tatpurusa x y = true :=
    (B006.sharedReferent _ _ _).mpr ⟨rfl, h.2.2⟩
  simp only [nameOrders, (ready_iff _ _).mpr h, if_true, hk]
  cases q <;> decide

theorem rejected_name (q : Quality) (x y : B006.Member) (h : ¬ ready x y) :
    nameOrders q x y = [] := by
  simp [nameOrders, ready_iff, h]

/-- A speaker's use of the name-first singular forces the exception.
This holds even if more than one lexical referent was supplied. -/
-- connects: Panini.Batch.B024 | Panini.Batch.B128 | name_first_iff | Use the two distinct final classes to rule out the ordinary order for every name-first pronunciation.
theorem name_first_iff (q : Quality) (x y : B006.Member) (w : String)
    (hw : w ∈ spell .sg ("jaimini", q.stem)) :
    w ∈ words .sg (nameOrders q x y) ↔ ready x y ∧ q.key ∈ B024.kadaraSample := by
  have head : split? "jaimini" = some ⟨"jaimin", .i⟩ := by decide
  let r : Stem := (split? q.stem).getD ⟨"", .a⟩
  have hr : split? q.stem = some r ∧ Theme.i ≠ r.theme := by
    unfold r
    cases q <;> decide
  have notFirst := reversal_disjoint .sg .sg _ _ _ _ _ head hr.1 hr.2 hw
  by_cases h : ready x y
  · rw [name_orders _ _ _ h, and_iff_right h]
    have key : q.key ∈ B024.kadaraSample ↔
        q ∈ [.kadara,.kana,.khanja,.gaura,.vrddha,.pingala,.tanu] := by
      cases q <;> decide
    rw [key]
    split <;> simp_all [words]
  · simp [rejected_name _ _ _ h, h, words]

/-! ## Bahuvrīhis

The two stem labels now describe a *different* referent, via a
non-nominative relation. The initial candidate can be a qualifier,
a niṣṭhā stem, or both. The partner has neither feature. No locative
member or aluk is assumed. Only āhita and agni represent 2.2.37.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
-/

structure Description where
  first : Nat
  partner : Nat
  external : Nat
  relation : B023.Vibhakti

def external (d : Description) : Prop :=
  d.external ≠ d.first ∧ d.external ≠ d.partner ∧ d.relation ≠ .nom

instance (d : Description) : Decidable (external d) := by
  unfold external
  infer_instance

def describe (d : Description) (n : Count) (x y : String)
    (q : Bool) (k : B023.Krt) : List String :=
  words n (B023.descriptionOrders
    (d.first, {stem := x, qualifier := q, suffix := k})
    (d.partner, {stem := y}) d.external d.relation)

-- coverage: 2.2.24 | describe_eq | Require a distinct external referent and non-nominative relation before any order can feed inflection.
-- coverage: 2.2.35 | describe_eq | A sole qualifier can supply the first member before a plain partner.
-- coverage: 2.2.36 | describe_eq | A niṣṭhā stem supplies that first member even without a separate qualification claim.
-- connects: Panini.Batch.B023 | Panini.Grammar.VowelJunction | describe_eq | Each surviving order gets its own boundary before the external nominative.
theorem describe_eq (d : Description) (n : Count) (x y : String)
    (q : Bool) (k : B023.Krt) :
    describe d n x y q k =
      if external d then
        if k = .kta ∧ x = "āhita" ∧ y = "agni" then spell n (x,y) ++ spell n (y,x)
        else if q = true ∨ k = .kta ∨ k = .ktavatu then spell n (x,y) else []
      else [] := by
  have gate : B023.analyze (.description [d.first,d.partner] d.external d.relation) =
      some (.bahuvrihi,.optional) ↔ external d := by
    simp [B023.external_description, external, and_assoc]
  simp only [describe, B023.descriptionOrders, gate]
  by_cases hd : external d
  · cases k <;> cases q <;> simp [hd, B023.bahuvrihiOrders, B023.firePair,
      B023.firstFeature, B023.nistha, words]
    all_goals split <;> simp_all
  · simp [hd, words]

-- coverage: 2.2.37 | reverse_description | With unlike final classes a reversed pronunciation requires the āhita-agni entry, kta and a valid external reading.
-- connects: Panini.Batch.B023 | Panini.Batch.B128 | reverse_description | Reverse member order is diagnosed by the surviving final class in either nominative.
theorem reverse_description (d : Description) (n : Count) (x y w : String)
    (q : Bool) (k : B023.Krt) (l r : Stem) (hx : split? x = some l)
    (hy : split? y = some r) (different : l.theme ≠ r.theme)
    (hw : w ∈ spell n (y,x)) :
    w ∈ describe d n x y q k ↔
      external d ∧ k = .kta ∧ x = "āhita" ∧ y = "agni" := by
  have no := reversal_disjoint n n y x w r l hy hx different.symm hw
  rw [describe_eq]
  split
  · split
    · simp_all
    · split <;> simp_all
  · simp_all

-- coverage: 6.1.77 | fire | With agni first, i becomes y before the long initial ā of āhita.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B128 | fire | The two different junctions also leave different themes for the two nominatives.
theorem fire (d : Description) (n : Count) (q : Bool) :
    describe d n "āhita" "agni" q .kta =
      if external d then
        match n with
        | .sg => ["āhitāgniḥ", "agnyāhitaḥ"]
        | .du => ["āhitāgnī", "agnyāhitau"]
      else [] := by
  rw [describe_eq]
  split
  · simp only [and_self, if_true]
    cases n <;> decide
  · rfl

private def cited (xs : List Nat) (c : B006.Vibhakti) : B006.Member := ⟨xs, c, id⟩

theorem qualifier_tests :
    words .sg (nameOrders .kadara (cited [0,1] .nom) (cited [1,2] .instr)) =
      ["kaḍārajaiminiḥ", "jaiminikaḍāraḥ"] ∧
    words .sg (nameOrders .krsna (cited [0] .nom) (cited [0] .instr)) =
      ["kṛṣṇajaiminiḥ"] ∧
    nameOrders .kadara (cited [0] .nom) (cited [1] .instr) = [] ∧
    nameOrders .kadara (cited [0] .nom) (cited [0] .nom) = [] ∧
    describe ⟨0,1,2,.gen⟩ .sg "kaḍāra" "puruṣa" true .other = ["kaḍārapuruṣaḥ"] ∧
    describe ⟨0,1,2,.gen⟩ .sg "pīta" "ambara" true .other = ["pītāmbaraḥ"] := by decide

theorem participle_tests :
    describe ⟨0,1,2,.ins⟩ .sg "bhukta" "odana" false .kta = ["bhuktaudanaḥ"] ∧
    describe ⟨0,1,2,.ins⟩ .sg "kṛta" "kaṭa" false .kta = ["kṛtakaṭaḥ"] ∧
    describe ⟨0,1,2,.gen⟩ .sg "āhita" "agni" true .other = ["āhitāgniḥ"] ∧
    describe ⟨0,1,2,.gen⟩ .sg "āhita" "agni" false .other = [] ∧
    describe ⟨0,1,1,.gen⟩ .sg "āhita" "agni" true .kta = [] ∧
    describe ⟨0,1,2,.nom⟩ .sg "āhita" "agni" true .kta = [] := by decide

end Panini.Derivation.MemberPrecedence
