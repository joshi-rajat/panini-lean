import Panini.Batch.B022
import Panini.Batch.B096
import Panini.Batch.B097
import Panini.Batch.B158
import Panini.Batch.B171
import Panini.Batch.B172
import Panini.Batch.B173
import Panini.Elision
import Panini.Fruit

/-!
# Prices, elision and the site of taddhita vṛddhi

The speaker elects a derivative for a single neuter thing bought for
the indicated price, in ordinary speech, with no conventional name.
The price is one measure, half a measure, one niṣka or a fresh dvigu
of two or three niṣkas or śāṇas. The numeral compounds are supplied as
such. For a half measure the part analysis is checked separately.
The case is that of the price in the paraphrase. The output case is
the nominative singular of the thing bought. No accent is transcribed.

Strings use SLP1. In particular R is ṇ, W is ṭh, D is dh, q is ḍ,
Y is ñ, E is ai and O is au. All final members here end in short a,
and no member junction needs sandhi. On this domain the simple ending
of the resulting neuter singular uses the same letters in IAST and SLP1.

Examples and contrasts in the Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.2.htm
* https://sanskritvidya.com/panini/5/1/20
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.28.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.30.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.36.htm
  (both 5.1.35 and 5.1.36)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.1.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.63.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.26.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.27.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
The commentary on 5.1.30 and 5.1.36 also explains the 7.3.17 contrast.
-/

namespace Panini.Derivation.TaddhitaGrade

open Batch Elision
open B097 (Vibhakti PurchaseRole)

inductive Volume where
  | drona | kudava | prastha
  deriving DecidableEq, Repr

def Volume.stem : Volume → String
  | .drona => "droRa"
  | .kudava => "kuqava"
  | .prastha => "prasTa"

inductive Numeral where
  | two | three
  deriving DecidableEq, Repr

def Numeral.stem : Numeral → String
  | .two => "dvi"
  | .three => "tri"

def Numeral.first : Numeral → B096.First
  | .two => .dvi
  | .three => .tri

def Numeral.count : Numeral → B097.Count
  | .two => .dvi
  | .three => .tri

inductive Weight where
  | niska | sana
  deriving DecidableEq, Repr

def Weight.stem : Weight → String
  | .niska => "nizka"
  | .sana => "SARa"

def Weight.member : Weight → B096.FinalMember
  | .niska => .niska
  | .sana => .sana

inductive Price where
  | niska
  | one (v : Volume)
  | half (v : Volume)
  | counted (n : Numeral) (w : Weight)
  deriving DecidableEq, Repr

def Price.members : Price → String × String
  | .niska => ("", "nizka")
  | .one v => ("", v.stem)
  | .half v => ("arDa", v.stem)
  | .counted n w => (n.stem, w.stem)

def Price.source : Price → B096.Base
  | .niska => .niskadi .niska false
  | .counted _ .niska => .niskadi .niska true
  | .one .drona => .niskadi .drona false
  | .half .drona => .niskadi .drona true
  | _ => .general .measure

def prior (p : Price) := B096.select {} p.source

def through35 (p : Price) : List (Option B096.Affix) :=
  match p with
  | .counted n w => B096.compound (.fresh n.first) false w.member (prior p)
  | _ => (prior p).map some

inductive Operation where
  | thak | thanj | an | yat | lukThanj
  deriving DecidableEq, Repr

def decode? : Option B096.Affix → Option Operation
  | some .thak => some .thak
  | some .thanj => some .thanj
  | some .yat => some .yat
  | none => some .lukThanj
  | _ => none

def Operation.outcome : Operation → B097.Outcome
  | .thak => .overt .Wak
  | .thanj => .overt .WaY
  | .an => .overt .aR
  | .yat => .overt .yat
  | .lukThanj => .luk .WaY

/-- Add just the new aṇ branch. Reverse the two older śāṇa alternatives
to follow B097's order, then check exact agreement of the resulting list. -/
def options (p : Price) : List Operation :=
  let earlier := (through35 p).filterMap decode?
  match p with
  | .counted n .sana =>
    if .overt .aR ∈ B097.weight n.count Weight.sana.stem then
      .an :: earlier.reverse
    else earlier
  | _ => earlier

def select (p : Price) (c : Vibhakti) (r : PurchaseRole) : List Operation :=
  if c = B097.governed (.purchase r) ∧ r = .price then options p else []

-- coverage: 5.1.18 | inherited | The ordinary measure ṭhañ is retained on both half and single kuḍava and prastha.
-- coverage: 5.1.19 | inherited | These two simple measures fall outside the inner ṭhak default.
-- coverage: 5.1.20 | inherited | On niṣka and droṇa the ṭhak exception holds only on the simple word.
theorem inherited (v : Volume) (n : Numeral) :
    prior .niska = [.thak] ∧ prior (.counted n .niska) = [.thanj] ∧
    prior (.one v) = (if v = .drona then [.thak] else [.thanj]) ∧
    prior (.half v) = [.thanj] := by
  cases v <;> cases n <;> decide

-- coverage: 5.1.28 | counted | Both non-name dvigus have a luk path for the earlier ṭhañ.
-- coverage: 5.1.30 | counted | Dvi and tri both permit the overt ṭhañ on niṣka.
-- coverage: 5.1.35 | counted | Before adding aṇ on śāṇa, yat remains alongside luk of ṭhañ.
-- coverage: 5.1.36 | counted | The additional aṇ is present only on the two śāṇa inputs.
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | counted | Resolve the earlier optional luk and yat before adding the new śāṇa alternative.
theorem counted (n : Numeral) :
    through35 (.counted n .niska) = [none, some .thanj] ∧
    through35 (.counted n .sana) = [none, some .yat] ∧
    options (.counted n .niska) = [.lukThanj, .thanj] ∧
    options (.counted n .sana) = [.an, .yat, .lukThanj] := by
  cases n <;> decide

-- coverage: 5.1.37 | agreement | Instrumental price alone licenses the purchase derivative, rejecting buyer and instrument.
-- connects: Panini.Batch.B096 | Panini.Batch.B097 | agreement | Exact identity and order of affix outcomes on all shared inputs, including wrong-case controls.
theorem agreement (c : Vibhakti) (r : PurchaseRole) (n : Numeral) :
    (select .niska c r).map Operation.outcome =
      B097.derive c (.purchase r) (.word "nizka") ∧
    (select (.one .prastha) c r).map Operation.outcome =
      B097.derive c (.purchase r) (.word "prasTa") ∧
    (select (.counted n .sana) c r).map Operation.outcome =
      B097.derive c (.purchase r) (.dvigu n.count "SARa") := by
  cases c <;> cases r <;> cases n <;> decide

theorem selection (p : Price) (c : Vibhakti) (r : PurchaseRole) :
    select p c r = (if c = .ins ∧ r = .price then options p else []) ∧
    (options p).length = (through35 p).length +
      (match p with | .counted _ .sana => 1 | _ => 0) := by
  refine ⟨rfl, ?_⟩
  cases p with
  | one v | half v => cases v <;> decide
  | niska => decide
  | counted n w => cases n <;> cases w <;> decide

/-! ## An affix may have a recoverable identity but no effect on the base -/

/-- Store the citation as label and the marker-free phones as form.
The two ṭha affixes have the same overt phones before 7.3.50. -/
def Operation.term : Operation → Term String
  | .thak => ⟨"Wak", ⟨.«ṭh», [.a]⟩⟩
  | .thanj | .lukThanj => ⟨"WaY", ⟨.«ṭh», [.a]⟩⟩
  | .an => ⟨"aR", ⟨.a, []⟩⟩
  | .yat => ⟨"yat", ⟨.y, [.a]⟩⟩

def Operation.slot (a : Operation) : Slot String :=
  if a = .lukThanj then .elided (.named .luk) a.term else .overt a.term

def Operation.active (a : Operation) := (a.slot.condition .anga).getD ""

def Operation.nominal (a : Operation) : B172.Nominal :=
  match a.active with
  | "WaY" => .WaY
  | "Wak" => .Wak
  | "aR" => .aR
  | _ => .unmarked

-- coverage: 1.1.63 | grade_trigger | Luk of ṭhañ leaves the original label but removes the grade trigger on the base.
-- connects: Panini.Elision | Panini.Batch.B171 | grade_trigger | Pass the label visible to an aṅga test to the marked-suffix predicate.
-- connects: Panini.Batch.B171 | Panini.Batch.B172 | grade_trigger | String markers and the nominal suffix inventory agree on the five purchase outcomes.
theorem grade_trigger (a : Operation) :
    a.slot.condition .other = some a.term.label ∧
    (a.slot.condition .anga = none ↔ a = .lukThanj) ∧
    (B171.marked a.active = true ↔ a.nominal ≠ .unmarked) ∧
    (a.nominal = .unmarked ↔ a = .lukThanj ∨ a = .yat) := by
  cases a <;> decide

def grades (p : Price) (a : Operation) : List (String × String) :=
  let (l, r) := p.members
  match p with
  | .counted _ _ => [B171.compound l r a.active]
  | .half _ => B172.pairs ⟨l, r, .measure⟩ a.nominal
  | _ => [(l, if B171.marked a.active then B171.grade r else r)]

def branches (p : Price) (c : Vibhakti) (r : PurchaseRole) :=
  (select p c r).flatMap fun a => (grades p a).map (a, ·)

-- coverage: 7.3.10 | numeral_grades | Among marked numeral compounds the niṣka branch shifts vṛddhi to the second member.
-- coverage: 7.3.17 | numeral_grades | Śāṇa is the exception and aṇ grades the numeral. Neither yat nor luk conditions grade.
-- connects: Panini.Batch.B096 | Panini.Batch.B171 | numeral_grades | The retained niṣka ṭhañ and its silent alternative feed distinct grades.
-- connects: Panini.Batch.B097 | Panini.Batch.B171 | numeral_grades | Only the added śāṇa aṇ triggers grade and the exception directs it to dvi or tri.
theorem numeral_grades (n : Numeral) :
    branches (.counted n .niska) .ins .price =
      [(.lukThanj, n.stem, "nizka"), (.thanj, n.stem, "nEzka")] ∧
    branches (.counted n .sana) .ins .price =
      [(.an, B171.grade n.stem, "SARa"), (.yat, n.stem, "SARa"),
       (.lukThanj, n.stem, "SARa")] ∧ B171.grade n.stem ≠ n.stem := by
  cases n <;> decide

theorem half_pairs (v : Volume) :
    grades (.half v) .thanj =
      if v.stem.toList.find? B172.vowel = some 'a' then
        [("arDa", v.stem), ("ArDa", v.stem)]
      else [("arDa", String.mk (B172.gradeFirst v.stem.toList)),
            ("ArDa", String.mk (B172.gradeFirst v.stem.toList))] :=
  B172.measure_options v.stem .WaY (by decide) (by cases v <;> decide)

/-- B022 uses an IAST lexical key for the half and is indifferent to
the spelling of the whole. We pass the SLP1 key of the supplied measure. -/
def halfInput (v : Volume) (g : B022.Gender) (owner count whole : Nat) : List Price :=
  (B022.partOrders "ardha" g owner count (B022.basic v.stem whole)).filterMap
    fun (l, r) => if l = "ardha" ∧ r = v.stem then some (.half v) else none

-- coverage: 2.2.2 | half_input | Only neuter ardha bound to one matching whole licenses this part-first compound.
theorem half_input (v : Volume) (g : B022.Gender) (owner count whole : Nat) :
    halfInput v g owner count whole =
      if owner = whole ∧ count = 1 ∧ g = .neuter then [.half v] else [] := by
  have hr : "ardha" ∉ B022.regions := by decide
  have hf : "ardha" ∉ B022.fractions := by decide
  by_cases h : owner = whole ∧ count = 1
  · simp [halfInput, B022.partOrders, B022.basic, hr, hf, h.1, h.2]
    split <;> simp
  · simp [halfInput, B022.partOrders, B022.basic, h, ← and_assoc]

def second (v : Volume) : String :=
  if v.stem.toList.find? B172.vowel = some 'a' then v.stem else B171.grade v.stem

-- coverage: 7.3.26 | half_grades | In a successful half-measure input the first member ardha can be graded or remain short.
-- coverage: 7.3.27 | half_grades | Only prastha among the three measures begins with the blocking short a.
-- connects: Panini.Batch.B022 | Panini.Batch.B172 | half_grades | Only a valid half compound proceeds to the two admissible grades.
-- connects: Panini.Batch.B096 | Panini.Batch.B172 | half_grades | The compound measure affix supplies the actual marker for the two-member grade.
theorem half_grades (v : Volume) (g : B022.Gender) (owner count whole : Nat) :
    ((halfInput v g owner count whole).flatMap (fun p => branches p .ins .price) =
      if owner = whole ∧ count = 1 ∧ g = .neuter then
        [(.thanj, "arDa", second v), (.thanj, "ArDa", second v)]
      else []) ∧
    (second v = v.stem ↔ v = .prastha) := by
  rw [half_input]
  constructor
  · split
    · cases v <;> rfl
    · rfl
  · cases v <;> decide

/-! ## The actual suffix after deletion or grade

The input to 7.3.50 is the intact a-final member. Only afterwards
does 6.4.148 drop the last vowel of the bha before a vowel or y.
An elided affix supplies neither an overt phone nor a bha operation.
-/

private def slp? : Sound → Option Char
  | .«ṭh» => some 'W'
  | .a => some 'a'
  | .y => some 'y'
  | _ => none

def Operation.visible (a : Operation) := a.slot.surface.filterMap slp?

def overt (s : String) (a : Operation) := B173.thaSuffix s "" a.visible

def attach (s : String) (a : Operation) : String :=
  let phones := overt s a
  let bha := phones.head?.any (fun c => B158.vowel c || c == 'y')
  String.mk ((if bha then B158.aiEdit (.tad .other) s.data else s.data) ++ phones)

-- coverage: 7.3.50 | after_a | Ṭhak and ṭhañ both give ika at the intact short-a boundary, even before later loss of a.
-- connects: Panini.Elision | Panini.Batch.B173 | after_a | The replacement only sees surviving phones. All such phones have an SLP1 representation.
theorem after_a (xs : List Char) (a : Operation) :
    a.visible.length = a.slot.surface.length ∧
    overt (String.mk (xs ++ ['a'])) a = match a with
      | .thak | .thanj => ['i','k','a']
      | .an => ['a']
      | .yat => ['y','a']
      | .lukThanj => [] := by
  constructor
  · cases a <;> rfl
  · cases a <;> first | exact B173.defaultIk xs ['a'] | rfl

/-- The two distinct ṭha affixes yield the same exponent. Aṇ and luk
of ṭhañ also agree at this boundary *after* the choice of grade. -/
def Operation.ending : Operation → String
  | .thak | .thanj => "ika"
  | .an | .lukThanj => "a"
  | .yat => "ya"

-- coverage: 6.4.148 | attach_exact | Final a falls before the surviving a, ya, ika and remains intact under luk.
-- connects: Panini.Batch.B173 | Panini.Batch.B158 | attach_exact | Compute the initial replacement before testing for final-vowel deletion at any short-a boundary.
theorem attach_exact (xs : List Char) (a : Operation) :
    attach (String.mk (xs ++ ['a'])) a = String.mk xs ++ a.ending := by
  have he := (B158.ai_loss xs 'a' (by decide) .other).1
  simp only [attach, (after_a xs a).2, he]
  cases a <;> try rfl
  change String.mk ((xs ++ ['a']) ++ []) = _
  rw [List.append_nil]
  rfl

abbrev Branch := Operation × String × String

def stage (t : Branch) := t.2.1 ++ t.2.2

def stem (t : Branch) : String := attach (stage t) t.1

/-- The first letters are opaque to the direct singular operation. -/
def word (t : Branch) : String :=
  Fruit.form (String.mk (stem t).data.dropLast) .singular

def derive (p : Price) (c : Vibhakti) (r : PurchaseRole) : List String :=
  (branches p c r).map word

theorem end_a (p : Price) : ∀ t ∈ branches p .ins .price, (stage t).data.getLast? = some 'a' := by
  cases p with
  | one v | half v => cases v <;> decide
  | niska => decide
  | counted n w => cases n <;> cases w <;> decide

private theorem short_tail (xs : List Char) (a : Operation) :
    let s := attach (String.mk (xs ++ ['a'])) a
    s.data.getLast? = some 'a' ∧
      Fruit.form (String.mk s.data.dropLast) .singular = s ++ "m" := by
  rw [attach_exact]
  have hi : "ika".data = ['i','k','a'] := rfl
  have hy : "ya".data = ['y','a'] := rfl
  have ha : "a".data = ['a'] := rfl
  have hf (s : String) : Fruit.form s .singular = s ++ "am" := rfl
  cases a <;> simp [Operation.ending, String.data_append, hi, hy, ha, hf] <;>
    apply String.ext <;> simp only [String.data_append, List.append_assoc] <;> rfl

-- coverage: 7.1.24 | neuter | The complete set of price derivatives reaches the short-a neuter singular branch.
-- coverage: 6.1.107 | neuter | The final stem vowel survives when combining with am in this singular.
-- connects: Panini.Batch.B173 | Panini.Fruit | neuter | After the ṭha substitution and final-vowel loss every licensed stem has the exact singular continuation m.
theorem neuter {p : Price} {t : Branch} {c : Vibhakti} {r : PurchaseRole}
    (h : t ∈ branches p c r) :
    (stem t).data.getLast? = some 'a' ∧ word t = stem t ++ "m" := by
  have ht : t ∈ branches p .ins .price := by
    rw [branches, (selection p c r).1] at h
    split at h
    · exact h
    · contradiction
  have he := end_a p t ht
  obtain ⟨xs, hx⟩ := List.getLast?_eq_some_iff.mp he
  have decomp : stage t = String.mk (xs ++ ['a']) := String.ext hx
  unfold word stem
  rw [decomp]
  exact short_tail _ _

/-! ## Recover the price, suffix operation and graded members -/

def prices : List Price :=
  [.niska] ++ [Volume.drona, .kudava, .prastha].flatMap (fun v => [.one v, .half v]) ++
    [Numeral.two, .three].flatMap (fun n => [.counted n .niska, .counted n .sana])

def histories (c : Vibhakti) (r : PurchaseRole) : List (Price × Branch) :=
  prices.flatMap fun p => (branches p c r).map (p, ·)

def analyze (c : Vibhakti) (r : PurchaseRole) (w : String) : List (Price × Branch) :=
  (histories c r).filter fun h => word h.2 == w

theorem prices_complete (p : Price) : p ∈ prices := by
  cases p with
  | one v | half v => cases v <;> decide
  | niska => decide
  | counted n w => cases n <;> cases w <;> decide

theorem history_iff (p : Price) (c : Vibhakti) (r : PurchaseRole) (t : Branch) :
    (p, t) ∈ histories c r ↔ t ∈ branches p c r := by
  simp [histories, prices_complete]

theorem histories_scope (c : Vibhakti) (r : PurchaseRole) :
    histories c r =
      if c = .ins ∧ r = .price then histories .ins .price else [] := by
  split
  · rename_i h
    rw [h.1, h.2]
  · rename_i h
    simp [histories, branches, (selection _ c r).1, h]

-- connects: Panini.Batch.B171 | Panini.Batch.B172 | forms_distinct | The numeral and half-measure grade alternatives give different words across the complete purchase inventory.
theorem forms_distinct (c : Vibhakti) (r : PurchaseRole) :
    let words := (histories c r).map (word ∘ Prod.snd)
    words.Nodup ∧ words.length = if c = .ins ∧ r = .price then 20 else 0 := by
  rw [histories_scope]
  split <;> decide +kernel

private theorem extract {α : Type} {xs : List α} {f : α → String} {x : α}
    (h : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => f y == f x) = [x] := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hm
    · rw [List.filter_cons_of_pos (by simp)]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro b hb e
      exact hn (List.mem_map.mpr ⟨b, hb, eq_of_beq e⟩)
    · rw [List.filter_cons_of_neg, ih ht hm]
      intro e
      exact hn (List.mem_map.mpr ⟨x, hm, (eq_of_beq e).symm⟩)

/-- In particular, aṇ and luk are distinguishable from the word even
though they produce the same final sequence on a given graded input. -/
theorem recover_iff (p : Price) (c : Vibhakti) (r : PurchaseRole) (t : Branch) (w : String) :
    analyze c r w = [(p,t)] ↔ t ∈ branches p c r ∧ word t = w := by
  constructor
  · intro h
    have hm : (p,t) ∈ analyze c r w := by simp [h]
    simpa [analyze, history_iff] using hm
  · rintro ⟨ht, rfl⟩
    exact extract (xs := histories c r) (f := word ∘ Prod.snd) (x := (p,t))
      (forms_distinct c r).1 ((history_iff p c r t).mpr ht)

theorem inverse_iff (p : Price) (c : Vibhakti) (r : PurchaseRole) (w : String) :
    w ∈ derive p c r ↔ ∃ t, analyze c r w = [(p,t)] := by
  simp only [derive, List.mem_map, recover_iff]

theorem rejected_iff (c : Vibhakti) (r : PurchaseRole) (w : String) :
    analyze c r w = [] ↔ ∀ p, w ∉ derive p c r := by
  constructor
  · intro h p hm
    obtain ⟨_, he⟩ := (inverse_iff ..).mp hm
    rw [he] at h
    contradiction
  · intro h
    apply List.filter_eq_nil_iff.mpr
    rintro ⟨p, t⟩ ht e
    exact h p (List.mem_map.mpr ⟨t, (history_iff ..).mp ht, eq_of_beq e⟩)

theorem purchase_examples :
    derive .niska .ins .price = ["nEzkikam"] ∧
    derive (.counted .two .niska) .ins .price = ["dvinizkam", "dvinEzkikam"] ∧
    derive (.counted .three .sana) .ins .price = ["trESARam", "triSARyam", "triSARam"] ∧
    derive (.one .drona) .ins .price = ["drORikam"] ∧
    derive (.half .drona) .ins .price = ["arDadrORikam", "ArDadrORikam"] ∧
    derive (.half .kudava) .ins .price = ["arDakOqavikam", "ArDakOqavikam"] ∧
    derive (.half .prastha) .ins .price = ["arDaprasTikam", "ArDaprasTikam"] := by
  decide +kernel

theorem inverse_examples :
    analyze .ins .price "dvinizkam" = [(.counted .two .niska, .lukThanj, "dvi", "nizka")] ∧
    analyze .ins .price "dvESARam" = [(.counted .two .sana, .an, "dvE", "SARa")] ∧
    analyze .ins .price "arDaprasTikam" = [(.half .prastha, .thanj, "arDa", "prasTa")] ∧
    analyze .ins .price "dvEnizkikam" = [] ∧
    analyze .ins .price "arDaprAsTikam" = [] ∧
    analyze .ins .buyer "nEzkikam" = [] ∧
    analyze .gen .price "nEzkikam" = [] := by
  simp only [recover_iff]
  repeat' first | apply And.intro | decide +kernel

end Panini.Derivation.TaddhitaGrade
