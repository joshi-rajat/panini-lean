import Panini.Context
import Panini.Batch.B003
import Panini.Batch.B004
import Panini.Batch.B061
import Panini.Batch.B063
import Panini.Batch.B074
import Panini.Batch.B170
import Panini.Batch.B183
import Panini.Grammar.VowelJunction

/-!
# Reading positions and references in actual operations

The rule numbers follow the project's sūtrapāṭha. The Kāśikā supplies
the example families below. In particular the order contrasts for
1.1.66 and 1.1.67 involve different units, a sound and a pada.
Inputs identify the rule and its grammatical roles in advance.

## Ṭi and upadhā

For the middle endings use B061's IAST characters. The attested endings
here have one character per vowel and consonants in the coda are simple.
The more general string result describes the local cut only. For the
penult, use SLP1, including single-character aspirates. Use B170's vowel
inventory, which omits vocalic ḷ. Assume an ordinary consonant-final
base, no blocking and no taddhita or special root rule.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.65.htm
* https://avg-sanskrit.org/sutras/3-4-79.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
-/

namespace Panini.Derivation.Metarules

open Panini.Batch

/-- Retain the prefix before ṭi. Reject a domain without a vowel. -/
def replaceTi (xs : List Char) : Option (List Char) :=
  (Context.ti? B061.isVowel xs).map fun part =>
    xs.take (xs.length - part.length) ++ ['e']

-- coverage: 1.1.64 | ti_cut | The suffix computed from the last vowel gives exactly the default e replacement, with explicit failure when no vowel exists.
-- connects: Panini.Context | Panini.Batch.B061 | ti_cut | Removing exactly the designated suffix agrees with scanning the coda right to left on every vowel-bearing input.
theorem ti_cut (xs : List Char) :
    replaceTi xs = if xs.any B061.isVowel then some (B061.replaceTi xs) else none := by
  unfold replaceTi
  cases h : Context.ti? B061.isVowel xs with
  | none =>
    have ha : xs.any B061.isVowel = false := by
      simpa [List.any_eq_false] using Context.ti_none_iff.mp h
    simp [ha]
  | some part =>
    obtain ⟨pre, v, post, rfl, rfl, hv, hc⟩ := Context.ti_iff.mp h
    simp [B061.tiReplacement pre post v hv hc, hv]

-- coverage: 3.4.79 | middle_cut | The ṭi reading predicts the complete default ṭit middle result, excluding thās and the two special perfect slots.
theorem middle_cut (l : B061.Lakara) (c : B061.Slot) (ht : l.tit = true)
    (hs : c ≠ .madSg) (hp : l = .lit → c ≠ .praSg ∧ c ≠ .praPl) :
    (replaceTi (B061.basic .atmane c).text.toList).map (fun cs => B061.plain (String.mk cs)) =
      some (B061.middle l c) := by
  have hv : (B061.basic .atmane c).text.toList.any B061.isVowel = true := by
    cases c <;> decide
  rw [ti_cut, hv, if_pos rfl, B061.defaultMiddle l c ht hs hp]
  rfl

theorem ti_controls :
    replaceTi "ātām".toList = some "āte".toList ∧
    replaceTi "dhvam".toList = some "dhve".toList ∧
    replaceTi "st".toList = none ∧
    replaceTi "thās".toList ≠ some (B061.middle .lat .madSg).text.toList := by decide

-- coverage: 1.1.65 | penult_change | A single a immediately before the final consonant is necessary and sufficient with ñit or ṇit.
-- coverage: 7.2.116 | penult_change | On ordinary consonant-final bases no earlier short a can independently trigger the right-edge vṛddhi.
-- connects: Panini.Context | Panini.Batch.B170 | penult_change | The independent penult locator characterizes the actual change under the four marker choices.
theorem penult_change (xs : List Char) (c : Char) (hc : B170.vocalic c = false)
    (m : B170.Marker) :
    B170.strengthen (.ordinary m) (xs ++ [c]) ≠ xs ++ [c] ↔
      Context.upadha? (xs ++ [c]) = some 'a' ∧ (m = .nyit ∨ m = .nit) := by
  rw [Context.upadha?, List.dropLast_concat, ← List.head?_reverse]
  cases hx : xs.reverse with
  | nil =>
    have he : xs = [] := by simpa using congrArg List.reverse hx
    subst xs
    cases m <;> simp [B170.strengthen, B170.Marker.isNasal, B170.atRight, hc]
  | cons v rest =>
    have he : xs = rest.reverse ++ [v] := by simpa using congrArg List.reverse hx
    subst xs
    cases m <;> by_cases h : v = 'a' <;>
      simp [B170.strengthen, B170.Marker.isNasal, B170.atRight, hc, h]

/-!
### Two independent SLP1 scans

Here the alphabet of B004 includes vocalic ḷ. A consonant on this
inventory is also outside the smaller vowel test of B170.
-/

private theorem scan_none (xs : List Char) (h : ∀ x ∈ xs, B004.vowel x = false) :
    B004.scanTi xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    simp [B004.scanTi, h.1, ih h.2]

-- connects: Panini.Context | Panini.Batch.B004 | ti_agreement | The recursive suffix and reverse scan agree for all strings, including vowel-free domains.
theorem ti_agreement (xs : List Char) : B004.ti xs = Context.ti? B004.vowel xs := by
  cases h : Context.ti? B004.vowel xs with
  | none =>
    have hs : ∀ x ∈ xs.reverse, B004.vowel x = false := by
      simpa using Context.ti_none_iff.mp h
    simp [B004.ti, scan_none _ hs]
  | some part =>
    obtain ⟨pre, v, post, rfl, rfl, hv, hc⟩ := Context.ti_iff.mp h
    have hs : ∀ x ∈ post.reverse, B004.vowel x = false := by simpa using hc
    simp [B004.ti, B004.scanTi_coda _ v hv post.reverse hs]

-- coverage: 1.1.64 | ti_penult | For a consonant-final string a two-sound ṭi occurs precisely when its penult is a vowel.
-- coverage: 1.1.65 | ti_penult | The first of those two sounds is the unique penult, with no restriction on earlier clusters or vowels.
theorem ti_penult (xs : List Char) (v c : Char) (hc : B004.vowel c = false) :
    B004.ti (xs ++ [c]) = some [v, c] ↔
      Context.upadha? (xs ++ [c]) = some v ∧ B004.vowel v = true := by
  rw [ti_agreement, Context.ti_iff]
  constructor
  · rintro ⟨pre, a, post, he, hp, hv, _⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj hp
    exact ⟨Context.upadha_iff.mpr ⟨pre, c, he⟩, hv⟩
  · rintro ⟨hu, hv⟩
    rw [Context.upadha?, List.dropLast_concat] at hu
    obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hu
    exact ⟨pre, v, [c], by simp, rfl, hv, by simp [hc]⟩

-- connects: Panini.Batch.B004 | Panini.Batch.B170 | strengthening_window | Under the ordinary marker test an a-initial ṭi of length two predicts precisely the consonant-final change.
theorem strengthening_window (xs : List Char) (c : Char) (hc : B004.vowel c = false)
    (m : B170.Marker) :
    B170.strengthen (.ordinary m) (xs ++ [c]) ≠ xs ++ [c] ↔
      B004.ti (xs ++ [c]) = some ['a', c] ∧ (m = .nyit ∨ m = .nit) := by
  have hv : B170.vocalic c = false := by
    have sub : ∀ v ∈ "aAiIuUfFeEoO".toList, B004.vowel v = true := by decide
    apply Bool.eq_false_iff.mpr
    intro ht
    exact Bool.noConfusion (hc.symm.trans (sub c (List.contains_iff_mem.mp ht)))
  rw [penult_change _ _ hv, ti_penult _ _ _ hc]
  simp [show B004.vowel 'a' = true by decide]

/-!
## Locative aci

In ordinary continuous speech, examine one word boundary before
the sound at index i + 1. A consonant is a genuine sound outside ac.
An empty list means there is no vowel junction here. At a vowel
junction return the primary operation of VowelJunction, before its
optional hiatus and without pragṛhya or special lexical overrides.
We follow its ṛ–ḷ savarṇa convention.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

open B127 (V)
open GradeAgreement (toInitial)
open Grammar.VowelJunction (Result primary target primary_eq)

inductive Segment where
  | vowel (v : V)
  | consonant (phoneme : Sound) (h : phoneme ∉ decode .a 4)
  deriving DecidableEq

def Segment.base : Segment → Sound
  | .vowel v => (toInitial v).base
  | .consonant phoneme _ => phoneme

def ac (s : Segment) := Context.denotes (Context.pratyahara .a .C 4) s.base

theorem ac_exact (s : Segment) : ac s = true ↔ ∃ v, s = .vowel v := by
  unfold ac
  rw [Context.resolved_iff (by decide)]
  cases s with
  | consonant _ h => simp [Segment.base, h]
  | vowel v =>
    simp only [Segment.vowel.injEq, exists_eq', iff_true]
    cases v <;> decide

def contact (xs : List Segment) (i : Nat) : List Result :=
  match Context.target? .locative ac xs (i + 1), xs[i + 1]? with
  | some (.vowel x), some (.vowel y) => primary .word x y
  | _, _ => []

-- coverage: 1.1.66 | contact_iff | A locative vowel trigger can affect only the immediately preceding vowel in this sandhi operation.
-- connects: Panini.Context | Panini.Grammar.VowelJunction | contact_iff | The locative selector followed by the primary junction computes exactly the local pair table at arbitrary indices.
theorem contact_iff (xs : List Segment) (i : Nat) (r : Result) :
    r ∈ contact xs i ↔ ∃ x y,
      xs[i]? = some (.vowel x) ∧ xs[i+1]? = some (.vowel y) ∧ r = target .word x y := by
  constructor
  · unfold contact
    split
    · rename_i x y ht hy
      intro h
      exact ⟨x, y, (Context.locative_iff.mp ht).1, hy, by simpa [primary_eq] using h⟩
    · simp
  · rintro ⟨x, y, hx, hy, rfl⟩
    have ht : Context.target? .locative ac xs (i+1) = some (.vowel x) :=
      Context.locative_iff.mpr ⟨hx, .vowel y, hy, (ac_exact _).mpr ⟨y, rfl⟩⟩
    simp [contact, ht, hy, primary_eq]

theorem yan_pair (x y : V) :
    (target .word x y).operation = .yan ↔
      Initial.ik (toInitial x) = true ∧
      Initial.savarnaWithVarttika (toInitial x).base (toInitial y).base = false := by
  cases x <;> cases y <;> decide

-- coverage: 6.1.77 | yan_iff | The primary glide arises exactly from adjacent ik and a dissimilar vowel, with vocalic liquids treated as a family.
-- connects: Panini.Context | Panini.Initial | yan_iff | The locative boundary and independent phonetic classes together characterize glide production.
-- connects: Panini.Grammar.VowelJunction | Panini.Initial | yan_iff | The operation tag distinguishes glide from merger at every ordinary vowel pair.
theorem yan_iff (xs : List Segment) (i : Nat) :
    (∃ r ∈ contact xs i, r.operation = .yan) ↔
    ∃ x y, xs[i]? = some (.vowel x) ∧ xs[i+1]? = some (.vowel y) ∧
      Initial.ik (toInitial x) = true ∧
      Initial.savarnaWithVarttika (toInitial x).base (toInitial y).base = false := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := (contact_iff xs i r).mp hr
    exact ⟨x, y, hx, hy, (yan_pair x y).mp h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨_, (contact_iff xs i _).mpr ⟨x, y, hx, hy, rfl⟩, (yan_pair x y).mpr h⟩

theorem blocked (xs : List Segment) (i : Nat) (phoneme : Sound) (h : phoneme ∉ decode .a 4)
    (hs : xs[i+1]? = some (.consonant phoneme h)) :
    contact xs i = [] ∧ contact xs (i+1) = [] := by
  constructor <;> apply List.eq_nil_iff_forall_not_mem.mpr <;>
    intro r <;> simp [contact_iff, hs]

theorem boundary_examples :
    (contact [.vowel .i, .vowel .u] 0).map (fun r => r.surface "dadh" "daka") =
      ["dadhyudaka"] ∧
    (contact [.vowel .u, .vowel .i] 0).map (fun r => r.surface "madh" "dam") =
      ["madhvidam"] ∧
    contact [.vowel .i, .consonant .t (by decide), .vowel .a] 1 = [] ∧
    contact [.vowel .i, .vowel .ii] 0 = [⟨.lengthen, "ī"⟩] := by decide

/-!
## Ablative atiṅaḥ

Use effective padas in reading order, after any transparent words have
been handled. There is no pāda break, linked particle or special sense.
The candidate verb at i + 1 has a separately supplied tense and pitch
contour. B183 takes the history in nearest-first order.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.29.htm
-/

def ating : Context.Reference B183.Pada := .term fun p => decide (p ≠ .finite)

def treatment (xs : List B183.Pada) (i : Nat) (t : B183.Tense) : B183.Treatment :=
  if t ≠ .lut ∧ Context.target? .ablative (Context.denotes ating) xs i = some .finite
  then .lower else .retain

-- coverage: 1.1.67 | next_word | An ablative nonfinite condition points forward by exactly one effective pada in ordinary verb accent.
-- coverage: 8.1.28 | next_word | Noninitial verbs in an unlinked neutral frame lower after a nonfinite pada, subject to the luṭ exception.
-- coverage: 8.1.29 | next_word | Luṭ keeps its contour even at an otherwise eligible target.
-- connects: Panini.Context | Panini.Batch.B183 | next_word | The ablative target operation in reading order agrees with the nearest-first accent rule on the entire preceding history.
theorem next_word (xs : List B183.Pada) (i : Nat) (t : B183.Tense)
    (hf : xs[i+1]? = some .finite) :
    B183.select (B183.unlinked (xs.take (i+1)).reverse) (.finite t) = treatment xs i t := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hf
  have hi : i < xs.length := by omega
  rw [List.take_succ_eq_append_getElem hi, List.reverse_append, treatment, Context.target?,
    List.getElem?_eq_getElem hi, hf]
  cases t <;> cases xs[i] <;> rfl

/-- If the underlying word was already low there is no audible effect. -/
theorem pitch_changes (xs : List B183.Pada) (i : Nat) (t : B183.Tense)
    (hf : xs[i+1]? = some .finite) (pitch : B183.Contour) :
    B183.outcomes (B183.unlinked (xs.take (i+1)).reverse) (.finite t) pitch ≠ [pitch] ↔
      t ≠ .lut ∧ (∃ p, xs[i]? = some p ∧ p ≠ .finite) ∧ B183.nighata pitch ≠ pitch := by
  rw [B183.outcomes, next_word xs i t hf]
  have ha : Context.target? .ablative (Context.denotes ating) xs i = some .finite ↔
      ∃ p, xs[i]? = some p ∧ p ≠ .finite := by
    simp [Context.ablative_iff, hf, Context.denotes, ating]
  unfold treatment
  split
  · rename_i h
    simp [B183.realize, h.1, ha.mp h.2]
  · rename_i h
    rw [ha] at h
    simp [B183.realize, ← and_assoc, h]

theorem order_controls (pre post : List B183.Pada) :
    treatment (pre ++ .ordinary :: .finite :: post) pre.length .other = .lower ∧
    treatment (pre ++ .finite :: .ordinary :: post) pre.length .other = .retain ∧
    treatment (pre ++ .ordinary :: .finite :: .finite :: post) (pre.length + 1) .other =
      .retain := by
  simp [treatment, Context.ablative_iff, Context.denotes, ating,
    show pre.length + 1 - pre.length = 1 by omega,
    show pre.length + 1 + 1 - pre.length = 2 by omega,
    List.getElem?_append_right (show pre.length ≤ pre.length + 1 by omega),
    List.getElem?_append_right (show pre.length ≤ pre.length + 1 + 1 by omega)]

/-!
## Literal mention and technical reference

In the deity relation the Kāśikā on 1.1.68 contrasts agni with other
words for fire. We use the normalized stem and the case of the source
in the paraphrase. The number of agner ḍhak is 4.2.33 in the pinned text.
The identity test compares the same sequence of characters on both sides,
without conversion between scripts. The controls below use IAST.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.33.htm
-/

-- connects: Panini.Context | Panini.Batch.B004 | literal_agreement | Every unmarked citation denotes exactly the original string.
theorem literal_agreement (cited w : String) :
    B004.refers (.literal cited) (B004.bare w) = Context.denotes (.form cited) w := by
  apply Bool.eq_iff_iff.mpr
  rw [Context.form_iff, B004.refers, beq_iff_eq]
  constructor
  · intro h
    let erase : B004.UnitSound → Char
      | .said c | .marked c => c
    have he := congrArg (fun cs => String.mk (cs.map erase)) h
    cases w
    cases cited
    simpa [B004.bare, List.map_map, Function.comp_def, erase] using he
  · rintro rfl
    rfl

theorem dhak_only (w : String) :
    B074.Affix.Dhak ∈ B074.deityAffixes w ↔ Context.denotes (.form "agni") w = true := by
  rw [Context.form_iff]
  by_cases h : w = "agni"
  · subst w
    decide
  have ht : B074.Affix.Dhak ∉ B074.temporalBhava w := by
    unfold B074.temporalBhava
    repeat' first | split | simp
  unfold B074.deityAffixes
  split
  · simp [h, ht]
  · split <;> simp [h]

-- coverage: 1.1.68 | agni_iff | The lexical condition on the deity derivative tests agni itself independently of its referent.
-- coverage: 4.2.33 | agni_iff | Exactly the nominative agni source in the deity paraphrase yields ḍhak with āgneya.
-- connects: Panini.Context | Panini.Batch.B074 | agni_iff | Literal reference determines the lexeme for the attested ḍhak derivative and excludes any synonym with a different spelling.
theorem agni_iff (w out : String) (c : B074.SourceCase) :
    (B074.Affix.Dhak, out) ∈ B074.derive c .deity w ↔
      c = .nom ∧ Context.denotes (.form "agni") w = true ∧ out = "āgneya" := by
  cases c with
  | nom =>
    constructor
    · intro hm
      have ha := List.mem_map_of_mem (f := Prod.fst) hm
      rw [B074.affixes_preserved] at ha
      have hw := (dhak_only w).mp ha
      obtain rfl := Context.form_iff.mp hw
      rw [B074.agni_deity.1] at hm
      exact ⟨rfl, hw, congrArg Prod.snd (List.mem_singleton.mp hm)⟩
    · rintro ⟨_, hw, rfl⟩
      rw [Context.form_iff.mp hw]
      decide
  | _ => simp [B074.derive, B074.license]

-- connects: Panini.Batch.B004 | Panini.Batch.B074 | same_referent | Equal referents cannot predict ḍhak when their literal forms differ.
theorem same_referent {α : Type} (meaning : String → α) (synonym : String)
    (he : meaning synonym = meaning "agni")
    (hd : B004.refers (.literal "agni") (B004.bare synonym) = false) :
    ¬ ∃ f : α → Bool, ∀ w, f (meaning w) = true ↔
      (B074.Affix.Dhak, "āgneya") ∈ B074.derive .nom .deity w := by
  rintro ⟨f, h⟩
  have yes := (h "agni").mpr (by decide)
  rw [← he, h, agni_iff, ← literal_agreement, hd] at yes
  exact Bool.noConfusion yes.2.1

theorem lexical_controls :
    B074.derive .nom .deity "agni" = [(.Dhak, "āgneya")] ∧
    B074.derive .nom .deity "jvalana" = [] ∧
    B074.derive .nom .deity "pāvaka" = [] ∧
    B074.derive .nom .deity "dhūmaketu" = [] := by decide

/-!
### SuṬ in the strong ending test

The technical term is interpreted by scanning affix citations up to a
terminal marker. We transcribe the first seven, including their markers,
from B004 into B003's segmented IAST. Later material can be arbitrary.
The resulting name test applies to all 21 original case endings. For
an-stem lengthening use the nonneuter, nonvocative branch before later
weak-stem operations or final n deletion.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.8.htm
-/

def transcribe : Char → String
  | 'O' => "au"
  | 'w' => "ṭ"
  | 'S' => "ś"
  | 'A' => "ā"
  | c => String.singleton c

def script (cs : B004.Citation) : B003.Script :=
  cs.map fun u => match u with
    | .said c => .sound (transcribe c)
    | .marked c => .it (transcribe c)

def name (cs : B004.Citation) : String :=
  String.join ((script cs).map fun u => match u with
    | .sound s | .it s => s)

def sut (later : List B004.Citation) : Context.Reference String :=
  .term fun w => (B004.throughMarker 'w' (B004.nominalStart ++ later)).any fun xs =>
    (xs.map name).contains w

-- coverage: 1.1.71 | sut_names | Terminal ṭ of auṭ closes the suṬ interval, independently of the material after ṭā.
-- connects: Panini.Context | Panini.Batch.B004 | sut_names | A technical denotation obtained from an affix scan is exactly the five IAST citation names.
theorem sut_names (later : List B004.Citation) (w : String) :
    Context.denotes (sut later) w = true ↔
      w = "su" ∨ w = "au" ∨ w = "jas" ∨ w = "am" ∨ w = "auṭ" := by
  unfold sut Context.denotes
  rw [(B004.sut_endpoint later).1]
  change (["su", "au", "jas", "am", "auṭ"] : List String).contains w = true ↔ _
  simp

-- coverage: 1.1.68 | sut_slots | SuṬ as a technical expression selects five underlying case endings across the 21 slots.
-- connects: Panini.Batch.B004 | Panini.Batch.B063 | sut_slots | The marker-terminated scan selects all nominatives and exactly the first two accusatives.
theorem sut_slots (later : List B004.Citation) (c : B063.Case) (n : B063.Count) :
    Context.denotes (sut later) (B063.sup c n) = true ↔
      c = .nom ∨ c = .acc ∧ n ≠ .pl := by
  rw [sut_names]
  cases c <;> cases n <;> decide

-- coverage: 4.1.2 | sut_inverse | Among all analyses returned by the case inventory the technical name test is exact in both directions.
-- connects: Panini.Context | Panini.Batch.B063 | sut_inverse | An arbitrary string belongs to the technical extension precisely when the inverse case table has a qualifying analysis.
theorem sut_inverse (later : List B004.Citation) (w : String) :
    Context.denotes (sut later) w = true ↔
      ∃ c n, (c, n) ∈ B063.readSup w ∧ (c = .nom ∨ c = .acc ∧ n ≠ .pl) := by
  constructor
  · rw [sut_names]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.nom, .sg, by decide⟩
    · exact ⟨.nom, .du, by decide⟩
    · exact ⟨.nom, .pl, by decide⟩
    · exact ⟨.acc, .sg, by decide⟩
    · exact ⟨.acc, .du, by decide⟩
  · rintro ⟨c, n, hm, hs⟩
    rw [← (B063.readSupIff w c n).mp hm]
    exact (sut_slots later c n).mpr hs

theorem no_literal_sut (later : List B004.Citation) :
    ¬ ∃ word, ∀ w, Context.denotes (.form word) w = Context.denotes (sut later) w := by
  rintro ⟨word, h⟩
  have hs := (sut_names later "su").mpr (.inl rfl)
  have ha := (sut_names later "au").mpr (.inr (.inl rfl))
  rw [← h, Context.form_iff] at hs ha
  exact (by decide : "su" ≠ "au") (hs.trans ha.symm)

-- coverage: 1.1.43 | strong_iff | Among the seven initial nonsubstituted endings, strength requires nonneuter gender and membership in suṬ.
-- connects: Panini.Batch.B004 | Panini.Batch.B003 | strong_iff | The marked scan and the independent strong-ending inventory agree after transcription.
theorem strong_iff (later : List B004.Citation) (x : B004.Citation)
    (hx : x ∈ B004.nominalStart) (neuter : Bool) :
    B003.strong neuter (script x) = true ↔
      neuter = false ∧ Context.denotes (sut later) (name x) = true := by
  rw [sut_names]
  simp [B004.nominalStart] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases neuter <;> decide

-- coverage: 6.4.8 | an_length | In the nonvocative nonneuter an-stem test, lengthening occurs precisely before the five named original endings.
-- connects: Panini.Context | Panini.Batch.B003 | an_length | The independently resolved technical reference predicts actual a length before final n.
theorem an_length (later : List B004.Citation) (pre : B003.Form) (x : B004.Citation)
    (hx : x ∈ B004.nominalStart) :
    B003.anStem pre (script x) = pre ++ ["ā", "n"] ↔
      Context.denotes (sut later) (name x) = true := by
  have hs := strong_iff later x hx false
  simp only [true_and] at hs
  rw [← hs]
  cases ht : B003.strong false (script x) <;> simp [B003.anStem, ht]

theorem homophones (pre : B003.Form) :
    B004.pronounced B004.jas = B004.pronounced B004.shas ∧
    B003.anStem pre (script B004.jas) = pre ++ ["ā", "n"] ∧
    B003.anStem pre (script B004.shas) = pre ++ ["a", "n"] := by
  exact ⟨rfl, rfl, rfl⟩

end Panini.Derivation.Metarules
