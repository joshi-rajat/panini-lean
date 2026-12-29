import Panini.Batch.B013
import Panini.Batch.B032
import Panini.Batch.B053
import Panini.Batch.B108
import Panini.Batch.B126
import Panini.Batch.B158
import Panini.Batch.B165
import Panini.Batch.B178
import Panini.Batch.B185
import Panini.Batch.B187
import Panini.Batch.B188

/-!
# Weight and the domain of operations at a nominal boundary

## Weight as an input to feminine action noun formation

We use segmented sounds, without pause, pluta, anusvāra or visarga.
An aspirate occupies one position. The list presented for the
weight-sensitive affix test is the simple root itself, before suffix
attachment. We adopt B053's regular feminine domain with the niṣṭhā
seṭ restriction of the vārttika, excluding separate lexical overrides.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.103.htm
* https://avg-sanskrit.org/sutras/3-3-103.html
-/

namespace Panini.Derivation.WordBoundaries

open Panini.Batch
open B126 (Phone)

def shape (x : Phone) : B053.Sound :=
  if x.hal then .consonant else if x.long then .long else .short

theorem shape_correct (x : Phone) :
    (shape x = .consonant ↔ x.radical ∈ decode .h 14) ∧
    (shape x = .short ↔ x.short = true) ∧ (shape x = .long ↔ x.long = true) := by
  cases x with
  | p phoneme => cases phoneme <;> decide
  | _ => decide

def atHead (x : Phone) (xs : List Phone) : List B013.Weight :=
  if x.vowel then
    B013.weights (if x.long then .long else .short) (xs.map Phone.radical)
  else []

def scan : List Phone → List B013.Weight
  | [] => []
  | x :: xs => atHead x xs ++ scan xs

-- connects: Panini.Batch.B013 | Panini.Batch.B053 | cluster_agreement | A cluster in the reduced root skeleton amounts to two immediately successive haL sounds.
theorem cluster_agreement (xs : List Phone) :
    B053.cluster (xs.map shape) = B013.startsCluster (xs.map Phone.radical) := by
  match xs with
  | [] | [_] => simp [B053.cluster, B013.startsCluster]
  | x :: y :: _ =>
    have h (a b : B053.Sound) (tail : List B053.Sound) :
        B053.cluster (a :: b :: tail) = true ↔ a = .consonant ∧ b = .consonant := by
      cases a <;> cases b <;> simp [B053.cluster]
    apply Bool.eq_iff_iff.mpr
    simp [h, (shape_correct x).1, (shape_correct y).1, B013.startsCluster]

-- coverage: 1.4.10 | weight_iff | A light vowel in the segmented input is short and has no immediately following cluster.
-- coverage: 1.4.11 | weight_iff | A short vowel before a cluster has only the heavy designation.
-- coverage: 1.4.12 | weight_iff | All long vowels, including e, o, ai and au, are heavy independently of their right context.
-- connects: Panini.Batch.B013 | Panini.Batch.B126 | weight_iff | Recover both weight classes from the full quantity-preserving alphabet.
theorem weight_iff (x : Phone) (xs : List Phone) :
    let c := B013.startsCluster (xs.map Phone.radical)
    (.laghu ∈ atHead x xs ↔ x.short = true ∧ c = false) ∧
    (.guru ∈ atHead x xs ↔ x.long = true ∨ x.short = true ∧ c = true) := by
  have hv := B126.vowel_quantity x
  dsimp only
  unfold atHead B013.weights B013.proposedWeights
  rw [hv.1]
  cases hs : x.short <;> cases hl : x.long <;> cases B013.startsCluster (xs.map Phone.radical) <;>
    simp_all

-- connects: Panini.Batch.B126 | Panini.Batch.B053 | guru_scan | The recursive heavy-root test agrees with collecting all the classified vowels in order.
theorem guru_scan (xs : List Phone) :
    B053.hasGuru (xs.map shape) = true ↔ .guru ∈ scan xs := by
  induction xs with
  | nil => simp [B053.hasGuru, scan]
  | cons x xs ih =>
    simp [B053.hasGuru, scan, ih, (weight_iff x xs).2, (shape_correct x).2.1,
      (shape_correct x).2.2, cluster_agreement, or_assoc]

def feminine (xs : List Phone) (takesIt : Bool) :=
  B053.regular true B053.action (.simple (xs.map shape) takesIt)

-- coverage: 3.3.103 | feminine_iff | The regular feminine action noun takes a precisely with a heavy vowel, consonant-final root and niṣṭhā seṭ status.
-- connects: Panini.Batch.B013 | Panini.Batch.B053 | feminine_iff | Vowel-by-vowel weight predicts the suffix rule on roots of arbitrary length.
theorem feminine_iff (xs : List Phone) (takesIt : Bool) :
    feminine xs takesIt = some .a ↔
      takesIt = true ∧ .guru ∈ scan xs ∧
      ∃ p, xs.getLast? = some p ∧ p.radical ∈ decode .h 14 := by
  rw [feminine, (B053.heavy_consonant_a _ _).1, guru_scan, List.getLast?_map]
  cases h : xs.getLast? with
  | none => simp
  | some p => simp [(shape_correct p).1]

theorem weight_controls :
    feminine [.p .k, .p .u, .p .«ṇ», .p .«ḍ»] true = some .a ∧
    feminine [.p .k, .p .r, .ii, .p .«ḍ»] true = some .a ∧
    feminine [.p .bh, .p .a, .p .j] true = some .ktin ∧
    feminine [.p .n, .ii] true = some .ktin ∧
    feminine [.p .d, .ii, .p .p] false = some .ktin := by decide

/-!
## The base and the whole expression

Consider a single nominal stem at a prescribed affix. Earlier pieces
are outside this aṅga. In the eleven case slots of B013 we use the
visible initial after marker deletion, with nominative dual nonneuter.
No independent lexical exceptions to n deletion, vocatives or compound
continuations are included. The edge is quantity-neutral, and the
transcription serves only the final consonant test.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

def key (edge : B185.Edge) := String.mk (edge.sounds.map B165.letter)

def isPada (base : String) (a : B013.Affix) :=
  B013.beforeAffix base a == some .pada

def caseEdge (edge : B185.Edge) (slot : B013.Sup) :=
  B185.nLopa edge true (isPada (key edge) (.sup slot))
    (if slot = .locSg then .ngi else .other)

-- coverage: 1.4.17 | loses_n | On the selected case slots the stem alone has pada before bhyām, bhyas and locative plural su.
-- coverage: 1.4.18 | loses_n | Bha before the weak vowel onsets blocks stem-final n loss. Nonneuter au has neither designation.
-- coverage: 8.2.7 | loses_n | An ordinary final n is removed exactly at the inner pada boundaries of this eleven-slot inventory.
-- connects: Panini.Batch.B013 | Panini.Batch.B185 | loses_n | Predict actual n deletion from the classification of the stem at the affix.
theorem loses_n (edge : B185.Edge) (slot : B013.Sup) :
    (caseEdge edge slot).length + 1 = edge.sounds.length ↔
      edge.last = .n ∧ (slot = .instrDu ∨ slot = .datPl ∨ slot = .locPl) := by
  by_cases h : slot = .locSg
  · subst slot
    simp [caseEdge, B185.nLopa]
  · rw [caseEdge, if_neg h, B185.loses_one_iff]
    simp [isPada, (B013.pada_before_sup _ _).1, and_comm]

theorem whole_is_too_broad (outer : List B013.Piece) (xs : List Sound) (slot : B013.Sup) :
    let edge := B185.Edge.mk xs .n
    let word := outer ++ [.base (key edge), .suffix (.sup slot)]
    B013.wordPada word = true ∧
    (B185.nLopa edge true (B013.wordPada word) .other ≠ caseEdge edge slot ↔
      B013.beforeAffix (key edge) (.sup slot) ≠ some .pada) := by
  have whole (w : String) :
      B013.wordPada (outer ++ [.base w, .suffix (.sup slot)]) = true := by
    simp [B013.wordPada, List.getLast?_append]
  dsimp only
  rw [whole]
  cases h : B013.beforeAffix (key ⟨xs, .n⟩) (.sup slot) with
  | none => simp [caseEdge, isPada, h, B185.nLopa, B185.Edge.sounds]
  | some status =>
    cases status with
    | bha => simp [caseEdge, isPada, h, B185.nLopa, B185.Edge.sounds]
    | pada =>
      have hs : slot ≠ .locSg := by
        intro hs
        subst slot
        simpa using (B013.pada_before_sup _ _).1.mp h
      simp [caseEdge, isPada, h, hs]

/-!
## Kyac in a wish

The original nominal has one morphological base part. We check its
prescribed host and overt ending before the elision of suP. For the
resulting eligible subanta assume that elision, an ordinary desired
object, and the domain of B032 (in particular no final m). We test
only the kyac branch, leaving kāmyac and the analytic option aside.
The caller supplies the right case for the intended object. A verb
ending closes a pada too, but it cannot supply the required subanta.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.33.htm
-/

def subanta (left : List B013.Piece) (right : B013.Piece) (origin : Option Nat) : Bool :=
  (B013.anga left right origin).any fun span =>
    span.length == 1 && B013.wordPada (span ++ [right]) &&
      match right with
      | .suffix (.sup _) => true
      | _ => false

-- coverage: 1.4.13 | single_host | A one-piece aṅga requires the actual prescription index at that stem, excluding all earlier material.
-- coverage: 1.4.14 | single_host | The ending certifying the nominal source must be an overt suP, beyond the shared word test with tiṅ.
theorem single_host (outer : List B013.Piece) (stem : String) (right : B013.Piece)
    (origin : Option Nat) :
    subanta (outer ++ [.base stem]) right origin = true ↔
      origin = some outer.length ∧ ∃ slot, right = .suffix (.sup slot) := by
  cases origin with
  | none => simp [subanta, B013.anga]
  | some i =>
    cases right with
    | base _ | augment _ => simp [subanta, B013.anga]
    | suffix a =>
      by_cases h : i < outer.length + 1
      · have hx : outer.length + 1 - i = 1 ↔ i = outer.length := by omega
        cases a <;> simp [subanta, B013.anga, B013.wordPada, h, hx]
      · have hx : i ≠ outer.length := by omega
        simp [subanta, B013.anga, h, hx]

def wish (outer : List B013.Piece) (stem : String) (right : B013.Piece)
    (origin : Option Nat) (role : B032.Role) (actor recipient : Nat) : Bool :=
  subanta (outer ++ [.base stem]) right origin &&
    (B032.choose .subanta role (.wish actor recipient)).contains (some .kyac)

-- coverage: 3.1.8 | wish_iff | An eligible one-stem subanta supplies kyac for an object the wisher desires for themselves.
-- connects: Panini.Batch.B013 | Panini.Batch.B032 | wish_iff | Verify the prescription, overt case boundary and semantic requirements before admitting the kyac branch.
theorem wish_iff (outer : List B013.Piece) (stem : String) (right : B013.Piece)
    (origin : Option Nat) (role : B032.Role) (actor recipient : Nat) :
    wish outer stem right origin role actor recipient = true ↔
      origin = some outer.length ∧ (∃ slot, right = .suffix (.sup slot)) ∧
      role = .object ∧ actor = recipient := by
  simp [wish, single_host, B032.wish_kyac, and_assoc]

def observe (edge : B185.Edge) (k : B013.Kya) (task : B185.Task) :=
  B185.view .nLopa 0 task edge.sounds
    (B185.nLopa edge true (isPada (key edge) (.kya k)) .other)

-- coverage: 1.4.15 | kya_edge | After suP elision only n-final stems count as padas before each of kyac, kyaṅ and kyaś.
-- connects: Panini.Batch.B013 | Panini.Batch.B165 | kya_edge | The final-character restriction in the nominal classifier agrees with the dental n sound in the table.
-- connects: Panini.Batch.B013 | Panini.Batch.B185 | kya_edge | On these ordinary nominal edges the boundary restriction makes exactly the n-final cases lose one sound.
theorem kya_edge (edge : B185.Edge) (k : B013.Kya) :
    (isPada (key edge) (.kya k) = true ↔ edge.last = .n) ∧
    ((observe edge k .other).length + 1 = edge.sounds.length ↔ edge.last = .n) := by
  have h : (B165.letter edge.last = 'n') ↔ edge.last = .n := by
    cases edge.last <;> decide
  have hp : isPada (key edge) (.kya k) = true ↔ edge.last = .n := by
    simp [isPada, key, B185.Edge.sounds, B013.beforeAffix, h]
  refine ⟨hp, ?_⟩
  change (B185.nLopa edge true (isPada (key edge) (.kya k)) .other).length + 1 =
    edge.sounds.length ↔ _
  simp [B185.loses_one_iff, hp]

-- coverage: 8.2.2 | exposed_a | On a stem in -an the designation test still sees n. A kyac vowel change can use the exposed a.
theorem exposed_a (front : List Sound) (k : B013.Kya) (task : B185.Task) :
    (observe ⟨front ++ [.a], .n⟩ k task).getLast? = some .a ↔
      task = .other ∨ task = .tuk false := by
  rw [observe, (kya_edge _ _).1.mpr rfl]
  exact B185.exposed_a_iff front task

/-- Ordinary short -an. The opaque IAST prefix precedes both sounds.
The local result shows the base before y, excluding later special cases. -/
def wishAn (outer : List B013.Piece) (front : String) (right : B013.Piece)
    (origin : Option Nat) (role : B032.Role) (actor recipient : Nat) : Option String :=
  if wish outer (front ++ "an") right origin role actor recipient then
    if (observe ⟨[.a], .n⟩ .kyac .other).getLast? = some .a then
      some (B178.ordinary ⟨front, .a⟩ .kyac)
    else none
  else none

-- coverage: 7.4.33 | wish_an_iff | In the regular kyac branch the short a exposed by n loss becomes ī.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | wish_an_iff | The personal wish and correct object attachment constrain the result of the vowel operation.
-- connects: Panini.Batch.B185 | Panini.Batch.B178 | wish_an_iff | N deletion visible to kyac supplies the a that becomes ī in the derived base.
theorem wish_an_iff (outer : List B013.Piece) (front out : String) (right : B013.Piece)
    (origin : Option Nat) (role : B032.Role) (actor recipient : Nat) :
    wishAn outer front right origin role actor recipient = some out ↔
      origin = some outer.length ∧ (∃ slot, right = .suffix (.sup slot)) ∧
      role = .object ∧ actor = recipient ∧ out = front ++ "ī" := by
  have hv : (observe ⟨[.a], .n⟩ .kyac .other).getLast? = some .a :=
    (exposed_a [] .kyac .other).mpr (.inl rfl)
  rw [wishAn, if_pos hv, (B178.ordinaryKyacA front).1]
  split
  · rename_i h
    rw [wish_iff] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2, eq_comm]
  · rename_i h
    rw [wish_iff] at h
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨ho, hs, hr, he, _⟩ => h ⟨ho, hs, hr, he⟩

theorem wish_controls :
    let w := fun right role recipient =>
      (wishAn [] "rāj" right (some 0) role 1 recipient).map (· ++ "yati")
    w (.suffix (.sup .accPl)) .object 1 = some "rājīyati" ∧
    w (.suffix (.ting .tip)) .object 1 = none ∧
    w (.suffix (.sup .accPl)) .object 2 = none ∧
    w (.suffix (.sup .accPl)) .instrument 1 = none := by decide

/-!
## Same onset, different boundary

These local operations take SLP1. A non-pada-final c before kyac
avoids both velarization and voicing. In a separate test before
taddhitas we isolate the ordinary final-vowel loss of 6.4.148.
We follow the Vedic-only reading of the particular yus example
in B108. The comparison with yañ is a test of the boundary rule
and presumes independent affix licensing.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.123.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.129.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

-- coverage: 8.2.30 | c_before_kyac | In the ordinary c-final case the kyac restriction removes the pada trigger for velarization before y.
-- connects: Panini.Batch.B013 | Panini.Batch.B187 | c_before_kyac | Compare the actual kyac boundary with the counterfactual word-final treatment of c.
theorem c_before_kyac (front rest : List Char) :
    let x := B187.Joint.mk front 'c' ('y' :: rest)
    let k := isPada (String.mk (front ++ ['c'])) (.kya .kyac)
    B187.forms {padaEnd := k} x = [front ++ 'c' :: 'y' :: rest] ∧
    B187.forms {padaEnd := true} x = [front ++ 'g' :: 'y' :: rest] := by
  have hc : isPada (String.mk (front ++ ['c'])) (.kya .kyac) = false := by
    simp [isPada, B013.beforeAffix]
  dsimp only
  rw [hc]
  exact ⟨rfl,rfl⟩

def vowelEdit (s : List Char) (d : B013.Taddhita) :=
  if B013.beforeAffix (String.mk s) (.secondary d) = some .bha
  then B158.aiEdit (.tad .other) s
  else s

-- coverage: 1.4.16 | y_contrast | The s marker of yus secures pada and blocks final vowel loss even though the onset agrees with yañ.
-- coverage: 6.4.148 | y_contrast | In ordinary bha status before yañ the final a, ā, i or ī is deleted.
-- connects: Panini.Batch.B013 | Panini.Batch.B158 | y_contrast | Resolve the s-it exception before the taddhita vowel operation on any eligible final vowel.
theorem y_contrast (front : List Char) (v : Char)
    (hv : (B158.sl "aAiI").contains v = true) :
    B013.Taddhita.yus.features.initial = B013.Taddhita.yan.features.initial ∧
    vowelEdit (front ++ [v]) .yus = front ++ [v] ∧
    vowelEdit (front ++ [v]) .yan = front := by
  refine ⟨rfl, rfl, ?_⟩
  exact (B158.ai_loss front v hv .other).1

def woolChar : Char → Char
  | 'U' => 'ū'
  | 'R' => 'ṇ'
  | 'A' => 'ā'
  | c => c

-- coverage: 5.2.123 | wool | Under the Vedic reading the resulting ūrṇāyu retains the final ā, unlike a bare y-onset calculation.
-- connects: Panini.Batch.B108 | Panini.Batch.B158 | wool | Derive the independently tabulated form from the actual vowel-loss decision at ūrṇā plus yus.
theorem wool (vedic : Bool) :
    let source := "UrRA".toList
    let preserved := String.mk ((vowelEdit source .yus).map woolChar) ++ "yu"
    B108.forms "ūrṇā" (B108.vedicSupplement "ūrṇā" vedic) =
      (if vedic then [preserved] else []) ∧
    preserved = "ūrṇāyu" ∧
    B158.aiEdit (.tad .other) source = "UrR".toList := by
  cases vedic <;> decide

/-!
## Possessive suffixes

Before vini, an ordinary stem in -as retains s. We test the absence
of ru there and contrast the abstract tva. The separate sraj example
instead needs a pada boundary to obtain g before vin. We assume the
possessive sense throughout the vini computation, excluding the Vedic
supplements. Strings for this computation are IAST. In the sraj example
the local j and the other characters used also agree with SLP1.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
-/

def atS (front : List Char) (d : B013.Taddhita) :=
  B188.ruAt (isPada (String.mk (front ++ ['s'])) (.secondary d)) front 's'

-- coverage: 1.4.19 | s_contrast | On the supplied possessive analyses both vini and matup give bha at final s.
-- coverage: 8.2.66 | s_contrast | In the same s-final context ru is excluded before the possessive suffixes but present at the tva boundary.
-- connects: Panini.Batch.B013 | Panini.Batch.B188 | s_contrast | The semantic change of suffix affects whether final s remains plain at this stage.
theorem s_contrast (front : List Char) :
    atS front .vini = .plain 's' ∧ atS front .matup = .plain 's' ∧
      atS front .tva = .ru := by
  simp [atS, B188.ruAt, isPada, B013.beforeAffix, B013.svadiStatus,
    B013.Taddhita.features, decode_aC]

/-- Render ordinary vini through the actual edge operations. The ru
branch would require further processing and is proved unreachable. -/
def renderVini (stem : String) : List String :=
  if stem = "sraj" then
    (B187.forms {padaEnd := isPada stem (.secondary .vini)}
      ⟨"sra".toList, 'j', "vin".toList⟩).map String.mk
  else if stem.toList.getLast? = some 's' then
    match atS stem.toList.dropLast .vini with
    | .plain _ => [stem ++ "vin"]
    | .ru => []
  else [stem ++ "vin"]

def vini (stem : String) :=
  if .vini ∈ B108.ordinaryVini stem then renderVini stem else []

-- coverage: 5.2.121 | vini_all | On the ordinary as-final and three named bases, boundary-sensitive rendering gives exactly the licensed vini forms.
-- connects: Panini.Batch.B108 | Panini.Batch.B187 | vini_all | The separate sraj spelling is obtained by the palatal and voicing routine at a pada edge.
-- connects: Panini.Batch.B108 | Panini.Batch.B188 | vini_all | Every eligible final s stays plain in the local rendering of vin.
theorem vini_all (stem : String) : vini stem = B108.forms stem (B108.ordinaryVini stem) := by
  by_cases h : stem = "sraj"
  · subst stem
    decide
  · unfold vini B108.ordinaryVini
    split
    · simp [renderVini, h, (s_contrast _).1, B108.forms, B108.realize]
    · simp [B108.forms]

theorem as_vini (front : List Char) :
    let w := String.mk (front ++ ['a', 's'])
    vini w = [w ++ "vin"] := by
  have hn : String.mk (front ++ ['a', 's']) ≠ "sraj" := by
    intro he
    have h := congrArg (fun x => x.toList.getLast?) he
    simp at h
  dsimp only
  rw [vini, if_pos (B108.as_final front)]
  simp [renderVini, hn, (s_contrast _).1]

/-!
With independently licensed matup, dental t remains unvoiced because
the base is bha. It still triggers the change of the initial m to v
outside yavādi. As in B185, the dictionary is supplied and the output
uses sound representatives before inflection or any later amendments.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.10.htm
-/

def withMatup (yavadi : List (List Sound)) (edge : B185.Edge) :=
  let tail := (B185.matup yavadi edge).map B165.letter
  B187.forms {padaEnd := isPada (key edge) (.secondary .matup)}
    ⟨edge.body.map B165.letter, B165.letter edge.last, tail⟩

-- coverage: 1.4.19 | t_matup | The t-final possessive base keeps its dental stop regardless of the yavādi decision.
-- coverage: 8.2.10 | t_matup | The suffix begins in v after t except for the supplied yavādi inventory.
-- coverage: 8.2.39 | t_matup | At a bha boundary the pada-final voicing of t to d is absent in both alternatives.
-- connects: Panini.Batch.B013 | Panini.Batch.B187 | t_matup | Feed the t-final possessive classification to the actual voicing stage.
-- connects: Panini.Batch.B185 | Panini.Batch.B187 | t_matup | The m or v picked by the matup rule supplies the full right context for the stem edge.
theorem t_matup (yavadi : List (List Sound)) (front : List Sound) :
    withMatup yavadi ⟨front, .t⟩ =
      [(front.map B165.letter) ++ ['t', if front ++ [.t] ∈ yavadi then 'm' else 'v', 'a', 't']] := by
  have hb : isPada (key ⟨front, .t⟩) (.secondary .matup) = false := by
    simp [isPada, key, B185.Edge.sounds, B165.letter, B013.beforeAffix, B013.svadiStatus,
      B013.Taddhita.features, decode_aC]
  unfold withMatup
  rw [hb]
  by_cases h : front ++ [.t] ∈ yavadi
  · rw [B185.yavadi_blocks yavadi ⟨front, .t⟩ h, if_pos h]
    rfl
  · rw [(B185.jhay_iff yavadi ⟨front, .t⟩ (by change Sound.t ∈ decode .jh 12; decide)).mpr h, if_neg h]
    rfl

theorem possession_controls :
    vini "yaśas" = ["yaśasvin"] ∧ vini "sraj" = ["sragvin"] ∧ vini "vāta" = [] ∧
    withMatup B185.sampleYavadi ⟨[.v,.i,.d,.y,.u], .t⟩ = ["vidyutvat".toList] ∧
    withMatup B185.sampleYavadi ⟨[.g,.a,.r,.u], .t⟩ = ["garutmat".toList] := by decide

end Panini.Derivation.WordBoundaries
