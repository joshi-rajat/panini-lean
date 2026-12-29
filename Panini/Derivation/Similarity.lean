import Panini.Elision
import Panini.Batch.B112
import Panini.Batch.B113
import Panini.Batch.B114
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B175

/-!
# Same spelling, different suffix histories

For the three animal words illustrated at 5.3.74, 96 and 97 we compare
direct disparagement, an explicitly invoked ground for blaming someone
else, and resemblance. The path words are a closed sample of 5.3.100.
The four further comparison bases use the special series of 5.3.101,
102, 108 and 109, which can express simple likeness even without a
replica or a name. We compute that series alone on those four inputs,
following the main ḍha reading for śilā. The ā of ekaśālā belongs to
the lexical input.

The bases are preanalysed. A naming flag concerns the result, a human
flag its referent. Livelihood is tested on replicas as in B113. The
representation of a flag combination is a local environment test with
no guarantee of contextual plausibility. The outputs stop at unaccented,
uninflected stems, independent of the gender of a possible referent.
The silent branch has an underlying kan. We omit any option to express
a meaning without a derivative.

Kāśikā on the parallel animal examples and the boundary of ka
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.75.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.97.htm

Kāśikā on the three lup conditions and the subsequent scope change
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.99.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.101.htm
-/

namespace Panini.Derivation.Similarity
open Batch Elision

inductive Base where
  | asva | ustra | gardabha
  | devapatha | hamsapatha | jalapatha | rajapatha
  | vasti | sila | anguli | ekasala
  deriving Repr, DecidableEq

def Base.slp : Base → String
  | .asva => "aSva"
  | .ustra => "uzwra"
  | .gardabha => "gardaBa"
  | .devapatha => "devapaTa"
  | .hamsapatha => "haMsapaTa"
  | .jalapatha => "jalapaTa"
  | .rajapatha => "rAjapaTa"
  | .vasti => "vasti"
  | .sila => "SilA"
  | .anguli => "aNguli"
  | .ekasala => "ekaSAlA"

/-- The SLP1 alphabet occurring in the lexical keys and outputs of this file. -/
def spell (xs : List Char) : String := String.join (xs.map fun c =>
  match c with
  | 'A' => "ā" | 'S' => "ś" | 'z' => "ṣ" | 'w' => "ṭ" | 'B' => "bh"
  | 'N' => "ṅ" | 'M' => "ṃ" | 'T' => "th" | 'E' => "ai"
  | x => String.singleton x)

def Base.text (b : Base) := spell b.slp.toList

def animal (b : Base) : Bool := decide (b ∈ [.asva, .ustra, .gardabha])
def road (b : Base) : Bool := decide (b ∈ [.devapatha, .hamsapatha, .jalapatha, .rajapatha])

inductive Op where
  | ka | kan | silentKan | dhany | dha | thak | thac
  deriving Repr, DecidableEq

def readGrant (g : B114.Grant) : Option Op :=
  match g.affix with
  | .kanLup => some .silentKan
  | .DhaNy => some .dhany
  | .Dha => some .dha
  | .Thak => some .thak
  | .Thac => some .thac
  | _ => none

def lexical (b : Base) (k : Option B114.Iva) : List Op :=
  (B114.likeness (.lexical b.text) k false).filterMap readGrant

def special : Base → List Op
  | .vasti => [.dhany]
  | .sila => [.dha]
  | .anguli => [.thak]
  | .ekasala => [.thac, .thak]
  | _ => []

def outer (l : B113.Likeness) : Option B114.Iva :=
  if !l.similar then none else
    if l.replica then some .replica else if l.naming then some .naming else some .plain

def usual (l : B113.Likeness) : List Op :=
  match B113.likeness l with
  | some .lup => [.silentKan]
  | some (.overt .kan) => [.kan]
  | _ => []

/-- A local override on the three classes of lexical keys above. -/
def compareTo (b : Base) (l : B113.Likeness) : List Op :=
  match lexical b (outer l) with
  | [] => usual l
  | xs => xs

/-- Several motives can apply. The result is still one loss of one kan. -/
inductive Motive where
  | humanName | livelihood | pathWord
  deriving Repr, DecidableEq

def motives (b : Base) (l : B113.Likeness) : List Motive :=
  (if l.naming && l.human then [.humanName] else []) ++
  (if l.replica && l.livelihood && !l.forSale then [.livelihood] else []) ++
  (if road b then [.pathWord] else [])

def kind (l : B113.Likeness) := l.replica || l.naming

theorem lexical_iff (b : Base) (k : Option B114.Iva) :
    lexical b k = match k with
      | none => []
      | some s => if road b ∧ (s = .replica ∨ s = .naming) then [.silentKan] else special b := by
  cases k with
  | none => rfl
  | some s => cases b <;> cases s <;> decide

theorem usual_eq (l : B113.Likeness) :
    usual l = if l.similar && kind l then
      [if l.naming && l.human || l.replica && l.livelihood && !l.forSale then .silentKan else .kan]
    else [] := by
  unfold usual B113.likeness kind
  cases h : l.similar && (l.replica || l.naming) <;>
    cases e : l.naming && l.human || l.replica && l.livelihood && !l.forSale <;> rfl

theorem special_empty (b : Base) : special b = [] ↔ animal b || road b := by
  cases b <;> decide

-- coverage: 5.3.96 | comparison_eq | Replica and resemblance license the kan series on the seven ordinary and path bases.
-- coverage: 5.3.97 | comparison_eq | Naming a lookalike licenses kan even when no replica was made.
-- coverage: 5.3.98 | comparison_eq | Naming a human contributes a sufficient motive for lup in the kan series.
-- coverage: 5.3.99 | comparison_eq | A livelihood replica contributes a lup motive only when excluded from sale.
-- coverage: 5.3.100 | comparison_eq | Each of four lexical path words suppresses kan after its independent license.
-- connects: Panini.Batch.B113 | Panini.Batch.B114 | comparison_eq | Match the replica and naming test at the path override and contrast the wider domain of later lexical derivatives.
theorem comparison_eq (b : Base) (l : B113.Likeness) :
    compareTo b l = if l.similar then
      if animal b || road b then
        if kind l then [if motives b l = [] then .kan else .silentKan] else []
      else special b
    else [] := by
  unfold compareTo
  rw [lexical_iff]
  by_cases hs : l.similar = true
  · have hk : lexical b (outer l) =
        if road b && kind l then [.silentKan] else special b := by
      rw [lexical_iff]
      cases hr : l.replica <;> cases hn : l.naming <;> simp [outer, kind, hs, hr, hn]
    rw [← lexical_iff, hk]
    by_cases hd : road b = true
    · have he : special b = [] := (special_empty b).mpr (by simp [hd])
      cases ht : kind l <;> simp [hd, hs, he, ht, usual_eq, motives]
    · by_cases ha : animal b = true
      · have he : special b = [] := (special_empty b).mpr (by simp [ha])
        rw [show (match (if road b && kind l then [Op.silentKan] else special b) with
          | [] => usual l | xs => xs) = usual l by simp [hd, he]]
        rw [usual_eq]
        unfold motives
        cases ht : kind l <;> cases h₁ : l.naming && l.human <;>
          cases h₂ : l.replica && l.livelihood && !l.forSale <;>
          rw [hs, ha, show road b = false by simpa using hd] <;> rfl
      · have he : special b ≠ [] := by simp [special_empty, ha, hd]
        cases hx : special b with
        | nil => contradiction
        | cons x xs => simp [hs, hd, ha, hx]
  · simp [outer, hs, usual_eq]

theorem silent_iff (b : Base) (l : B113.Likeness) :
    .silentKan ∈ compareTo b l ↔ l.similar = true ∧
      (animal b = true ∨ road b = true) ∧
      (l.replica = true ∨ l.naming = true) ∧ motives b l ≠ [] := by
  have hn : Op.silentKan ∉ special b := by cases b <;> decide
  rw [comparison_eq]
  cases hs : l.similar <;> cases ha : animal b <;> cases hr : road b <;>
    simp [hn, kind] <;> split <;> simp_all

/-! ## Direct disparagement and a distinct target -/

inductive Use where
  | disparage (makesName : Bool)
  | ground (referent : Nat) (target : Option Nat) (grounds : List Nat)
  | likeness (l : B113.Likeness)
  deriving Repr

def blame (b : Base) (name : Bool) : List Op :=
  (B112.choices .nominal b.slp.toList (.disparage name)).filterMap fun a =>
    match a with
    | .ka => some .ka
    | .kan => some .kan
    | _ => none

def select (b : Base) : Use → List Op
  | .disparage name => if animal b then blame b name else []
  | .ground x t gs => if animal b && B113.rebuke x t gs == some .kan then [.kan] else []
  | .likeness l => compareTo b l

-- coverage: 5.3.74 | reproach | On the sampled animal words non-naming direct blame takes the inherited ka.
-- coverage: 5.3.75 | reproach | Using the result as a disparaging name changes the suffix label to kan.
-- coverage: 5.3.95 | reproach | Invoking the same animal in a rebuke of another requires an explicit distinct target and a listed ground.
-- connects: Panini.Batch.B112 | Panini.Batch.B113 | reproach | Direct blame and an invoked ground recover different ka and kan histories on the same input.
theorem reproach (b : Base) (name : Bool) (x : Nat) (t : Option Nat) (gs : List Nat) :
    select b (.disparage name) =
      (if animal b then [if name then .kan else .ka] else []) ∧
    (select b (.ground x t gs) = [.kan] ↔
      animal b = true ∧ x ∈ gs ∧ ∃ y, t = some y ∧ x ≠ y) := by
  constructor
  · cases name <;> rfl
  · simp [select, B113.oblique_rebuke, and_assoc]

/-! ## Retaining the affix label while spelling out the exponent

The marker-free terms are supplied. In the labels, final n in kan is
dental, distinct from a retroflex ṇ marker. Both ḍha suffixes expand to
eya and both ṭha suffixes give ika in the examples. Vṛddhi reads the
retained ñ or k marker. Initial replacement sees the intact stem before
bha-final loss, which requires a surviving vowel-initial exponent here.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.108.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.3.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
-/

def Op.term : Op → Term String
  | .ka => ⟨"ka", ⟨.k, [.a]⟩⟩
  | .kan | .silentKan => ⟨"kan", ⟨.k, [.a]⟩⟩
  | .dhany => ⟨"QaY", ⟨.«ḍh», [.a]⟩⟩
  | .dha => ⟨"Qa", ⟨.«ḍh», [.a]⟩⟩
  | .thak => ⟨"Wak", ⟨.«ṭh», [.a]⟩⟩
  | .thac => ⟨"Wac", ⟨.«ṭh», [.a]⟩⟩

def Op.slot (a : Op) : Slot String :=
  if a = .silentKan then .elided (.named .lup) a.term else .overt a.term

def Op.mark (a : Op) : B170.Marker :=
  match (a.slot.condition .anga).bind (fun s => s.toList.getLast?) with
  | some 'Y' => .nyit
  | some 'k' => .kit
  | _ => .plain

-- coverage: 1.1.61 | lup_history | In the kan series the recorded loss is lup precisely under one or more of the three licensed motives.
-- coverage: 1.1.63 | lup_history | The silent kan label remains visible for other tests but is unavailable as a condition on the base.
-- connects: Panini.Batch.B113 | Panini.Elision | lup_history | Preserve kan identity and suppress its aṅga access after a semantic cause for lup.
-- connects: Panini.Batch.B114 | Panini.Elision | lup_history | The path-word override gives the same named loss as the earlier causes.
theorem lup_history {b : Base} {l : B113.Likeness} {a : Op}
    (h : a ∈ compareTo b l) :
    (a.slot.lumat = some .lup ↔ (animal b = true ∨ road b = true) ∧ motives b l ≠ []) ∧
    a.slot.condition .other = some a.term.label ∧
    (a.slot.condition .anga = none ↔ a = .silentKan) := by
  have he : a.slot.lumat = some .lup ↔ a = .silentKan := by cases a <;> decide
  refine ⟨?_, by cases a <;> decide, by cases a <;> decide⟩
  rw [he]
  constructor
  · rintro rfl
    have hm := (silent_iff ..).mp h
    exact ⟨hm.2.1, hm.2.2.2⟩
  · rintro ⟨hb, hs⟩
    rw [comparison_eq, if_pos (show (animal b || road b) = true by simpa using hb), if_neg hs] at h
    split at h <;> simp_all

def graded (b : Base) (a : Op) : List Char :=
  B170.strengthen (.taddhita a.mark false) b.slp.toList

def exponent (b : Base) (a : Op) : List Char :=
  B173.thaSuffix (String.mk (graded b a)) "" (B159.expandInitial (a.slot.surface.map B175.code))

def stem (b : Base) (a : Op) : String :=
  let t := exponent b a
  let s := graded b a
  spell ((if t.head?.any B158.vowel then B158.aiEdit (.tad .other) s else s) ++ t)

def derive (b : Base) (u : Use) : List String := (select b u).map (stem b)

-- coverage: 7.1.2 | common_exponents | Both post-marker ḍha suffixes give eya on the two listed comparison bases.
-- coverage: 7.3.50 | common_exponents | The shared ṭha of ṭhac and ṭhak gives ika in the ekaśālā choice and ṭhak does so for aṅguli.
-- connects: Panini.Elision | Panini.Batch.B159 | common_exponents | Only visible suffix phones feed ḍha expansion.
-- connects: Panini.Batch.B159 | Panini.Batch.B173 | common_exponents | The two pairs of distinct affixes each have one common surface exponent.
theorem common_exponents :
    exponent .vasti .dhany = "eya".toList ∧ exponent .sila .dha = "eya".toList ∧
    exponent .anguli .thak = "ika".toList ∧
    exponent .ekasala .thac = "ika".toList ∧ exponent .ekasala .thak = "ika".toList ∧
    exponent .devapatha .silentKan = [] := by decide

theorem ka_surface (b : Base) :
    stem b .ka = b.text ++ "ka" ∧ stem b .kan = b.text ++ "ka" ∧
    stem b .silentKan = b.text := by cases b <;> decide

-- coverage: 5.3.101 | reproduce | Vasti admits ḍhañ also in simple comparison, producing vāsteya.
-- coverage: 5.3.102 | reproduce | Śilā takes the principal unstrengthened ḍha branch, producing śileya.
-- coverage: 5.3.108 | reproduce | Aṅguli gives āṅgulika through the marked ṭhak path.
-- coverage: 5.3.109 | reproduce | Both ekaśālā branches survive, ṭhac without initial vṛddhi and ṭhak with it.
-- coverage: 6.4.148 | reproduce | Final i and ā are deleted at the exposed eya and ika boundaries of this sample.
-- coverage: 7.2.117 | reproduce | The ñ marker of ḍhañ produces initial vṛddhi on vasti, contrasting ḍha.
-- coverage: 7.2.118 | reproduce | The final k of ṭhak triggers the same initial grade class in the two shared examples.
-- connects: Panini.Batch.B114 | Panini.Batch.B170 | reproduce | Recover the comparison spellings from the actual ñit, kit and unmarked labels.
-- connects: Panini.Batch.B114 | Panini.Batch.B158 | reproduce | The lexical derivatives agree with bha-final deletion only at a visible vowel-initial boundary.
-- connects: Panini.Batch.B114 | Panini.Batch.B173 | reproduce | The actual two selected ekaśālā suffixes share ṭha replacement while retaining distinct grades.
theorem reproduce (b : Base) (k : Option B114.Iva) :
    (lexical b k).map (stem b) = B114.compared (.lexical b.text) k false := by
  cases k with
  | none => rfl
  | some k => cases b <;> cases k <;> decide

theorem usual_realization (b : Base) (l : B113.Likeness) :
    (usual l).map (stem b) = (B113.realizeLikeness b.text l).toList := by
  unfold usual B113.realizeLikeness
  cases he : B113.likeness l with
  | none => rfl
  | some y =>
    cases y with
    | lup => simp [(ka_surface b).2.2]
    | overt a => cases a <;> simp [(ka_surface b).2.1]

-- connects: Panini.Batch.B113 | Panini.Batch.B114 | agree | Partition the shared comparison input by vocabulary, recovering exactly the appropriate uninflected outputs even on failure.
theorem agree (b : Base) (l : B113.Likeness) :
    derive b (.likeness l) = if animal b then (B113.realizeLikeness b.text l).toList
      else B114.compared (.lexical b.text) (outer l) false := by
  rw [derive, select, ← usual_realization, ← reproduce]
  unfold compareTo
  by_cases ha : animal b = true
  · have hr : road b = false := by cases b <;> first | rfl | contradiction
    have he : special b = [] := (special_empty b).mpr (by simp [ha])
    rw [lexical_iff, if_pos ha]
    cases outer l <;> simp [hr, he]
  · rw [if_neg ha]
    cases he : lexical b (outer l) with
    | cons a as => rfl
    | nil =>
      have hn : ¬ (l.similar = true ∧ kind l = true) := by
        rintro ⟨hs, hk⟩
        have htag : outer l = some .replica ∨ outer l = some .naming := by
          cases hr : l.replica <;> simp_all [outer, kind]
        have hz : special b ≠ [] ∨ road b = true := by
          cases h : road b <;> simp [special_empty, ha, h]
        rw [lexical_iff] at he
        rcases htag with h | h <;> rcases hz with z | z <;>
          simp [h, z] at he <;> split at he <;> contradiction
      simp [usual_eq, hn]

/-! ## Inversion without a supplied meaning -/

def bases : List Base :=
  [.asva, .ustra, .gardabha, .devapatha, .hamsapatha, .jalapatha,
   .rajapatha, .vasti, .sila, .anguli, .ekasala]

/-- Three actual environments suffice to enumerate all distinct histories.
They are witnesses of availability, with no assumptions on the eventual
meaning used by a caller. -/
def operations (b : Base) : List Op :=
  (select b (.disparage false) ++
    select b (.likeness {similar := true, replica := true}) ++
    select b (.likeness {similar := true, naming := true, human := true})).eraseDups

theorem operations_eq (b : Base) :
    operations b = if animal b then [.ka, .kan, .silentKan] else
      if road b then [.silentKan] else special b := by cases b <;> decide

theorem witnesses (b : Base) : ∀ a ∈ operations b,
    a ∈ select b (.disparage false) ∨
    a ∈ select b (.likeness {similar := true, replica := true}) ∨
    a ∈ select b (.likeness {similar := true, naming := true, human := true}) := by
  cases b <;> decide

theorem operations_iff (b : Base) (a : Op) :
    a ∈ operations b ↔ ∃ u, a ∈ select b u := by
  constructor
  · intro ha
    rcases witnesses b a ha with h | h | h
    · exact ⟨.disparage false, h⟩
    · exact ⟨.likeness {similar := true, replica := true}, h⟩
    · exact ⟨.likeness {similar := true, naming := true, human := true}, h⟩
  · rintro ⟨u, hu⟩
    rw [operations_eq]
    cases u with
    | disparage n =>
      rw [(reproach b n 0 none []).1] at hu
      cases ha : animal b <;> cases n <;> simp_all
    | ground x t gs =>
      rw [select] at hu
      split at hu
      · next h =>
        simp at h hu
        simp [h.1, hu]
      · contradiction
    | likeness l =>
      rw [select, comparison_eq] at hu
      cases hs : l.similar <;> cases ha : animal b <;> cases hr : road b <;>
        simp [hs, ha, hr] at hu ⊢
      · exact hu
      · have hm : motives b l ≠ [] := by simp [motives, hr]
        simpa [hm] using hu.2
      all_goals split at hu <;> simp [hu.2]

def analyses (s : String) : List (Base × Op) :=
  bases.flatMap fun b =>
    ((operations b).filter fun a => stem b a == s).map (b, ·)

theorem analyses_iff (s : String) (b : Base) (a : Op) :
    (b, a) ∈ analyses s ↔ (∃ u, a ∈ select b u) ∧ stem b a = s := by
  rw [analyses, List.mem_flatMap, ← operations_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    cases e
    simpa using hy
  · rintro ⟨ha, he⟩
    exact ⟨b, by cases b <;> decide, List.mem_map.mpr ⟨a, by simp [ha, he], rfl⟩⟩

theorem disambiguate (s : String) (b : Base) (u : Use) :
    s ∈ derive b u ↔ ∃ a, (b, a) ∈ analyses s ∧ a ∈ select b u := by
  rw [derive, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨a, (analyses_iff ..).mpr ⟨⟨u, ha⟩, he⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, hu, ((analyses_iff ..).mp ha).2⟩

/-- Ignoring the meaning loses exactly the distinction between ka and
overt kan on the three animal words. Even the ṭha pair is recoverable. -/
theorem parse_exact (b : Base) : ∀ a ∈ operations b,
    analyses (stem b a) = if animal b ∧ (a = .ka ∨ a = .kan) then
      [(b, .ka), (b, .kan)] else [(b, a)] := by
  cases b <;> decide

theorem unique_base {s : String} {b c : Base} {a d : Op}
    (h : (b, a) ∈ analyses s) (h' : (c, d) ∈ analyses s) : b = c := by
  obtain ⟨h₁, rfl⟩ := (analyses_iff ..).mp h
  rw [parse_exact b a ((operations_iff ..).mpr h₁)] at h'
  split at h' <;> simp at h'
  · rcases h' with h | h <;> exact h.1.symm
  · exact h'.1.symm

theorem ambiguous_iff (s : String) :
    1 < (analyses s).length ↔ s ∈ ["aśvaka", "uṣṭraka", "gardabhaka"] := by
  constructor
  · intro h
    obtain ⟨⟨b, a⟩, hm⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt h)
    obtain ⟨h₁, rfl⟩ := (analyses_iff ..).mp hm
    rw [parse_exact b a ((operations_iff ..).mpr h₁)] at h
    split at h
    · next ha =>
      obtain ⟨hb, ha⟩ := ha
      rcases ha with rfl | rfl <;> cases b <;> first | contradiction | decide
    · contradiction
  · simp
    rintro (rfl | rfl | rfl) <;> decide

theorem scope_examples :
    derive .asva (.likeness { similar := true }) = [] ∧
    derive .devapatha (.likeness { similar := true }) = [] ∧
    derive .vasti (.likeness { similar := true }) = ["vāsteya"] ∧
    derive .sila (.likeness { similar := true }) = ["śileya"] ∧
    derive .anguli (.likeness { similar := true }) = ["āṅgulika"] ∧
    derive .ekasala (.likeness { similar := true }) = ["ekaśālika", "aikaśālika"] ∧
    derive .ekasala (.likeness { similar := false, replica := true }) = [] := by decide

theorem competing_motives :
    let sale : B113.Likeness :=
      { similar := true, replica := true, livelihood := true, forSale := true }
    let both := { sale with naming := true, human := true, forSale := false }
    derive .asva (.likeness sale) = ["aśvaka"] ∧
    derive .asva (.likeness {sale with forSale := false}) = ["aśva"] ∧
    derive .devapatha (.likeness sale) = ["devapatha"] ∧
    motives .devapatha both = [.humanName, .livelihood, .pathWord] ∧
    compareTo .devapatha both = [.silentKan] ∧
    analyses "devapathaka" = [] ∧ analyses "devapatha" = [(.devapatha, .silentKan)] := by decide

theorem ambiguity_controls :
    derive .asva (.disparage false) = ["aśvaka"] ∧
    derive .asva (.ground 5 (some 6) [5, 7]) = ["aśvaka"] ∧
    derive .asva (.ground 5 (some 5) [5, 7]) = [] ∧
    derive .asva (.ground 5 (some 6) [7]) = [] ∧
    derive .asva (.likeness { similar := true, naming := true }) = ["aśvaka"] ∧
    analyses "aśvaka" = [(.asva, .ka), (.asva, .kan)] ∧
    analyses "ekaśālika" = [(.ekasala, .thac)] ∧
    analyses "aikaśālika" = [(.ekasala, .thak)] := by decide

end Panini.Derivation.Similarity
