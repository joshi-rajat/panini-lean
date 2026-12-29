import Panini.Derivation.CaseRealization

/-!
# What the spelling of a dependent reveals about the construction

Analyse one short-a common noun at a time, under alternative supplied
relations. As in Paradigm we use the ordinary masculine and neuter
declensions, in isolation, with both pause spellings of the ablative.
Only the case choice for √hu is register-sensitive here. In particular
there is no attempt to enumerate Vedic inflectional variants. The
Nyāsa on 2.3.3 specifically discusses the neuter ājyena.

We follow the Kāśikā and Nyāsa on 2.3.1–10. The expression test
concerns the particular kāraka relation. It does not reject an
independently proposed measure or upapada reading of the same token.
We do not resolve competing relations in a single analysis.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.3.htm
-/

namespace Panini.Derivation.CaseAlternatives

open Batch Grammar Integration
open B063 (Case Count)
open Paradigm (Gender)
open CaseRealization (generate fixed)

/-- Keep all spellings and all derivations, but project away the tags
when asking if a particular word could be heard. -/
def words (q : Roles.Choices) (stem : String) (g : Gender) (k : Nat) : List String :=
  (generate q stem g k).map Prod.snd

theorem word_iff (q : Roles.Choices) {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) {k : Nat} {n : Count} (hk : NumberCase.number? k = some n) (w : String) :
    w ∈ words q stem g k ↔ ∃ c ∈ q (Roles.nominalCount n), w ∈ Paradigm.forms b g c n := by
  simp [words, generate, hb, hk]
  constructor
  · rintro ⟨_, _, c, hc, hw, _, _⟩
    exact ⟨c, hc, hw⟩
  · rintro ⟨c, hc, hw⟩
    exact ⟨c, n, c, hc, hw, rfl, rfl⟩

/-- The queried count may differ from the number of the original reading. -/
theorem hears_iff (q : Roles.Choices) {stem b w : String} {g : Gender} {c : Case}
    {n m : Count} {k : Nat} (hb : Retroflex.base? stem = some b)
    (hw : w ∈ Paradigm.forms b g c n) (hk : NumberCase.number? k = some m) :
    w ∈ words q stem g k ↔ ∃ d ∈ q (Roles.nominalCount m), (d,m) ∈ Paradigm.readings g c n := by
  rw [word_iff q hb _ hk, ← Paradigm.search_exact hw]
  simp only [Paradigm.mem_search_iff]

theorem failed (q : Roles.Choices) (stem : String) (g : Gender) (k : Nat) :
    words q stem g k = [] ↔ Retroflex.base? stem = none ∨ k = 0 ∨
      ∃ n, NumberCase.number? k = some n ∧ q (Roles.nominalCount n) = [] := by
  rw [← (NumberCase.count_iff k).1]
  cases hb : Retroflex.base? stem with
  | none => simp [words, generate, hb]
  | some b =>
    cases hk : NumberCase.number? k with
    | none => simp [words, generate, hb, hk]
    | some n =>
      cases hq : q (Roles.nominalCount n) with
      | nil => simp [words, generate, hb, hk, hq]
      | cons c cs =>
        have hm : Paradigm.form b g c n ∈ words q stem g k :=
          (word_iff q hb g hk _).mpr ⟨c, by simp [hq], Paradigm.form_mem _ _ _ _⟩
        simp [List.ne_nil_of_mem hm, hq]

/-! ## Offered material

We keep one agent and one object of transitive √hu. A finite ending
expresses one of them. Extra analysed marks allow the expression test
to inspect a larger context. These are hypotheses about reference,
without any claim that all combinations are grammatical sentences.
On an expressed object the independent bare noun has only its
intrinsic nominal content, hence the nominative of 2.3.46.
-/

structure Offering where
  event : Nat
  agent : Nat
  item : Nat
  voice : Roles.Voice
  vedic : Bool
  extra : List B024.Mark := []

def Offering.slot (q : Offering) : B024.Slot := ⟨q.event, q.item, .karman⟩

def offered (q : Offering) : Roles.Choices :=
  let verb : B061.Use := {root := "hu", objectId := some q.item}
  let finite := Roles.finiteMark? verb q.event q.agent q.voice
  Roles.rows (finite.toList ++ q.extra) q.slot (.hu q.vedic)

def blocked (q : Offering) : Bool :=
  decide (q.voice = .passive) || B024.expressed q.extra q.slot

-- connects: Panini.Batch.B061 | Panini.Batch.B024 | offered_eq | Finite object expression blocks the relation before both √hu alternatives are mapped to case rows.
theorem offered_eq (q : Offering) (n : B026.Count) :
    offered q n = if blocked q then [.nom] else if q.vedic then [.acc, .instr] else [.acc] := by
  have hm : B024.expressed
      ((Roles.finiteMark? {root := "hu", objectId := some q.item} q.event q.agent q.voice).toList
        ++ q.extra) q.slot = blocked q := by
    rcases q with ⟨e,a,x,v,r,ms⟩
    cases v <;> simp [Roles.finiteMark?, Roles.Voice.denotes, B061.lakaraReadings,
      B024.expressed, Offering.slot, blocked]
  simp only [offered, Roles.rows, B024.assign, hm]
  cases blocked q <;> cases h : q.vedic <;> rfl

-- coverage: 2.3.1 | blocked_iff | Finite object expression or a matching non-sup mark removes both object cases. Marking a different role of the same person is insufficient.
-- connects: Panini.Batch.B024 | Panini.Grammar.Roles | blocked_iff | An independently licensed object reading of the finite ending has the same suppressing effect as a matching mark.
theorem blocked_iff (q : Offering) (n : B026.Count) :
    offered q n = [.nom] ↔ q.voice = .passive ∨
      ∃ m ∈ q.extra, m.slot = q.slot ∧ m.via ≠ .sup := by
  rw [← B024.expressed_iff]
  rw [offered_eq]
  by_cases h : q.voice = .passive <;> cases q.vedic <;> simp [blocked, h]

-- coverage: 2.3.2 | hears_acc | The accusative is always available to an unexpressed offering. A suppressed accusative spelling survives as nominative in the neuter and in the masculine dual only.
-- connects: Panini.Grammar.Roles | Panini.Grammar.Paradigm | hears_acc | Test the effect of suppressing an object case on the word heard, including all direct-case syncretisms.
theorem hears_acc (q : Offering) {stem b w : String} {g : Gender} {n : Count} {k : Nat}
    (hb : Retroflex.base? stem = some b) (hk : NumberCase.number? k = some n)
    (hw : w ∈ Paradigm.forms b g .acc n) :
    w ∈ words (offered q) stem g k ↔ blocked q = false ∨ g = .neuter ∨ n = .du := by
  rw [hears_iff _ hb hw hk, offered_eq]
  cases blocked q <;> cases q.vedic <;> cases g <;> cases n <;>
    simp [Paradigm.readings]

-- coverage: 2.3.3 | hears_instr | A regular instrumental spelling of the object identifies Vedic √hu and lack of expression. Its accusative counterpart remains possible.
-- connects: Panini.Batch.B024 | Panini.Derivation.CaseRealization | hears_instr | Invert the generated instrumental word even where its ending also has dative and ablative readings.
theorem hears_instr (q : Offering) {stem b w : String} {g : Gender} {n : Count} {k : Nat}
    (hb : Retroflex.base? stem = some b) (hk : NumberCase.number? k = some n)
    (hw : w ∈ Paradigm.forms b g .instr n) :
    (w ∈ words (offered q) stem g k ↔ blocked q = false ∧ q.vedic = true) ∧
    (w ∈ words (offered q) stem g k →
      ∀ z ∈ Paradigm.forms b g .acc n, z ∈ words (offered q) stem g k) := by
  have iff' : w ∈ words (offered q) stem g k ↔ blocked q = false ∧ q.vedic = true := by
    rw [hears_iff _ hb hw hk, offered_eq]
    cases blocked q <;> cases q.vedic <;> cases g <;> cases n <;>
      simp [Paradigm.readings]
  exact ⟨iff', fun h _ hz => (hears_acc q hb hk hz).mpr (.inl (iff'.mp h).1)⟩

def oblation (v : Roles.Voice) (vedic : Bool) (ms : List B024.Mark := []) : Offering :=
  ⟨7, 2, 4, v, vedic, ms⟩

theorem ajya :
    generate (offered (oblation .active true)) "ājya" .neuter 1 =
      [((.acc, .sg), "ājyam"), ((.instr, .sg), "ājyena")] ∧
    generate (offered (oblation .passive true)) "ājya" .neuter 1 =
      [((.nom, .sg), "ājyam")] ∧
    words (offered (oblation .active false)) "ājya" .neuter 1 = ["ājyam"] ∧
    words (offered (oblation .active true [⟨⟨7,4,.karman⟩,.krt⟩])) "ājya" .neuter 1 =
      ["ājyam"] ∧
    words (offered (oblation .active true
      [⟨⟨7,4,.karman⟩,.sup⟩, ⟨⟨6,4,.karman⟩,.krt⟩])) "ājya" .neuter 1 =
      ["ājyam","ājyena"] := by decide +kernel

/-! ## Extent or interval

An interval is supplied by two ordered coordinates in units of the
same noun. Every natural position in [lo, hi) denotes one whole unit.
For an extent, 'visited' records units covered throughout. Repetitions,
ordering and positions outside the span cannot make up for omissions.
For the other reading the endpoints are already identified as kāraka
occurrences. They can be two actions of the very same person. The noun
measures the intervening time or distance, independently of any
continuous occupation. Divisions into units are supplied, and the
number of units is computed. A single lexical unit such as dvyaha
would count as one.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.7.htm
-/

structure Span where
  axis : B024.Dimension
  lo : Nat
  hi : Nat

def Span.width (s : Span) : Nat := s.hi - s.lo

def cells (s : Span) (visited : List Nat) : List Bool :=
  (List.range s.width).map fun i => visited.contains (s.lo + i)

def Whole (s : Span) (visited : List Nat) : Prop :=
  s.lo < s.hi ∧ ∀ i, s.lo ≤ i → i < s.hi → i ∈ visited

theorem whole_iff (s : Span) (visited : List Nat) :
    cells s visited ≠ [] ∧ (cells s visited).all id = true ↔ Whole s visited := by
  simp [cells, Span.width, Whole]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨by omega, fun i h₁ h₂ => ?_⟩
    have he : i = s.lo + (i - s.lo) := by omega
    rw [he]
    exact h' _ (by omega)
  · rintro ⟨h, h'⟩
    exact ⟨by omega, fun _ hi => h' _ (by omega) (by omega)⟩

def measureRows (s : Span) (u : B024.MeasureUse) : Roles.Choices :=
  fixed ((B024.measure s.axis u).map Roles.localRow)

def extent (s : Span) (visited : List Nat) (ended attained : Bool) :
    String → Gender → List String :=
  fun stem g => words (measureRows s (.extent (cells s visited) ended attained)) stem g s.width

def interval (s : Span) (l r : B024.Slot) : String → Gender → List String :=
  fun stem g => words (measureRows s (.interval l r)) stem g s.width

def extentCase (ended attained : Bool) : Case :=
  if ended && attained then .instr else .acc

-- coverage: 2.3.5 | extent_iff | A gap-free time or distance extent yields precisely the accusative forms unless ending and result coincide.
-- coverage: 2.3.6 | extent_iff | Instrumental forms require coverage of every unit, cessation and attainment, with number from the actual span.
-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | extent_iff | Compute cell coverage from positions and pass the selected case and measured count to word formation.
theorem extent_iff (s : Span) (visited : List Nat) (ended attained : Bool)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender) {n : Count}
    (hk : NumberCase.number? s.width = some n) (w : String) :
    w ∈ extent s visited ended attained stem g ↔
      s.axis ≠ .weight ∧ Whole s visited ∧
      w ∈ Paradigm.forms b g (extentCase ended attained) n := by
  unfold extent
  rw [word_iff _ hb _ hk, ← whole_iff]
  simp only [measureRows, fixed, List.mem_map, B024.measure, B024.guarded_mem,
    decide_eq_true_eq, Bool.and_eq_true, List.mem_singleton]
  cases ended <;> cases attained <;> simp [extentCase, Roles.localRow, and_assoc]

-- coverage: 2.3.7 | interval_iff | Either case on either axis, accepting all and only the locative and ablative spellings of the interval between distinct role occurrences.
-- connects: Panini.Batch.B024 | Panini.Derivation.CaseRealization | interval_iff | The two interval prescriptions survive the measured count and the two pause choices of singular ablative.
theorem interval_iff (s : Span) (l r : B024.Slot)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Gender) {n : Count}
    (hk : NumberCase.number? s.width = some n) (w : String) :
    w ∈ interval s l r stem g ↔
      s.axis ≠ .weight ∧ l ≠ r ∧
      (w ∈ Paradigm.forms b g .loc n ∨ w ∈ Paradigm.forms b g .abl n) := by
  unfold interval
  rw [word_iff _ hb _ hk]
  by_cases h : s.axis = .weight <;> by_cases he : l = r <;>
    simp [measureRows, fixed, B024.measure, B024.guarded, Roles.localRow, h, he,
      or_and_right, exists_or]

private theorem intersection (g : Gender) (ended attained : Bool) (n m : Count) :
    ((.loc,m) ∈ Paradigm.readings g (extentCase ended attained) n ∨
     (.abl,m) ∈ Paradigm.readings g (extentCase ended attained) n) ↔
    n = .du ∧ (if ended && attained then m = .du else g = .neuter ∧ m = .sg) := by
  cases g <;> cases ended <;> cases attained <;> cases n <;> cases m <;> decide

/-- Keep the same unit noun and axis but allow distinct spans and
counts in the two analyses. Complete extent in the sense of 2.3.6 can
meet interval ablative in the dual. Accusative dual can instead meet
singular locative, and only in the neuter. -/
-- connects: Panini.Grammar.Paradigm | Panini.Integration.NumberCase | also_interval | A spelling shared by extent and interval forces exact counts, including a two-unit versus one-unit ambiguity.
theorem also_interval (s t : Span) (l r : B024.Slot) (visited : List Nat)
    (ended attained : Bool) {stem b w : String} {g : Gender}
    (hb : Retroflex.base? stem = some b) (ha : t.axis = s.axis)
    (hw : w ∈ extent s visited ended attained stem g) :
    w ∈ interval t l r stem g ↔ l ≠ r ∧ s.width = 2 ∧
      (if ended && attained then t.width = 2 else g = .neuter ∧ t.width = 1) := by
  cases hs : NumberCase.number? s.width with
  | none => simp [extent, words, generate, hs] at hw
  | some n =>
    obtain ⟨hd, _, hg⟩ := (extent_iff s visited ended attained hb g hs w).mp hw
    cases ht : NumberCase.number? t.width with
    | none =>
      have hz := (NumberCase.count_iff _).1.mp ht
      simp [interval, words, generate, ht, hz, NumberCase.number?, B014.select, B014.column]
    | some m =>
      rw [interval_iff t l r hb _ ht, ← Paradigm.mem_search_iff, ← Paradigm.mem_search_iff,
        Paradigm.search_exact hg, intersection, ha, ← (NumberCase.count_iff s.width).2.2.1,
        ← (NumberCase.count_iff t.width).2.2.1, ← (NumberCase.count_iff t.width).2.1]
      simp [hs, ht, hd]

theorem measures :
    extent ⟨.time, 3, 5⟩ [4,4,3] true true "māsa" .masc = ["māsābhyām"] ∧
    extent ⟨.time, 3, 5⟩ [4,4,2] true true "māsa" .masc = [] ∧
    extent ⟨.time, 3, 5⟩ [3,4] true false "māsa" .masc = ["māsau"] ∧
    interval ⟨.time, 3, 5⟩ ⟨1,7,.kartr⟩ ⟨2,7,.kartr⟩ "māsa" .masc =
      ["māsayoḥ","māsābhyām"] ∧
    interval ⟨.time, 3, 5⟩ ⟨1,7,.kartr⟩ ⟨1,7,.kartr⟩ "māsa" .masc = [] ∧
    extent ⟨.distance, 3, 5⟩ [3,4] false false "yojana" .neuter = ["yojane"] ∧
    interval ⟨.distance, 0, 1⟩ ⟨1,7,.kartr⟩ ⟨1,9,.karman⟩ "yojana" .neuter =
      ["yojane","yojanāt","yojanād"] := by decide +kernel

/-! ## Independent upapada readings

The two lexical forms in 2.3.4 must be indeclinables. The Nyāsa
distinguishes a feminine form and an instrumental singular of antara.
For the remaining cues the candidate particle and its reading are
supplied. With adhi the link identifies just one of the two relata.
The sample uses the ordinary landmark interpretation, a supplied
standard and total, exclusion and a supplied āṅ limit. The separate
exchange uses of prati are outside this sample.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.8.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.10.htm
-/

inductive Head where
  | antara | antarena
  deriving DecidableEq, Repr

inductive Use where
  | between | without | declined
  deriving DecidableEq, Repr

inductive Cue where
  | medial (h : Head) (reading : Use)
  | landmark (p : B024.Particle)
  | excess (p : B024.Particle) (total standard : Nat)
  | authority (p : B024.Particle)
  | exclusion (p : B024.Particle)
  | limit (p : B024.Particle)
  deriving Repr

def governor : Cue → Option B024.Governor
  | .medial _ .declined | .medial .antara .without => none
  | .medial .antara _ => some (.lexical "अन्तरा" false)
  | .medial .antarena _ => some (.lexical "अन्तरेण" false)
  | .landmark p => some (.particle p .indication)
  | .excess p t s => if s < t then some (.particle p .excess) else none
  | .authority p => some (.particle p .lordship)
  | .exclusion p => some (.particle p .exclusion)
  | .limit p => some (.particle p .limit)

def linked (r : Cue) (d x : Nat) : Roles.Choices :=
  fixed ((governor r).toList.flatMap fun h => (B024.govern h d x).map Roles.localRow)

def prescribed : Cue → Option Case
  | .medial _ .between | .medial .antarena .without
  | .landmark .anu | .landmark .prati | .landmark .pari => some .acc
  | .excess .upa t s => if s < t then some .loc else none
  | .authority .adhi => some .loc
  | .exclusion .apa | .exclusion .pari | .limit .ang => some .abl
  | _ => none

-- coverage: 2.3.4 | linked_eq | A linked nominal receives accusative with either medial indeclinable. Only antareṇa also works in the privative sense. Inflected homographs fail.
-- coverage: 2.3.8 | linked_eq | Linked landmarks take accusative with anu, prati and pari.
-- coverage: 2.3.9 | linked_eq | The strict excess standard of upa and the selected argument of adhi take locative.
-- coverage: 2.3.10 | linked_eq | Exclusion with apa and pari and the limit use of āṅ give ablative, replacing the default accusative.
theorem linked_eq (r : Cue) (d x : Nat) (n : B026.Count) :
    linked r d x n = if d = x then (prescribed r).toList else [] := by
  by_cases h : d = x
  · subst x
    rw [if_pos rfl]
    simp only [linked, fixed, B024.govern, B024.guarded, decide_true, if_true]
    cases r with
    | medial h u => cases h <;> cases u <;> rfl
    | excess p t s =>
      by_cases h : s < t <;> cases p <;> simp only [linked, governor, h, prescribed] <;> rfl
    | landmark p | authority p | exclusion p | limit p => cases p <;> rfl
  · simp [linked, fixed, B024.unrelated_token _ h, h]

-- connects: Panini.Batch.B024 | Panini.Grammar.Paradigm | antarena | An actual instrumental spelling of antara cannot license a case by its shape alone.
theorem antarena :
    Paradigm.derive? "antara" .neuter .instr 1 = some ["antareṇa"] ∧
    words (linked (.medial .antarena .declined) 3 3) "yatna" .masc 1 = [] ∧
    words (linked (.medial .antarena .without) 3 3) "yatna" .masc 1 = ["yatnam"] ∧
    words (linked (.medial .antara .without) 3 3) "yatna" .masc 1 = [] ∧
    words (linked (.medial .antarena .without) 3 2) "yatna" .masc 1 = [] := by
  decide +kernel

private theorem cue_cases (r : Cue) :
    prescribed r = none ∨ prescribed r = some .acc ∨
      prescribed r = some .loc ∨ prescribed r = some .abl := by
  cases r with
  | medial h u => cases h <;> cases u <;> decide
  | excess p t s => by_cases h : s < t <;> cases p <;> simp [prescribed, h]
  | landmark p | authority p | exclusion p | limit p => cases p <;> decide

private theorem object_cases (q : Offering) (n : Count) (c : Case)
    (hc : c ∈ offered q (Roles.nominalCount n)) : c = .nom ∨ c = .acc ∨ c = .instr := by
  rw [offered_eq] at hc
  split at hc
  · exact .inl (by simpa using hc)
  · right
    split at hc
    · simpa using hc
    · exact .inl (by simpa using hc)

/-- The compared readings concern the same stem and word. Their assumed
numbers can differ. A surface match between two analyses does not
combine them into one syntactic relation. -/
-- connects: Panini.Derivation.CaseRealization | Panini.Grammar.Paradigm | also_linked | Exactly when a generated offering can be reanalysed under one of the linked cues, including count-changing locative ambiguity.
theorem also_linked (q : Offering) (r : Cue) (d x : Nat)
    {stem b w : String} {g : Gender} {c : Case} {n m : Count} {k j : Nat}
    (hb : Retroflex.base? stem = some b) (hj : NumberCase.number? j = some m)
    (hw : ((c,n), w) ∈ generate (offered q) stem g k) :
    w ∈ words (linked r d x) stem g j ↔ d = x ∧
      ((prescribed r = some .acc ∧ m = n ∧ (c = .acc ∨ c = .nom ∧ (g = .neuter ∨ n = .du))) ∨
       (prescribed r = some .loc ∧ g = .neuter ∧ n = .du ∧ m = .sg ∧ (c = .nom ∨ c = .acc)) ∨
       (prescribed r = some .abl ∧ c = .instr ∧ n = .du ∧ m = .du)) := by
  rw [CaseRealization.generate_iff, CaseRealization.mem_analyze,
    Paradigm.analyze, hb] at hw
  obtain ⟨_, ha, hc⟩ := hw
  have hf := (Paradigm.mem_search_iff _ _ _ _ _).mp ha
  rw [hears_iff _ hb hf hj, linked_eq]
  by_cases h : d = x
  · rw [if_pos h, and_iff_right h]
    rcases cue_cases r with hr | hr | hr | hr
    · simp [hr]
    all_goals
      rw [hr]
      simp only [Option.toList_some, List.mem_singleton, exists_eq_left]
      rcases object_cases q n c hc with rfl | rfl | rfl <;>
        cases g <;> cases n <;> cases m <;> decide
  · simp [h]

theorem readings :
    words (linked (.landmark .pari) 3 3) "vṛkṣa" .masc 1 = ["vṛkṣam"] ∧
    words (linked (.exclusion .pari) 3 3) "vṛkṣa" .masc 1 = ["vṛkṣāt", "vṛkṣād"] ∧
    words (linked (.excess .upa 4 3) 3 3) "droṇa" .masc 1 = ["droṇe"] ∧
    words (linked (.excess .upa 3 3) 3 3) "droṇa" .masc 1 = [] ∧
    words (linked (.authority .adhi) 3 4) "deva" .masc 1 = [] ∧
    words (linked (.limit .ang) 3 3) "grāma" .masc 1 = ["grāmāt","grāmād"] := by
  decide +kernel

end Panini.Derivation.CaseAlternatives
