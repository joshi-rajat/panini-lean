import Panini.Derivation.Homogeneity
import Panini.Derivation.WordAccent
import Panini.Derivation.Recitation
import Panini.Batch.B189

/-!
# Half-mātrā timing on a segmented reading

The unit of analysis is a single vowel, with the three integral
durations of 1.2.27. A pair of short vowels is never resegmented into
one long one. Only the vowel contributes to the clock here. An empty
consonant track says nothing about actual consonant duration. High and
low are relative registers. We follow B006 in using the low remainder
of svarita, setting aside the variant on short svarita in the Kāśikā.
The independent accents from WordAccent are read before any further
dependent accent or junction operations. In particular, low is realized
as anudātta at that stage. Recitation supplies separately chosen pluta
marks on the original vowel, before any subsequent treatment of ec.

For distant calls we follow the Nyāsa on 8.2.84. The compositional
reading keeps the newly assigned final high pluta and levels the
remainder. We use the non-eastern branch without he/hai. The ritual
comparison below is at the whole-unit stage of 1.2.34. Its inputs omit
vauṣaṭ and the later special recitations.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.84.htm
-/

namespace Panini.Derivation.AccentTime
open Batch Grammar
open B006 (Quantity Accent Register contour matras)
open B189 (Segment WordForm)
open B163 (Phone Stem)

/-- The duration inferred from a sample count must reproduce the exact
list, including its last sample. In particular integer division by two
alone would accept a spurious final half-mātrā. -/
def measure (src : Sound) (r : List Register) : Option (Quantity × Accent) := do
  let q ← B006.quantityAt src (r.length / 2)
  let a ← B006.readAccent src r
  if contour q a = r then some (q, a) else none

theorem sample_length (q : Quantity) (a : Accent) :
    (contour q a).length = 2 * matras q := by cases q <;> cases a <;> rfl

private theorem measure_contour (src : Sound) (hs : src ∈ decode .a 4)
    (q : Quantity) (a : Accent) : measure src (contour q a) = some (q, a) := by
  have h := (B006.accentRoundTrip src q a).mpr hs
  simp only [B006.retime, if_pos hs, Option.bind_some] at h
  change B006.readAccent src (contour q a) = some a at h
  have hq := (B006.quantityAt_iff src ((contour q a).length / 2) q).mpr
    ⟨hs, by rw [sample_length]; omega⟩
  simp [measure, hq, h]

-- coverage: 1.2.27 | measure_iff | A complete half-mātrā trace determines a single vowel's integral duration and rejects all odd and overlong traces.
-- coverage: 1.2.28 | measure_iff | A named quantity and accent are recoverable together exactly on their single-vowel realizations.
theorem measure_iff (src : Sound) (r : List Register) (q : Quantity) (a : Accent) :
    measure src r = some (q, a) ↔ src ∈ decode .a 4 ∧ r = contour q a := by
  constructor
  · intro h
    cases hq : B006.quantityAt src (r.length / 2) with
    | none => simp [measure, hq] at h
    | some d =>
      cases ha : B006.readAccent src r with
      | none => simp [measure, hq, ha] at h
      | some p =>
        by_cases he : contour d p = r
        · simp [measure, hq, ha, he] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨((B006.quantityAt_iff ..).mp hq).1, he.symm⟩
        · simp [measure, hq, ha, he] at h
  · rintro ⟨hs, rfl⟩
    exact measure_contour _ hs _ _

-- coverage: 1.2.29 | accent_tests | A licensed unlevelled trace lacks low samples exactly for udātta.
-- coverage: 1.2.30 | accent_tests | A licensed unlevelled trace lacks high samples exactly for anudātta.
-- coverage: 1.2.31 | accent_tests | Both registers occur within the very same accepted vowel exactly for svarita.
-- coverage: 1.2.32 | accent_tests | The accepted mixed trace has just its initial half-mātrā high in every quantity.
theorem accent_tests {src : Sound} {r : List Register} {q : Quantity} {a : Accent}
    (h : measure src r = some (q, a)) :
    (.low ∉ r ↔ a = .udatta) ∧ (.high ∉ r ↔ a = .anudatta) ∧
    (.high ∈ r ∧ .low ∈ r ↔ a = .svarita) ∧
    (a = .svarita ↔ r = .high :: List.replicate (2 * matras q - 1) .low) := by
  rw [((measure_iff ..).mp h).2]
  cases q <;> cases a <;> decide

def quantity : B189.Quantity → Quantity
  | .short => .hrasva | .long => .dirgha | .pluta => .pluta

def accent : B189.Accent → Accent
  | .anudatta => .anudatta | .udatta => .udatta | .svarita => .svarita

def ordinary (v : B127.V) : B189.Quantity :=
  match Homogeneity.normalQuantity v with
  | .short => .short | .long => .long | .protracted => .pluta

def pitch : B190.Pitch → B189.Accent
  | .anudatta => .anudatta | .udatta => .udatta | .svarita => .svarita

/-- An unmarked slot keeps its ordinary lexical accent. Marked slots
carry both a quantity instruction and a replacement pitch. -/
def slot (s : B190.Slot) (lexical : B189.Accent) : Segment :=
  let v := Recitation.asOrdinary s.1.2
  .v (Phonemes.ofVowel v).base (if s.2.isSome then .pluta else ordinary v)
    ((s.2.map pitch).getD lexical)

def samples : Segment → List Register
  | .v _ q a => contour (quantity q) (accent a)
  | _ => []

-- coverage: 1.2.27 | slot_exact | Recover the actual duration on every spoken vowel, including three mātrās exactly for a protraction mark.
-- connects: Panini.Derivation.Recitation | Panini.Derivation.Homogeneity | slot_exact | Ordinary timbre and duration from the expanded inventory agree with the unmarked segmented reading.
-- connects: Panini.Batch.B006 | Panini.Batch.B190 | slot_exact | The measured duration and pitch of the trace reconstruct the assigned prolation or ordinary lexical reading.
theorem slot_exact (s : B190.Slot) (old : B189.Accent) (q : Quantity) (a : Accent) :
    measure (Phonemes.ofVowel (Recitation.asOrdinary s.1.2)).base
      (samples (slot s old)) = some (q, a) ↔
      B190.matras s = matras q ∧ a = accent ((s.2.map pitch).getD old) := by
  let v := Recitation.asOrdinary s.1.2
  let d := if s.2.isSome then B189.Quantity.pluta else ordinary v
  have hs : (Phonemes.ofVowel v).base ∈ decode .a 4 := by
    generalize v = w
    cases w <;> decide
  have hd : B190.matras s = matras (quantity d) := by
    obtain ⟨⟨onset, site⟩, mark⟩ := s
    cases mark <;> cases site <;> rfl
  have hi (x y : Quantity) : matras x = matras y ↔ x = y := by
    cases x <;> cases y <;> decide
  change measure _ (contour (quantity d) (accent ((s.2.map pitch).getD old))) = _ ↔ _
  rw [measure_contour _ hs, hd, hi]
  simp [eq_comm]


/-- The sound representative for the measurement is taken from the
unmarked input clause. A mark on an earlier vowel is irrelevant here. -/
def finals (c : B190.Clause) (setting : Recitation.Setting) (old : B189.Accent) :=
  (Recitation.readings c setting).map fun r =>
    measure (Phonemes.ofVowel (Recitation.asOrdinary c.last.last.2)).base
      (samples (slot r.last.last old))

-- connects: Panini.Derivation.Recitation | Panini.Batch.B006 | final_iff | Invert any selected final trace against exactly the licensed readings of the original segmented clause.
theorem final_iff (c : B190.Clause) (setting : Recitation.Setting) (old : B189.Accent)
    (q : Quantity) (a : Accent) :
    some (q, a) ∈ finals c setting old ↔
      ∃ r ∈ Recitation.readings c setting, B190.matras r.last.last = matras q ∧
        a = accent ((B190.finalPitch r |>.map pitch).getD old) := by
  have he (r : B190.Reading) (hr : r ∈ Recitation.readings c setting) :
      c.last.last.2 = r.last.last.1.2 := by
    rw [← (Recitation.original_end c setting).2 r hr]
    rfl
  rw [finals, List.mem_map]
  constructor
  · rintro ⟨r, hr, h⟩
    rw [he r hr] at h
    exact ⟨r, hr, (slot_exact ..).mp h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, by rw [he r hr]; exact (slot_exact ..).mpr h⟩

-- coverage: 8.2.100 | question_fall | Low and mixed three-mātrā alternatives remain distinct when measured at the original question ending.
-- coverage: 8.2.105 | question_fall | Contrast narration, which lacks the uniformly low question alternative.
theorem question_fall (c : B190.Clause) (old : B189.Accent) :
    finals c (.discourse .question) old =
      [some (.pluta, .anudatta), some (.pluta, .svarita)] ∧
    finals c (.discourse .narration) old = [some (.pluta, .svarita)] ∧
    finals c (.discourse .praise) old = [some (.pluta, .anudatta)] := by
  have h (p : B190.Pitch) :
      measure (Phonemes.ofVowel (Recitation.asOrdinary c.last.last.2)).base
        (samples (slot (c.last.last, some p) old)) =
        some (.pluta, accent (pitch p)) :=
    (slot_exact (c.last.last, some p) old _ _).mpr ⟨(B190.three_iff_marked _).mpr (by simp), rfl⟩
  simp only [finals, Recitation.readings, B190.discourse, List.map_cons, List.map_nil,
    B190.throughout, B190.close, B190.terminal, h]
  exact ⟨rfl, rfl, rfl⟩

/-! ## What can be recovered from level and distinct readings?

Each segment retains its sound representative. A level vowel has one
unclassified sample per half-mātrā, distinct from either register of a
differentiated vowel. The technical ru is kept separate. -/

inductive Frame where
  | ru
  | c (base : Sound)
  | v (base : Sound) (trace : List (Option Register))
  deriving DecidableEq, Repr

def track (flat : Bool) (q : B189.Quantity) (a : B189.Accent) :=
  (contour (quantity q) (accent a)).map fun r => if flat then none else some r

def emit (flat : Bool) : Segment → Frame
  | .ru => .ru
  | .c x => .c x
  | .v x d a => .v x (track flat d a)

def clock : Frame → Nat
  | .v _ r => r.length
  | _ => 0

theorem duration_fixed (x : Segment) (flat : Bool) :
    clock (emit flat x) = (samples x).length := by
  cases x <;> simp [emit, clock, samples, track]

/-- Equality key only. The dummy low in this key is never pronounced. -/
def key (flat : Bool) : Segment → Segment
  | .v x d a => .v x d (if flat then .anudatta else a)
  | x => x

private theorem track_eq (flat : Bool) (d e : B189.Quantity) (a b : B189.Accent) :
    track flat d a = track flat e b ↔
      d = e ∧ (if flat then B189.Accent.anudatta else a) =
        (if flat then B189.Accent.anudatta else b) := by
  cases flat <;> cases d <;> cases e <;> cases a <;> cases b <;> decide

theorem emit_eq (flat : Bool) (x y : Segment) :
    emit flat x = emit flat y ↔ key flat x = key flat y := by
  cases x <;> cases y <;> simp [emit, key, track_eq]

def perform (flat : Bool) (w : WordForm) := w.map (emit flat)

theorem same_reading (flat : Bool) (w z : WordForm) :
    perform flat w = perform flat z ↔ w.map (key flat) = z.map (key flat) := by
  induction w generalizing z with
  | nil => cases z <;> simp [perform]
  | cons x w ih =>
    cases z with
    | nil => simp [perform]
    | cons y z =>
      change emit flat x :: perform flat w = emit flat y :: perform flat z ↔ _
      simp only [List.cons.injEq, emit_eq, ih, List.map_cons]

theorem distinct_inj (w z : WordForm) :
    perform false w = perform false z ↔ w = z := by
  have he : key false = id := funext (fun x => by cases x <;> rfl)
  rw [same_reading, he, List.map_id, List.map_id]


/-! ## Ordinary word readings

Call `score` on aligned readings. With this invariant the tone fallback
is never used. No tone is fitted to the consonant slots and the phone,
rather than a count of written characters, determines the duration. -/

abbrev Entry := Phone × Option B132.Tone

def fromTone : B132.Tone → B189.Accent
  | .low => .anudatta | .udatta => .udatta | .svarita => .svarita

def lexical (x : Entry) : Segment :=
  match Phonemes.asVowel? x.1 with
  | none => .c x.1.base
  | some v => .v x.1.base (ordinary v) (fromTone (x.2.getD .low))

def score (w : WordAccent.Reading) := w.map lexical

def toTone : Segment → Option B132.Tone
  | .v _ _ .anudatta => some .low
  | .v _ _ .udatta => some .udatta
  | .v _ _ .svarita => some .svarita
  | _ => none

-- coverage: 1.2.28 | lexical_site | Exactly the aligned vowel slots have a nonempty track. Timing ignores every consonant slot, including aspirates.
-- connects: Panini.Grammar.Phonemes | Panini.Derivation.WordAccent | recover_tones | Scoring each phone and projecting to tones recovers the full contour of any aligned reading.
theorem lexical_site (x : Entry) (h : x.2.isSome = B163.vowel x.1) :
    toTone (lexical x) = x.2 ∧
    ((samples (lexical x)).length > 0 ↔ B163.vowel x.1 = true) := by
  obtain ⟨p, t⟩ := x
  have he := Phonemes.asVowel_exact p
  change t.isSome = B163.vowel p at h
  dsimp only
  cases t with
  | none =>
    have hn : Phonemes.asVowel? p = none := by simpa [← h] using he
    simp [lexical, hn, ← h, toTone, samples]
  | some t =>
    rw [← h] at he
    cases hv : Phonemes.asVowel? p with
    | none => simp [hv] at he
    | some v =>
      simp only [lexical, hv, Option.getD_some, ← h]
      cases t <;> generalize ordinary v = d <;> cases d <;> exact ⟨rfl, iff_of_true (Nat.succ_pos _) rfl⟩

theorem recover_tones (w : WordAccent.Reading) (h : WordAccent.aligned w) :
    (score w).filterMap toTone = WordAccent.contour w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hw : WordAccent.aligned w := fun z hz => h z (.tail _ hz)
    simp only [score, WordAccent.contour, List.map_cons, List.filterMap_cons,
      (lexical_site x (h x (.head _))).1]
    have e := ih hw
    unfold score WordAccent.contour at e
    rw [e]

private theorem level_key (w : WordAccent.Reading) :
    (score w).map (key true) =
      (WordAccent.erase w).map (fun p => key true (lexical (p, none))) := by
  simp only [score, WordAccent.erase, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, lexical]
  split <;> rfl

-- connects: Panini.Derivation.WordAccent | Panini.Batch.B189 | alternatives_eq | For any two readings on one stem, the ordinary trace distinguishes them exactly. The level trace retains their phones and durations with no pitch distinction.
theorem alternatives_eq (w z : WordAccent.Reading) (hw : WordAccent.aligned w)
    (hz : WordAccent.aligned z) (he : WordAccent.erase w = WordAccent.erase z)
    (flat : Bool) :
    perform flat (score w) = perform flat (score z) ↔ flat = true ∨ w = z := by
  cases flat with
  | true => simp [same_reading, level_key, he]
  | false =>
    rw [distinct_inj]
    constructor
    · intro hs
      have ht : WordAccent.contour w = WordAccent.contour z := by
        rw [← recover_tones w hw, ← recover_tones z hz, hs]
      have ha := (WordAccent.inverse w).mpr hw
      rw [he, ht, (WordAccent.inverse z).mpr hz] at ha
      exact .inr (Option.some.inj ha.symm)
    · rintro (h | rfl)
      · contradiction
      · rfl

def tags (w : WordForm) : List B006.Nucleus :=
  w.filterMap (fun x => match x with
    | .v _ _ a => some (.other, accent a)
    | _ => none)

def level (o : B006.Occasion) (w : WordForm) : Bool :=
  (B006.readings o (tags w)).contains (.level (tags w).length)

/-- Projection to the non-cry reading. The raised cry needs its own
realization, and is excluded in the ritual theorems. -/
def ritual (part : B006.Rite) (w : WordAccent.Reading) : Option (List Frame) :=
  if part = .vausat then none else
    some (perform (level (.sacrifice part) (score w)) (score w))

theorem level_rite (part : B006.Rite) (w : WordForm) :
    level (.sacrifice part) w = decide (part ≠ .japa ∧ part ≠ .nyunkha ∧ part ≠ .saman) := by
  apply Bool.eq_iff_iff.mpr
  simp [level, (B006.ritualExceptions part (tags w)).1]

-- coverage: 1.2.34 | ritual_eq | On the same underlying phones, only japa, nyūṅkha and sāman distinguish different supplied accents in this non-cry comparison.
-- connects: Panini.Batch.B006 | Panini.Derivation.WordAccent | ritual_eq | Determine collapse of two independently assigned, timed readings under the ritual exceptions.
theorem ritual_eq (part : B006.Rite) (h : part ≠ .vausat)
    (w z : WordAccent.Reading) (hw : WordAccent.aligned w)
    (hz : WordAccent.aligned z) (he : WordAccent.erase w = WordAccent.erase z) :
    ritual part w = ritual part z ↔
      (part ≠ .japa ∧ part ≠ .nyunkha ∧ part ≠ .saman) ∨ w = z := by
  simp only [ritual, h, if_false, Option.some.injEq, level_rite, alternatives_eq w z hw hz he,
    decide_eq_true_eq]


/-- Comparing the two registers on derived words tests the acoustical
projection. It does not posit a ritual context for any given form. -/
def derived (base : String) (xs : Stem) (aff : B132.Affix) (flat : Bool) :=
  (WordAccent.readings base xs aff).map (fun w => perform flat (score w))

-- coverage: 6.1.194 | derived_contrast | Ṇamul's two independent alternatives on a polysyllabic base remain distinct in the timed reading.
-- coverage: 6.1.196 | derived_contrast | Augmented thal yields three or four different independent traces, all of one underlying duration profile.
-- connects: Panini.Derivation.WordAccent | Panini.Batch.B006 | derived_contrast | Every licensed accent alternative survives half-mātrā sampling, while the level projection identifies all readings of one derivative.
theorem derived_contrast (base : String) (xs : Stem) (aff : B132.Affix)
    (k : Nat) (hw : WordAccent.width xs = k + 1) :
    (derived base xs aff false).length = WordAccent.count k aff ∧
    (derived base xs aff false).Nodup ∧
    ∃ z, derived base xs aff true = List.replicate (WordAccent.count k aff) z := by
  obtain ⟨hl, hd⟩ := WordAccent.distinct_count base xs aff k hw
  have hu {w z : WordAccent.Reading} (hw : w ∈ WordAccent.readings base xs aff)
      (hz : z ∈ WordAccent.readings base xs aff) (flat : Bool) :
      perform flat (score w) = perform flat (score z) ↔ flat = true ∨ w = z := by
    obtain ⟨ew, aw, _⟩ := (WordAccent.readings_iff ..).mp hw
    obtain ⟨ez, az, _⟩ := (WordAccent.readings_iff ..).mp hz
    exact alternatives_eq w z aw az (ew.trans ez.symm) flat
  refine ⟨by rw [derived, List.length_map, hl], ?_, ?_⟩
  · apply List.pairwise_map.mpr
    exact hd.imp_of_mem fun hw hz ne eq => ne (((hu hw hz false).mp eq).resolve_left (by decide))
  · have hn : WordAccent.count k aff ≠ 0 := by
      unfold WordAccent.count
      split <;> (try split) <;> decide
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil (WordAccent.readings base xs aff)
      (by intro he; rw [he] at hl; exact hn hl.symm)
    refine ⟨perform true (score w), ?_⟩
    rw [derived, ← hl, List.map_eq_replicate_iff]
    exact fun z hz => (hu hz hw true).mpr (.inl rfl)

/-! ## Distant address

The B006 decision covers the utterance. A new pluta assigned by B189
overrides this setting locally. Inputs have no previous protraction.
The Boolean `final` says that the vocative stands at the end. It is
independent of the pragmatic distance condition. -/

def ordinaryInput (w : WordForm) := ∀ x ∈ w, ∀ src a, x ≠ Segment.v src .pluta a

def callFrame (flat : Bool) (x : Segment) : Frame :=
  match x with
  | .v _ .pluta _ => emit false x
  | _ => emit flat x

def address (distant final : Bool) (lead word : WordForm) :=
  let flat := level (.speech true distant) (lead ++ word)
  (B189.realize (.address distant final) false lead word).map (List.map (callFrame flat))

private theorem flat_word {w : WordForm} (hw : ordinaryInput w) :
    w.map (callFrame true) = perform true w := by
  apply List.map_congr_left
  intro x hx
  cases x with
  | v src d a =>
    cases d
    · rfl
    · rfl
    · exact False.elim (hw _ hx src a rfl)
  | _ => rfl

theorem level_speech (addressed distant : Bool) (w : WordForm) :
    level (.speech addressed distant) w = (addressed && distant) := by
  cases addressed <;> cases distant <;> simp [level, B006.readings]

-- coverage: 1.2.33 | call_exact | A distant address levels even the earlier vowels. Only a sentence-final vocative gets the exceptional final high pluta.
-- coverage: 1.2.28 | call_exact | The actual pitch and protraction target precedes any coda, whose consonants have no vowel samples.
-- coverage: 8.2.84 | call_exact | In the non-eastern non-particle case the final call has six high half-mātrās. Nearby and nonfinal calls have no new protraction.
-- connects: Panini.Batch.B006 | Panini.Batch.B189 | call_exact | Use the same address distance at both stages while keeping pragmatic address separate from vocative position.
theorem call_exact (lead left : WordForm) (base : Sound) (d : B189.Quantity)
    (a : B189.Accent) (coda : List Sound) (hl : ordinaryInput lead)
    (hp : ordinaryInput left) (hd : d ≠ .pluta) :
    let word := left ++ .v base d a :: coda.map Segment.c
    address true true lead word =
      [perform true lead ++ perform true left ++
        .v base (List.replicate 6 (some .high)) :: coda.map Frame.c] ∧
    address true false lead word = [perform true (lead ++ word)] ∧
    ∀ final, address false final lead word = [perform false (lead ++ word)] := by
  have h₁ : callFrame true (.v base d a) = emit true (.v base d a) := by
    cases d <;> first | rfl | contradiction
  have h₂ : callFrame false = emit false := by
    funext x
    cases x with
    | v src q t => cases q <;> rfl
    | _ => rfl
  dsimp only
  simp only [address, level_speech, B189.realize, B189.readings, B189.lastVowelOnly,
    Bool.true_and, Bool.and_false, Bool.false_and, if_true, Bool.false_eq_true, if_false,
    List.map_cons, List.map_nil, List.map_append, flat_word hl, flat_word hp, h₁, h₂]
  simp [perform, List.map_map, Function.comp_def, emit, callFrame, List.append_assoc]
  <;> rfl


/-! ## Why preserving boundaries matters

This final experiment deliberately discards the intervening boundary.
It compares register sequences only, without asserting that a new vowel
is licensed. The timing test alone does not check an inventory's
restrictions on particular combinations of quality and quantity. As
in B189, typed vowel slots in input words stand for actual vowels. -/

def continuation : Accent → Accent
  | .udatta => .udatta
  | .anudatta | .svarita => .anudatta

private theorem unsegmented (p q : Quantity) (a b : Accent) :
    measure .a (contour p a ++ contour q b) =
      if b = continuation a then
        (B006.quantityAt .a (matras p + matras q)).map (·, a)
      else none := by
  cases p <;> cases q <;> cases a <;> cases b <;> decide

-- coverage: 1.2.27 | lost_boundary | Exact ambiguity of a single-vowel duration test if applied across two adjacent vowels after dropping their boundary.
-- coverage: 1.2.32 | lost_boundary | A second onset of a high-to-low fall can never continue one svarita. Only a uniform low trace extends the first fall.
theorem lost_boundary (p q d : Quantity) (a b c : Accent) :
    contour p a ++ contour q b = contour d c ↔
      matras p + matras q = matras d ∧ b = continuation a ∧ a = c := by
  have h := measure_iff .a (contour p a ++ contour q b) d c
  rw [unsegmented, and_iff_right (show Sound.a ∈ decode .a 4 by decide)] at h
  rw [← h]
  split
  · rename_i he
    simp [B006.quantityAt_iff, he, show Sound.a ∈ decode .a 4 by decide]
    exact ⟨fun ⟨_, hm, hq, ha⟩ => ⟨hq ▸ hm, ha⟩, fun ⟨hm, ha⟩ => ⟨d, hm, rfl, ha⟩⟩
  · rename_i hn
    simp [hn]

theorem timing_controls :
    measure .t [.high, .low] = none ∧
    measure .i [.high, .low, .low] = none ∧
    measure .u [.high, .high, .low, .low] = none ∧
    measure .a [.high, .low, .low, .low] = some (.dirgha, .svarita) ∧
    samples (lexical (.listed .ai, some .udatta)) =
      samples (lexical (.listed .a, some .udatta)) ++
        samples (lexical (.listed .i, some .udatta)) ∧
    perform false (score [(.listed .ai, some .udatta)]) ≠
      perform false (score [(.listed .a, some .udatta), (.listed .i, some .udatta)]) := by
  decide

/-- In kartavai the two independent peaks are simultaneous in one
word. The last, ai, contributes four half-mātrās as a single vowel. -/
theorem kartavai :
    (WordAccent.readSLP "kṛ" "kar" .tavai).map (fun w => perform false (score w)) =
      [[.c .k, .v .a [some .high, some .high], .c .r, .c .t,
        .v .a [some .low, some .low], .c .v,
        .v .ai (List.replicate 4 (some .high))]] := by decide


/-- Timing probes on a segmented utterance. They contrast the three
ritual exclusions with ordinary performance, without assigning the
test input to a particular ritual text. -/
theorem reading_controls :
    let high : WordAccent.Reading := [(.listed .o, some .udatta)]
    let low : WordAccent.Reading := [(.listed .o, some .low)]
    ritual .ordinary high = ritual .ordinary low ∧
    ritual .japa high ≠ ritual .japa low ∧
    ritual .saman high ≠ ritual .saman low ∧
    ritual .nyunkha high ≠ ritual .nyunkha low ∧
    ritual .vausat high = none ∧
    address true true [.v .o .long .svarita] [.v .i .short .anudatta, .c .t] =
      [[.v .o (List.replicate 4 none), .v .i (List.replicate 6 (some .high)), .c .t]] ∧
    address true false [.v .o .long .svarita] [.v .i .short .anudatta, .c .t] =
      [[.v .o (List.replicate 4 none), .v .i (List.replicate 2 none), .c .t]] ∧
    address false true [.v .o .long .svarita] [.v .i .short .anudatta, .c .t] =
      [[.v .o [some .high, some .low, some .low, some .low], .v .i [some .low, some .low], .c .t]] := by
  decide

end Panini.Derivation.AccentTime
