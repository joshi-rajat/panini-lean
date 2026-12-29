import Panini.Derivation.WordAccent
import Panini.Derivation.Coreference
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B126
import Panini.Batch.B134
import Panini.Batch.B140
import Panini.Batch.B185
import Panini.Batch.B200

/-!
# From marked words to a recited accent line

One line is a supplied saṃhitā domain with the surviving vowel nuclei
already segmented. A separate line resets the scan. We first obtain
dependent svarita with the indicated school, then apply the occasion's
choices, then the local 1.2.39–40 rules on the distinct reading. This
order is motivated by the dependent svarita examples of the Kāśikā on
1.2.37–39. We make no general claim about visibility across the Tripādī.
The half-mātrā timing below uses B006's low remainder for svarita.
Level and exceptionally low are distinct labels, with no frequency
assigned to them. The raised cry remains an instruction for the unit.

The lexical readings, discourse relations and occasion are inputs.
The ordinary and formula examples are accent windows, without segment
changes, reconstruction of Vedic text or a claim that an arbitrary word
belongs in the Subrahmaṇyā.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.35.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.67.htm
-/

namespace Panini.Derivation.RecitedAccent

open Batch Grammar
open B006 (WordTag Surface Occasion)
open B200 (School)

abbrev Input := List (WordTag × B200.Nucleus)

def tone : B132.Tone → B200.Accent
  | .low => .anudatta | .udatta => .udatta | .svarita => .svarita

def quantity : B163.Phone → B200.Quantity
  | .listed .a | .listed .i | .listed .u | .listed .«ṛ» | .listed .«ḷ» => .short
  | _ => .long

/-- Use the sound bearing each accent. Only aligned readings are passed
by the checked front end. The current spelling input is oral. -/
def extract (tag : WordTag) (w : WordAccent.Reading) : Input :=
  w.filterMap fun p =>
    p.2.map fun t => (tag, ⟨p.1.base, quantity p.1, tone t, false⟩)

def parse (tag : WordTag) (slp : String) (ts : B132.Pattern) : Option Input := do
  let stem ← Phonemes.readSLP? slp
  if ts.isEmpty then none else
    return extract tag (← WordAccent.attach stem ts)

-- connects: Panini.Grammar.Phonemes | Panini.Derivation.WordAccent | parse_domain | A word must decode, have a nucleus and provide exactly one tone for each actual vowel.
theorem parse_domain (tag : WordTag) (slp : String) (ts : B132.Pattern) :
    (∃ xs, parse tag slp ts = some xs) ↔
      ts ≠ [] ∧ ∃ w, Phonemes.readSLP? slp = some w ∧ ts.length = WordAccent.width w := by
  cases hw : Phonemes.readSLP? slp with
  | none => simp [parse, hw]
  | some w =>
    rw [show (∃ x, some w = some x ∧ ts.length = WordAccent.width x) ↔
      ts.length = WordAccent.width w by simp, ← WordAccent.attach_domain]
    cases ht : WordAccent.attach w ts <;> by_cases he : ts = [] <;> simp [parse, hw, ht, he]

def accent : B200.Accent → B006.Accent
  | .anudatta => .anudatta | .udatta => .udatta | .svarita => .svarita

def prepared (s : School) (xs : Input) : List B006.Nucleus :=
  let spoken := B200.chant s none (xs.map Prod.snd)
  (xs.map Prod.fst).zip (spoken.map fun v => accent v.tone)

private theorem chant_length (s : School) (vs : List B200.Nucleus) :
    (B200.chant s none vs).length = vs.length := by
  simpa using congrArg List.length (B200.chantPreservesVowels s none vs)

-- connects: Panini.Batch.B200 | Panini.Batch.B006 | alignment | All lexical exception tags are retained at the same vowel positions through the dependent svarita pass.
theorem alignment (s : School) (xs : Input) :
    (prepared s xs).map Prod.fst = xs.map Prod.fst ∧
    (prepared s xs).map Prod.snd =
      (B200.chant s none (xs.map Prod.snd)).map fun v => accent v.tone := by
  unfold prepared
  exact ⟨List.map_fst_zip (by simp [chant_length]), List.map_snd_zip (by simp [chant_length])⟩

theorem prepared_length (s : School) (xs : Input) :
    (prepared s xs).length = xs.length := by
  simpa using congrArg List.length (alignment s xs).1

inductive Line where
  | distinct (track : List Surface)
  | level (count : Nat)
  | raised
  deriving DecidableEq, Repr

def line : B006.Reading → Line
  | .level n => .level n
  | .elevatedCry => .raised
  | .distinct xs => .distinct (B006.scan false xs)

def recite (s : School) (o : Occasion) (xs : Input) : List Line :=
  (B006.readings o (prepared s xs)).map line

def underlying : Surface → B006.Accent
  | .keep a => a
  | .level | .sannatara => .anudatta

/-- A locally level vowel and a sannatara both reveal their source low.
This inversion applies only within a distinct reading. -/
theorem undo_scan (flag : Bool) (ts : List B006.Accent) :
    (B006.scan flag ts).map underlying = ts := by
  induction ts generalizing flag with
  | nil => rfl
  | cons a ts ih =>
    cases a <;> simp only [B006.scan, List.map_cons, ih] <;>
      repeat' first | split | rfl

def undo : Line → B006.Reading
  | .level n => .level n
  | .raised => .elevatedCry
  | .distinct ts => .distinct (ts.map underlying)

theorem undo_line (r : B006.Reading) : undo (line r) = r := by
  cases r <;> simp [line, undo, undo_scan]

-- connects: Panini.Batch.B200 | Panini.Batch.B006 | recite_iff | The final line recovers exactly a permitted occasion reading and must realize that reading's complete scan.
theorem recite_iff (s : School) (o : Occasion) (xs : Input) (out : Line) :
    out ∈ recite s o xs ↔
      undo out ∈ B006.readings o (prepared s xs) ∧ line (undo out) = out := by
  rw [recite, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    simp [undo_line, hr]
  · exact fun h => ⟨_, h.1, h.2⟩

-- coverage: 1.2.36 | study | In the study branch the locally scanned and whole-unit level alternatives remain distinguishable at every length.
theorem study (s : School) (xs : Input) :
    recite s .study xs = [.distinct (B006.scan false ((prepared s xs).map Prod.snd)),
      .level xs.length] ∧ (recite s .study xs).Nodup := by
  simp [recite, B006.readings, line, prepared_length]

/-- Require the ritual cry's actual spelling when selecting its special
branch from segmented input. Its two vowels must be explicitly supplied. -/
def cry (s : School) (slp : String) (ts : B132.Pattern) : List Line :=
  if slp = "vOzaw" then
    (parse .other slp ts).toList.flatMap (recite s (.sacrifice .vausat))
  else []

-- coverage: 1.2.35 | cry_exact | Vauṣaṭ in sacrifice has the level and raised readings only on this exact SLP1 spelling and two supplied vowel slots.
-- connects: Panini.Derivation.WordAccent | Panini.Batch.B006 | cry_exact | A malformed pitch assignment or different ritual token cannot reach the raised-cry instruction.
theorem cry_exact (s : School) (slp : String) (ts : B132.Pattern) :
    cry s slp ts = if slp = "vOzaw" ∧ ts.length = 2 then [.level 2, .raised] else [] := by
  by_cases h : slp = "vOzaw"
  · subst slp
    cases ts with
    | nil => rfl
    | cons a ts =>
      cases ts with
      | nil => rfl
      | cons b ts =>
        cases ts with
        | cons => rfl
        | nil => simp [cry, recite, B006.readings, prepared_length, line]; rfl
  · simp [cry, h]

/-! ## Recovering the independent high positions -/

def high (a : B006.Accent) := a == .udatta

def peaks (xs : Input) := xs.map fun p => high (accent p.2.tone)

private theorem chant_peaks (s : School) (p : Option B200.Accent)
    (xs : List B200.Nucleus) :
    (B200.chant s p xs).map (fun v => high (accent v.tone)) =
      xs.map (fun v => high (accent v.tone)) := by
  have eq : ∀ t, high (accent t) = decide (t = B200.Accent.udatta) := by
    intro t; cases t <;> decide
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [B200.chant, List.map_cons, ih]
    simp [eq, B200.stepPreservesUdatta]

/-- A high at the start of a falling contour is distinguished from
an independent udātta. A globally level reading has no inverse here. -/
def readPeaks : Line → Option (List Bool)
  | .distinct ts => some (ts.map (high ∘ underlying))
  | _ => none

def spoken (s : School) (xs : Input) :=
  Line.distinct (B006.scan false ((prepared s xs).map Prod.snd))

-- connects: Panini.Batch.B200 | Panini.Batch.B006 | peaks_recovered | Every school preserves the independent high positions through dependent svarita, locally level runs and the extra-low prescription.
theorem peaks_recovered (s : School) (xs : Input) :
    readPeaks (spoken s xs) = some (peaks xs) := by
  unfold spoken
  rw [readPeaks, ← List.map_map, undo_scan, (alignment s xs).2, List.map_map]
  change some ((B200.chant s none (xs.map Prod.snd)).map
    (fun v => high (accent v.tone))) = _
  rw [chant_peaks]
  simp [peaks, Function.comp_def]

theorem distinct_histories {xs ys : Input} (s t : School) (h : peaks xs ≠ peaks ys) :
    spoken s xs ≠ spoken t ys := by
  intro he
  have e := congrArg readPeaks he
  rw [peaks_recovered, peaks_recovered] at e
  exact h (Option.some.inj e)

/-! ## Half-mātrā slots in a distinct reading -/

def duration : B200.Quantity → B006.Quantity
  | .short => .hrasva | .long => .dirgha | .protracted => .pluta

inductive Sample where
  | ordinary (r : B006.Register)
  | level | lower
  deriving DecidableEq, Repr

def samples (q : B200.Quantity) : Surface → List Sample
  | .keep a => (B006.contour (duration q) a).map Sample.ordinary
  | .level => List.replicate (2 * B006.matras (duration q)) .level
  | .sannatara => List.replicate (2 * B006.matras (duration q)) .lower

def beats (xs : Input) := xs.map fun p => 2 * B006.matras (duration p.2.quantity)

def time (xs : Input) : Line → Option (List (List Sample))
  | .distinct ts =>
    if ts.length = xs.length then
      some (List.zipWith (fun x t => samples x.2.quantity t) xs ts)
    else none
  | _ => none

theorem sample_length (q : B200.Quantity) (t : Surface) :
    (samples q t).length = 2 * B006.matras (duration q) := by
  cases t with
  | keep a => cases a <;> cases q <;> decide
  | _ => simp [samples]

private theorem timed_lengths (xs : Input) (ts : List Surface) (h : ts.length = xs.length) :
    (List.zipWith (fun x t => samples x.2.quantity t) xs ts).map List.length = beats xs := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all [beats]
  | cons x xs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      have ht := Nat.succ.inj h
      rw [List.zipWith_cons_cons, List.map_cons, sample_length, ih ts ht]
      rfl

-- connects: Panini.Batch.B200 | Panini.Batch.B006 | timing_exact | For every distinct recitation each individual vowel retains its complete duration even where pitch has changed.
theorem timing_exact (s : School) (o : Occasion) (xs : Input) (ts : List Surface)
    (h : .distinct ts ∈ recite s o xs) :
    (time xs (.distinct ts)).map (List.map List.length) = some (beats xs) := by
  have hr := (recite_iff s o xs _).mp h
  have le : (ts.map underlying).length = (prepared s xs).length := by
    have hr' := hr.1
    cases o with
    | sacrifice part => cases part <;> simp [B006.readings, undo] at hr' <;> rw [hr', List.length_map]
    | speech a d => cases a <;> cases d <;> simp [B006.readings, undo] at hr' <;> rw [hr', List.length_map]
    | _ => simp [B006.readings, undo] at hr' <;> rw [hr', List.length_map]
  rw [List.length_map, prepared_length] at le
  simp [time, le, timed_lengths xs ts le]

/-!
## Vocative histories

In a connected pair of addresses, a co-referential generic first
vocative normally makes the second word lose its independent accent.
For the plural compare the two predecessor views under 8.1.74.
We take just the retaining view for the Subrahmaṇyā window, following
the Nyāsa on 1.2.38. The spellings devā and brahmāṇa omit the final
consonants of the plural vocatives, irrelevant to this vowel scan.
The indra example takes the two initial nuclei at the address before
the remainder of the formula. Its second vowel has no following peak
in the window. Its quality after sandhi is outside this calculation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.198.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.74.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.38.htm
-/

def pitch : B132.Tone → B185.Pitch
  | .udatta => .high | .low => .low | .svarita => .svarita

def mark : B185.Pitch → B132.Tone
  | .high => .udatta | .low => .low | .svarita => .svarita

/-- The previous marks are immaterial at a vocative reset. -/
def address (n : B185.GrNumber) (slp : String) : B132.Pattern :=
  let k := match n with | .singular => B132.Number.sg | .plural => .pl
  B132.nominal .other (.address k true) (B132.lows (B132.nuclei slp))

def pair (i : Nat) (n : B185.GrNumber) (left right : String)
    (a b : WordTag) : List Input :=
  let ts := (address n right).map pitch
  (B185.addressAccent false ⟨i, .general, n⟩ ⟨i, .specific, n⟩ ts).filterMap fun r => do
    let l ← parse a left (address n left)
    let g ← parse b right (r.map mark)
    return l ++ g

def calls (i : Nat) : List Input := pair i .plural "devA" "brahmARa" .deva .brahman

private theorem calls_eq (i : Nat) : calls i = calls 0 := by
  simp [calls, pair, B185.addressAccent, B185.predecessorViews]

-- coverage: 6.1.198 | independent_addresses | Vocative initial accent resets both supplied words before the positional test.
-- coverage: 8.1.74 | independent_addresses | Both predecessor views remain visible as different sets of peaks in the ordinary co-referential plural window.
-- connects: Panini.Batch.B132 | Panini.Batch.B185 | independent_addresses | Initial accent assignment supplies the two vocatives to the optional lowering test.
theorem independent_addresses (i : Nat) (s : School) :
    ((calls i).map (fun x => readPeaks (spoken s x))) =
      [some [true, false, true, false, false], some [true, false, false, false, false]] := by
  simp only [calls_eq i, peaks_recovered]
  decide

def formula (i : Nat) (s : School) : List Line :=
  (calls i).head?.toList.flatMap (recite s .subrahmanya)

-- coverage: 8.4.67 | school_neutralized | Before the second independent high, the common school blocks the dependent svarita that the named schools produce.
-- coverage: 1.2.38 | school_neutralized | On the double-vocative reading the formula lowers svarita on deva and brahman. Both school paths give the same output.
-- connects: Panini.Batch.B200 | Panini.Batch.B006 | school_neutralized | A real school difference before high ceases to be audible in this Subrahmaṇyā window.
-- connects: Panini.Batch.B185 | Panini.Batch.B200 | school_neutralized | Retaining the second independent address accent creates the school-dependent environment in the first word.
theorem school_neutralized (i : Nat) (s : School) :
    (calls i).head?.map (spoken s) =
      some (.distinct [.keep .udatta, if s = .common then .sannatara else .keep .svarita,
        .keep .udatta, .keep .svarita, .level]) ∧
    formula i s =
      [.distinct [.keep .udatta, .sannatara, .keep .udatta, .keep .anudatta, .keep .anudatta]] := by
  unfold formula
  rw [calls_eq i]
  cases s <;> decide +kernel

def indra : Option Input := parse .other "indra" (address .singular "indra")

-- coverage: 1.2.37 | raised_second | A dependent svarita on the second nucleus of the indra window becomes high, excluding the level reading and any surviving svarita.
-- connects: Panini.Batch.B132 | Panini.Batch.B200 | raised_second | The vocative reset supplies the initial high that makes a dependent svarita in the ordinary reading.
theorem raised_second (s : School) :
    indra.map (spoken s) = some (.distinct [.keep .udatta, .keep .svarita]) ∧
    indra.toList.flatMap (recite s .subrahmanya) =
      [.distinct [.keep .udatta, .keep .udatta]] := by
  cases s <;> decide

-- coverage: 1.2.39 | connected_addresses | After the dependent svarita all six remaining lows in the singular māṇavaka jaṭilaka window are level.
-- coverage: 8.4.66 | connected_addresses | After the initial high of māṇavaka, the second vowel acquires dependent svarita and controls the following low run.
-- coverage: 8.1.73 | connected_addresses | A singular generic first address suppresses the independent accent of a co-referential specific second address.
-- connects: Panini.Batch.B185 | Panini.Batch.B006 | connected_addresses | Positional lowering of the specific vocative extends the locally level run through the second word.
theorem connected_addresses (i : Nat) (s : School) :
    let lines := pair i .singular "mARavaka" "jawilaka" .other .other
    lines.map (spoken s) =
      [.distinct ([.keep .udatta, .keep .svarita] ++ List.replicate 6 .level)] ∧
    lines.map beats = [[4, 2, 2, 2, 2, 2, 2, 2]] := by
  have e : pair i .singular "mARavaka" "jawilaka" .other .other =
      pair 0 .singular "mARavaka" "jawilaka" .other .other := by
    simp [pair, B185.addressAccent, B185.predecessorViews]
  rw [e]
  cases s <;> decide +kernel

-- coverage: 1.2.40 | final_low | On any prepared line with the indicated post-svarita run, only the last low is extra-low before the next high or svarita.
-- connects: Panini.Batch.B200 | Panini.Batch.B006 | final_low | Test the low run after school-sensitive dependent accent formation with an arbitrary remaining tail.
theorem final_low (s : School) (xs : Input) (n : Nat) (a : B006.Accent)
    (rest : List B006.Accent) (ha : a = .udatta ∨ a = .svarita)
    (h : (prepared s xs).map Prod.snd =
      .svarita :: (List.replicate (n + 1) .anudatta ++ a :: rest)) :
    spoken s xs = .distinct (.keep .svarita ::
      (List.replicate n .level ++ .sannatara :: B006.scan true (a :: rest))) := by
  rw [spoken, h, B006.scan, B006.lowerLastLow _ _ _ ha]

/-!
## The suffix as a source of pitch positions

Use vi-family suffixes at the stage where their indicatory elements
are identified. The residue must be v or vi. Assume that earlier
stem work, including any 6.1.66 glide loss, has already taken place.
The supplied contour belongs to the word after suffix deletion.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
-/

def viTail (ss : List B006.Segment) : Option B163.Stem :=
  let ys := B006.residual ss
  if ys = [.v] ∨ ys = [.v, .i] then
    if B006.aprkta (.affix ss) then some [] else some (ys.map B163.Phone.listed)
  else none

-- coverage: 1.2.41 | vi_agreement | Within marked vi-family citations only an isolated v is apṛkta after indicatory sounds are removed.
-- coverage: 6.1.67 | vi_agreement | The apṛkta test deletes v and leaves overt vi, agreeing with the independent residue computation.
-- connects: Panini.Batch.B006 | Panini.Batch.B126 | vi_agreement | Marker erasure and singleton designation predict exactly the vi-family deletion result.
theorem vi_agreement (ss : List B006.Segment)
    (hs : B006.residual ss = [.v] ∨ B006.residual ss = [.v, .i]) :
    (B006.aprkta (.affix ss) = true ↔ B006.residual ss = [.v]) ∧
    (viTail ss).map (List.map fun p => B126.Phone.p p.base) =
      some (B126.viResidue ((B006.residual ss).map B126.Phone.p)) := by
  rcases hs with hs | hs <;> simp [viTail, B006.aprkta, hs] <;> rfl

def withVi (w : B163.Stem) (ss : List B006.Segment) (ts : B132.Pattern) :
    Option Input := do
  let tail ← viTail ss
  let marked ← WordAccent.attach (w ++ tail) ts
  return extract .other marked

-- connects: Panini.Batch.B006 | Panini.Derivation.WordAccent | vi_slots | Exactly one extra tone is required for a surviving vi, and none after apṛkta deletion.
theorem vi_slots (w : B163.Stem) (ss : List B006.Segment) (ts : B132.Pattern)
    (hs : B006.residual ss = [.v] ∨ B006.residual ss = [.v, .i]) :
    (∃ q, withVi w ss ts = some q) ↔
      ts.length = WordAccent.width w + (if B006.aprkta (.affix ss) then 0 else 1) := by
  have hw (tail : B163.Stem) (ht : viTail ss = some tail) :
      (∃ q, withVi w ss ts = some q) ↔
        ts.length = WordAccent.width w + WordAccent.width tail := by
    rw [← WordAccent.width_append, ← WordAccent.attach_domain]
    cases h : WordAccent.attach (w ++ tail) ts <;> simp [withVi, ht, h]
  rcases hs with hs | hs
  · rw [hw [] (by simp [viTail, B006.aprkta, hs])]
    simp [B006.aprkta, hs, WordAccent.width]
  · rw [hw [.listed .v, .listed .i] (by simp [viTail, B006.aprkta, hs])]
    simp only [B006.aprkta, hs]
    rfl

/-- Kartavai has two simultaneous independent peaks, so its middle
vowel is precisely the school-sensitive site before a high.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.200.htm -/
def kartavai : List Input :=
  (WordAccent.readSLP "kṛ" "kar" .tavai).map (extract .other)

-- coverage: 6.1.200 | kartavai_readings | The simultaneous first and final high accents of kartavai reach the distinct reading under all four school choices.
-- connects: Panini.Derivation.WordAccent | Panini.Batch.B200 | kartavai_readings | A generated double peak admits the school contrast at an intervening short vowel.
-- connects: Panini.Derivation.WordAccent | Panini.Batch.B006 | kartavai_readings | The last ai occupies one long nucleus. In study the two independent peaks permit a second, entirely level reading.
theorem kartavai_readings (s : School) :
    let middle : Surface := if s = .common then .sannatara else .keep .svarita
    kartavai.flatMap (recite s .study) =
      [.distinct [.keep .udatta, middle, .keep .udatta], .level 3] ∧
    kartavai.map (fun x => time x (spoken s x)) =
      [some [[.ordinary .high, .ordinary .high], samples .short middle,
        List.replicate 4 (.ordinary .high)]] := by
  cases s <;> decide +kernel

/-!
## The two rājya histories in the Kāśikā

Compare the joined tatpuruṣa alternatives only. Supply a laudatory
parama or the brāhmaṇa possessor, in the latter case with a licensed
possessive relation and no independent genitive prohibition. Assume
ordinary compound-final accent in the absence of the rājya special
rule. These are pre-inflectional vowel tracks. No special ku compound
or change in the number of vowels at this boundary is included.

In both formation rules the dependent is cited in the nominative,
independently of its case in the paraphrase. In the cited teaching
edition the sat-mahat-parama rule is on the page for 2.1.60. The
project follows the 2.1.61 numbering of its own sūtrapāṭha.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.130.htm
-/

inductive Rajya where
  | praise | possession
  deriving DecidableEq, Repr

def left (i : Nat) : Rajya → Coreference.Item
  | .praise => {term := B021.word "parama" i}
  | .possession => {term := B021.word "brāhmaṇa" i, form := .gen}

def head (j : Nat) : Coreference.Item := {term := B021.word "rājya" j}

def joins (x y : Coreference.Item) : Rajya → Bool
  | .praise => (B021.honor y.term x.term .praise).isSome
  | .possession =>
    B022.genitive {stem := x.term.key, referent := x.term.locus}
      {stem := y.term.key, referent := y.term.locus} .possession != .blocked

def history (f : Rajya) (i j : Nat) : Option (B023.Pair × Bool) := do
  let x := left i f
  let y := head j
  guard (joins x y f)
  let answer := Coreference.build x y
  let [l, r] := answer.members | none
  let prior := B006.upasarjana .priorPlacement (x.member .nom) (y.member .instr)
  return (B023.dependentOrder r l (if prior then .right else .left), answer.karmadharaya)

-- coverage: 1.2.42 | history_eq | The qualifying member parama must share the locus of rājya while the genitive possessor must differ.
-- coverage: 1.2.43 | history_eq | In both histories the nominatively cited dependent goes first despite its different paraphrase case.
-- connects: Panini.Batch.B021 | Panini.Derivation.Coreference | history_eq | The laudatory formation and the karmadhāraya test agree on the shared referent.
-- connects: Panini.Batch.B022 | Panini.Batch.B006 | history_eq | The admissible possession branch excludes shared reference and uses the dependent's citation for placement.
-- connects: Panini.Derivation.Coreference | Panini.Batch.B023 | history_eq | Order the two members left by internal sup removal with the designation supplied by the formation rule.
theorem history_eq (i j : Nat) :
    history .praise i j =
      (if i = j then some (("parama", "rājya"), true) else none) ∧
    history .possession i j =
      (if i = j then none else some (("brāhmaṇa", "rājya"), false)) := by
  have hp : joins (left i .praise) (head j) .praise = decide (i = j) := by
    by_cases eq : i = j <;>
      simp [joins, left, head, B021.honor, B021.word, B021.initialHonor, B021.offer, eq]
  have hg : joins (left i .possession) (head j) .possession = decide (i ≠ j) := by
    by_cases eq : i = j <;>
      simp [joins, left, head, B021.word, B022.genitive, B022.headRestriction,
        B022.agentPolicy, eq]
  have shared (f : Rajya) :
      (Coreference.build (left i f) (head j)).karmadharaya = decide (i = j) := by
    rw [Bool.eq_iff_iff, (Coreference.build_spec _ _).2.1]
    cases f <;> simp [left, head, B021.word]
  by_cases eq : i = j <;>
    simp only [history, hp, hg, (Coreference.build_spec _ _).1, shared] <;>
    simp [eq, guard] <;> rfl

/-- B140 reports a zero-based position. The older compound default
counts its first vowel as one. -/
def site (p : B023.Pair × Bool) : Nat :=
  let (l, r) := p.1
  let rel := if p.2 then B140.Relation.karmadharaya else .genitive
  (B140.accent (.tat {relation := rel}) l r).getD ((B134.compoundFinal l r).pos - 1)

def announce (s : School) (f : Rajya) (i j : Nat) : Option Line := do
  let p ← history f i j
  let w ← Phonemes.uniqueIAST? (p.1.1 ++ p.1.2)
  let k := site p
  let r ← WordAccent.attach w (B132.acute k (WordAccent.width w - (k + 1)))
  return spoken s (extract .other r)

def laudatory : Line := .distinct [.keep .anudatta, .keep .anudatta, .keep .anudatta,
  .sannatara, .keep .udatta]

def possessive : Line := .distinct [.keep .anudatta, .keep .anudatta, .sannatara,
  .keep .udatta, .keep .svarita]

-- coverage: 6.2.130 | rajya_accent | The genitive gives initial high on rājya, with a dependent svarita on its second vowel. Apposition suppresses this special accent.
-- coverage: 6.1.223 | rajya_accent | On the parama reading the fallback accent is the final vowel of the compound.
-- connects: Panini.Derivation.Coreference | Panini.Batch.B140 | rajya_accent | The computed class of the ordered compound controls the right-hand accent override.
-- connects: Panini.Batch.B140 | Panini.Batch.B134 | rajya_accent | The local override and the older compound-final default lead to different vowel positions.
-- connects: Panini.Batch.B140 | Panini.Batch.B200 | rajya_accent | The right-hand peak determines whether there is a following vowel to acquire svarita.
theorem rajya_accent (s : School) (i j : Nat) :
    announce s .praise i j = (if i = j then some laudatory else none) ∧
    announce s .possession i j = (if i = j then none else some possessive) := by
  unfold announce
  rw [(history_eq i j).1, (history_eq i j).2]
  by_cases eq : i = j <;> simp only [eq, if_true, if_false, ↓reduceIte] <;>
    cases s <;> decide +kernel

theorem reject_controls :
    parse .other "vOzaw" [.udatta] = none ∧
    parse .other "devA" [.udatta, .low, .low] = none ∧
    parse .other "dev!" [.udatta] = none ∧
    cry .common "vazaw" [.udatta, .low] = [] ∧
    viTail [.audible .i] = none ∧
    time [] (.distinct [.sannatara]) = none ∧
    announce .common .praise 1 2 = none ∧
    announce .common .possession 2 2 = none := by decide +kernel

end Panini.Derivation.RecitedAccent
