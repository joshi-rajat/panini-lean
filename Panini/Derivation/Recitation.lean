import Panini.Batch.B190
import Panini.Batch.B191
import Panini.Grammar.VowelJunction

/-!
# From an occasion for pluta to a particular vowel contact

Input clauses are already segmented and the speech act and grammatical
analysis are supplied. We retain B190's entire reading, including earlier
words and pitch. Only the last vowel of its last word can feed our external
vowel contact. A consonantal coda prevents that contact, even if a vowel
immediately before it is pluta. Onsets and codas are trusted annotations.

Two projections of these readings are provided below.

* Simple contact is a noncompound junction before short a, i, u or ṛ,
  including the special status of anārṣa iti. Output is the junction in
  B129 notation. The digit 3 follows the long vowel denoting its quality.
  For 129–130 we take B129's ordinary joining branch and its ī3 option,
  excluding additional extensions and alternative hiatus analyses.
* The ec projection is a timed pronunciation of a selected protracted
  nucleus in specified discourse and sacrificial contexts. The right
  context can also be empty or begin with a consonant.

Only ordinary nominal dual ī, ū and e are tested for pragṛhya. All other
analyses in these experiments are assumed free of independent protections.
These projections omit all other junctions and further pitch changes.

Kāśikā and Nyāsa on the two branches of ī3, the continuing audibility of
pragṛhya before iti, the optional reply and the dependent imperative
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.129.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.130.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.93.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.104.htm
-/
namespace Panini.Derivation.Recitation

open Batch B190 Grammar.VowelJunction
open B129 (Quality Following)

inductive Setting where
  | reply (prior : Prior) (response : Response)
  | verb (finite dependent : Bool) (force : Force)
  | cue (use : Use)
  | discourse (act : FunctionOfClause)
  | yajya (use : Use) (earlier : List Clause)
  | deliberateFirst (register : B190.Register) (other : Clause)
  | deliberateSecond (register : B190.Register) (other : Clause)
  deriving DecidableEq, Repr

/-- Select the clause at which the contact is being studied. In
deliberation its place in the actual order of utterance matters. -/
def readings (c : Clause) : Setting → List Reading
  | .reply b a => reply b a c
  | .verb f d m => [verb f d m c]
  | .cue u => [cue u c]
  | .discourse a => discourse a c
  | .yajya u cs => [(yajya u ⟨cs, c⟩).last]
  | .deliberateFirst r y => [(deliberate r c y).1]
  | .deliberateSecond r x => [(deliberate r x c).2]

/-- Every setting has a reading. The projection to the lexical last
word is sound even when the first vowel was the selected site. -/
theorem original_end (c : Clause) (s : Setting) :
    readings c s ≠ [] ∧ ∀ r ∈ readings c s, erase r.last = c.last := by
  have h₀ : erase (speak c.last) = c.last := (erase_prolation .udatta _).1
  have h₁ (p : Pitch) : erase (terminal p c.last) = c.last :=
    (erase_prolation p _).2.1
  have h₂ (p : Pitch) : erase (initial p c.last) = c.last :=
    (erase_prolation p _).2.2
  cases s with
  | reply b a =>
    simp only [readings, reply]
    split <;> simp [readPlain, close, h₀, h₁]
  | verb f d m =>
    cases m <;> simp only [readings, verb] <;> (repeat' split) <;>
      simp [readPlain, close, h₀, h₁]
  | cue u =>
    simp only [readings, cue]
    split <;> simp [readPlain, h₀, h₂]
  | discourse a =>
    cases a <;> simp [readings, discourse, throughout, close, readPlain, h₀, h₁]
  | yajya u cs =>
    cases u <;> simp [readings, yajya, close, readPlain, h₀, h₁]
  | deliberateFirst r y | deliberateSecond r y =>
    cases r <;> simp [readings, deliberate, vedicChoice, close, readPlain, h₀, h₁]

def asOrdinary : Vowel → B127.V
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
  | .rV => .r | .rrV => .rr | .lV => .l
  | .e => .e | .ai => .ai | .o => .o | .au => .au

def protectedDual (dual : Bool) (v : Vowel) : Bool :=
  let ending := if dual then Pragrhya.Ending.nominalDual else .other
  Pragrhya.matchesRule (.word [] (analysisPhone (asOrdinary v)) { ending }) .other .dual

-- coverage: 1.1.11 | dual_iff | The grammatical test uses the original ending even after a three-mora reading has been selected.
theorem dual_iff (dual : Bool) (v : Vowel) :
    protectedDual dual v = true ↔ dual = true ∧ v ∈ [Vowel.ii, .uu, .e] := by
  cases dual <;> cases v <;> decide

def simple : Vowel → Option (Quality × B128.Qty)
  | .a => some (.a, .short) | .aa => some (.a, .long)
  | .i => some (.i, .short) | .ii => some (.i, .long)
  | .u => some (.u, .short) | .uu => some (.u, .long)
  | .rV => some (.vocalicR, .short) | .rrV => some (.vocalicR, .long)
  | _ => none

theorem simple_sound {v : Vowel} {q : Quality} {d : B128.Qty}
    (h : simple v = some (q, d)) : asOrdinary v = asV q d := by
  cases v <;> simp [simple] at h <;> rcases h with ⟨rfl, rfl⟩ <;> rfl

/-- A protracted contact uses the duration read from the selected slot.
In an ordinary contact use the general vowel junction procedure. -/
def contact (w : Spoken) (dual : Bool) (next : Following) : List B129.Form :=
  if w.coda ≠ "" then [] else
  let v := w.last.1.2
  let pg := protectedDual dual v
  match simple v with
  | none => []
  | some (q, _) =>
    if matras w.last = 3 then B129.boundary q .pluta pg next
    else (enumerate .word pg (asOrdinary v) (asV next.onset .short)).map
      fun out => out.text.toList

def paths (c : Clause) (s : Setting) (dual : Bool) (n : Following) :
    List (Reading × B129.Form) :=
  (readings c s).flatMap fun r => (contact r.last dual n).map (r, ·)

theorem path_iff (c : Clause) (s : Setting) (dual : Bool) (n : Following)
    (r : Reading) (z : B129.Form) :
    (r, z) ∈ paths c s dual n ↔ r ∈ readings c s ∧ z ∈ contact r.last dual n := by
  simp [paths]

-- connects: Panini.Batch.B190 | Panini.Grammar.VowelJunction | contact_eq | The ordinary junction is used precisely on unprotracted final slots in the simple-vowel domain.
-- connects: Panini.Batch.B190 | Panini.Batch.B129 | contact_eq | Only the actual pitch mark on the last vowel changes the duration to pluta, and a coda rules out vowel contact.
theorem contact_eq (w : Spoken) (dual : Bool) (n : Following) (q : Quality)
    (d : B128.Qty) (h : simple w.last.1.2 = some (q, d)) :
    contact w dual n =
      if w.coda = "" then
        B129.boundary q (if w.last.2 ≠ none then .pluta else duration d)
          (protectedDual dual w.last.1.2) n
      else [] := by
  by_cases hc : w.coda = ""
  · simp only [contact, hc, ne_eq, not_true_eq_false, if_false, if_true, h,
      three_iff_marked, simple_sound h, b129_exact]
    split <;> rfl
  · simp [contact, hc]

private theorem nonempty_boundary (q : Quality) (d : B129.Duration) (p : Bool)
    (n : Following) : B129.boundary q d p n ≠ [] := by
  cases n with
  | upasthita => cases q <;> cases d <;> cases p <;> decide
  | ordinary r => cases q <;> cases d <;> cases p <;> cases r <;> decide

theorem contact_rejected (w : Spoken) (dual : Bool) (n : Following) :
    contact w dual n = [] ↔ w.coda ≠ "" ∨ simple w.last.1.2 = none := by
  cases h : simple w.last.1.2 with
  | none => simp [contact, h]
  | some pair =>
    obtain ⟨q, d⟩ := pair
    rw [contact_eq w dual n q d h]
    by_cases hc : w.coda = ""
    · simp [hc, nonempty_boundary]
    · simp [hc]

theorem paths_rejected (c : Clause) (s : Setting) (dual : Bool) (n : Following) :
    paths c s dual n = [] ↔ c.last.coda ≠ "" ∨ simple c.last.last.2 = none := by
  have empty (r : Reading) (hr : r ∈ readings c s) :
      contact r.last dual n = [] ↔ c.last.coda ≠ "" ∨ simple c.last.last.2 = none := by
    rw [contact_rejected, ← (original_end c s).2 r hr]
    rfl
  constructor
  · intro h
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (original_end c s).1
    apply (empty r hr).mp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    have hm := (path_iff c s dual n r z).mpr ⟨hr, hz⟩
    rw [h] at hm
    contradiction
  · intro bad
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨r, z⟩ hm
    obtain ⟨hr, hz⟩ := (path_iff c s dual n r z).mp hm
    rw [(empty r hr).mpr bad] at hz
    contradiction

-- coverage: 8.2.102 | low_before_coda | In second position after the supplied first alternative only upari svid āsīt has low pluta, and final t excludes contact.
theorem low_before_coda (x c : Clause) (n : Following) :
    let s := Setting.deliberateSecond .vedic x
    ((readings c s).map finalPitch = [some .anudatta] ∧ paths c s false n = []) ↔
      c = above := by
  dsimp only
  rw [paths_rejected]
  simp only [readings, deliberate, List.map, List.cons.injEq, and_true,
    (upari_exception c).1]
  exact and_iff_left_of_imp (fun h => by subst c; exact .inl (by decide))

private theorem survives (q : Quality) (d : B129.Duration) (p : Bool)
    (n : Following) :
    [q.long, '3', n.onset.short] ∈ B129.boundary q d p n ↔
      d = .pluta ∧ (p = true ∨ q = .i ∨ n ≠ .upasthita) := by
  cases n with
  | upasthita => cases q <;> cases d <;> cases p <;> decide
  | ordinary r => cases q <;> cases d <;> cases p <;> cases r <;> decide

-- coverage: 6.1.125 | audible_iff | At an open simple-vowel contact, ordinary followers allow every pluta to survive and dual protection preserves it even before iti.
-- coverage: 6.1.129 | audible_iff | Anārṣa iti removes the retained option for unprotected pluta outside ī in the B129 fragment.
-- coverage: 6.1.130 | audible_iff | Pluta ī always has a retained path before the represented vowel onsets.
-- connects: Panini.Pragrhya | Panini.Batch.B129 | audible_iff | The dual designation can preserve a protracted ū before iti where protraction alone cannot.
theorem audible_iff (w : Spoken) (dual : Bool) (n : Following) (q : Quality)
    (d : B128.Qty) (h : simple w.last.1.2 = some (q, d)) :
    [q.long, '3', n.onset.short] ∈ contact w dual n ↔
      w.coda = "" ∧ w.last.2 ≠ none ∧
        ((dual = true ∧ w.last.1.2 ∈ [Vowel.ii, .uu, .e]) ∨
          q = .i ∨ n ≠ .upasthita) := by
  rw [contact_eq w dual n q d h]
  by_cases hc : w.coda = ""
  · rw [if_pos hc, survives, dual_iff]
    by_cases hp : w.last.2 = none <;> cases d <;> simp [duration, hp, hc]
  · simp [hc]

/-- The same surface junction can have distinct derivations. Preserve
the selected final pitch separately, including on a joining branch. -/
def report (c : Clause) (s : Setting) (dual : Bool) (n : Following) :
    List (Option Pitch × B129.Form) :=
  (paths c s dual n).map fun p => (finalPitch p.1, p.2)

-- coverage: 8.2.93 | hi_paths | Answer-final hi adds high pluta only in reply to a question, retaining the entire ordinary branch.
-- coverage: 6.1.130 | hi_paths | The added branch has two realizations, retained ī3 and ordinary joining.
-- connects: Panini.Batch.B190 | Panini.Batch.B129 | hi_paths | Optional high pluta feeds both the retained and joined outcomes even before iti.
theorem hi_paths (xs : List Pada) (b : Prior) (n : Following) :
    report ⟨xs, hi⟩ (.reply b .answer) false n =
      (B129.boundary .i .short false n).map (none, ·) ++
      if b = .question then
        [(some .udatta, ['ī', '3', n.onset.short]), (some .udatta, B129.joined .i n.onset)]
      else [] := by
  cases n with
  | upasthita => cases b <;> rfl
  | ordinary r => cases r <;> cases b <;> rfl

theorem hi_collision (xs : List Pada) (b : Prior) (n : Following) :
    let c : Clause := ⟨xs, hi⟩
    let ps := paths c (.reply b .answer) false n
    let z := B129.joined .i n.onset
    ((readPlain c, z) ∈ ps ∧ (close .udatta c, z) ∈ ps) ↔ b = .question := by
  dsimp only
  rw [path_iff, path_iff]
  have plain : B129.joined .i n.onset ∈ contact (speak hi) false n := by
    cases n with
    | upasthita => decide
    | ordinary r => cases r <;> decide
  have high : B129.joined .i n.onset ∈ contact (terminal .udatta hi) false n :=
    List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)
  cases b <;> simp [readings, reply, readPlain, close, terminal, speak, unmarked] at *
  exact ⟨plain, high⟩

-- coverage: 8.2.94 | restatement_iti | Optional protraction of final a on a reproachful restatement is audible before ordinary i but the two paths coincide before anārṣa iti.
theorem restatement_iti (xs : List Pada) (bs : List Beat) (onset : String) :
    let c : Clause := ⟨xs, ⟨bs, (onset, .a), ""⟩⟩
    let s := Setting.reply .refutedClaim .reproachfulRestatement
    report c s false (.ordinary .i) =
      [(none, ['e']), (some .udatta, ['ā','3','i'])] ∧
    report c s false .upasthita =
      [(none, ['e']), (some .udatta, ['e'])] := by
  exact ⟨rfl, rfl⟩

-- coverage: 8.2.91 | cue_contact | Protraction of the first syllable of the five multisyllabic cues leaves the final simple-vowel junction procedure unchanged.
theorem cue_contact (c : Clause) (u : Use) (n : Following) (dual : Bool) :
    contact (cue u c).last dual n = contact (speak c.last) dual n := by
  unfold cue
  split
  · next h =>
    have hh := h.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with h | h | h | h | h <;> rw [h] <;> rfl
  · rfl

-- coverage: 8.2.96 | verb_iff | A threat reaching the vowel junction requires a dependent finite verb immediately preceded by aṅga.
-- coverage: 8.2.104 | verb_iff | Misconduct, blessing and injunction supply the other protracted contacts under the shared finite and dependence conditions.
-- connects: Panini.Batch.B190 | Panini.Batch.B129 | verb_iff | For an ordinary following vowel, read off the grammatical grounds and open ending from a retained protracted verb.
theorem verb_iff (c : Clause) (f d : Bool) (m : Force) (q r : Quality)
    (len : B128.Qty) (hv : simple c.last.last.2 = some (q, len)) :
    [q.long, '3', r.short] ∈ contact (verb f d m c).last false (.ordinary r) ↔
      c.last.coda = "" ∧ f ∧ d ∧
        ((m = .threat ∧ c.earlier.getLast? = some anga) ∨
          m ∈ [.misconduct, .blessing, .injunction]) := by
  have h : simple (verb f d m c).last.last.1.2 = some (q, len) := by
    cases m <;> simp only [verb] <;> (repeat' split) <;> exact hv
  change [q.long, '3', (Following.ordinary r).onset.short] ∈
      contact (verb f d m c).last false (.ordinary r) ↔ _
  rw [audible_iff _ false (.ordinary r) q len h]
  by_cases ha : c.earlier.getLast? = some anga <;> cases m <;> cases f <;> cases d <;>
    simp [verb, ha, close, readPlain, terminal, speak, unmarked]

/-! ## Protracted ec at an open ending

The vārttika under 107 limits the split to five contexts. We use the
four available in B190, leaving aside the greeting reply. A question
and a narrative can both have final svarita, but only the question is
in this list. An empty result here says that this treatment of ec is
unavailable. The question-final alternative is retained even when the
spellings coincide. Timing of the two components follows B191. Pitch
refers to the protracted nucleus, with no separate pitch on the tail.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.108.htm
-/

def ec? : Vowel → Option B191.Ec
  | .e => some (.guna .i)
  | .o => some (.guna .u)
  | .ai => some (.aic .i)
  | .au => some (.aic .u)
  | _ => none

def occasion : Setting → Option B191.Occasion
  | .discourse .question => some .questionEnd
  | .discourse .praise => some .praise
  | .deliberateFirst .. | .deliberateSecond .. => some .deliberation
  | .yajya .. => some .yajyaaEnd
  | _ => none

def ecPaths (c : Clause) (s : Setting) (dual joined : Bool) (right : B191.Sounds) :
    List (Pitch × B191.Timed) :=
  let v := c.last.last.2
  if c.last.coda ≠ "" then [] else
  match ec? v, occasion s with
  | some e, some why =>
    let prolation := B191.prolong e why (protectedDual dual v)
    ((readings c s).filterMap finalPitch).map (·, B191.pronounce joined right prolation)
  | _, _ => []

/-- For a vowel-final clause the Vedic exception upari svid āsīt is
impossible, since the t in āsīt is part of the supplied word. -/
def ecPitches : Setting → List Pitch
  | .discourse .question => [.anudatta, .svarita]
  | .discourse .praise => [.anudatta]
  | .deliberateFirst .. | .deliberateSecond .vedic _ | .yajya .sacrifice _ => [.udatta]
  | _ => []

-- coverage: 8.2.90 | pitches_eq | Only the sacrificial use selects high pluta at this open yājyā ending.
-- coverage: 8.2.97 | pitches_eq | In Vedic deliberation both open endings allow the high pluta treatment.
-- coverage: 8.2.98 | pitches_eq | In ordinary deliberation the second ending lacks the pluta needed for the split.
-- coverage: 8.2.100 | pitches_eq | Low pluta on the last word in praise and as one of the two question endings.
-- coverage: 8.2.105 | pitches_eq | Question-final svarita is retained alongside anudātta but narrative svarita is outside the split contexts.
theorem pitches_eq (c : Clause) (s : Setting) (hc : c.last.coda = "") :
    (if (occasion s).isSome then (readings c s).filterMap finalPitch else []) =
      ecPitches s := by
  have h : c ≠ above := by
    intro eq
    subst c
    contradiction
  cases s with
  | discourse a => cases a <;> rfl
  | yajya u cs => cases u <;> rfl
  | deliberateFirst r y | deliberateSecond r y =>
    cases r <;> simp [occasion, readings, deliberate, vedicChoice, h, ecPitches,
      finalPitch, close, readPlain, terminal, speak, unmarked]
  | _ => rfl

def timing (e : B191.Ec) (dual joined : Bool) (right : B191.Sounds) : B191.Timed :=
  if dual ∧ e = .guna .i then [(.vowel .e, 3)]
  else if joined && B191.startsWithClass B191.Phone.ac right then
    [(.vowel .a, 3), (e.lastPart.glide, 0)]
  else [(.vowel .a, 3), (e.lastPart.short, 1)]

theorem sound_eq (v : Vowel) (e : B191.Ec) (hv : ec? v = some e)
    (why : B191.Occasion) (hw : why ≠ .distantCall)
    (dual joined : Bool) (right : B191.Sounds) :
    B191.pronounce joined right (B191.prolong e why (protectedDual dual v)) =
      timing e dual joined right := by
  cases v <;> simp [ec?] at hv <;> subst e <;> cases dual <;>
    simp [timing, B191.prolong, hw, B191.pronounce, protectedDual, asOrdinary,
      Pragrhya.matchesRule, Pragrhya.Form.analysis, Pragrhya.Form.last, analysisPhone] <;>
    rfl

-- coverage: 8.2.107 | ec_eq | In the four available non-call settings only selected ec gets a three-mora a plus the i or u component, with dual e preserved.
-- coverage: 8.2.108 | ec_eq | A vocalic right onset and continuous speech jointly turn the split component into a zero-mora glide.
-- connects: Panini.Batch.B190 | Panini.Batch.B191 | ec_eq | The clause reading selects the pitch and supplies a real protraction site before component timing and glide choice.
-- connects: Panini.Pragrhya | Panini.Batch.B191 | ec_eq | The morphology of the original final e suppresses splitting when the nominal dual test succeeds.
theorem ec_eq (c : Clause) (s : Setting) (e : B191.Ec)
    (hv : ec? c.last.last.2 = some e) (dual joined : Bool) (right : B191.Sounds) :
    ecPaths c s dual joined right =
      if c.last.coda = "" then (ecPitches s).map (·, timing e dual joined right)
      else [] := by
  by_cases hc : c.last.coda = ""
  · rw [if_pos hc, ← pitches_eq c s hc]
    cases ho : occasion s with
    | none => simp [ecPaths, hc, hv, ho]
    | some why =>
      have hw : why ≠ .distantCall := by
        intro eq
        subst why
        cases s with
        | discourse a => cases a <;> simp [occasion] at ho
        | _ => simp [occasion] at ho
      simp [ecPaths, hc, hv, ho, sound_eq _ e hv why hw]
  · simp [ecPaths, hc]

theorem ec_rejected (c : Clause) (s : Setting) (dual joined : Bool)
    (right : B191.Sounds) :
    ecPaths c s dual joined right = [] ↔
      c.last.coda ≠ "" ∨ ec? c.last.last.2 = none ∨ ecPitches s = [] := by
  cases hv : ec? c.last.last.2 with
  | none => simp [ecPaths, hv]
  | some e =>
    rw [ec_eq c s e hv]
    by_cases hc : c.last.coda = "" <;> simp [hc]

/-! ## Word-level examples

Print the final word together with the continuation at a simple contact.
The tail begins after the onset in the ordinary case and after the whole
particle iti in the special case. Only the preceding syllables of that
word are printed here. For any earlier marked nucleus the digit is a
quantity flag on its citation form. The output retains the full reading
separately, including any pitch that is inaudible after coalescence. -/

def prelude (w : Spoken) : String :=
  String.join (w.prior.map fun b =>
    b.1.1 ++ (asOrdinary b.1.2).text ++ if b.2.isSome then "3" else "") ++ w.last.1.1

def words (c : Clause) (s : Setting) (dual : Bool) (n : Following) (tail : String) :
    List (Reading × String) :=
  let rest := match n with
    | .ordinary _ => tail
    | .upasthita => "ti" ++ tail
  (paths c s dual n).map fun p =>
    (p.1, prelude p.1.last ++ String.mk p.2 ++ rest)

theorem hi_example :
    let c : Clause := ⟨[], hi⟩
    (words c (.reply .question .answer) false .upasthita "").map Prod.snd =
      ["hīti", "hī3iti", "hīti"] ∧
    (words c (.reply .other .answer) false .upasthita "").map Prod.snd =
      ["hīti"] := by decide

theorem dual_counterexample :
    let c : Clause := ⟨[], ⟨[("", .a)], ("gn", .ii), ""⟩⟩
    (words c (.discourse .praise) true .upasthita "").map Prod.snd = ["agnī3iti"] ∧
    (words c (.discourse .praise) false .upasthita "").map Prod.snd =
      ["agnī3iti", "agnīti"] := by decide

example :
    let c : Clause := ⟨[], bruhi⟩
    marks (cue .sacrifice c).last = [some .udatta, none] ∧
    (words c (.cue .sacrifice) false (.ordinary .i) "dam").map Prod.snd =
      ["brū3hīdam"] ∧
    words ⟨[], srausat⟩ (.cue .sacrifice) false (.ordinary .a) "sti" = [] ∧
    paths above (.deliberateSecond .vedic below) false (.ordinary .i) = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem agne_example :
    let c : Clause := ⟨[], ⟨[("", .a)], ("gn", .e), ""⟩⟩
    ecPaths c (.discourse .question) false true [.vowel .aa] =
      [(.anudatta, [(.vowel .a, 3), (.y, 0)]),
       (.svarita, [(.vowel .a, 3), (.y, 0)])] ∧
    ecPaths c (.discourse .praise) false false [.vowel .aa] =
      [(.anudatta, [(.vowel .a, 3), (.vowel .i, 1)])] ∧
    ecPaths c (.discourse .narration) false true [.vowel .aa] = [] := by decide

example :
    let c : Clause := ⟨[], ⟨[("p", .a)], ("ṭ", .o), ""⟩⟩
    ecPaths c (.discourse .praise) false true [.vowel .u] =
      [(.anudatta, [(.vowel .a, 3), (.v, 0)])] ∧
    ecPaths c (.discourse .praise) false true [.h] =
      [(.anudatta, [(.vowel .a, 3), (.vowel .u, 1)])] ∧
    ecPaths c (.deliberateSecond .ordinary c) false true [.vowel .u] = [] ∧
    ecPaths c (.deliberateSecond .vedic c) false true [.vowel .u] =
      [(.udatta, [(.vowel .a, 3), (.v, 0)])] := by decide

end Panini.Derivation.Recitation
