import Std

/-!
# Pāṇini 8.2.87–105 · Pluta, its locus and its pitch

We start with segmented, unprolated padas. Each beat contains the consonants
before a vowel and that vowel. The consonants after the last vowel form the
coda. A pitch mark here means a three-mātrā vowel bearing that pitch.
Unmarked beats retain their quantity and have no new pitch assigned.

The caller supplies discourse function, grammatical analysis and the
division into clauses or metrical units. The operations are local to those
domains. No inference from raw text, general conflict resolution, Vedic
variants beyond those specified, or subsequent 8.2.106–108 is assumed.

Readings and contrasts follow the Kāśikāvṛtti and Nyāsa on 8.2.82 and
8.2.87–105, in particular the following passages.

* [8.2.82, final vowel even before consonants](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.82.htm)
* [8.2.87, opening and quotation](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.87.htm)
* [8.2.88, ye yajāmahe](https://sanskritvidya.com/panini/8/2/88)
* [8.2.89, replacement of all of ṭi](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.89.htm)
* [8.2.90, whole yājyā](https://sanskritvidya.com/panini/8/2/90)
* [8.2.91, five cues](https://avg-sanskrit.org/sutras/8-2-91.html)
* [8.2.92, the two commands](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.92.htm)
* [8.2.93, final hi](https://sanskritvidya.com/panini/8/2/93)
* [8.2.94, restatement](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.94.htm)
* [8.2.95, one copy at a time](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.95.htm)
* [8.2.96, all four conditions](https://sanskritvidya.com/panini/8/2/96)
* [8.2.97](https://sanskritvidya.com/panini/8/2/97) and [8.2.98, order of speech](https://sanskritvidya.com/panini/8/2/98)
* [8.2.99, three senses](https://sanskritvidya.com/panini/8/2/99)
* [8.2.100, question and praise](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.100.htm)
* [8.2.101, overt particle](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.101.htm)
* [8.2.102, exception to 97](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.102.htm)
* [8.2.103, optional first copy](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.103.htm)
* [8.2.104, dependence](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.104.htm)
* [8.2.105, nonfinal words and competing final pitches](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.105.htm)
-/

namespace Panini.Batch.B190

inductive Vowel where
  | a | aa | i | ii | u | uu | rV | rrV | lV | e | ai | o | au
  deriving DecidableEq, Repr

inductive Pitch where
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

abbrev Beat := String × Vowel
abbrev Slot := Beat × Option Pitch

def matras : Slot → Nat
  | (_, some _) => 3
  | ((_, .a), _) | ((_, .i), _) | ((_, .u), _) | ((_, .rV), _) | ((_, .lV), _) => 1
  | _ => 2

theorem three_iff_marked (s : Slot) : matras s = 3 ↔ s.2 ≠ none := by
  rcases s with ⟨⟨cs, v⟩, p⟩
  cases p <;> cases v <;> simp [matras]

structure Word (α : Type) where
  prior : List α
  last : α
  coda : String
  deriving DecidableEq, Repr

abbrev Pada := Word Beat
abbrev Spoken := Word Slot

def unmarked (b : Beat) : Slot := (b, none)

def speak (w : Pada) : Spoken :=
  ⟨w.prior.map unmarked, unmarked w.last, w.coda⟩

def terminal (p : Pitch) (w : Pada) : Spoken :=
  ⟨w.prior.map unmarked, (w.last, some p), w.coda⟩

def initial (p : Pitch) (w : Pada) : Spoken :=
  match w.prior with
  | [] => terminal p w
  | b :: bs => ⟨(b, some p) :: bs.map unmarked, unmarked w.last, w.coda⟩

def erase (w : Spoken) : Pada := ⟨w.prior.map Prod.fst, w.last.1, w.coda⟩

theorem erase_prolation (p : Pitch) (w : Pada) :
    erase (speak w) = w ∧ erase (terminal p w) = w ∧ erase (initial p w) = w := by
  rcases w with ⟨bs, b, c⟩
  cases bs <;> simp [erase, speak, terminal, initial, List.map_map, Function.comp_def, unmarked]

def marks (w : Spoken) : List (Option Pitch) := w.prior.map Prod.snd ++ [w.last.2]

theorem initial_marks (p : Pitch) (w : Pada) :
    marks (initial p w) = some p :: List.replicate w.prior.length none := by
  rcases w with ⟨bs, b, c⟩
  cases bs with
  | nil => rfl
  | cons h t =>
    suffices (t.map unmarked).map Prod.snd ++ [none] =
        List.replicate (t.length + 1) (none : Option Pitch) from
      congrArg (List.cons (some p)) this
    induction t with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons none) ih

structure Series (α : Type) where
  earlier : List α
  last : α
  deriving DecidableEq, Repr

abbrev Clause := Series Pada
abbrev Reading := Series Spoken

def readPlain (c : Clause) : Reading := ⟨c.earlier.map speak, speak c.last⟩
def close (p : Pitch) (c : Clause) : Reading := ⟨c.earlier.map speak, terminal p c.last⟩

theorem close_exact (p : Pitch) (c : Clause) :
    (close p c).earlier = (readPlain c).earlier ∧
    (close p c).last.prior = (readPlain c).last.prior ∧
    (close p c).last.last = (c.last.last, some p) ∧
    (close p c).last.coda = c.last.coda := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Ritual recitation -/

def om : Pada := ⟨[], ("", .o), "m"⟩
def ye : Pada := ⟨[], ("y", .e), ""⟩
def yajamahe : Pada := ⟨[("y", .a), ("j", .aa), ("m", .a)], ("h", .e), ""⟩

/-- The first token can instead be a quotation of the syllable om. -/
def opening (beginsRecitation : Bool) (x : Pada) (rest : List Pada) : List Spoken :=
  (if beginsRecitation ∧ x = om then terminal .udatta x else speak x) :: rest.map speak

-- coverage: 8.2.87 | opening_exact | Only recitation-initial om gets a three-matra o with m retained, leaving all following words alone.
theorem opening_exact (b : Bool) (x : Pada) (xs : List Pada) :
    opening b x xs = ⟨[], (("", .o), some .udatta), "m"⟩ :: xs.map speak ↔
      b = true ∧ x = om := by
  unfold opening
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; simp [om, terminal]
  · next h => simp [speak, unmarked, h]

inductive Use where
  | sacrifice | study
  deriving DecidableEq, Repr

/-- The two padas of the formula are supplied before external sandhi. -/
def yeFormula (u : Use) (x y : Pada) : Spoken × Spoken :=
  (if u = .sacrifice ∧ x = ye ∧ y = yajamahe then terminal .udatta x else speak x, speak y)

-- coverage: 8.2.88 | ye_exact | Requires sacrificial use and both words of ye yajāmahe, excluding study and other continuations.
theorem ye_exact (u : Use) (x y : Pada) :
    (yeFormula u x y).1.last.2 = some .udatta ↔
      u = .sacrifice ∧ x = ye ∧ y = yajamahe := by
  unfold yeFormula
  split
  · next h => exact iff_of_true rfl h
  · next h => exact iff_of_false (by simp [speak, unmarked]) h

inductive Boundary where
  | pada | halfVerse | interior
  deriving DecidableEq, Repr

/-- The o and om realizations of praṇava in a metrical unit selected for
this recitation. The old coda belongs to ṭi and disappears with it. -/
def pranava (u : Use) (b : Boundary) (w : Pada) : List Spoken :=
  if u = .sacrifice ∧ b ≠ .interior then
    ["", "m"].map fun c => terminal .udatta {w with last := (w.last.1, .o), coda := c}
  else [speak w]

-- coverage: 8.2.89 | pranava_replaces_ti | In a selected sacrificial pada or half-verse, replace the last vowel and any coda by pluta o or om.
theorem pranava_replaces_ti (b : Boundary) (hb : b ≠ .interior)
    (bs : List Beat) (onset coda : String) (v : Vowel) :
    pranava .sacrifice b ⟨bs, (onset, v), coda⟩ =
      [⟨bs.map unmarked, ((onset, .o), some .udatta), ""⟩,
       ⟨bs.map unmarked, ((onset, .o), some .udatta), "m"⟩] := by
  simp [pranava, hb, terminal]

theorem no_pranava_in_study (w : Pada) (b : Boundary) :
    pranava .study b w = [speak w] ∧ pranava .sacrifice .interior w = [speak w] := by
  simp [pranava]

/-- A yājyā may contain several clauses. -/
def yajya (u : Use) (hymn : Series Clause) : Series Reading :=
  ⟨hymn.earlier.map readPlain,
    if u = .sacrifice then close .udatta hymn.last else readPlain hymn.last⟩

-- coverage: 8.2.90 | yajyas_final_only | In a supplied yajya, leave earlier clauses and nonfinal words unchanged and mark only the very last vowel in sacrifice.
theorem yajyas_final_only (u : Use) (h : Series Clause) :
    (yajya u h).earlier = h.earlier.map readPlain ∧
    (yajya u h).last.earlier = h.last.earlier.map speak ∧
    ((yajya u h).last.last.last.2 = some .udatta ↔ u = .sacrifice) := by
  cases u <;> simp [yajya, close, readPlain, speak, terminal, unmarked]

def bruhi : Pada := ⟨[("br", .uu)], ("h", .i), ""⟩
def presya : Pada := ⟨[("pr", .e)], ("ṣy", .a), ""⟩
def srausat : Pada := ⟨[("śr", .au)], ("ṣ", .a), "ṭ"⟩
def vausat : Pada := ⟨[("v", .au)], ("ṣ", .a), "ṭ"⟩
def avaha : Pada := ⟨[("", .aa), ("v", .a)], ("h", .a), ""⟩

/-- Restricted to clause-final sacrificial cues on the prolation reading.
This excludes the clause-initial āvaha counterexample. -/
def cue (u : Use) (c : Clause) : Reading :=
  if u = .sacrifice ∧ c.last ∈ [bruhi, presya, srausat, vausat, avaha] then
    ⟨c.earlier.map speak, initial .udatta c.last⟩
  else readPlain c

-- coverage: 8.2.91 | cue_initial_only | For the five listed final ritual cues mark the first vowel of the cue and no other vowel.
theorem cue_initial_only (c : Clause) (h : c.last ∈ [bruhi, presya, srausat, vausat, avaha]) :
    (cue .sacrifice c).earlier = c.earlier.map speak ∧
    marks (cue .sacrifice c).last = some .udatta :: List.replicate c.last.prior.length none ∧
    cue .study c = readPlain c := by
  simp [cue, h, initial_marks]

def aa : Pada := ⟨[], ("", .aa), ""⟩
def o : Pada := ⟨[], ("", .o), ""⟩
def sravaya : Pada := ⟨[("śr", .aa), ("v", .a)], ("y", .a), ""⟩

/-- Only the two attested commands to the Agnīdh officiant. -/
def command (u : Use) (toAgnidh : Bool) (x y : Pada) : Spoken × Spoken :=
  if u = .sacrifice ∧ toAgnidh ∧ x ∈ [aa, o] ∧ y = sravaya then
    (initial .udatta x, initial .udatta y)
  else (speak x, speak y)

-- coverage: 8.2.92 | command_pair | Both opening nuclei of ā or o followed by śrāvaya get high pluta only in the two sacrificial commands to Agnīdh.
theorem command_pair (u : Use) (a : Bool) (x y : Pada) :
    (marks (command u a x y).1 = [some .udatta] ∧
     marks (command u a x y).2 = [some .udatta, none, none]) ↔
        u = .sacrifice ∧ a ∧ x ∈ [aa, o] ∧ y = sravaya := by
  unfold command
  split
  · next h =>
      have hy := h.2.2.2
      have hx := h.2.2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [iff_true_intro h, iff_true, hy]
      rcases hx with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · next h =>
      simp only [iff_false_intro h, iff_false]
      rintro ⟨he, _⟩
      have := congrArg List.getLast? he
      simp [marks, speak, unmarked] at this

/-! ## Replies and reiterated addresses

Each output list enumerates the locally licensed readings. The input for
the address rules is the first two padas of an utterance, after 8.1.8.
For 8.2.95 we take the Kāśikā's alternating reading and for 8.2.103 its
explicit optional reading.
-/

def hi : Pada := ⟨[], ("h", .i), ""⟩

inductive Prior where
  | question | refutedClaim | other
  deriving DecidableEq, Repr

inductive Response where
  | answer | reproachfulRestatement | other
  deriving DecidableEq, Repr

def reply (before : Prior) (act : Response) (c : Clause) : List Reading :=
  if (before = .question ∧ act = .answer ∧ c.last = hi) ∨
      (before = .refutedClaim ∧ act = .reproachfulRestatement) then
    [readPlain c, close .udatta c]
  else [readPlain c]

def finalPitch (r : Reading) : Option Pitch := r.last.last.2

-- coverage: 8.2.93 | hi_optional | In the answer branch the two pitch options require a prior question and the overt final particle hi.
theorem hi_optional (b : Prior) (c : Clause) :
    (reply b .answer c).map finalPitch = [none, some .udatta] ↔
    b = .question ∧ c.last = hi := by
  cases b <;> by_cases h : c.last = hi <;>
    simp [reply, h, finalPitch, readPlain, close, terminal, speak, unmarked]

-- coverage: 8.2.94 | restatement_optional | After refutation a reproachful restatement optionally prolongs the clause-final vowel regardless of the final word.
theorem restatement_optional (b : Prior) (c : Clause) :
    (reply b .reproachfulRestatement c).map finalPitch = [none, some .udatta] ↔
    b = .refutedClaim := by
  cases b <;> simp [reply, finalPitch, readPlain, close, terminal, speak, unmarked]

inductive Attitude where
  | threat | envy | approval | anger | contempt | other
  deriving DecidableEq, Repr

def address (vocative : Bool) (m : Attitude) (x y : Pada) : List (Spoken × Spoken) :=
  let unchanged := (speak x, speak y)
  if vocative ∧ x = y then
    match m with
    | .threat => [(speak x, terminal .udatta y), (terminal .udatta x, speak y)]
    | .envy | .approval | .anger | .contempt =>
      [unchanged, (terminal .svarita x, speak y)]
    | .other => [unchanged]
  else [unchanged]

def pitches (w : Spoken × Spoken) : Option Pitch × Option Pitch :=
  (w.1.last.2, w.2.last.2)

-- coverage: 8.2.95 | threatening_copies | In a threatening initial vocative pair exactly one copy at a time bears high pluta, with both orders available.
theorem threatening_copies (v : Bool) (x y : Pada) :
    (address v .threat x y).map pitches =
      [(none, some .udatta), (some .udatta, none)] ↔ v ∧ x = y := by
  by_cases h : v ∧ x = y
  · simp [address, h, pitches, terminal, speak, unmarked, h.1, h.2]
  · simp only [address, if_neg h, iff_false_intro h]
    simp

-- coverage: 8.2.103 | expressive_copies | Four expressive functions of the repeated initial vocative license optional svarita on the first copy only.
theorem expressive_copies (m : Attitude) (x : Pada) :
    (address true m x x).map pitches = [(none, none), (some .svarita, none)] ↔
      m ∈ [.envy, .approval, .anger, .contempt] := by
  cases m <;> simp [address, pitches, terminal, speak, unmarked]

theorem no_simultaneous_pluta (v : Bool) (m : Attitude) (x y : Pada)
    (z : Spoken × Spoken) (hz : z ∈ address v m x y) :
    z.1.last.2 = none ∨ z.2.last.2 = none := by
  by_cases h : v ∧ x = y
  · cases m <;> simp only [address, if_pos h, List.mem_cons, List.not_mem_nil, or_false] at hz
    all_goals first
      | (rcases hz with rfl | rfl <;> simp [speak, unmarked])
      | (subst z; exact Or.inl rfl)
  · simp only [address, if_neg h, List.mem_singleton] at hz
    subst z
    exact Or.inl rfl

/-! ## Dependent finite verbs

The clause supplied here ends in the word under examination. Dependence
means that the sense still calls for a continuation. In the threat case
we consider only aṅga directly before the verb.
-/

def anga : Pada := ⟨[("", .a)], ("ṅg", .a), ""⟩

inductive Force where
  | threat | misconduct | blessing | injunction | other
  deriving DecidableEq, Repr

def verb (finite dependent : Bool) (m : Force) (c : Clause) : Reading :=
  if finite ∧ dependent then
    match m with
    | .threat =>
      if c.earlier.getLast? = some anga then close .udatta c else readPlain c
    | .misconduct | .blessing | .injunction => close .svarita c
    | .other => readPlain c
  else readPlain c

-- coverage: 8.2.96 | anga_threat | High pluta requires an expectant finite verb, immediately preceding aṅga and a threat.
theorem anga_threat (f d : Bool) (m : Force) (c : Clause) :
    finalPitch (verb f d m c) = some .udatta ↔
    f ∧ d ∧ m = .threat ∧ c.earlier.getLast? = some anga := by
  by_cases h : f ∧ d
  · cases m <;> simp [verb, h.1, h.2, finalPitch, readPlain, close, speak, unmarked, terminal]
    split <;> simp_all
  · simp only [verb, if_neg h]
    simp [finalPitch, readPlain, speak, unmarked, ← and_assoc, h]

-- coverage: 8.2.104 | dependent_svarita | Svarita on the finite word requires dependence plus one of kṣiyā, blessing or injunction.
theorem dependent_svarita (f d : Bool) (m : Force) (c : Clause) :
    finalPitch (verb f d m c) = some .svarita ↔
    f ∧ d ∧ m ∈ [.misconduct, .blessing, .injunction] := by
  by_cases h : f ∧ d
  · cases m <;> simp [verb, h.1, h.2, finalPitch, readPlain, close, speak, unmarked, terminal]
    split <;> simp_all
  · simp only [verb, if_neg h]
    simp [finalPitch, readPlain, speak, unmarked, ← and_assoc, h]

/-! ## Deliberation in two registers

The two alternatives are ordered as uttered. In 8.2.102 we supply svid
with the dental already voiced before āsīt and retain separate tokens.
-/

inductive Register where
  | vedic | ordinary
  deriving DecidableEq, Repr

def adhah : Pada := ⟨[("", .a)], ("dh", .a), "ḥ"⟩
def upari : Pada := ⟨[("", .u), ("p", .a)], ("r", .i), ""⟩
def svid : Pada := ⟨[], ("sv", .i), "d"⟩
def asit : Pada := ⟨[("", .aa)], ("s", .ii), "t"⟩
def below : Clause := ⟨[adhah, svid], asit⟩
def above : Clause := ⟨[upari, svid], asit⟩

def vedicChoice (c : Clause) : Reading :=
  close (if c = above then .anudatta else .udatta) c

def deliberate (r : Register) (x y : Clause) : Reading × Reading :=
  match r with
  | .vedic => (vedicChoice x, vedicChoice y)
  | .ordinary => (close .udatta x, readPlain y)

-- coverage: 8.2.97 | vedic_alternatives | Both clauses under Vedic deliberation prolong their final vowels at high pitch outside the 8.2.102 formula.
theorem vedic_alternatives (x y : Clause) (hx : x ≠ above) (hy : y ≠ above) :
    finalPitch (deliberate .vedic x y).1 = some .udatta ∧
    finalPitch (deliberate .vedic x y).2 = some .udatta ∧
    (deliberate .vedic x y).1.earlier = x.earlier.map speak ∧
    (deliberate .vedic x y).2.earlier = y.earlier.map speak := by
  simp [deliberate, vedicChoice, hx, hy, finalPitch, close, terminal]

-- coverage: 8.2.98 | ordinary_first | In ordinary two-way deliberation only the first clause in actual order receives pluta.
theorem ordinary_first (x y : Clause) :
    finalPitch (deliberate .ordinary x y).1 = some .udatta ∧
    (deliberate .ordinary x y).2 = readPlain y ∧
    finalPitch (deliberate .ordinary y x).1 = some .udatta ∧
    (deliberate .ordinary y x).2 = readPlain x := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.102 | upari_exception | The complete upari svid āsīt clause gets low pluta on ī, in contrast with high pluta in adhaḥ svid āsīt.
theorem upari_exception (c : Clause) :
    (finalPitch (vedicChoice c) = some .anudatta ↔ c = above) ∧
    (deliberate .vedic below above).1.last.last = (("s", .ii), some .udatta) ∧
    (deliberate .vedic below above).2.last.last = (("s", .ii), some .anudatta) ∧
    (deliberate .vedic below above).2.last.coda = "t" := by
  constructor
  · by_cases h : c = above <;> simp [vedicChoice, finalPitch, close, terminal, h]
  · have h : below ≠ above := by decide
    simp [deliberate, vedicChoice, h, close, terminal]
    exact ⟨rfl, rfl, rfl⟩

/-! ## Discourse function and the question-final alternative

Here the 8.2.99 examples are ordinary speech. The question and narrative
readings follow the Kāśikā on 8.2.105. Each reading marks the last vowel
of every pada. Only the question has an alternative at its final word.
-/

inductive FunctionOfClause where
  | assent | promise | attending | praise | question | narration | other
  deriving DecidableEq, Repr

def throughout (p : Pitch) (c : Clause) : Reading :=
  ⟨c.earlier.map (terminal .svarita), terminal p c.last⟩

def discourse (a : FunctionOfClause) (c : Clause) : List Reading :=
  match a with
  | .assent | .promise | .attending => [close .udatta c]
  | .praise => [close .anudatta c]
  | .question => [throughout .anudatta c, throughout .svarita c]
  | .narration => [throughout .svarita c]
  | .other => [readPlain c]

-- coverage: 8.2.99 | assent_and_listening | Within the ordinary discourse functions modeled, assent, promise and attending alone have a high pluta close.
theorem assent_and_listening (a : FunctionOfClause) (c : Clause) :
    (discourse a c).map finalPitch = [some .udatta] ↔ a ∈ [.assent, .promise, .attending] := by
  cases a <;> simp [discourse, throughout, close, readPlain, finalPitch, terminal, speak, unmarked]

-- coverage: 8.2.100 | question_or_praise | Low pluta at question end is an alternative to svarita, while praise has just the low close in this fragment.
theorem question_or_praise (a : FunctionOfClause) (c : Clause) :
    (some .anudatta ∈ (discourse a c).map finalPitch ↔ a = .question ∨ a = .praise) ∧
    (discourse .question c).map finalPitch = [some .anudatta, some .svarita] ∧
    (discourse .praise c).map finalPitch = [some .anudatta] := by
  cases a <;> simp [discourse, throughout, close, readPlain, finalPitch, terminal, speak, unmarked]

-- coverage: 8.2.105 | every_nonfinal | Every nonfinal word in either question reading and in narration has final svarita pluta with all earlier nuclei intact.
theorem every_nonfinal (a : FunctionOfClause) (ha : a = .question ∨ a = .narration)
    (c : Clause) (r : Reading) (hr : r ∈ discourse a c) :
    r.earlier = c.earlier.map (terminal .svarita) ∧
    (∀ w ∈ r.earlier, w.last.2 = some .svarita ∧ matras w.last = 3) ∧
    r.earlier.map erase = c.earlier ∧
    (a = .narration → finalPitch r = some .svarita) := by
  have hh : r.earlier = c.earlier.map (terminal .svarita) := by
    rcases ha with rfl | rfl
    · simp only [discourse, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    · simp only [discourse, List.mem_singleton] at hr
      subst r
      rfl
  refine ⟨hh, ?_, ?_, ?_⟩
  · rw [hh]
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨rfl, (three_iff_marked _).mpr (by simp [terminal])⟩
  · rw [hh, List.map_map]
    have hi : erase ∘ terminal .svarita = id :=
      funext fun w => (erase_prolation .svarita w).2.1
    simp [hi]
  · intro hn
    subst a
    simp only [discourse, List.mem_singleton] at hr
    subst r
    rfl

/-- In the simile case we take the overt particle cid as a separate,
nonfinal token, as in agni-cid bhāyāt. The sense applies to this particle. -/
def cid : Pada := ⟨[], ("c", .i), "d"⟩

def comparison (simile : Bool) (c : Clause) : Reading :=
  if simile ∧ cid ∈ c.earlier then close .anudatta c else readPlain c

-- coverage: 8.2.101 | overt_simile | Requires both the simile sense and overt nonfinal cid, marking the clause ending and leaving cid unchanged.
theorem overt_simile (simile : Bool) (c : Clause) :
    (finalPitch (comparison simile c) = some .anudatta ↔ simile ∧ cid ∈ c.earlier) ∧
    (comparison simile c).earlier = c.earlier.map speak := by
  unfold comparison
  split
  · next h => exact ⟨iff_of_true rfl h, rfl⟩
  · next h => exact ⟨iff_of_false (by simp [finalPitch, readPlain, speak, unmarked]) h, rfl⟩

/-! ## Boundary cases from the commentaries -/

/-- Quotation of om, study of the right formula and a different continuation
of ye all leave these syllables alone. -/
theorem ritual_exclusions (xs : List Pada) :
    opening false om xs = speak om :: xs.map speak ∧
    yeFormula .study ye yajamahe = (speak ye, speak yajamahe) ∧
    let devaso : Pada := ⟨[("d", .e), ("v", .aa)], ("s", .o), ""⟩
    yeFormula .sacrifice ye devaso = (speak ye, speak devaso) := by
  exact ⟨rfl, rfl, by decide⟩

/-- Aṅga paca as a complete utterance lacks the required dependence. -/
example :
    let paca : Pada := ⟨[("p", .a)], ("c", .a), ""⟩
    let c : Clause := ⟨[anga], paca⟩
    verb true false .threat c = readPlain c := by rfl

/-- In agni-cid bhāyāt, the final long ā becomes trimoraic and the
following t remains. Either missing condition blocks this reading. -/
theorem cid_contrast :
    let agni : Pada := ⟨[("", .a)], ("gn", .i), ""⟩
    let bhayat : Pada := ⟨[("bh", .aa)], ("y", .aa), "t"⟩
    let c : Clause := ⟨[agni, cid], bhayat⟩
    let d : Clause := ⟨[agni], bhayat⟩
    (comparison true c).last = ⟨[(("bh", .aa), none)], (("y", .aa), some .anudatta), "t"⟩ ∧
    matras (comparison true c).last.last = 3 ∧
    comparison false c = readPlain c ∧ comparison true d = readPlain d := by decide

end Panini.Batch.B190
