import Panini.Batch.B182
import Panini.Batch.B183
import Panini.Batch.B184
import Panini.Batch.B185
import Panini.Derivation.VerbalStem

/-!
# An effective left context for finite accent

Read tokens in utterance order, within one sentence. The target is the
whole finite pada. A vocative remains spoken but cannot count toward
the position of a following verb, the position of an initial particle
or the distance from that particle to the verb. This is the reading of
the Kāśikā on 8.1.72, which gives examples for jātu and āho.

The input supplies the clause, the pāda boundary, the grammatical analysis
and independent pitch on each vowel. We take at most one connected particle
from jātu, āho and utāho. The last two have long initial ā, distinct from
the aho of 8.1.40–41. There is no other special discourse reading, competing
trigger, sandhi, pluti, or inference of underlying accent. Output order
preserves derivations, including branches that agree in pitch.

* https://avg-sanskrit.org/sutras/8-1-28.html
* https://avg-sanskrit.org/sutras/8-1-47.html
* https://brijs.github.io/ashtadhyayi-explorer/sutra/8.1.49/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.72.htm
-/

namespace Panini.Derivation.UtteranceAccent

open Panini.Batch Panini.Grammar.Personal

inductive Token where
  | subject | object | finite
  | address (a : B185.Address)
  | jatu | aho | utaho
  | preverb (s : String)
  deriving DecidableEq, Repr

/-- Each token's own contribution to the left context of a nonvocative.
Earlier words are processed separately, hence the empty prior view. -/
def visible : Token → Bool
  | .address a => (B185.predecessorViews false a none).contains true
  | _ => true

def effective (xs : List Token) := xs.filter visible

def kind : Token → B183.Pada
  | .finite => .finite
  | .preverb _ => .upasarga
  | _ => .ordinary

/-- Representatives for the position test in B184. The address is already
transparent by this stage. A preverb is an actual upasarga from the request. -/
def word : Token → String
  | .subject => "devadattaḥ"
  | .object => "kaṭam"
  | .finite => "bhavati"
  | .address _ => "devadatta"
  | .jatu => "jātu"
  | .aho => "āho"
  | .utaho => "utāho"
  | .preverb s => s

def frame (initial : Bool) (xs : List Token) : B183.Frame :=
  {B183.unlinked ((effective xs).reverse.map kind) with initial}

/-- Later restrictions on nighāta can act only where the baseline
would have lowered. The neutral B183 frame never selects either. -/
def policy (initial : Bool) (t : B183.Tense) (xs : List Token) : B184.Policy :=
  match B183.select (frame initial xs) (.finite t) with
  | .retain => .retain
  | .either => .optional
  | .lower => B184.opening ((effective xs).map word)

-- coverage: 8.1.72 | skip_address | A vocative contributes neither a predecessor nor a position for the opening-particle rules.
-- connects: Panini.Batch.B185 | Panini.Batch.B184 | skip_address | A nonvocative target uses the transparent view even inside a particle gap.
theorem skip_address (initial : Bool) (t : B183.Tense) (before after : List Token)
    (a : B185.Address) :
    policy initial t (before ++ .address a :: after) = policy initial t (before ++ after) := by
  simp [policy, frame, effective, visible, B185.predecessorViews]

-- coverage: 8.1.28 | last_effective | For a noninitial finite target a preceding finite blocks lowering, while other predecessors pass to the opening rules except before luṭ.
-- coverage: 8.1.29 | last_effective | Luṭ retains its accent regardless of the effective predecessor and even if a later rule would allow two branches.
-- connects: Panini.Batch.B183 | Panini.Batch.B184 | last_effective | Only baseline nighāta sites admit the later restriction, after reversing the history for B183.
theorem last_effective (initial : Bool) (t : B183.Tense) (xs front : List Token)
    (last : Token) (h : effective xs = front ++ [last]) :
    policy initial t xs =
      if initial ∨ t = .lut ∨ last = .finite then .retain
      else B184.opening ((front ++ [last]).map word) := by
  have hn : (B183.Sense.neutral == .actionQuestion) = false := rfl
  cases initial <;> cases t <;> cases last <;>
    simp [policy, frame, h, B183.unlinked, B183.select, B183.previous, kind,
      B183.verbalTreatment, B183.kimTreatment, hn]

theorem empty_history (initial : Bool) (t : B183.Tense) (xs : List Token)
    (h : effective xs = []) : policy initial t xs = .retain := by
  cases initial <;> cases t <;>
    simp [policy, frame, h, B183.unlinked, B183.select, B183.previous]

-- coverage: 8.1.47 | jatu | Effective initial jātu protects across any gap, but an earlier object defeats the rule before a neutral final word.
theorem jatu (before gap : List Token) (h : effective before = []) :
    policy false .other (before ++ .jatu :: gap ++ [.subject]) = .retain ∧
    policy false .other (.object :: (before ++ .jatu :: gap ++ [.subject])) = .ordinary := by
  have prior : effective (before ++ .jatu :: gap) = .jatu :: effective gap := by
    unfold effective at h
    simp [effective, visible, h]
  have tail : effective (before ++ .jatu :: gap ++ [.subject]) =
      (.jatu :: effective gap) ++ [.subject] := by
    rw [← prior]
    simp [effective, visible]
  rw [last_effective _ _ _ _ _ tail]
  have control : effective (.object :: (before ++ .jatu :: gap ++ [.subject])) =
      (.object :: .jatu :: effective gap) ++ [.subject] := by
    change .object :: effective _ = _
    rw [tail]
    rfl
  rw [last_effective _ _ _ _ _ control]
  simp [word, B184.opening, B184.kimForms]

-- coverage: 8.1.49 | adjacent | Āho and utāho preserve accent with transparent material on either side, compared with a preceding ordinary word.
-- coverage: 8.1.50 | adjacent | An ordinary intervening word changes obligatory retention to optional retention.
theorem adjacent (p : Token) (hp : p = .aho ∨ p = .utaho)
    (before gap : List Token) (hb : effective before = []) (hg : effective gap = []) :
    policy false .other (before ++ p :: gap) = .retain ∧
    policy false .other (before ++ p :: gap ++ [.subject]) = .optional ∧
    policy false .other (.subject :: (before ++ p :: gap)) = .ordinary := by
  have hn : (B183.Sense.neutral == .actionQuestion) = false := rfl
  unfold effective at hb hg
  rcases hp with rfl | rfl <;>
    simp [policy, frame, effective, hb, hg, visible, kind, word,
      B183.select, B183.unlinked, B183.previous, B183.verbalTreatment,
      B183.kimTreatment, B184.opening, B184.kimForms, hn]

def toTone : B184.Pitch → B183.Tone
  | .high => .udatta
  | .low => .anudatta
  | .falling => .svarita

def toPitch : B184.Pitch → B185.Pitch
  | .high => .high
  | .low => .low
  | .falling => .svarita

-- coverage: 8.1.18 | baseline | Outside the opening exceptions, every vowel of a deaccented finite pada is low, with the same result in both representations.
-- connects: Panini.Batch.B183 | Panini.Batch.B184 | baseline | Exact equality of the two pitch operations in the absence of an opening override.
theorem baseline (initial : Bool) (t : B183.Tense) (xs : List Token)
    (tones : List B184.Pitch) (h : B184.opening ((effective xs).map word) = .ordinary) :
    (B184.readings (policy initial t xs) tones).map (List.map toTone) =
      B183.outcomes (frame initial xs) (.finite t) (tones.map toTone) := by
  have low : (tones.map fun _ => B184.Pitch.low).map toTone =
      B183.nighata (tones.map toTone) := by
    induction tones with
    | nil => rfl
    | cons x xs ih =>
      unfold B183.nighata at *
      simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
      rfl
  unfold policy B183.outcomes
  cases B183.select (frame initial xs) (.finite t) <;>
    simp only [h, B184.readings, B183.realize, List.map_cons, List.map_nil, low]

/-- The whole finite target is accented first. Each branch separately
feeds the contiguous gati sequence on its left. -/
def grouped (p : B184.Policy) (gs : List B185.Track) (tones : List B184.Pitch) :
    List B185.VerbalGroup :=
  (B184.readings p tones).map fun ys =>
    let track := ys.map toPitch
    ⟨B185.gatiChain track gs, track⟩

-- coverage: 8.1.70 | chain | Earlier contiguous gatis lower on both branches, including the branch with a fully lowered verb.
-- coverage: 8.1.71 | chain | For a verb with an underlying high pitch the last gati lowers on the retaining branch and retains on the lowering branch.
-- connects: Panini.Batch.B184 | Panini.Batch.B185 | chain | The optional reading branches before the last preverb's accent is computed.
theorem chain (p : B184.Policy) (front : List B185.Track) (last : B185.Track)
    (tones : List B184.Pitch) (high : .high ∈ tones) :
    let t := tones.map toPitch
    let keep : B185.VerbalGroup := ⟨front.map B185.lower ++ [B185.lower last], t⟩
    let drop : B185.VerbalGroup := ⟨front.map B185.lower ++ [last], B185.lower t⟩
    grouped p (front ++ [last]) tones =
      match p with
      | .ordinary => [drop]
      | .retain => [keep]
      | .optional => [keep, drop] := by
  have hh : B185.Pitch.high ∈ tones.map toPitch :=
    List.mem_map.mpr ⟨.high, high, rfl⟩
  have lo : (tones.map fun _ => B184.Pitch.low).map toPitch =
      B185.lower (tones.map toPitch) := by simp [B185.lower, Function.comp_def, toPitch]
  have nh : B185.Pitch.high ∉ B185.lower (tones.map toPitch) := by simp [B185.lower]
  cases p <;>
    simp only [grouped, B184.readings, List.map_cons, List.map_nil, lo, B185.gati_chain_last,
      if_pos hh, if_neg nh]

-- connects: Panini.Batch.B184 | Panini.Batch.B185 | group_length | The gati operation preserves the number of vowel slots of each preverb and of every finite reading.
theorem group_length (p : B184.Policy) (gs : List B185.Track)
    (tones : List B184.Pitch) (r : B185.VerbalGroup) (hr : r ∈ grouped p gs tones) :
    r.finite.length = tones.length ∧ r.preverbs.map List.length = gs.map List.length := by
  obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hr
  constructor
  · exact (List.length_map _).trans (B184.readings_preserve_length _ _ _ hy)
  · suffices ∀ (ps : List B185.Track),
        (B185.gatiChain (ys.map toPitch) ps).map List.length = ps.map List.length from this gs
    intro ps
    induction ps with
    | nil => rfl
    | cons g rest ih =>
      cases rest with
      | nil =>
        simp only [B185.gatiChain, List.map_cons, List.map_nil]
        split <;> simp [B185.lower]
      | cons u us =>
        simp only [B185.gatiChain, List.map_cons, B185.lower, List.length_map] at *
        exact congrArg (List.cons g.length) ih

/-!
## From the present system to the utterance

The grammatical request carries the verb's preverb analysis. We use it both
to recover the effective gap for the particle rules and to build the ordered
list of tracks for 8.1.70–71. Supply the history *before* this group.
The same lexical assumptions as VerbalStem apply, including that the
chosen preverb and sense are possible together. The supplied lexical tones
are indexed by the individual IAST spelling, before external sandhi.
-/

def prefixes : B010.Preverbs → List String
  | .bare => []
  | .adhi => ["adhi"]
  | .vi => ["vi"]
  | .upa => ["upa"]
  | .para => ["parā"]
  | .aa => ["ā"]
  | .pra => ["pra"]
  | .apa => ["apa"]
  | .sam => ["sam"]
  | .prati => ["prati"]
  | .anu => ["anu"]
  | .ava => ["ava"]
  | .samPra => ["sam", "pra"]
  | .viPra => ["vi", "pra"]

def preverbs : Verb → List String
  | .pac _ => []
  | .upaRam => ["upa"]
  | .kram p _ => prefixes p

abbrev Lexicon := (w : String) → Fin (B182.slots w.toList) → B184.Pitch

def lexical (supply : Lexicon) (w : String) : List B184.Pitch := List.ofFn (supply w)

def site (initial : Bool) (before : List Token) (v : Verb) : B184.Policy :=
  policy initial .other (before ++ (preverbs v).map Token.preverb)

def tracks (supply : Lexicon) (v : Verb) : List B185.Track :=
  (preverbs v).map fun s => (lexical supply s).map toPitch

def utter (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) : List (String × B185.VerbalGroup) :=
  (VerbalStem.forms m q).flatMap fun w =>
    (grouped (site initial before q.verb) (tracks supply q.verb)
      (lexical supply w)).map fun r => (w, r)

-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B185 | utter_iff | Every output consists of a generated finite spelling paired with a preverb and verb reading for that spelling.
theorem utter_iff (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) (w : String) (r : B185.VerbalGroup) :
    (w, r) ∈ utter initial before supply m q ↔
      w ∈ VerbalStem.forms m q ∧ r ∈ grouped (site initial before q.verb)
        (tracks supply q.verb) (lexical supply w) := by
  simp [utter]

/-- The existence of both a high and a highless reading of one spelling
detects optionality, provided its supplied accent actually has a high.
This condition prevents identical all-low outputs from serving as evidence. -/
-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B184 | optional_iff | At a fixed generated spelling a contrast in the presence of udātta characterizes the optional policy.
theorem optional_iff (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) (w : String) (hw : w ∈ VerbalStem.forms m q)
    (high : .high ∈ lexical supply w) :
    ((∃ r, (w, r) ∈ utter initial before supply m q ∧ .high ∈ r.finite) ∧
     (∃ r, (w, r) ∈ utter initial before supply m q ∧ .high ∉ r.finite)) ↔
      site initial before q.verb = .optional := by
  have hh : B185.Pitch.high ∈ (lexical supply w).map toPitch :=
    List.mem_map.mpr ⟨.high, high, rfl⟩
  have nh : B185.Pitch.high ∉
      ((lexical supply w).map fun _ => B184.Pitch.low).map toPitch := by
    simp [Function.comp_def, toPitch]
  simp only [utter_iff, hw, true_and]
  cases site initial before q.verb <;>
    simp only [grouped, B184.readings, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left', exists_eq_left,
      hh, nh] <;>
    simp

-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B182 | vowel_slots | Each independently generated finite spelling determines its own vowel count, including when hi disappears.
-- connects: Panini.Batch.B182 | Panini.Batch.B185 | vowel_slots | Each preverb and the verb retain the number of pitch positions determined by B182's IAST vowel scanner.
theorem vowel_slots (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) (w : String) (r : B185.VerbalGroup)
    (h : (w, r) ∈ utter initial before supply m q) :
    w ∈ VerbalStem.forms m q ∧ r.finite.length = B182.slots w.toList ∧
    r.preverbs.map List.length = (preverbs q.verb).map fun s => B182.slots s.toList := by
  obtain ⟨hw, hr⟩ := (utter_iff _ _ _ _ _ _ _).mp h
  refine ⟨hw, ?_⟩
  simpa [tracks, lexical, Function.comp_def] using group_length _ _ _ _ hr

-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B184 | utter_count | Optional nighāta doubles derivations across all the personal and stem alternatives.
theorem utter_count (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) :
    (utter initial before supply m q).length =
      (VerbalStem.forms m q).length * (if site initial before q.verb = .optional then 2 else 1) := by
  unfold utter
  induction VerbalStem.forms m q with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_cons,
      Nat.succ_mul, Nat.add_comm]
    cases site initial before q.verb <;> simp [grouped, B184.readings]

-- connects: Panini.Derivation.VerbalStem | Panini.Grammar.Personal | utter_rejected | Applying the accent procedure neither repairs unsupported grammatical requests nor discards a supported request.
theorem utter_rejected (initial : Bool) (before : List Token) (supply : Lexicon)
    (m : Mood) (q : Request) :
    utter initial before supply m q = [] ↔ ¬Supported q := by
  rw [← List.length_eq_zero_iff, utter_count, ← VerbalStem.forms_rejected_iff m q]
  split <;> simp [Nat.mul_eq_zero]

/-- A single preverb counts as an effective intervener even if the
placement of the preceding words has stayed the same. -/
-- connects: Panini.Grammar.Personal | Panini.Batch.B184 | preverb_gap | Presence of a preverb in the selected verb distinguishes immediate āho from a gap.
theorem preverb_gap (v : Verb) :
    site false [.aho] v =
      if preverbs v = [] then .retain else .optional := by
  cases v with
  | pac _ => rfl
  | upaRam => rfl
  | kram p _ => cases p <;> rfl

/-!
## A second application of the same history

The Kāśikā on 8.1.72 also contrasts genitive tava and mama with their
weak replacements. We use a singular genitive without an associated
blocking particle or verb of perception, outside anvādeśa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.26.htm
-/

def prior : Token → B182.Prior
  | .subject => .nominal .nom
  | .object => .nominal .acc
  | _ => .other

def full : B182.Pronoun → B182.Word
  | .yusmad => B182.plain "tava"
  | .asmad => B182.plain "mama"

def weak : B182.Pronoun → B182.Word
  | .yusmad => B182.unaccented "te"
  | .asmad => B182.unaccented "me"

def genitive (before : List Token) (p : B182.Pronoun) :=
  B182.realize ⟨(effective before).reverse.map prior, false, []⟩
    .whole (.personal p .sg .gen) (full p)

-- coverage: 8.1.22 | common_boundary | A lone effective nominative licenses te or me while a transparent address alone leaves tava or mama.
-- coverage: 8.1.26 | common_boundary | After a nominative the earlier word must itself be effective to admit the full form alongside the weak one.
-- connects: Panini.Batch.B182 | Panini.Batch.B185 | common_boundary | The same transparent vocatives that disappear for finite accent do not license a weak pronoun or an extra full alternative.
theorem common_boundary (p : B182.Pronoun) (before gap : List Token)
    (hb : effective before = []) (hg : effective gap = []) :
    policy false .other before = .retain ∧ genitive before p = [full p] ∧
    genitive (before ++ .subject :: gap) p = [weak p] ∧
    genitive (.object :: (before ++ .subject :: gap)) p = [weak p, full p] := by
  refine ⟨empty_history _ _ _ hb, ?_⟩
  unfold effective at hb hg
  cases p <;> simp only [genitive, effective, List.filter_append, List.filter_cons, hb, hg,
    show visible .subject = true from rfl, show visible .object = true from rfl,
    if_true, List.nil_append] <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Controls

The following first-vowel accent is a test input, with no independent
claim about lexical accents. The kram examples keep the preverb upa
separate from the imperative body, as in the input to sandhi.
-/

private def testAccent : Lexicon := fun _ i => if i.val = 0 then .high else .low

private def call : Token := .address ⟨1, .name, .singular⟩

example : policy false .other [.subject, .finite, call] = .retain ∧
    policy false .other [.finite, call, .subject] = .ordinary ∧
    policy false .other [.aho, call, .subject] = .optional ∧
    policy false .lut [.aho, call, .subject] = .retain ∧
    policy true .other [.aho, call, .subject] = .retain := by decide

example : utter false [call] testAccent .lat (secondPerson (.pac (.intended 7))) =
      [("pacasi", ⟨[], [.high, .low, .low]⟩)] ∧
    utter false [.object, call] testAccent .lat (secondPerson (.pac (.intended 7))) =
      [("pacasi", ⟨[], [.low, .low, .low]⟩)] ∧
    utter false [.object] testAccent .lat {VerbalStem.motion with agent := ⟨1, 0⟩} =
      [] := by decide

example : utter false [.aho, call] testAccent .lot (secondPerson (.kram .upa .go)) =
    [("krāmya", ⟨[[.low, .low]], [.high, .low]⟩),
     ("krāmya", ⟨[[.high, .low]], [.low, .low]⟩),
     ("krāma", ⟨[[.low, .low]], [.high, .low]⟩),
     ("krāma", ⟨[[.high, .low]], [.low, .low]⟩)] := by decide

end Panini.Derivation.UtteranceAccent
