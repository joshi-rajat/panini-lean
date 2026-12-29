import Panini.Batch.B008
import Panini.Grammar.Personal
import Panini.Batch.B159

/-!
# From the teaching form to the personal ending

The first pass works on the segmented phones of B008. It returns an
explanation of every decision, including the *negative* decision for
inflectional tusmāḥ. No new sound exposed by deletion becomes a candidate.
For root openings we use the same convention as B008, with an accent-unspecified
oral vowel in the two-phone marker. The regular interface has B008's
restrictions on lexical exceptions and subsequent replacements.

The finite application takes action readings of the four roots of B008.
It selects an ordinary agentive laṭ series from the *removed* material.
No preverbs, linked words indicating benefit, other readings, or competing
licenses are assumed. Only the actor and the intended principal beneficiary
fields of the frame are used. Agreement is another independent input.
The program distinguishes a retained jh awaiting its replacement from
ordinary removal of an affix-initial palatal. Only the two regular thematic
roots are taken through 7.1.3. No root grade, stem formation, junction,
accent restoration, or finished word is claimed.

Sources for interpretation and examples, including the full deletion
of a compound marker and the prospective treatment of jh in 1.3.7
* Kāśikā 1.3.1–9, 1.3.12, 1.3.72 and 1.3.78
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.3.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.5.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.6.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
* Personal endings, ṭi replacement and jh
  https://learnsanskrit.org/vyakarana/tinanta/tin/
  https://www.learnsanskrit.org/vyakarana/tinanta/tin-siddhi/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
-/
namespace Panini.Derivation.Markers

open Panini.Batch
open Panini.Batch.B008 (Phone Vowel Consonant Accent Piece Domain oral)
open Panini.Batch.B018 (Pada)
open Panini.Grammar.Personal (Agreement)

inductive Event where
  | plain (p : Phone)
  | nasal (v : Vowel) (tone : Accent)
  | finalIt (c : Consonant)
  | protectedFinal (c : Consonant)
  | opening (c : Consonant) (v : Vowel)
  | initialSS
  | cutu (c : Consonant)
  | lasaku (c : Consonant)
  | pendingJh
  deriving DecidableEq, Repr

def jh : Consonant := .stop .palatal .voicedAsp

/-- Forget the rule name but preserve the original marker units. -/
def Event.piece : Event → Piece
  | .plain p => .kept p
  | .nasal v tone => .marker (.v v tone true)
  | .finalIt c | .cutu c | .lasaku c => .marker (.c c)
  | .protectedFinal c => .kept (.c c)
  | .opening c v => .opening c v
  | .initialSS => .marker (.c .ss)
  | .pendingJh => .kept (.c jh)

abbrev Log := List Event

def source (l : Log) := (l.map Event.piece).flatMap Piece.original
def audible (l : Log) := (l.map Event.piece).flatMap Piece.overt
def deleted (l : Log) := (l.map Event.piece).flatMap Piece.lost

def position (d : Domain) (last : Bool) (p : Phone) : Event :=
  if d = .prose then .plain p
  else match p with
  | .v v t true => .nasal v t
  | .v _ _ false => .plain p
  | .c c =>
    if last then
      if d.inflection && B008.tusma c then .protectedFinal c else .finalIt c
    else .plain p

def remainder (d : Domain) : List Phone → Log
  | [] => []
  | p :: ps => position d ps.isEmpty p :: remainder d ps

def initial (secondary : Bool) (c : Consonant) : Option Event :=
  match c with
  | .ss => some .initialSS
  | .stop .palatal _ | .stop .retroflex _ => some (.cutu c)
  | .l | .sh | .stop .velar _ => if secondary then none else some (.lasaku c)
  | _ => none

def parse : Domain → List Phone → Log
  | .root, .c c :: .v v .unspecified false :: ps =>
    if B008.openingPair c v then .opening c v :: remainder .root ps
    else remainder .root (.c c :: oral v :: ps)
  | .affix t f, .c c :: ps =>
    match initial t c with
    | some e => e :: remainder (.affix t f) ps
    | none => remainder (.affix t f) (.c c :: ps)
  | d, ps => remainder d ps

private theorem position_eq (d : Domain) (last : Bool) (p : Phone) :
    (position d last p).piece = B008.slot p (B008.mark d last p) := by
  by_cases h : d = .prose
  · simp [position, B008.mark, h, B008.slot, Event.piece]
  cases p with
  | v v a n => cases n <;> simp [position, B008.mark, h, B008.slot, Event.piece]
  | c c => cases last <;> cases he : d.inflection && B008.tusma c <;>
      simp [position, B008.mark, h, B008.slot, Event.piece, he]

private theorem remainder_eq (d : Domain) (ps : List Phone) :
    (remainder d ps).map Event.piece = B008.scan d ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [remainder, B008.scan, List.map_cons, position_eq, ih]

private theorem initial_eq (t : Bool) (c : Consonant) :
    (initial t c).map Event.piece =
      if B008.affixInitial t c then some (.marker (.c c)) else none := by
  cases c with
  | stop p m => cases p <;> cases t <;> rfl
  | _ => cases t <;> rfl

/-- The more detailed log refines the original regular analysis even on
empty inputs and on forms where deletion leaves a new final consonant. -/
theorem parse_eq (d : Domain) (ps : List Phone) :
    (parse d ps).map Event.piece = B008.analyse d ps := by
  unfold parse
  split
  · rename_i c v tail
    split <;> simp only [B008.analyse, *, Bool.false_eq_true, if_true, if_false, List.map_cons,
      Event.piece, remainder_eq]
  · rename_i t f c tail
    have h := initial_eq t c
    cases he : initial t c <;> cases hc : B008.affixInitial t c <;>
      simp only [he, hc, Option.map_none, Option.map_some, Bool.false_eq_true,
        if_true, if_false] at h
    · simp only [B008.analyse, hc, Bool.false_eq_true, if_false, remainder_eq]
    · contradiction
    · contradiction
    · simp only [List.map_cons, Option.some.inj h, B008.analyse, hc, if_true, remainder_eq]
  · rw [remainder_eq]
    unfold B008.analyse
    split <;> first | rfl | solve_by_elim | (exfalso; solve_by_elim)

-- coverage: 1.3.9 | accounting | With all the original regular domain restrictions, deleting every recorded marker recovers exactly the ordered B008 residue and accounts for the whole deficit.
theorem accounting (d : Domain) (ps : List Phone) :
    source (parse d ps) = ps ∧ audible (parse d ps) = B008.surface d ps ∧
    (audible (parse d ps)).length + (deleted (parse d ps)).length = ps.length := by
  unfold source audible deleted
  rw [parse_eq]
  exact ⟨B008.reconstruction d ps, rfl, (B008.elision d ps).2⟩


-- coverage: 1.3.6 | onset_partition | Regular affix-initial ṣ is labelled separately and removed independently of both inflection and secondary status.
-- coverage: 1.3.7 | onset_partition | The two stop series are regular initial markers in both secondary and primary affixes, prior to lexical exceptions.
-- coverage: 1.3.8 | onset_partition | The remaining initial class l, ś and velars depends precisely on the absence of secondary status.
theorem onset_partition (secondary inflection : Bool) (ps : List Phone)
    (c : Consonant) :
    parse (.affix secondary inflection) (.c .ss :: ps) =
      .initialSS :: remainder (.affix secondary inflection) ps ∧
    (initial secondary c = some (.cutu c) ↔
      ∃ m, c = .stop .palatal m ∨ c = .stop .retroflex m) ∧
    (initial secondary c = some (.lasaku c) ↔
      secondary = false ∧ (c = .l ∨ c = .sh ∨ ∃ m, c = .stop .velar m)) := by
  refine ⟨rfl, ?_⟩
  cases c with
  | stop p m => cases p <;> cases secondary <;> simp [initial]
  | _ => cases secondary <;> simp [initial]

/-! ## The root and the recorded evidence for its pada -/

def roots (u : B008.Use) (form : List Phone) : List (List Phone) :=
  if u = .action then B008.rootList.filter fun e => decide (audible (parse .root e) = form)
  else []

-- coverage: 1.3.1 | roots_exact | Recognition of the action readings of four entries agrees with B008 after projection from their explanatory logs.
theorem roots_exact (u : B008.Use) (form : List Phone) :
    roots u form = B008.roots u form := by
  simp only [roots, B008.roots, (accounting .root _).2.1]

def fixed : Event → Bool
  | .finalIt (.stop .velar .nasal) | .nasal _ .anudatta => true
  | _ => false

def byBenefit : Event → Bool
  | .finalIt (.stop .palatal .nasal) | .nasal _ .svarita => true
  | _ => false

def basis (l : Log) : B012.Basis :=
  if l.any fixed then .fixedMiddle
  else if l.any byBenefit then .fruitDependent
  else .residual

/-- The input does not contain a second word explicitly signalling
the beneficiary. Payments are incidental to the principal result. -/
def fruit (f : B011.Frame) : B012.Fruit :=
  if f.beneficiary = f.actor then .agent else .other

def license (f : B011.Frame) (l : Log) : List Pada :=
  (B012.realize (basis l) (fruit f)).map Grammar.Personal.from12

-- coverage: 1.3.2 | root_logs | The nasal low a of edha is the sole removed vowel, leaving dh in place.
-- coverage: 1.3.3 | root_logs | The two different final nasal stops in śīṅ and ḍukṛñ give separate marker events.
-- coverage: 1.3.5 | root_logs | The first two sounds of ḍukṛñ form one initial marker, distinct from the final ñ.
theorem root_logs :
    parse .root B008.bhu = B008.bhu.map Event.plain ∧
    parse .root B008.edha =
      [.plain (oral .e), .plain (.c (.stop .dental .voicedAsp)), .nasal .a .anudatta] ∧
    parse .root B008.shiNg =
      [.plain (.c .sh), .plain (oral .ii), .finalIt (.stop .velar .nasal)] ∧
    parse .root B008.dukrn =
      [.opening (.stop .retroflex .voiced) .u, .plain (.c (.stop .velar .voiceless)),
        .plain (oral .vocalicR), .finalIt (.stop .palatal .nasal)] := by decide

private theorem fixed_remainder (ps : List Phone) :
    (remainder .root ps).any fixed = (B008.scan .root ps).any B008.middleSignal := by
  have same (p : Phone) (last : Bool) :
      fixed (position .root last p) = B008.middleSignal (B008.slot p (B008.mark .root last p)) := by
    cases p with
    | v v a n => cases n <;> cases a <;> rfl
    | c c =>
      cases last
      · rfl
      cases c with
      | stop p m => cases p <;> cases m <;> rfl
      | _ => rfl
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [remainder, B008.scan, List.any_cons, same, ih]

/-- This equality holds for every segmented root instruction. It does
not assert that every instruction belongs to the lexicon. -/
theorem root_signal (ps : List Phone) :
    (parse .root ps).any fixed = (B008.analyse .root ps).any B008.middleSignal := by
  unfold parse
  split
  · split <;> simp only [B008.analyse, *, Bool.false_eq_true, if_true, if_false,
      List.any_cons, fixed, B008.middleSignal, fixed_remainder]
  · contradiction
  · rw [fixed_remainder]
    unfold B008.analyse
    split <;> first | rfl | (exfalso; solve_by_elim)

/-- In particular the affix marker of mahiṅ cannot enter the root log. -/
-- coverage: 1.3.12 | fixed_exact | The fixed middle decision agrees with B008 on every action root in this dictionary, with recognition from the audible root.
-- connects: Panini.Batch.B008 | Panini.Batch.B012 | fixed_exact | The root-only decision from recorded vowel accent or final ṅ supplies the fixed middle basis exactly on the entries returned by B008.
theorem fixed_exact (u : B008.Use) (form e : List Phone) :
    e ∈ roots u form ∧ basis (parse .root e) = .fixedMiddle ↔
      e ∈ B008.atmanepada u form := by
  rw [roots_exact, B008.atmanepada, List.mem_filter]
  rw [basis, root_signal]
  cases (B008.analyse .root e).any B008.middleSignal <;>
    cases (parse .root e).any byBenefit <;> simp

-- coverage: 1.3.72 | kr_benefit | The ñ left in the historical log of bare kṛ licenses middle endings exactly for an intended agent beneficiary.
-- connects: Panini.Batch.B008 | Panini.Batch.B011 | kr_benefit | Removing ḍu and ñ from the teaching form supplies the same benefit condition as the independent finite kṛ analysis.
-- connects: Panini.Batch.B011 | Panini.Batch.B012 | kr_benefit | The frame with arbitrary incidental payments and the ordinary bare-kṛ selection agree on both series.
theorem kr_benefit (f : B011.Frame) (paid : List Nat) :
    license f (parse .root B008.dukrn) =
      (B012.select .agent (.simple .kr .bare) (fruit f)).map Grammar.Personal.from12 ∧
    (.atmane ∈ license f (parse .root B008.dukrn) ↔
      B011.choose .kr { f with paid := paid } (.finite .lat) = .atmane) ∧
    (.parasmai ∈ license f (parse .root B008.dukrn) ↔ f.beneficiary ≠ f.actor) := by
  rw [B011.principal_fruit f .lat paid .kr (by decide)]
  by_cases h : f.beneficiary = f.actor
  · rw [show fruit f = .agent from if_pos h]
    simp only [h, ne_eq, not_true_eq_false, license, fruit, if_true]
    exact ⟨rfl, by decide⟩
  · rw [show fruit f = .other from if_neg h]
    simp only [h, ne_eq, not_false_eq_true, license, fruit, if_false]
    exact ⟨rfl, by decide⟩

-- coverage: 1.3.78 | fixed_series | Bare bhū in this agentive fragment has no recorded middle condition. Edh and śī keep the middle even when another receives the benefit.
theorem fixed_series (f : B011.Frame) :
    license f (parse .root B008.bhu) = [.parasmai] ∧
    license f (parse .root B008.edha) = [.atmane] ∧
    license f (parse .root B008.shiNg) = [.atmane] := by
  exact ⟨rfl, rfl, rfl⟩


/-! ## Fresh analysis of the assigned ending -/

private def column (m : B008.Manner) (a b c d n : String) : String :=
  match m with
  | .voiceless => a | .voicelessAsp => b | .voiced => c | .voicedAsp => d | .nasal => n

def letter : Consonant → String
  | .stop .velar m => column m "k" "kh" "g" "gh" "ṅ"
  | .stop .palatal m => column m "c" "ch" "j" "jh" "ñ"
  | .stop .retroflex m => column m "ṭ" "ṭh" "ḍ" "ḍh" "ṇ"
  | .stop .dental m => column m "t" "th" "d" "dh" "n"
  | .stop .labial m => column m "p" "ph" "b" "bh" "m"
  | .y => "y" | .v => "v" | .r => "r" | .l => "l" | .sh => "ś"
  | .ss => "ṣ" | .s => "s" | .h => "h"

def vowel : Vowel → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī"
  | .u => "u" | .uu => "ū" | .vocalicR => "ṛ" | .longR => "ṝ"
  | .vocalicL => "ḷ" | .e => "e" | .ai => "ai" | .o => "o" | .au => "au"

/-- Unaccented IAST for comparison with the ending tables. -/
def spell (xs : List Phone) : String :=
  String.join (xs.map fun p => match p with
    | .v v _ n => vowel v ++ (if n then "̐" else "")
    | .c c => letter c)

private def t : Phone := .c (.stop .dental .voiceless)
private def th : Phone := .c (.stop .dental .voicelessAsp)
private def m : Phone := .c (.stop .labial .nasal)
private def p : Phone := .c (.stop .labial .voiceless)

def citation : Pada → B061.Slot → List Phone
  | .parasmai, .praSg => [t, oral .i, p]
  | .parasmai, .praDu => [t, oral .a, .c .s]
  | .parasmai, .praPl => [.c jh, oral .i]
  | .parasmai, .madSg => [.c .s, oral .i, p]
  | .parasmai, .madDu => [th, oral .a, .c .s]
  | .parasmai, .madPl => [th, oral .a]
  | .parasmai, .uttSg => [m, oral .i, p]
  | .parasmai, .uttDu => [.c .v, oral .a, .c .s]
  | .parasmai, .uttPl => [m, oral .a, .c .s]
  | .atmane, .praSg => [t, oral .a]
  | .atmane, .praDu => [oral .aa, t, oral .aa, m]
  | .atmane, .praPl => [.c jh, oral .a]
  | .atmane, .madSg => [th, oral .aa, .c .s]
  | .atmane, .madDu => [oral .aa, th, oral .aa, m]
  | .atmane, .madPl => [.c (.stop .dental .voicedAsp), .c .v, oral .a, m]
  | .atmane, .uttSg => [oral .i, .c (.stop .retroflex .voiceless)]
  | .atmane, .uttDu => [.c .v, oral .a, .c .h, oral .i]
  | .atmane, .uttPl => [m, oral .a, .c .h, oral .i, .c (.stop .velar .nasal)]

def inflection : Domain := .affix false true

/-- The pending replacement is attached only to the assigned jhi/jha
tokens. This is not a general licence to ignore initial palatals. -/
def ending (d : Pada) (s : B061.Slot) : Log :=
  let ps := citation d s
  if s = .praPl then .pendingJh :: remainder inflection ps.tail
  else parse inflection ps

def baseText (d : Pada) (s : B061.Slot) : String := spell (audible (ending d s))

-- coverage: 1.3.3 | assignment | All five assigned nonprotected final stops are recovered as markers, including the three p markers and ṭ and ṅ.
-- coverage: 1.3.9 | assignment | On the tiṅ grid deleting precisely the marker events leaves the assigned text before ṭi and jh substitution.
-- coverage: 3.4.78 | assignment | All eighteen original tiṅ citations agree with the indexed series after transcription.
-- connects: Panini.Batch.B008 | Panini.Batch.B061 | assignment | Explanation of the transcription of each assigned ending recovers its full source, overt part and right marker separately.
-- connects: Panini.Batch.B018 | Panini.Grammar.Personal | assignment | Every marked citation has the same person, number and series index as the personal-ending calculation.
theorem assignment (a : Agreement) (d : Pada) :
    let s := Grammar.Personal.slot a
    let l := ending d s
    let raw := B061.basic (Grammar.Personal.to61 d) s
    source l = citation d s ∧
    spell (source l) = B018.tingNames.get (B018.selectTing d a.person a.number) ∧
    (Grammar.Personal.token .lat a d).affix = some raw ∧
    spell (deleted l) = raw.rightIt ∧
    baseText d s = raw.text ∧
    (Event.finalIt (.stop .labial .voiceless) ∈ l ↔ raw.pit = true) := by
  rcases a with ⟨h, n⟩
  cases h <;> cases n <;> cases d <;> decide

-- coverage: 1.3.4 | protected_endings | In the assigned laṭ grid exactly a final s or m gives the negative marker decision. Removing the vibhakti condition would erase it instead.
theorem protected_endings (d : Pada) (s : B061.Slot) (c : Consonant) :
    .protectedFinal c ∈ ending d s ↔
      (c = .s ∨ c = .stop .labial .nasal) ∧ (citation d s).getLast? = some (.c c) ∧
      .finalIt c ∈ parse (.affix false false) (citation d s) := by
  have cases_all : ∀ z ∈ [Consonant.s, .stop .labial .nasal],
      .protectedFinal z ∈ ending d s ↔
      (citation d s).getLast? = some (.c z) ∧
      .finalIt z ∈ parse (.affix false false) (citation d s) := by
    cases d <;> cases s <;> decide
  let allowed : Event → Bool
    | .protectedFinal k => decide (k = .s ∨ k = .stop .labial .nasal)
    | _ => true
  have only : ∀ e ∈ ending d s, allowed e = true := by
    cases d <;> cases s <;> decide
  constructor
  · intro h
    have h' : c = .s ∨ c = .stop .labial .nasal := of_decide_eq_true (only _ h)
    exact ⟨h', (cases_all c (by simpa using h')).mp h⟩
  · rintro ⟨hc, h⟩
    exact (cases_all c (by simpa using hc)).mpr h

/-- The unrestricted regular scanner would lose exactly the jh needed
in both third plural slots. Restricted deferral is detectable before any
later sound law is run. -/
theorem pending_exact (d : Pada) (s : B061.Slot) :
    (Event.pendingJh ∈ ending d s ↔ s = .praPl) ∧
    (audible (ending d s) ≠ B008.surface inflection (citation d s) ↔ s = .praPl) ∧
    (s = .praPl → audible (ending d s) = .c jh :: B008.surface inflection (citation d s)) := by
  cases d <;> cases s <;> decide

def fromLog (d : Pada) (l : Log) : String :=
  let raw := spell (audible l)
  match d with
  | .parasmai => raw
  | .atmane =>
    if raw = "thās" then "se" else String.mk (B061.replaceTi raw.toList)

def endingText (d : Pada) (s : B061.Slot) : String := fromLog d (ending d s)

-- coverage: 3.4.79 | realized | After marker loss the laṭ middle replaces the ṭi portion in all regular cells.
-- coverage: 3.4.80 | realized | Only the retained inflectional s in thās gives the exact whole-affix input for se.
-- connects: Panini.Batch.B061 | Panini.Grammar.Personal | realized | Reading the raw phones after the marker pass and applying ṭi or whole substitution recovers the personal laṭ material.
theorem realized (a : Agreement) (d : Pada) :
    endingText d (Grammar.Personal.slot a) = (Grammar.Personal.realize .lat a d).ending ∧
    (endingText d (Grammar.Personal.slot a) = "se" ↔
      d = .atmane ∧ a = ⟨.madhyama, .eka⟩) := by
  rcases a with ⟨h, n⟩
  cases h <;> cases n <;> cases d <;> decide


/-! ## Joining both passes without reanalysing the residues -/

structure Reading where
  rootLog : Log
  series : Pada
  slot : B061.Slot
  suffixLog : Log
  deriving DecidableEq, Repr

def attach (a : Agreement) (l : Log) (d : Pada) : Reading :=
  let s := Grammar.Personal.slot a
  ⟨l, d, s, ending d s⟩

def derive (u : B008.Use) (form : List Phone) (f : B011.Frame) (a : Agreement) :
    List Reading :=
  (roots u form).flatMap fun e =>
    let l := parse .root e
    (license f l).map (attach a l)

def Reading.text (r : Reading) : String := fromLog r.series r.suffixLog

def texts (u : B008.Use) (form : List Phone) (f : B011.Frame) (a : Agreement) :=
  (derive u form f a).map Reading.text

/-- Soundness and completeness against the original lexicon, with both
logs fixed by the chosen citation. -/
-- connects: Panini.Batch.B008 | Panini.Grammar.Personal | reading_iff | The action-root membership and independently supplied agreement jointly determine precisely the permissible marked analyses.
theorem reading_iff (u : B008.Use) (form : List Phone) (f : B011.Frame)
    (a : Agreement) (r : Reading) :
    r ∈ derive u form f a ↔ ∃ e ∈ B008.roots u form,
      ∃ d ∈ license f (parse .root e), attach a (parse .root e) d = r := by
  simp only [derive, roots_exact, List.mem_flatMap, List.mem_map]

-- connects: Panini.Batch.B008 | Panini.Batch.B061 | recover_both | Both original instructions, including all deleted phones, are recovered for each recognized root and its assigned personal ending.
theorem recover_both {u : B008.Use} {form : List Phone} {f : B011.Frame}
    {a : Agreement} {r : Reading} (hr : r ∈ derive u form f a) :
    u = .action ∧ source r.rootLog ∈ B008.rootList ∧ audible r.rootLog = form ∧
    r.series ∈ license f r.rootLog ∧ r.slot = Grammar.Personal.slot a ∧
    source r.suffixLog = citation r.series r.slot ∧
    spell (deleted r.suffixLog) = (B061.basic (Grammar.Personal.to61 r.series) r.slot).rightIt ∧
    r.text = (Grammar.Personal.realize .lat a r.series).ending := by
  obtain ⟨e, he, d, hd, rfl⟩ := (reading_iff u form f a r).mp hr
  obtain ⟨act, lex, formEq⟩ := (B008.root_recognition u form e).mp he
  have member : e ∈ B008.rootList := by simpa [B008.rootList] using lex
  have acct := accounting .root e
  have ass := assignment a d
  exact ⟨act, acct.1.symm ▸ member, acct.2.1.trans formEq, hd, rfl,
    ass.1, ass.2.2.2.1, (realized a d).1⟩

/-- Reanalysis as a fresh root discards the trigger from śīṅ, while
reanalysis of the audible edh would now mark its newly final dh. -/
theorem invalid_shortcuts (f : B011.Frame) :
    license f (parse .root B008.shiNg) = [.atmane] ∧
    license f (parse .root (audible (parse .root B008.shiNg))) = [.parasmai] ∧
    spell (audible (parse .root B008.edha)) = "edh" ∧
    spell (audible (parse .root (audible (parse .root B008.edha)))) = "e" ∧
    parse inflection (citation .atmane .madSg) =
      [.plain th, .plain (oral .aa), .protectedFinal .s] ∧
    spell (audible (parse (.affix false false) (citation .atmane .madSg))) = "thā" := by
  exact ⟨rfl, rfl, by decide, by decide, rfl, by decide⟩

def kr : List Phone := [.c (.stop .velar .voiceless), oral .vocalicR]
def edh : List Phone := [oral .e, .c (.stop .dental .voicedAsp)]
def shi : List Phone := [.c .sh, oral .ii]

/-- Every agreement slot is reachable through both series on the same
kṛ input. Changing the intended beneficiary changes only the series and
its ending. -/
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | kr_grid | A frame-based decision on the deleted ñ controls every one of the nine present agreement cells.
theorem kr_grid (f : B011.Frame) (a : Agreement) :
    texts .action kr f a =
      [(Grammar.Personal.realize .lat a
        (if f.beneficiary = f.actor then .atmane else .parasmai)).ending] := by
  have only : roots .action kr = [B008.dukrn] := by decide
  have grant := (kr_benefit f []).1
  simp only [texts, derive, only, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    grant]
  by_cases h : f.beneficiary = f.actor
  · rw [if_pos h, show fruit f = .agent from if_pos h]
    exact congrArg (fun z => [z]) (realized a .atmane).1
  · rw [if_neg h, show fruit f = .other from if_neg h]
    exact congrArg (fun z => [z]) (realized a .parasmai).1

theorem reject_controls (form : List Phone) (f : B011.Frame) (a : Agreement) :
    derive .nominal form f a = [] ∧ derive .action B008.dukrn f a = [] ∧
    derive .action B008.edha f a = [] := by
  exact ⟨rfl, rfl, rfl⟩

def thirdPlural : Agreement := ⟨.prathama, .bahu⟩

/-- Only jhi and jhe are in the domain of this local IAST to SLP1
conversion. The thematic stem is supplied in SLP1 as a conditioning
input. No vowel junction is performed. -/
def expand? (stem : B159.Form) (s : String) : Option B159.Form :=
  match s.toList with
  | ['j', 'h', 'i'] => some (B159.jhEdit (.simple stem) ['J', 'i'])
  | ['j', 'h', 'e'] => some (B159.jhEdit (.simple stem) ['J', 'e'])
  | _ => none

def thematicPlural (u : B008.Use) (form : List Phone) (f : B011.Frame) :
    List B159.Form :=
  (derive u form f thirdPlural).filterMap fun r =>
    let entry := source r.rootLog
    if entry = B008.bhu then expand? (B159.w "Bava") r.text
    else if entry = B008.edha then expand? (B159.w "eDa") r.text
    else none

-- coverage: 7.1.3 | plural_path | Only the two regular simple thematic readings are sent to jh substitution, yielding suffix material anti and ante before vowel junction.
-- connects: Panini.Batch.B008 | Panini.Batch.B159 | plural_path | The root-marker distinction of bhū versus edh propagates through jhi versus jha to different final vowels after jh expansion.
-- connects: Panini.Grammar.Personal | Panini.Batch.B159 | plural_path | The retained jh of the intermediate laṭ grid supplies the target of ant replacement on both selected branches.
theorem plural_path (f : B011.Frame) :
    texts .action B008.bhu f thirdPlural = ["jhi"] ∧
    texts .action edh f thirdPlural = ["jhe"] ∧
    thematicPlural .action B008.bhu f = [B159.w "anti"] ∧
    thematicPlural .action edh f = [B159.w "ante"] ∧
    thematicPlural .action shi f = [] ∧
    expand? (B159.w "Bava") (spell (B008.surface inflection (citation .parasmai .praPl))) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem contrasts :
    texts .action kr {actor := 2, beneficiary := 2} ⟨.prathama, .eka⟩ = ["te"] ∧
    texts .action kr {actor := 2, beneficiary := 1, paid := [2]} ⟨.prathama, .eka⟩ = ["ti"] ∧
    texts .action shi {} ⟨.madhyama, .eka⟩ = ["se"] ∧
    texts .action edh {} ⟨.uttama, .bahu⟩ = ["mahe"] := by decide

end Panini.Derivation.Markers
