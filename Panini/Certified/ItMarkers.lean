import Panini.RuleExact
import Panini.Batch.B008
import Panini.Batch.B009

/-!
# Local exactness of teaching-form operations and pada grants

A marking query proposes the complete span to designate at a zero-based
position in the *original* upadeśa. The domain distinguishes instruction
from ordinary use. The vowel, nasality and accent are those of recitation,
before deletion or substitution. B008's phone inventory represents the
traditional vowel qualities and the five stop series including their nasals.
In these tests irrelevant phonetic distinctions (including pluta duration)
are projected to their vowel class. We assume normalized instruction, with
recitational fillers removed. Appointments elsewhere in the grammar such
as substitutions for yu and vu are separate steps. A positive decision is
specific to this rule, so another rule can license the same span.
-/

namespace Panini.Certified.ItMarkers
open Batch
open B008 (Phone Vowel Consonant Accent Domain Piece oral)
/-!
The bhūvādi source is an external gaṇa-structured Dhātupāṭha,
parameterized over recensions. The query identifies a lexical token and
its teaching sounds, together with the sense of that use. An arbitrary
homonym of a listed form need not be the action-denoting entry.
-/

structure Lexeme where
  entry : String
  citation : List Phone
  deriving DecidableEq

inductive Denotation where
  | action | substance | particle | other
  deriving DecidableEq

structure Catalogue where
  ganas : List (List Lexeme)
  candidate : Lexeme
  meaning : Denotation

def root (q : Catalogue) : Bool :=
  decide (q.meaning = .action) && q.ganas.flatten.contains q.candidate

def rootSpec (q : Catalogue) : Prop :=
  ∃ g ∈ q.ganas, ∃ e ∈ g, e.entry = q.candidate.entry ∧
    e.citation = q.candidate.citation ∧ q.meaning = .action

private def bhu : Lexeme := ⟨"bhū", [.c (.stop .labial .voicedAsp), oral .uu]⟩

-- coverage: 1.3.1 | exactRoot | Designate an action-denoting bhūvādi entry as dhātu across arbitrary gaṇas, distinguishing a nonverbal use.
-- reading: 1.3.1 | exactRoot | Kāśikā takes bhūvādi in the inherited kriyāvacana sense | Supplied complete Dhātupāṭha recension, lexical identity with citation, sense of the use | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.1.htm
theorem exactRoot : RuleExact "1.3.1" root rootSpec := by
  refine ⟨?_, ⟨⟨[[bhu]], bhu, .action⟩, by decide⟩, ⟨⟨[[bhu]], bhu, .substance⟩, by decide⟩⟩
  intro q
  simp only [root, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff, List.mem_flatten,
    rootSpec]
  constructor
  · rintro ⟨ha, g, hg, he⟩
    exact ⟨g, hg, _, he, rfl, rfl, ha⟩
  · rintro ⟨g, hg, e, he, hi, hc, ha⟩
    have eq : e = q.candidate := by
      rw [show e = ⟨e.entry, e.citation⟩ from rfl, hi, hc]
    exact ⟨ha, g, hg, eq ▸ he⟩

inductive Origin where
  | kimAt | itAt | other
  deriving DecidableEq

inductive Effect where
  | mark | barFinal
  deriving DecidableEq

structure Site where
  domain : Domain
  text : List Phone
  pos : Nat
  span : List Phone
  effect : Effect := .mark
  origin : Origin := .other

/-- One original position. The classifier constructs its own proposed
effect and checks the supplied span against the actual cited phone. -/
def one (f : Site → Phone → Option Effect) (q : Site) : Bool :=
  match q.text[q.pos]? with
  | none => false
  | some p => decide (q.span = [p]) && decide (f q p = some q.effect)

def here (q : Site) (p : Phone) : Prop :=
  ∃ l r, q.text = l ++ p :: r ∧ l.length = q.pos ∧ q.span = [p]

private theorem locate (xs : List Phone) (n : Nat) (p : Phone) :
    xs[n]? = some p ↔ ∃ l r, xs = l ++ p :: r ∧ l.length = n := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero =>
      constructor
      · intro h
        exact ⟨[], xs, by simp [show a = p from Option.some.inj h], rfl⟩
      · rintro ⟨l, r, h, hl⟩
        simp at hl
        subst l
        simp at h
        simp [h.1]
    | succ n =>
      rw [List.getElem?_cons_succ, ih]
      constructor
      · rintro ⟨l, r, hl, hn⟩
        exact ⟨a :: l, r, by simp [hl], by simp [hn]⟩
      · rintro ⟨l, r, h, hn⟩
        cases l with
        | nil => simp at hn
        | cons b l =>
          simp at h hn
          exact ⟨l, r, h.2, hn⟩

private theorem one_iff (f : Site → Phone → Option Effect) (q : Site) :
    one f q = true ↔ ∃ p, here q p ∧ f q p = some q.effect := by
  have eq (p : Phone) : here q p ↔ q.text[q.pos]? = some p ∧ q.span = [p] := by
    rw [locate]
    constructor
    · rintro ⟨l, r, e, hn, hs⟩
      exact ⟨⟨l, r, e, hn⟩, hs⟩
    · rintro ⟨⟨l, r, e, hn⟩, hs⟩
      exact ⟨l, r, e, hn, hs⟩
  simp only [eq, one]
  cases q.text[q.pos]? <;> simp [and_assoc]

def nasal (q : Site) (p : Phone) : Option Effect :=
  if B008.mark q.domain false p then some .mark else none

def nasalSpec (q : Site) : Prop :=
  q.domain ≠ .prose ∧ q.effect = .mark ∧
    ∃ v a, here q (.v v a true)

private def lowA := Phone.v .a .anudatta true

-- coverage: 1.3.2 | exactNasal | At arbitrary original positions designate a nasalized vowel of upadeśa, with no accent restriction.
-- reading: 1.3.2 | exactNasal | Kāśikā includes the sūtra and supplementary instruction, with traditional nasality | Original phones and nasality, instruction domain and proposed span, before independent substitutions | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.2.htm
theorem exactNasal : RuleExact "1.3.2" (one nasal) nasalSpec := by
  refine ⟨?_, ⟨⟨.root, B008.edha, 2, [lowA], .mark, .other⟩, by decide⟩,
    ⟨⟨.prose, [lowA], 0, [lowA], .mark, .other⟩, by decide⟩⟩
  intro q
  rw [one_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hd : q.domain = .prose
    · simp [nasal, B008.mark, hd] at h
    cases p with
    | c => simp [nasal, B008.mark, hd] at h
    | v v a n =>
      cases n <;> simp [nasal, B008.mark, hd] at h
      exact ⟨hd, h.symm, v, a, hp⟩
  · rintro ⟨hd, he, v, a, hp⟩
    exact ⟨_, hp, by simp [nasal, B008.mark, hd, he]⟩
/-!
## Final consonants and the vibhakti veto

We follow the two explicit exceptions in the Kāśikā *on 1.3.4*.
The at of kim (5.3.12) and the at replacing iṭ (3.4.106) are distinct
citation identities. On this reading the t is in the taught string.
The alternative analysis in the commentary on 3.4.106 treats that t as
a pronunciation aid and would instead remove it in normalization.
Vibhakti status can include special affixes outside sup and tiṅ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.106.htm
-/

private def dentalT := Consonant.stop .dental .voiceless

def finalVote (q : Site) : Phone → Option Effect
  | .v .. => none
  | .c c =>
    if q.domain = .prose ∨ q.pos + 1 ≠ q.text.length then none
    else if q.domain.inflection && B008.tusma c &&
        !(decide (c = dentalT) && decide (q.origin ≠ .other)) then some .barFinal
    else some .mark

def atEnd (e : Effect) (q : Site) := decide (q.effect = e) && one finalVote q

def protectedFinal (q : Site) (c : Consonant) : Prop :=
  (∃ t, q.domain = .affix t true) ∧
  c ∈ [.stop .dental .voiceless, .stop .dental .voicelessAsp,
    .stop .dental .voiced, .stop .dental .voicedAsp, .stop .dental .nasal,
    .s, .stop .labial .nasal] ∧
  ¬ (c = dentalT ∧ (q.origin = .kimAt ∨ q.origin = .itAt))

def endSite (q : Site) (c : Consonant) : Prop :=
  ∃ l, q.text = l ++ [.c c] ∧ l.length = q.pos ∧ q.span = [.c c]

private theorem end_iff (q : Site) (c : Consonant) :
    endSite q c ↔ here q (.c c) ∧ q.pos + 1 = q.text.length := by
  constructor
  · rintro ⟨l, h, hl, hs⟩
    exact ⟨⟨l, [], h, hl, hs⟩, by simp [h, hl]⟩
  · rintro ⟨⟨l, r, h, hl, hs⟩, hn⟩
    rw [h, List.length_append, List.length_cons, hl] at hn
    have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨l, by simpa [hr] using h, hl, hs⟩

private theorem protected_iff (q : Site) (c : Consonant) :
    (q.domain.inflection && B008.tusma c &&
      !(decide (c = dentalT) && decide (q.origin ≠ .other))) = true ↔ protectedFinal q c := by
  have inf : q.domain.inflection = true ↔ ∃ t, q.domain = .affix t true := by
    cases q.domain with
    | affix t v => cases v <;> simp [Domain.inflection]
    | _ => simp [Domain.inflection]
  have ori : q.origin ≠ .other ↔ q.origin = .kimAt ∨ q.origin = .itAt := by
    cases q.origin <;> decide
  have cls : B008.tusma c = true ↔
      c ∈ [.stop .dental .voiceless, .stop .dental .voicelessAsp,
        .stop .dental .voiced, .stop .dental .voicedAsp, .stop .dental .nasal,
        .s, .stop .labial .nasal] := by
    cases c with
    | stop p m => cases p <;> cases m <;> decide
    | _ => decide
  simp only [protectedFinal, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    inf, cls, decide_eq_true_eq, ori, and_assoc, ne_eq]

def finalSpec (q : Site) : Prop :=
  q.effect = .mark ∧ q.domain ≠ .prose ∧ ∃ c, endSite q c ∧ ¬ protectedFinal q c

def vetoSpec (q : Site) : Prop :=
  q.effect = .barFinal ∧ ∃ c, endSite q c ∧ protectedFinal q c

private theorem vote_iff (q : Site) (c : Consonant) (e : Effect) :
    finalVote q (.c c) = some e ↔
      q.domain ≠ .prose ∧ q.pos + 1 = q.text.length ∧
        ((e = .barFinal ∧ protectedFinal q c) ∨ (e = .mark ∧ ¬ protectedFinal q c)) := by
  simp only [finalVote]
  split
  · rename_i h
    rcases h with hd | hn <;> simp_all
  · rename_i h
    simp [not_or] at h
    split
    · rename_i t
      have hp := (protected_iff q c).mp t
      cases e <;> simp [h, hp]
    · rename_i t
      have hp := mt (protected_iff q c).mpr t
      cases e <;> simp [h, hp]

private def jas : Site :=
  ⟨.affix false true, [.c (.stop .palatal .voiced), oral .a, .c .s], 2,
    [.c .s], .barFinal, .other⟩

private def kimAt : Site :=
  ⟨.affix true true, [oral .a, .c dentalT], 1, [.c dentalT], .mark, .kimAt⟩

-- coverage: 1.3.3 | exactFinal | Designate a consonant at the original right edge of instruction unless the 1.3.4 protection applies.
-- reading: 1.3.3 | exactFinal | Kāśikā reads the end of the taught unit, with the vibhakti veto and two at exceptions of 1.3.4 | Original teaching unit, domain, citation provenance and proposed operation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.3.htm
theorem exactFinal : RuleExact "1.3.3" (atEnd .mark) finalSpec := by
  refine ⟨?_, ⟨kimAt, by decide⟩, ⟨{ jas with effect := .mark }, by decide⟩⟩
  intro q
  simp only [atEnd, Bool.and_eq_true, decide_eq_true_eq, one_iff]
  constructor
  · rintro ⟨he, p, hp, hv⟩
    cases p with
    | v => contradiction
    | c c =>
      rw [he, vote_iff] at hv
      exact ⟨he, hv.1, c, (end_iff q c).mpr ⟨hp, hv.2.1⟩,
        (hv.2.2.resolve_left (by simp)).2⟩
  · rintro ⟨he, hd, c, hs, hg⟩
    obtain ⟨hp, hn⟩ := (end_iff q c).mp hs
    exact ⟨he, _, hp, (vote_iff q c _).mpr ⟨hd, hn, .inr ⟨he, hg⟩⟩⟩

-- coverage: 1.3.4 | exactVeto | Bar final marking of the five dentals, s and m in vibhaktis except t of the two specified at citations.
-- reading: 1.3.4 | exactVeto | Kāśikā here exempts both kimo 't and iṭo 't from the otherwise regular prohibition | Vibhakti status and the source identity of the instruction, original position and candidate effect | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.4.htm
theorem exactVeto : RuleExact "1.3.4" (atEnd .barFinal) vetoSpec := by
  refine ⟨?_, ⟨jas, by decide⟩, ⟨{ kimAt with effect := .barFinal }, by decide⟩⟩
  intro q
  simp only [atEnd, Bool.and_eq_true, decide_eq_true_eq, one_iff]
  constructor
  · rintro ⟨he, p, hp, hv⟩
    cases p with
    | v => contradiction
    | c c =>
      rw [he, vote_iff] at hv
      exact ⟨he, c, (end_iff q c).mpr ⟨hp, hv.2.1⟩,
        (hv.2.2.resolve_right (by simp)).2⟩
  · rintro ⟨he, c, hs, hg⟩
    obtain ⟨hp, hn⟩ := (end_iff q c).mp hs
    have hd : q.domain ≠ .prose := by obtain ⟨t, ht⟩ := hg.1; simp [ht]
    exact ⟨he, _, hp, (vote_iff q c _).mpr ⟨hd, hn, .inl ⟨he, hg⟩⟩⟩
/-! ## Initial spans -/

def onset (q : Site) : Bool :=
  decide (q.domain ≠ .prose ∧ q.pos = 0 ∧ q.effect = .mark) &&
    match q.text with
    | .c c :: .v v a false :: _ =>
      B008.openingPair c v && decide (q.span = [.c c, .v v a false])
    | _ => false

def pairSpec (q : Site) : Prop :=
  q.domain ≠ .prose ∧ q.pos = 0 ∧ q.effect = .mark ∧
  ∃ tail, q.text = q.span ++ tail ∧ ∃ a,
    q.span = [.c (.stop .palatal .nasal), .v .i a false] ∨
    q.span = [.c (.stop .retroflex .voiceless), .v .u a false] ∨
    q.span = [.c (.stop .retroflex .voiced), .v .u a false]

private theorem opening_iff (c : Consonant) (v : Vowel) :
    B008.openingPair c v = true ↔
      (c = .stop .palatal .nasal ∧ v = .i) ∨
      (c = .stop .retroflex .voiceless ∧ v = .u) ∨
      (c = .stop .retroflex .voiced ∧ v = .u) := by
  cases c with
  | stop p m => cases p <;> cases m <;> cases v <;> decide
  | _ => cases v <;> decide

private def du := [Phone.c (.stop .retroflex .voiced), oral .u]

-- coverage: 1.3.5 | exactPair | Recognize exactly the whole initial ñi, ṭu or ḍu as a single two-phone marker of instruction.
-- reading: 1.3.5 | exactPair | Kāśikā reads the three sequences as units in initial position under upadeśe | Normalized recitation with short oral i or u for these taught pairs, accent retained | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.5.htm
theorem exactPair : RuleExact "1.3.5" onset pairSpec := by
  refine ⟨?_, ⟨⟨.root, B008.dukrn, 0, du, .mark, .other⟩, by decide⟩,
    ⟨⟨.root, B008.dukrn, 0, [oral .u], .mark, .other⟩, by decide⟩⟩
  intro q
  simp only [onset, Bool.and_eq_true, decide_eq_true_eq, pairSpec]
  constructor
  · rintro ⟨⟨hd, hi, he⟩, h⟩
    split at h <;> try contradiction
    rename_i c v a tail ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, opening_iff] at h
    refine ⟨hd, hi, he, tail, by rw [ht, h.2]; rfl, a, ?_⟩
    rw [h.2]
    rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨hd, hi, he, tail, ht, a, hs | hs | hs⟩ <;>
      exact ⟨⟨hd, hi, he⟩, by rw [ht, hs]; simp [B008.openingPair]⟩

def affixStart (f : Bool → Consonant → Bool) (q : Site) : Bool :=
  decide (q.pos = 0 ∧ q.effect = .mark) &&
    match q.domain, q.text with
    | .affix t _, .c c :: _ => f t c && decide (q.span = [.c c])
    | _, _ => false

def startSpec (p : Bool → Consonant → Prop) (q : Site) : Prop :=
  q.effect = .mark ∧ ∃ t b c, q.domain = .affix t b ∧
    p t c ∧ q.pos = 0 ∧ here q (.c c)

private theorem start_iff (f : Bool → Consonant → Bool) (p : Bool → Consonant → Prop)
    (hf : ∀ t c, f t c = true ↔ p t c) (q : Site) :
    affixStart f q = true ↔ startSpec p q := by
  simp only [affixStart, Bool.and_eq_true, decide_eq_true_eq, startSpec]
  constructor
  · rintro ⟨⟨hi, he⟩, h⟩
    split at h <;> try contradiction
    rename_i t b c tail hd ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, hf] at h
    exact ⟨he, t, b, c, hd, h.1, hi, [], tail, ht, hi.symm, h.2⟩
  · rintro ⟨he, t, b, c, hd, hp, hi, l, r, ht, hl, hs⟩
    have hn := List.length_eq_zero_iff.mp (hl.trans hi)
    subst l
    exact ⟨⟨hi, he⟩, by simp [hd, ht, hs, (hf t c).mpr hp]⟩

def ssOnly (_ : Bool) : Consonant → Bool
  | .ss => true
  | _ => false

private def initial (d : Domain) (c : Consonant) : Site :=
  ⟨d, [.c c, oral .a], 0, [.c c], .mark, .other⟩

-- coverage: 1.3.6 | exactSs | Mark only affix-initial ṣ, with both primary and secondary affixes included.
-- reading: 1.3.6 | exactSs | Kāśikā carries ādi and upadeśa and requires pratyaya status | Identity as an instructed affix, original phones and position | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.6.htm
theorem exactSs : RuleExact "1.3.6" (affixStart ssOnly) (startSpec fun _ c => c = .ss) := by
  refine ⟨start_iff _ _ ?_, ⟨initial (.affix false false) .ss, by decide⟩,
    ⟨initial .otherInstruction .ss, by decide⟩⟩
  intro t c
  cases c <;> simp [ssOnly]

def lashaku (t : Bool) (c : Consonant) : Bool :=
  B008.affixInitial t c && !B008.affixInitial true c

def lashakuSpec (t : Bool) (c : Consonant) : Prop :=
  t = false ∧ c ∈ [.l, .sh, .stop .velar .voiceless, .stop .velar .voicelessAsp,
    .stop .velar .voiced, .stop .velar .voicedAsp, .stop .velar .nasal]

-- coverage: 1.3.8 | exactLashaku | The extra initial markers admitted outside taddhita are l, ś and all five velar stops.
-- reading: 1.3.8 | exactLashaku | Kāśikā restricts initial laśaku to a taught affix other than a taddhita | Original phones and pratyaya and taddhita classifications | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
theorem exactLashaku : RuleExact "1.3.8" (affixStart lashaku) (startSpec lashakuSpec) := by
  refine ⟨start_iff _ _ ?_, ⟨initial (.affix false false) (.stop .velar .voiceless), by decide⟩,
    ⟨initial (.affix true false) (.stop .velar .voiceless), by decide⟩⟩
  intro t c
  unfold lashakuSpec
  cases c with
  | stop p m => cases p <;> cases m <;> cases t <;> decide
  | _ => cases t <;> decide
/-!
## Elision and metarules

Each earlier designation is a nonempty occurrence and may contain more
than one sound. The local operation acts on the supplied designations
simultaneously. It does not rediscover marker positions in the output.
-/

inductive Block where
  | sound (s : Phone)
  | it (first : Phone) (rest : List Phone)
  deriving DecidableEq

structure Deletion where
  input : List Block
  output : List Phone

def Block.overt : Block → List Phone
  | .sound s => [s]
  | .it .. => []

def erase (q : Deletion) : Bool :=
  q.input.any (fun b => b.overt.isEmpty) && decide (q.input.flatMap Block.overt = q.output)

inductive Retention : List Block → List Phone → Prop where
  | nil : Retention [] []
  | keep {xs ys} (p) : Retention xs ys → Retention (.sound p :: xs) (p :: ys)
  | omit {xs ys} (p ps) : Retention xs ys → Retention (.it p ps :: xs) ys

def deletionSpec (q : Deletion) : Prop :=
  (∃ p ps, Block.it p ps ∈ q.input) ∧ Retention q.input q.output

private theorem retention_iff (xs : List Block) (ys : List Phone) :
    xs.flatMap Block.overt = ys ↔ Retention xs ys := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases x with
      | sound p => exact .keep p ih
      | it p ps => exact .omit p ps ih
  · intro h
    induction h <;> simp_all [Block.overt]

-- coverage: 1.3.9 | exactDeletion | Erase every entire it occurrence in a marked input and preserve all other sounds in order.
-- reading: 1.3.9 | exactDeletion | Kāśikā takes tasya to require complete lopa even of a many-sound unit | Segmentation with prior it designations and a proposed sequence of survivors | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
theorem exactDeletion : RuleExact "1.3.9" erase deletionSpec := by
  let xs := [Block.it (.c (.stop .retroflex .voiced)) [oral .u], .sound (.c (.stop .velar .voiceless))]
  refine ⟨?_, ⟨⟨xs, [.c (.stop .velar .voiceless)]⟩, by decide +revert⟩,
    ⟨⟨xs, [oral .u, .c (.stop .velar .voiceless)]⟩, by decide +revert⟩⟩
  intro q
  simp only [erase, Bool.and_eq_true, decide_eq_true_eq, retention_iff,
    deletionSpec, List.any_eq_true]
  apply and_congr_left'
  constructor
  · rintro ⟨b, hb, h⟩
    cases b with
    | sound => contradiction
    | it p ps => exact ⟨p, ps, hb⟩
  · rintro ⟨p, ps, h⟩
    exact ⟨_, h, rfl⟩

/-!
Svarita here is the traditional textual sign. We follow the Nyāsa on
1.3.11 in permitting it on consonants too. The Kāśikā on 1.3.10 reads
the sign from 1.3.11 back into the pairing rule (contrast the discussion
of 4.4.130–131). The accent-bearing locus is supplied by textual analysis.
Ordinary spoken accents have no role in these two queries.
-/

abbrev Signs := List (Phone × Accent)

def marked (s : Signs) : Bool := s.any fun x => decide (x.2 = .svarita)

private theorem sign_iff (s : Signs) :
    marked s = true ↔ ∃ x, (x, Accent.svarita) ∈ s := by
  simp only [marked, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, a⟩, hx, he⟩
    change a = .svarita at he
    exact ⟨x, he ▸ hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx, rfl⟩

/-- Nonempty enumerations. String labels can name arbitrary items and
may repeat. The relation tests the proposed ordered correspondence. -/
structure Pairing where
  signs : Signs
  head : String
  more : List String
  later : String
  rest : List String
  out : List (String × String)

def pair (q : Pairing) : Bool :=
  marked q.signs && decide (B008.assign (q.head :: q.more) (q.later :: q.rest) = some q.out)

def pairingSpec (q : Pairing) : Prop :=
  (∃ x, (x, Accent.svarita) ∈ q.signs) ∧
    q.out.map Prod.fst = q.head :: q.more ∧ q.out.map Prod.snd = q.later :: q.rest

private def paired : Pairing :=
  ⟨[(oral .u, .svarita)], "tūdī", ["śalātura", "varmatī", "kūcavāra"],
    "ḍhak", ["chaṇ", "ḍhañ", "yak"],
    [("tūdī","ḍhak"), ("śalātura","chaṇ"), ("varmatī","ḍhañ"), ("kūcavāra","yak")]⟩

-- coverage: 1.3.10 | exactAssignment | For marked corresponding enumerations, accept exactly the complete same-index pairing, excluding unequal lengths.
-- reading: 1.3.10 | exactAssignment | Kāśikā reads svaritena back from 1.3.11 for yathāsaṅkhya | Ordered nonempty uddeśa and anudeśa lists, their traditional signal locus and a proposed assignment | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.10.htm
theorem exactAssignment : RuleExact "1.3.10" pair pairingSpec := by
  refine ⟨?_, ⟨paired, by decide⟩, ⟨{ paired with rest := ["chaṇ"] }, by decide⟩⟩
  intro q
  simp only [pair, pairingSpec, Bool.and_eq_true, decide_eq_true_eq, sign_iff]
  apply and_congr_right'
  constructor
  · intro h
    obtain ⟨hl, hr, _⟩ := B008.ordered_assignment h
    exact ⟨hl, hr⟩
  · rintro ⟨hl, hr⟩
    have len : (q.head :: q.more).length = (q.later :: q.rest).length := by
      rw [← hl, ← hr, List.length_map, List.length_map]
    rw [B008.assign, if_pos len, ← List.zip_of_prod hl hr]

structure Unit where
  label : String
  source : Nat
  last : Nat
  signs : Signs

structure Inheritance where
  text : List Unit
  atRule : Nat
  inherited : String

def asHeading (h : Unit) : B008.Heading String :=
  ⟨h.label, if marked h.signs then .svarita else .unspecified, h.source, h.last⟩

def inheritTerm (q : Inheritance) :=
  (B008.inherited q.atRule (q.text.map asHeading)).contains q.inherited

def inheritanceSpec (q : Inheritance) : Prop :=
  ∃ h ∈ q.text, h.label = q.inherited ∧ h.source < q.atRule ∧ q.atRule ≤ h.last ∧
    ∃ x, (x, Accent.svarita) ∈ h.signs

/-- An abstract four-position scope with a consonantal sign. -/
private def carry : Inheritance :=
  ⟨[⟨"ṇ", 7, 10, [(.c (.stop .retroflex .nasal), .svarita)]⟩], 9, "ṇ"⟩

-- coverage: 1.3.11 | exactInheritance | A svarita-marked textual unit supplies its term at later positions through the inclusive end of its scope.
-- reading: 1.3.11 | exactInheritance | Kāśikā forward adhikāra with the Nyāsa reading of the traditional sign on any phoneme | Textual units with traditional marks, ordered positions and external scope endpoints | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.11.htm
theorem exactInheritance : RuleExact "1.3.11" inheritTerm inheritanceSpec := by
  refine ⟨?_, ⟨carry, by decide⟩, ⟨{ carry with atRule := 11 }, by decide⟩⟩
  intro q
  simp only [inheritTerm, List.contains_iff, B008.inherited_iff,
    List.mem_map, inheritanceSpec]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, he, ht, hl, hr⟩
    exact ⟨h, hh, he, hl, hr, (sign_iff _).mp (by simpa [asHeading] using ht)⟩
  · rintro ⟨h, hh, he, hl, hr, hs⟩
    exact ⟨_, ⟨h, hh, rfl⟩, he, by simp [asHeading, (sign_iff _).mpr hs], hl, hr⟩

/-!
## Series selection

The local grant is the ātmanepada class. The class request is general
and entails no restriction to finite forms. There is also a finite query
for its member at a *supplied* person-number slot, using the second nine
of 3.4.78. Slot assignment is upstream. Failure means absence of this
particular grant. It never asserts that a rival grant is impossible.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.78.htm
-/

open B009 (Root Left Preverb Slot Ending)

inductive Target where
  | series
  | finite (s : Slot)
  deriving DecidableEq

inductive Choice where
  | atmanepada | parasmaipada
  | tang (e : Ending)
  | otherFinite
  deriving DecidableEq

structure Selection where
  target : Target
  proposed : Choice

def grant (eligible : Bool) (s : Selection) : Bool :=
  if eligible then
    let selected := match s.target with
      | .series => Choice.atmanepada
      | .finite slot => Choice.tang (B009.ending slot)
    decide (selected = s.proposed)
  else false

def middle (s : Selection) : Prop :=
  (s.target = .series ∧ s.proposed = .atmanepada) ∨
    ∃ e, s.target = .finite e.slot ∧ s.proposed = .tang e

private theorem grant_iff (b : Bool) (s : Selection) :
    grant b s = true ↔ b = true ∧ middle s := by
  rcases s with ⟨t, o⟩
  cases b with
  | false => simp [grant]
  | true =>
    cases t with
    | series => simp [grant, middle, eq_comm]
    | finite slot =>
      simp only [grant, middle, if_true, true_and, decide_eq_true_eq,
        Target.finite.injEq, reduceCtorEq, false_and, false_or, Choice.tang.injEq]
      constructor
      · rintro rfl
        exact ⟨_, ((B009.ending_iff _ _).mp rfl).symm, rfl⟩
      · rintro ⟨e, hs, rfl⟩
        exact congrArg Choice.tang ((B009.ending_iff _ e).mpr hs.symm)

private def series : Selection := ⟨.series, .atmanepada⟩
private def third : Selection := ⟨.finite ⟨.prathama, .singular⟩, .tang .ta⟩

structure RootSelection where
  markers : List Piece
  ask : Selection

def inherent (q : RootSelection) := grant (q.markers.any B008.middleSignal) q.ask

def inherentSpec (q : RootSelection) : Prop :=
  (Piece.marker (.c (.stop .velar .nasal)) ∈ q.markers ∨
    ∃ v n, Piece.marker (.v v .anudatta n) ∈ q.markers) ∧ middle q.ask

-- coverage: 1.3.12 | exactInherent | Grant ātmanepada to a dhātu bearing an anudātta it or ṅ as it, including all nine finite specializations.
-- reading: 1.3.12 | exactInherent | Kāśikā takes the two marker conditions disjunctively for this local restriction | A dhātu with original marker history and a class request or independently assigned finite slot | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
-- connects: Panini.Batch.B008 | Panini.Batch.B009 | exactInherent | Marker analysis is tested before projection to the requested middle ending.
theorem exactInherent : RuleExact "1.3.12" inherent inherentSpec := by
  refine ⟨?_, ⟨⟨B008.analyse .root B008.edha, third⟩, by decide⟩, ⟨⟨[.kept lowA], third⟩, by decide⟩⟩
  intro q
  rw [inherent, grant_iff, B008.recorded_signal]
  rfl

/-- Karmakartṛ is supplied with karma-treatment under the designation
transfer reading of 3.1.87 discussed in the Nyāsa on 1.3.13. -/
inductive Expressed where
  | agent | karman | karmakartari | bhava
  deriving DecidableEq

structure RoleSelection where
  expressed : Expressed
  ask : Selection

def impersonalSlot : Target → Bool
  | .series => true
  | .finite s => decide (B009.ending s = .ta)

def nonAgent (q : RoleSelection) := grant (match q.expressed with
  | .agent => false
  | .bhava => impersonalSlot q.ask.target
  | _ => true) q.ask

def nonAgentSpec (q : RoleSelection) : Prop :=
  ((q.expressed = .bhava ∧ (q.ask.target = .series ∨
      q.ask.target = .finite ⟨.prathama, .singular⟩)) ∨
    q.expressed = .karman ∨ q.expressed = .karmakartari) ∧ middle q.ask

-- coverage: 1.3.13 | exactNonAgent | Grant ātmanepada in bhāva and karman including transferred object status, with impersonal finite specialization only in third singular.
-- reading: 1.3.13 | exactNonAgent | Kāśikā and Nyāsa including the karma-treatment of a karmakartṛ | Licensed lakāra meaning after kāraka analysis and requested class or finite slot | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm
theorem exactNonAgent : RuleExact "1.3.13" nonAgent nonAgentSpec := by
  refine ⟨?_, ⟨⟨.bhava, third⟩, by decide⟩, ⟨⟨.agent, third⟩, by decide⟩⟩
  intro q
  rw [nonAgent, grant_iff, nonAgentSpec]
  apply and_congr_left'
  cases q.expressed <;> simp
  cases q.ask.target with
  | series => simp [impersonalSlot]
  | finite s =>
    simp [impersonalSlot, B009.ending_iff]
    exact eq_comm
/-!
## Lexical grants following kartari

The query is for the *contribution* of one rule in the agent construction.
A negative answer leaves unrelated grants open. A left context is read
outward from the root. Only augments belonging to the verbal base can
intervene. A particle in another function or a word containing identical
sounds does not count. Root names disambiguate lexical homonyms. The
catch-all lexical classes retain every other root and preverb as controls.
The predicates on meaning concern the action expressed by this root.
-/

inductive Interpretation where
  | revealIntent | arbiter | noise | other
  deriving DecidableEq

inductive Activity where
  | intentionalExertion | spontaneous | state
  deriving DecidableEq

inductive Direction where
  | upward | downward | horizontal | noDisplacement
  deriving DecidableEq

structure Verb where
  root : Root
  left : List Left
  ask : Selection := series
  expressed : Expressed := .agent
  meaning : Interpretation := .other
  activity : Activity := .state
  direction : Direction := .noDisplacement
  arguments : List B009.Argument := []

def lexical (r : Root) (p : Verb → Bool) (q : Verb) : Bool :=
  grant (decide (q.expressed = .agent) && decide (q.root = r) && p q) q.ask

def lexicalSpec (r : Root) (condition : Verb → Prop) (q : Verb) : Prop :=
  q.expressed = .agent ∧ q.root = r ∧ condition q ∧ middle q.ask

private theorem lexical_iff (r : Root) (p : Verb → Bool) (condition : Verb → Prop)
    (hp : ∀ q, p q = true ↔ condition q) (q : Verb) :
    lexical r p q = true ↔ lexicalSpec r condition q := by
  simp only [lexical, lexicalSpec, grant_iff, Bool.and_eq_true, decide_eq_true_eq, hp, and_assoc]

def precedes (p : Preverb) (q : Verb) : Prop :=
  ∃ k tail, q.left = List.replicate k .augment ++ .upasarga p :: tail

def among (ps : List Preverb) (q : Verb) : Bool :=
  (B009.preverb q.left).any ps.contains

private theorem among_iff (ps : List Preverb) (q : Verb) :
    among ps q = true ↔ ∃ p ∈ ps, precedes p q := by
  simp only [precedes, ← B009.preverb_iff, among]
  cases B009.preverb q.left <;> simp [Option.any]

private def withPrefix (r : Root) (p : Preverb) : Verb :=
  { root := r, left := [.upasarga p] }

def enter := lexical .vish (among [.ni])
def enterSpec := lexicalSpec .vish (precedes .ni)

-- coverage: 1.3.17 | exactEnter | For agent viś grant the middle after ni as upasarga, allowing augments of the verbal base.
-- reading: 1.3.17 | exactEnter | Kāśikā includes nyaviśata and excludes incidental ni in another word | Root identity, role, typed left context nearest first and proposed series or finite member | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.17.htm
theorem exactEnter : RuleExact "1.3.17" enter enterSpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨{ root := .vish, left := [.augment, .upasarga .ni] },
    by decide⟩, ⟨withPrefix .vish .pra, by decide⟩⟩
  intro q
  simp [among_iff]

def buy := lexical .kriBuy (among [.pari, .vi, .ava])
def buySpec := lexicalSpec .kriBuy fun q =>
  precedes .pari q ∨ precedes .vi q ∨ precedes .ava q

-- coverage: 1.3.18 | exactBuy | Agent krī in buying takes the middle under pari, vi or ava independently of who benefits.
-- reading: 1.3.18 | exactBuy | Kāśikā takes ḍukriñ in exchange and actual upasargas, covering even non-agent benefit | Lexical identity, role, parsed preverbs with augments and requested output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.18.htm
theorem exactBuy : RuleExact "1.3.18" buy buySpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨withPrefix .kriBuy .ava, by decide⟩,
    ⟨withPrefix .krDo .ava, by decide⟩⟩
  intro q
  simp [among_iff, or_and_right, exists_or]

def conquer := lexical .ji (among [.vi, .para])
def conquerSpec := lexicalSpec .ji fun q => precedes .vi q ∨ precedes .para q

-- coverage: 1.3.19 | exactConquer | Agent ji takes the middle under vi or parā as preverbs.
-- reading: 1.3.19 | exactConquer | Kāśikā requires the preverb readings of vi and parā with jayati | Root, role, left context distinguishing words from preverbs, proposed output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.19.htm
theorem exactConquer : RuleExact "1.3.19" conquer conquerSpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨withPrefix .ji .para, by decide⟩,
    ⟨{ root := .ji, left := [.separateWord, .upasarga .vi] }, by decide⟩⟩
  intro q
  simp [among_iff, or_and_right, exists_or]

/-- The commentary's restriction of sam to non-kūjana is included.
The separate supplementary grants concerning gam, śikṣ and nāth do
not concern krīḍ. -/
def play := lexical .krid fun q =>
  among [.aa, .anu, .pari] q || (among [.sam] q && decide (q.meaning ≠ .noise))

def playSpec := lexicalSpec .krid fun q =>
  precedes .aa q ∨ precedes .anu q ∨ precedes .pari q ∨
    (precedes .sam q ∧ q.meaning ≠ .noise)

-- coverage: 1.3.21 | exactPlay | Agent krīḍ takes the middle after anu, pari, inherited āṅ and also sam outside kūjana.
-- reading: 1.3.21 | exactPlay | Kāśikā retains āṅ via ca, excludes karmapravacanīya anu and includes the sam restriction | Root and role, preverb structure, distinction of sounding from other uses, proposed output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.21.htm
theorem exactPlay : RuleExact "1.3.21" play playSpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨withPrefix .krid .aa, by decide⟩,
    ⟨{ withPrefix .krid .sam with meaning := .noise }, by decide⟩⟩
  intro q
  simp [among_iff, or_and_right, exists_or, or_assoc]

def stand := lexical .stha (among [.sam, .ava, .pra, .vi])
def standSpec := lexicalSpec .stha fun q =>
  precedes .sam q ∨ precedes .ava q ∨ precedes .pra q ∨ precedes .vi q

-- coverage: 1.3.22 | exactStand | The four preverbs sam, ava, pra and vi each license the middle with agent sthā.
-- reading: 1.3.22 | exactStand | Kāśikā and the four named preverbs, with the supplemental āṅ in pratijñā a separate stipulation | Root, role, parsed context and proposed series or finite member | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.22.htm
theorem exactStand : RuleExact "1.3.22" stand standSpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨withPrefix .stha .pra, by decide⟩,
    ⟨withPrefix .stha .ud, by decide⟩⟩
  intro q
  simp [among_iff, or_and_right, exists_or]

/-- The semantic grant carries sthā itself, without carrying the
four-preverb restriction. Reveal means expressing one's own intention.
Arbiter means taking someone as the authority for settling a dispute. -/
def disclose := lexical .stha fun q =>
  match q.meaning with
  | .revealIntent | .arbiter => true
  | _ => false

def discloseSpec := lexicalSpec .stha fun q =>
  q.meaning = .revealIntent ∨ q.meaning = .arbiter

-- coverage: 1.3.23 | exactDisclose | Grant the middle to agent sthā expressing one's own intent or referring a dispute to an arbiter.
-- reading: 1.3.23 | exactDisclose | Kāśikā construes prakāśana and stheyākhyā as two semantic grounds without requiring the preceding list of preverbs | Root, analysed sense, role and requested output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.23.htm
theorem exactDisclose : RuleExact "1.3.23" disclose discloseSpec := by
  refine ⟨lexical_iff _ _ _ ?_, ⟨{ root := .stha, left := [], meaning := .arbiter }, by decide⟩,
    ⟨{ root := .stha, left := [] }, by decide⟩⟩
  intro q
  cases q.meaning <;> decide

/-- Īhā qualifies the nonupward action in the Kāśikā and Nyāsa.
Arising as revenue counts as spontaneous. Rising from a seat is upward.
Both fail, by different tests. -/
def exert := lexical .stha fun q =>
  among [.ud] q && match q.direction with
  | .upward => false
  | _ => decide (q.activity = .intentionalExertion)

def exertSpec := lexicalSpec .stha fun q =>
  precedes .ud q ∧ q.activity = .intentionalExertion ∧ q.direction ≠ .upward

-- coverage: 1.3.24 | exactExert | Require preverb ud, agent sthā, nonupward direction and intentional exertion together.
-- reading: 1.3.24 | exactExert | Kāśikā with the Nyāsa takes īhā as a qualification of anūrdhvakarman, excluding spontaneous accrual | Root, role, typed context, activity type, direction and proposed output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.24.htm
theorem exactExert : RuleExact "1.3.24" exert exertSpec := by
  refine ⟨lexical_iff _ _ _ ?_,
    ⟨{ withPrefix .stha .ud with activity := .intentionalExertion }, by decide⟩,
    ⟨{ withPrefix .stha .ud with activity := .spontaneous }, by decide⟩⟩
  intro q
  cases q.direction <;> simp [among_iff]

/-- For the mantra clause the mantra must be the instrument of
the event. We follow the Nyāsa on 1.3.25 in assigning the distinct
supplements such as devapūjā to the extension by ca in the next rule. -/
def worship := lexical .stha fun q =>
  among [.upa] q && q.arguments.any fun a => match a with
    | .karana .mantra => true
    | _ => false

def worshipSpec := lexicalSpec .stha fun q =>
  precedes .upa q ∧ B009.Argument.karana .mantra ∈ q.arguments

-- coverage: 1.3.25 | exactInstrument | Grant the middle to agent upa plus sthā when the mantra itself serves as karaṇa.
-- reading: 1.3.25 | exactInstrument | Kāśikā mantra clause with the Nyāsa distinction of the supplementary grants under the following ca | Root, role, ordered preverb context, complete semantic arguments and proposed output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.25.htm
theorem exactInstrument : RuleExact "1.3.25" worship worshipSpec := by
  refine ⟨lexical_iff _ _ _ ?_,
    ⟨{ withPrefix .stha .upa with arguments := [.karana .mantra] }, by decide⟩,
    ⟨{ withPrefix .stha .upa with arguments := [.karman .mantra] }, by decide⟩⟩
  intro q
  simp [among_iff, List.any_eq_true]
  intro _
  constructor
  · rintro ⟨a, h, ha⟩
    cases a with
    | karana e => cases e <;> first | contradiction | exact h
    | _ => contradiction
  · intro h
    exact ⟨_, h, rfl⟩

example : exert { withPrefix .stha .ud with activity := .intentionalExertion, direction := .upward } = false ∧
    play { root := .krid, left := [.karmapravacaniya .anu] } = false ∧
    enter { withPrefix .vish .ni with ask := ⟨third.target, .tang .vahi⟩ } = false ∧
    nonAgent { expressed := .karmakartari, ask := series } = true := by decide
/-!
## Exchange of actions

Following the Kāśikā on 1.3.14 we require two distinct parties each
doing the other's task. A party can itself be a group. The tasks belong
to one event and share the relevant action kind. The two vetoes attach
to this ground for the middle alone. They can co-occur.

For 1.3.15 we include the supplementary hasādi prohibition as explained
by the Nyāsa. The Bālamanoramā describes this as a semantic type,
hasaprakāra, with no fixed gaṇa. Its classification, e.g. for laughing,
chattering and reciting, is an upstream lexical analysis. Under the
Bālamanoramā reading of artha we test the root's own motion and injury
senses. Injury derived only through prefixed use, as in saṃ-pra-hṛ, is
therefore insufficient. For 1.3.16 we include paraspara under ca after
the Nyāsa. Upapadas are linked to the event in either linear order.
-/

inductive Meaning where
  | motion | harm | hasaKind | other
  deriving DecidableEq

structure Exchange where
  expressed : Expressed
  tasks : List (Nat × Nat)
  /-- Semantic features of the root itself in this use. -/
  senses : List Meaning
  /-- Additional meanings contributed only by preverbs. -/
  preverbSenses : List Meaning
  /-- Normalized lexemes, including compounds functioning as units. -/
  linked : List String

def reverseTasks (q : Exchange) : Prop :=
  q.expressed = .agent ∧ ∃ i j, i ≠ j ∧ (i, j) ∈ q.tasks ∧ (j, i) ∈ q.tasks

def reciprocal (q : Exchange) := decide (q.expressed = .agent) && B009.exchanged q.tasks

def classVeto (q : Exchange) := q.senses.any fun m => match m with
  | .other => false
  | _ => true

def explicitVeto (q : Exchange) := q.linked.any (["itaretara", "anyonya", "paraspara"].contains ·)

def classSpec (q : Exchange) : Prop :=
  .motion ∈ q.senses ∨ .harm ∈ q.senses ∨ .hasaKind ∈ q.senses

def explicitSpec (q : Exchange) : Prop :=
  "itaretara" ∈ q.linked ∨ "anyonya" ∈ q.linked ∨ "paraspara" ∈ q.linked

private theorem reverse_iff (q : Exchange) : reciprocal q = true ↔ reverseTasks q := by
  simp [reciprocal, reverseTasks, B009.exchanged_iff]

private theorem class_iff (q : Exchange) : classVeto q = true ↔ classSpec q := by
  rw [classVeto, List.any_eq_true, classSpec]
  constructor
  · rintro ⟨m, h, he⟩
    cases m <;> first | contradiction | simp [h]
  · rintro (h|h|h) <;> exact ⟨_, h, rfl⟩

private theorem explicit_iff (q : Exchange) : explicitVeto q = true ↔ explicitSpec q := by
  simp [explicitVeto, explicitSpec, List.any_eq_true, and_or_left, exists_or]

def exchange (q : Exchange × Selection) :=
  grant (reciprocal q.1 && !(classVeto q.1 || explicitVeto q.1)) q.2

def exchangeSpec (q : Exchange × Selection) : Prop :=
  (reverseTasks q.1 ∧ ¬ classSpec q.1 ∧ ¬ explicitSpec q.1) ∧ middle q.2

private def traded : Exchange := ⟨.agent, [(7,9), (9,7)], [.other], [], []⟩

-- coverage: 1.3.14 | exactExchange | The agent grant requires a bilateral exchange of tasks and survives precisely in the absence of both named prohibitions.
-- reading: 1.3.14 | exactExchange | Kāśikā on reciprocal action with both subsequent vetoes including hasādi and paraspara | Complete event tasks by performer and rightful party, role, lexical meanings, linked terms and requested output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.14.htm
theorem exactExchange : RuleExact "1.3.14" exchange exchangeSpec := by
  refine ⟨?_, ⟨(traded, third), by decide⟩,
    ⟨({ traded with tasks := [(7,9)] }, third), by decide⟩⟩
  intro q
  simp only [exchange, grant_iff, exchangeSpec, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, Bool.or_eq_true, not_or, reverse_iff, class_iff, explicit_iff]

inductive Objection where
  | barExchangeMiddle | barOtherGrant | barActive
  deriving DecidableEq

def objectTo (f : Exchange → Bool) (q : Exchange × Objection) : Bool :=
  if reciprocal q.1 && f q.1 then decide (q.2 = .barExchangeMiddle) else false

def objectionSpec (p : Exchange → Prop) (q : Exchange × Objection) : Prop :=
  reverseTasks q.1 ∧ p q.1 ∧ q.2 = .barExchangeMiddle

private theorem objection_iff (f : Exchange → Bool) (p : Exchange → Prop)
    (hf : ∀ q, f q = true ↔ p q) (q : Exchange × Objection) :
    objectTo f q = true ↔ objectionSpec p q := by
  simp [objectTo, objectionSpec, reverse_iff, hf, and_assoc]

-- coverage: 1.3.15 | exactMotion | Block only the exchange grant with inherent motion or injury meaning or the supplementary hasaprakāra class.
-- reading: 1.3.15 | exactMotion | Kāśikā and Nyāsa with the Bālamanoramā distinction of inherent meaning from preverb-induced harm | Task relation, root and preverb meanings kept distinct, upstream hasaprakāra analysis and proposed veto | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.15.htm
theorem exactMotion : RuleExact "1.3.15" (objectTo classVeto) (objectionSpec classSpec) := by
  exact ⟨objection_iff _ _ class_iff,
    ⟨({ traded with senses := [.harm] }, .barExchangeMiddle), by decide⟩,
    ⟨({ traded with preverbSenses := [.harm] }, .barExchangeMiddle), by decide⟩⟩

-- coverage: 1.3.16 | exactExplicit | Block the exchange grant with linked itaretara, anyonya or paraspara regardless of position.
-- reading: 1.3.16 | exactExplicit | Kāśikā and Nyāsa include paraspara through ca and require upapada linkage | Role, event tasks, normalized linked words in either order and proposed veto | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.16.htm
theorem exactExplicit : RuleExact "1.3.16" (objectTo explicitVeto) (objectionSpec explicitSpec) := by
  exact ⟨objection_iff _ _ explicit_iff,
    ⟨({ traded with linked := ["paraspara"] }, .barExchangeMiddle), by decide⟩,
    ⟨({ traded with linked := ["anyonya"] }, .barOtherGrant), by decide⟩⟩

/-!
## Āṅ and dāñ

The Kāśikā and Nyāsa extend the exclusion to similar actions (splitting
a fissure or bank) and exempt the opening of another's body part.
We model a single analysed action with its semantic object, including
an understood object. Taking even one's own mouth as an object is
distinct from opening it. No claim is made here about an independent
grant on grounds of benefit to the agent.
-/

inductive Affected where
  | bodily (owner : Nat)
  | external
  deriving DecidableEq

inductive Act where
  | opening (what : Affected)
  | other
  deriving DecidableEq

structure Giving where
  verb : Verb
  actor : Nat
  act : Act

def take (q : Giving) : Bool :=
  let openingExclusion := match q.act with
    | .opening .external => true
    | .opening (.bodily n) => decide (q.actor = n)
    | .other => false
  lexical .daGive (fun v => among [.aa] v && !openingExclusion) q.verb

def takeSpec (q : Giving) : Prop :=
  lexicalSpec .daGive (fun v =>
    precedes .aa v ∧
      (q.act = .other ∨ ∃ n, q.act = .opening (.bodily n) ∧ n ≠ q.actor)) q.verb

private def opened (a : Nat) (x : Affected) : Giving :=
  ⟨{ root := .daGive, left := [.upasarga .aa, .upasarga .vi] }, a, .opening x⟩

-- coverage: 1.3.20 | exactGiving | Grant the middle for agent āṅ plus dāñ outside opening and its analogues, restoring the grant on another's body part.
-- reading: 1.3.20 | exactGiving | Kāśikā and Nyāsa on analogous splitting and actor-relative svāṅga, distinguishing other roots with the same surface form | Lexical identity, ordered left context, actor and affected body owner, action interpretation and requested output | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.20.htm
theorem exactGiving : RuleExact "1.3.20" take takeSpec := by
  refine ⟨?_, ⟨opened 7 (.bodily 8), by decide⟩, ⟨opened 7 (.bodily 7), by decide⟩⟩
  intro q
  unfold take takeSpec
  apply lexical_iff
  intro v
  cases q.act with
  | other => simp [among_iff]
  | opening a =>
    cases a with
    | external => simp [among_iff]
    | bodily owner => simp [among_iff, ne_comm]

example : take (opened 7 .external) = false ∧
    take ⟨withPrefix .daGive .aa, 7, .other⟩ = true ∧
    exchange ({ traded with senses := [.hasaKind] }, series) = false ∧
    exchange ({ traded with preverbSenses := [.harm] }, series) = true ∧
    exchange ({ traded with linked := ["other", "itaretara"] }, series) = false := by decide

/-!
## A shared marker history

This bridge applies to arbitrary prior histories. Its deletion stage
does not require the regular classifier of B008 to decide lexical
exceptions. A positive 1.3.12 grant always witnesses real deletion in
1.3.9, although many deletions supply no such ground for the middle.
-/

def block : Piece → Block
  | .kept p => .sound p
  | .marker p => .it p []
  | .opening c v => .it (.c c) [oral v]

theorem inherentErasure (q : RootSelection) (h : inherent q = true) :
    erase ⟨q.markers.map block, q.markers.flatMap Piece.overt⟩ = true := by
  apply (exactDeletion.iff_spec _).mpr
  obtain ⟨hm, _⟩ := (exactInherent.iff_spec q).mp h
  constructor
  · rcases hm with hn | ⟨v, n, hv⟩
    · exact ⟨_, [], List.mem_map_of_mem (f := block) hn⟩
    · exact ⟨_, [], List.mem_map_of_mem (f := block) hv⟩
  · apply (retention_iff _ _).mp
    have eq : (fun a => (block a).overt) = Piece.overt := by
      funext p
      cases p <;> rfl
    simp [List.flatMap_map, eq]

example :
    let m := B008.analyse .root B008.dukrn
    erase ⟨m.map block, [.c (.stop .velar .voiceless), oral .vocalicR]⟩ = true ∧
      inherent ⟨m, series⟩ = false := by decide

end Panini.Certified.ItMarkers
