import Panini.Batch.B025
import Panini.Grammar.Roles
import Panini.Grammar.Paradigm

/-!
# Source relations, case selection and inflection

This fragment starts with an independently identified verbal sense, an
event and its pivot, and one or more directed facts as in B014. The five
constructions are restricted to 1.4.24–28. Following B014 on prevention,
the pivot is the restrained party and the source is what *it* was seeking.
The senses and the suitability of the lexical material are supplied.
A negative result means no local ablative, without implying any fallback.

An expression record means that an independently licensed exponent has
actually conveyed the given relation. This module tests identity of
occurrence, not whether such an exponent is available in the first place.
The table of B024 has no apādāna slot. We add one disjoint constructor
and prove compatibility on its four original roles.

The first output is an underlying sup citation. For the two special stems
of B014, including the Vedic readings of 1.4.20, we stop there. We make no
claim about an attested clause containing them or Vedic inflection. For
ordinary masculine or neuter short-a count nouns we also compute the
isolated forms and their complete paradigm analyses, with Paradigm's
lexical exclusions and optional pause voicing. No external sandhi.

References
* Vasu on the two exceptional stem readings
  https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.20/
* Kāśikā on number and the scope of kāraka
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.23.htm
* Kāśikā on apādāna and the reading of īpsita in prevention
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.24.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.25.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.26.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.27.htm
  https://akshara.ru/sutraani/1/4/27
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.28.htm
* In the contrast with spṛh we use the intended endpoint reading,
  excluding the stronger object construal discussed by the Nyāsa.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.36.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.13.htm
* Expression elsewhere, ablative case and inflection
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
  https://www.learnsanskrit.org/vyakarana/subanta/sup/
  https://learnsanskrit.org/guide/nominals/a-stems/
-/
namespace Panini.Derivation.CaseDomains

open Panini.Batch Panini.Integration Panini.Grammar

inductive Role where
  | source
  | other (r : B024.Role)
  deriving DecidableEq, Repr

structure Occurrence where
  event : Nat
  participant : Nat
  role : Role
  deriving DecidableEq, Repr

structure Mark where
  atSlot : Occurrence
  via : B024.Exponent
  deriving DecidableEq, Repr

def extend (s : B024.Slot) : Occurrence := ⟨s.event, s.participant, .other s.role⟩
def liftMark (m : B024.Mark) : Mark := ⟨extend m.slot, m.via⟩

def expressed (ms : List Mark) (s : Occurrence) : Bool :=
  ms.any fun m => decide (m.atSlot = s ∧ m.via ≠ .sup)

def source (i x : Nat) : Occurrence := ⟨i, x, .source⟩

theorem expression_extension (ms : List B024.Mark) (s : B024.Slot) (i x : Nat) :
    expressed (ms.map liftMark) (extend s) = B024.expressed ms s ∧
    expressed (ms.map liftMark) (source i x) = false := by
  constructor
  · have inj : ∀ a b, extend a = extend b ↔ a = b := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩
      simp [extend]
    simp [expressed, B024.expressed, liftMark, List.any_map, Function.comp_def, inj]
  · simp [expressed, liftMark, extend, source]

inductive Sense where
  | separation
  | hazard (verb : B014.HazardVerb)
  | endure (para : Bool)
  | prevent
  | conceal
  deriving DecidableEq, Repr

def Sense.verb : Sense → B014.Verb
  | .separation => .depart
  | .hazard v => .hazard v
  | .endure para => .ji para
  | .prevent => .prevent
  | .conceal => .conceal

structure Query where
  token : Nat
  sense : Sense
  pivot : Nat
  target : Nat
  deriving DecidableEq, Repr

def Query.event (q : Query) : B014.Event Nat := ⟨q.token, q.sense.verb, q.pivot⟩

abbrev Fact := B014.Fact Nat

/-- A local case decision is possible only after a successful role query.
The expression test is about the relation to this event, not the spelling
of the noun. -/
def case? (q : Query) (f : Fact) (ms : List Mark) : Option B063.Case :=
  if B014.assign q.event f = some (q.target, .apadana) ∧
      expressed ms (source q.token q.target) = false then some .abl else none

def Free (ms : List Mark) (i x : Nat) : Prop :=
  ∀ m ∈ ms, m.atSlot = source i x → m.via = .sup

theorem free_iff (ms : List Mark) (i x : Nat) :
    expressed ms (source i x) = false ↔ Free ms i x := by
  simp [expressed, Free]

-- coverage: 2.3.1 | selection | A non-sup expression suppresses the source case precisely on a matching event, participant and role.
-- coverage: 2.3.28 | selection | For all five modeled verbal constructions, a successful unexpressed source licenses just the ablative.
-- connects: Panini.Batch.B014 | Panini.Batch.B024 | selection | The semantic assignment supplies both identifiers for the expression test on the extra source role.
theorem selection (q : Query) (f : Fact) (ms : List Mark) (c : B063.Case) :
    case? q f ms = some c ↔ B014.assign q.event f = some (q.target, .apadana) ∧
      Free ms q.token q.target ∧ c = .abl := by
  simp [case?, free_iff, and_assoc, eq_comm (a := B063.Case.abl)]

theorem suppression (q : Query) (f : Fact) (ms : List Mark) (m : Mark) :
    case? q f (m :: ms) =
      if m.atSlot = source q.token q.target ∧ m.via ≠ .sup then none else case? q f ms := by
  by_cases h : m.atSlot = source q.token q.target ∧ m.via ≠ .sup
  · simp [case?, expressed, h.1, h.2]
  · have ne : decide (m.atSlot = source q.token q.target ∧ m.via ≠ .sup) = false :=
      decide_eq_false h
    simp only [if_neg h, case?, expressed, List.any_cons, ne, Bool.false_or]

/-- Retain all qualifying facts in their original order. -/
def evidence (q : Query) (fs : List Fact) (ms : List Mark) : List Fact :=
  fs.filter fun f => case? q f ms == some .abl

-- coverage: 1.4.23 | evidence_iff | Every surviving fact is attached to this action token with the correct pivot and direction. Noun links and unrelated actions are excluded.
theorem evidence_iff (q : Query) (fs : List Fact) (ms : List Mark) (f : Fact) :
    f ∈ evidence q fs ms ↔ f ∈ fs ∧ f.head = .action q.token ∧
      ((B014.orientation q.sense.verb f.relation = some .forward ∧
          f.first = q.pivot ∧ f.second = q.target) ∨
       (B014.orientation q.sense.verb f.relation = some .backward ∧
          f.second = q.pivot ∧ f.first = q.target)) ∧
      Free ms q.token q.target := by
  have hd : B014.designation q.sense.verb = .apadana := by
    cases q.sense <;> rfl
  simp only [evidence, List.mem_filter, beq_iff_eq, selection, B014.assign_iff,
    Query.event, hd, and_true, and_assoc]

theorem discard_attachments (q : Query) (fs : List Fact) (ms : List Mark) (f : Fact)
    (h : f.head ≠ .action q.token) :
    evidence q (f :: fs) ms = evidence q fs ms := by
  have no : case? q f ms ≠ some .abl := fun eq =>
    h ((B014.assign_iff _ _ _ _).mp ((selection _ _ _ _).mp eq).1).1
  simp [evidence, no]


/-! ## Physical and nonphysical sources -/

def gap (a b : Nat) : Nat := (a - b) + (b - a)

def motion (token mover origin x₀ x₁ r₀ r₁ : Nat) : Fact :=
  ⟨.action token, mover, .distance (gap x₀ r₀) (gap x₁ r₁), origin⟩

-- coverage: 1.4.24 | relative_separation | In the one-dimensional motion sample the reference may itself move. Initial coincidence and final separation are necessary and sufficient for the semantic condition.
theorem relative_separation (i p x q x₀ x₁ r₀ r₁ : Nat) (ms : List Mark) :
    case? ⟨i, .separation, p, q⟩ (motion i p x x₀ x₁ r₀ r₁) ms = some .abl ↔
      x₀ = r₀ ∧ x₁ ≠ r₁ ∧ x = q ∧ Free ms i q := by
  rw [selection]
  simp only [Query.event, Sense.verb, motion, B014.separation, gap, true_and,
    and_true, and_assoc]
  have first : x₀ - r₀ + (r₀ - x₀) = 0 ↔ x₀ = r₀ := by omega
  have last : 0 < x₁ - r₁ + (r₁ - x₁) ↔ x₁ ≠ r₁ := by omega
  rw [first, last]

/-- The two times may have different origins of coordinates. -/
theorem translation (i p x x₀ x₁ r₀ r₁ a b : Nat) :
    motion i p x (x₀ + a) (x₁ + b) (r₀ + a) (r₁ + b) = motion i p x x₀ x₁ r₀ r₁ := by
  simp [motion, gap]
  omega

-- connects: Panini.Batch.B014 | Panini.Batch.B025 | fixed_place | With a stationary source and place labels used as coordinates, the relative-distance calculation and endpoint-based rule agree exactly.
-- coverage: 2.3.28 | fixed_place | A departure from a fixed place agrees with the existing spatial ablative procedure, including coincident endpoints and suppression.
theorem fixed_place (i p start finish q : Nat) (ms : List Mark) :
    case? ⟨i, .separation, p, q⟩ (motion i p start start finish start start) ms = some .abl ↔
      .abl ∈ B025.placeCases (.depart start finish) q (expressed ms (source i q)) := by
  rw [relative_separation, B025.departure_source, free_iff]
  simp [ne_comm (a := finish), eq_comm (a := start) (b := q), and_assoc,
    and_comm, and_left_comm]

variable (i p q x y : Nat) (g : B014.Head) (ms : List Mark)

-- coverage: 1.4.25 | danger | Both fear and protection construe the origin of the threat as the source, never the mere location.
theorem danger (v : B014.HazardVerb) :
    (case? ⟨i, .hazard v, p, q⟩ ⟨g, x, .threatens, y⟩ ms = some .abl ↔
      g = .action i ∧ y = p ∧ x = q ∧ Free ms i q) ∧
    case? ⟨i, .hazard v, p, q⟩ ⟨g, x, .locatedAt, y⟩ ms = none := by
  constructor
  · simp only [selection, Query.event, Sense.verb, B014.dangerSource, and_assoc, and_true]
  · simp [case?, Query.event, Sense.verb, B014.locationIsNotDanger]

-- coverage: 1.4.26 | endurance | Only parā-ji with an unbearable experience qualifies. Defeating someone supplies no ablative here.
theorem endurance (para bearable : Bool) :
    (case? ⟨i, .endure para, p, q⟩ ⟨g, x, .experiences bearable, y⟩ ms = some .abl ↔
      g = .action i ∧ para = true ∧ bearable = false ∧ x = p ∧ y = q ∧ Free ms i q) ∧
    case? ⟨i, .endure true, p, q⟩ ⟨g, x, .defeats, y⟩ ms = none := by
  constructor
  · simp only [selection, Query.event, Sense.verb, B014.unbearable, and_assoc, and_true]
  · simp [case?, Query.event, Sense.verb, B014.defeatingEnemies]

-- coverage: 1.4.27 | prevention | In the prevention reading the desired endpoint of the restrained participant is the source.
theorem prevention :
    case? ⟨i, .prevent, p, q⟩ ⟨g, x, .wants, y⟩ ms = some .abl ↔
      g = .action i ∧ x = p ∧ y = q ∧ Free ms i q := by
  simp only [selection, Query.event, Sense.verb, B014.wardedOff, and_assoc, and_true]

-- coverage: 1.4.28 | concealment | An intent to escape observation is essential to this source, independently of whether the observer noticed.
theorem concealment (avoid seen : Bool) :
    case? ⟨i, .conceal, p, q⟩ ⟨g, x, .observes avoid seen, y⟩ ms = some .abl ↔
      g = .action i ∧ avoid = true ∧ y = p ∧ x = q ∧ Free ms i q := by
  simp only [selection, Query.event, Sense.verb, B014.avoidedObserver, and_assoc, and_true]

/-! ## A common citation stage and two levels of lexical support -/

inductive Noun where
  | ordinary (stem : String) (gender : Paradigm.Gender)
  | cited (vedic : Bool) (sample : B014.Sample)
  deriving DecidableEq, Repr

def Noun.stem : Noun → String
  | .ordinary s _ => s
  | .cited vedic sample => B014.spelling vedic sample

def attach? (query : Query) (fact : Fact) (marks : List Mark) (noun : Noun)
    (k : Nat) : Option (B063.Base × B063.Affix) := do
  let c ← case? query fact marks
  NumberCase.attach? (.plain noun.stem) c k

variable (query : Query) (fact : Fact)

-- coverage: 4.1.2 | citation_iff | On an eligible ordinary count reading the recovered source takes the fifth row's underlying citation.
-- connects: Panini.Batch.B014 | Panini.Integration.NumberCase | citation_iff | Starting from a directed event link, the source and the count jointly determine a possibly ambiguous sup name.
theorem citation_iff (noun : Noun) (k : Nat) (sup : String) :
    attach? query fact ms noun k = some (.plain noun.stem, .nominal sup) ↔
    B014.assign query.event fact = some (query.target, .apadana) ∧
      Free ms query.token query.target ∧ NumberCase.predict? .abl k = some sup := by
  unfold attach?
  cases h : case? query fact ms with
  | none =>
    have neg := mt (selection query fact ms .abl).mpr (by simp [h])
    simp only [and_true] at neg
    exact ⟨fun eq => by contradiction, fun t => (neg ⟨t.1, t.2.1⟩).elim⟩
  | some c =>
    obtain ⟨hit, free, rfl⟩ := (selection query fact ms c).mp h
    simp [NumberCase.attach_iff, NumberCase.mem_casesFor, hit, free]


/-- The two checks are genuinely different for ṛc + vat. The first
supplies the input of the second. SLP1 f stands for vocalic ṛ. -/
def rcAt (early late : Bool) : List String :=
  let contact : B187.Joint := ⟨['f'], 'c', ['v', 'a', 't']⟩
  (B187.finals {padaEnd := early} contact).map fun c =>
    let result := B187.wordVoice {padaEnd := late} {contact with last := c}
    "ṛ" ++ String.singleton result.last ++ "vat"

-- coverage: 1.4.20 | two_checks | In ṛkvat one pada effect must apply and the other must fail. In ayasmaya the s is kept outside the pada-final ru operation.
-- connects: Panini.Batch.B014 | Panini.Batch.B187 | two_checks | Palatal substitution and final voicing reproduce each of B014's two register readings of ṛc with vat.
-- connects: Panini.Batch.B014 | Panini.Batch.B188 | two_checks | The status keeping the internal s in ayasmaya prevents its replacement by ru. The ordinary o is taken from B014.
theorem two_checks (vedic early late : Bool) :
    rcAt true (!vedic) = [(Noun.cited vedic .rcVat).stem] ∧
    ("ṛkvat" ∈ rcAt early late ↔ early = true ∧ late = false) ∧
    (B188.ruAt (!vedic) "aya".toList 's' = .plain 's' ↔
      (Noun.cited vedic .ayasMaya).stem = "ayasmaya") := by
  cases vedic <;> cases early <;> cases late <;> decide

-- connects: Panini.Batch.B014 | Panini.Batch.B063 | stem_before_citation | A register change alters the cited stem but leaves the role-selected underlying affix unchanged.
theorem stem_before_citation (sample : B014.Sample) (vedic : Bool) (k : Nat)
    (hc : case? query fact ms = some .abl) :
    attach? query fact ms (.cited vedic sample) k =
      (NumberCase.number? k).map (fun n =>
        (.plain (B014.spelling vedic sample), .nominal (B063.sup .abl n))) ∧
    (Noun.cited true sample).stem ≠ (Noun.cited false sample).stem := by
  constructor
  · simp only [attach?, hc, NumberCase.attach?, Noun.stem]
    cases NumberCase.number? k <;> rfl
  · cases sample <;> decide

/-! ## Ordinary stems and all pause variants -/

structure Output where
  number : B063.Count
  citation : String
  forms : List String
  deriving DecidableEq, Repr

def realize? (req : Query) (f : Fact) (marks : List Mark) (noun : Noun)
    (k : Nat) : Option Output := do
  let .ordinary stem g := noun | none
  let c ← case? req f marks
  let n ← NumberCase.number? k
  let b ← Retroflex.base? stem
  return ⟨n, B063.sup c n, Paradigm.forms b g c n⟩

theorem cited_limit (sample : B014.Sample) (vedic : Bool) (k : Nat) :
    realize? query fact ms (.cited vedic sample) k = none := rfl

-- connects: Panini.Batch.B014 | Panini.Grammar.Paradigm | output_iff | The semantic source, absence of prior expression, number and stem parser recover the entire result, including alternative spellings.
theorem output_iff (stem : String) (g : Paradigm.Gender) (k : Nat) (out : Output) :
    realize? query fact ms (.ordinary stem g) k = some out ↔
      case? query fact ms = some .abl ∧
      ∃ n b, NumberCase.number? k = some n ∧ Retroflex.base? stem = some b ∧
        out = ⟨n, B063.sup .abl n, Paradigm.forms b g .abl n⟩ := by
  cases hc : case? query fact ms with
  | none => simp [realize?, hc]
  | some c =>
    obtain ⟨_, _, rfl⟩ := (selection _ _ _ _).mp hc
    cases hn : NumberCase.number? k <;> cases hb : Retroflex.base? stem <;>
      simp [realize?, hc, hn, hb, eq_comm]

-- connects: Panini.Integration.NumberCase | Panini.Grammar.Paradigm | consistent | The stored citation is exactly the role-based attachment, while every displayed word comes from that number's full paradigm cell.
theorem consistent {req : Query} {f : Fact} {marks : List Mark}
    {s : String} {g : Paradigm.Gender} {k : Nat} {out : Output}
    (h : realize? req f marks (.ordinary s g) k = some out) :
    attach? req f marks (.ordinary s g) k = some (.plain s, .nominal out.citation) ∧
    Paradigm.derive? s g .abl k = some out.forms ∧ out.forms ≠ [] := by
  obtain ⟨hc, n, b, hn, hb, rfl⟩ := (output_iff marks req f s g k out).mp h
  exact ⟨by simp [attach?, hc, NumberCase.attach?, hn, B063.attach, Noun.stem],
    by simp [Paradigm.derive?, hb, hn], Paradigm.forms_ne_nil _ _ _ _⟩

def row (base : String) : B063.Count → Output
  | .sg => ⟨.sg, "ṅasi", [base ++ "āt", base ++ "ād"]⟩
  | .du => ⟨.du, "bhyām", [base ++ "ābhyām"]⟩
  | .pl => ⟨.pl, "bhyas", [base ++ "ebhyaḥ"]⟩

private theorem row_exact (base : String) (g : Paradigm.Gender) (n : B063.Count) :
    (Output.mk n (B063.sup .abl n) (Paradigm.forms base g .abl n)) = row base n := by
  unfold Paradigm.forms Paradigm.tails
  cases (Retroflex.nasalAfter base == 'R') <;> cases g <;> cases n <;> rfl

-- coverage: 1.4.21 | by_count | For a licensed source, all counts at least three give bhyas and its regular ebhyaḥ pause realization.
-- coverage: 1.4.22 | by_count | With the same source and no prior expression, exactly one and two give the singular and dual cells. Zero is excluded.
-- connects: Panini.Integration.NumberCase | Panini.Grammar.Paradigm | by_count | All three ablative columns have the predicted technical names and all their pause variants, with no gender-dependent change.
theorem by_count {stem b : String} (g : Paradigm.Gender) (k : Nat)
    (hb : Retroflex.base? stem = some b) (hc : case? query fact ms = some .abl) :
    realize? query fact ms (.ordinary stem g) k =
      if k = 0 then none else if k = 1 then some (row b .sg)
      else if k = 2 then some (row b .du) else some (row b .pl) := by
  obtain ⟨h0,h1,h2,_⟩ := NumberCase.count_iff k
  simp only [← h0, ← h1, ← h2]
  cases hn : NumberCase.number? k with
  | none => simp [realize?, hc, hn]
  | some n =>
    cases n <;> simp [realize?, hc, hn, hb, row_exact]


/-! ## Inverse interpretation in context

The inverse takes an actual word, its lexical stem and gender and the
event query. It does not take a count. It can recover the number column,
but cannot distinguish three individuals from four. -/

def readings (req : Query) (f : Fact) (marks : List Mark) (stem : String)
    (g : Paradigm.Gender) (word : String) : List Paradigm.Cell :=
  (Paradigm.analyze stem g word).filter (fun cell => case? req f marks == some cell.1)

-- connects: Panini.Batch.B014 | Panini.Grammar.Paradigm | inverse | A contextual reading in the selected number column exists precisely when the forward calculation actually generates the word.
theorem inverse (stem : String) (g : Paradigm.Gender) (k : Nat) (w : String) :
    (∃ out, realize? query fact ms (.ordinary stem g) k = some out ∧ w ∈ out.forms) ↔
      ∃ n, NumberCase.number? k = some n ∧
        (.abl, n) ∈ readings query fact ms stem g w := by
  simp only [output_iff, readings, List.mem_filter, beq_iff_eq]
  cases hb : Retroflex.base? stem <;> cases hn : NumberCase.number? k <;>
    simp [Paradigm.analyze, hb, Paradigm.mem_search_iff, and_assoc, and_left_comm, and_comm]

-- connects: Panini.Grammar.Paradigm | Panini.Integration.NumberCase | recover_number | The semantic source removes every competing analysis, including the dative and instrumental in the dual, without a count supplied to the inverse.
theorem recover_number {req : Query} {f : Fact} {marks : List Mark}
    {stem w : String} {g : Paradigm.Gender} {k : Nat} {out : Output}
    (h : realize? req f marks (.ordinary stem g) k = some out) (hw : w ∈ out.forms) :
    NumberCase.number? k = some out.number ∧
    readings req f marks stem g w = [(.abl, out.number)] := by
  obtain ⟨hc, n, b, hn, hb, rfl⟩ := (output_iff marks req f stem g k out).mp h
  refine ⟨hn, ?_⟩
  change w ∈ Paradigm.forms b g .abl n at hw
  rw [readings, Paradigm.analyze_exact hb hw]
  simp only [hc]
  cases g <;> cases n <;> rfl

/-! ## Holding the fact fixed and changing the verb

Keep the same two participants and the same desire. In one construal
the first is restrained, in the other the first longs for the second.
Neither relation is already conveyed. -/

inductive Construal where
  | restraint | longing
  deriving DecidableEq, Repr

def desire (e actor goal : Nat) : Fact := ⟨.action e, actor, .wants, goal⟩

def wishRows (e actor goal : Nat) : Construal → Roles.Choices
  | .restraint => fun _ =>
      (case? ⟨e, .prevent, actor, goal⟩ (desire e actor goal) []).toList
  | .longing => Roles.edgeRows ⟨e, .sprh, actor⟩ (desire e actor goal) goal

-- coverage: 1.4.36 | same_desire | Under spṛh with the intended endpoint reading, the same desire link that gave an apādāna now gives a sampradāna.
-- coverage: 2.3.13 | same_desire | The unexpressed intended endpoint in this spṛh reading takes just the dative.
-- connects: Panini.Batch.B014 | Panini.Grammar.Roles | same_desire | Changing the governing verb switches the row while preserving the exact endpoints, relation and action identifier.
theorem same_desire (n : B026.Count) :
    wishRows i p q .restraint n = [.abl] ∧
    wishRows i p q .longing n = [.dat] := by
  constructor
  · have h : case? ⟨i, .prevent, p, q⟩ (desire i p q) [] = some .abl := by
      rw [desire, prevention]
      simp [Free]
    rw [wishRows, h]
    rfl
  · apply (Roles.edge_rows_iff _ _ _ _).2.mpr
    exact (B014.longing i (.action i) p p q q).1.mpr ⟨rfl, rfl, rfl⟩

def wishWords (e actor goal : Nat) (mode : Construal) (base : String)
    (gender : Paradigm.Gender) (n : B063.Count) : List String :=
  (wishRows e actor goal mode (Roles.nominalCount n)).flatMap
    fun c => Paradigm.forms base gender c n

-- connects: Panini.Grammar.Roles | Panini.Grammar.Paradigm | shared_word | The dative and source cells with the same number share a spelling exactly in the dual and plural.
theorem shared_word (b : String) (gender : Paradigm.Gender) (n : B063.Count) :
    (∃ w ∈ wishWords i p q .restraint b gender n,
      w ∈ wishWords i p q .longing b gender n) ↔ n = .du ∨ n = .pl := by
  obtain ⟨ha, hd⟩ := same_desire i p q (Roles.nominalCount n)
  simp only [wishWords, ha, hd, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Paradigm.syncretism_iff]
  cases gender <;> cases n <;> decide

-- connects: Panini.Grammar.Roles | Panini.Integration.NumberCase | shared_name | The same ambiguity is already present in the two technical citations at all counts above one.
theorem shared_name (k : Nat) :
    (∃ s, (.abl, s) ∈ Roles.citations (wishRows i p q .restraint) k ∧
      (.dat, s) ∈ Roles.citations (wishRows i p q .longing) k) ↔ 2 ≤ k := by
  have cols : 2 ≤ k ↔ NumberCase.number? k = some .du ∨ NumberCase.number? k = some .pl := by
    rw [(NumberCase.count_iff k).2.2.1, (NumberCase.count_iff k).2.2.2]
    omega
  rw [cols]
  cases h : NumberCase.number? k with
  | none => simp [Roles.citations, h]
  | some n =>
    obtain ⟨ha, hd⟩ := same_desire i p q (Roles.nominalCount n)
    simp only [Roles.citations, h, ha, hd]
    cases n <;> simp [B063.sup]


/-! ## Concrete checks at pause

The examples use the reference noun alone. In particular the plural
barley example displays -ebhyaḥ before external sandhi. -/

def exampleForms (sense : Sense) (fact : Fact) (stem : String)
    (gender : Paradigm.Gender) (k : Nat) : List String :=
  ((realize? ⟨1, sense, 2, 3⟩ fact [] (.ordinary stem gender) k).map Output.forms).getD []

theorem five_domains :
    exampleForms .separation (motion 1 2 3 5 7 5 5) "grāma" .masc 1 =
      ["grāmāt", "grāmād"] ∧
    exampleForms (.hazard .fear) ⟨.action 1, 3, .threatens, 2⟩ "cora" .masc 3 =
      ["corebhyaḥ"] ∧
    exampleForms (.hazard .protect) ⟨.action 1, 3, .threatens, 2⟩ "cora" .masc 2 =
      ["corābhyām"] ∧
    exampleForms (.endure true) ⟨.action 1, 2, .experiences false, 3⟩ "adhyayana" .neuter 1 =
      ["adhyayanāt", "adhyayanād"] ∧
    exampleForms .prevent (desire 1 2 3) "yava" .masc 8 = ["yavebhyaḥ"] ∧
    exampleForms .conceal ⟨.action 1, 3, .observes true true, 2⟩ "upādhyāya" .masc 1 =
      ["upādhyāyāt", "upādhyāyād"] := by decide +kernel

theorem no_spurious_case :
    exampleForms .separation (motion 1 2 3 5 7 5 7) "grāma" .masc 1 = [] ∧
    exampleForms (.hazard .fear) ⟨.action 1, 3, .locatedAt, 2⟩ "araṇya" .neuter 1 = [] ∧
    exampleForms (.endure true) ⟨.action 1, 2, .defeats, 3⟩ "asura" .masc 3 = [] ∧
    exampleForms .prevent ⟨.noun 1, 2, .wants, 3⟩ "yava" .masc 8 = [] ∧
    exampleForms .prevent (desire 2 2 3) "yava" .masc 8 = [] ∧
    exampleForms .prevent (desire 1 2 3) "yava" .masc 0 = [] ∧
    exampleForms .conceal ⟨.action 1, 3, .observes false false, 2⟩ "upādhyāya" .masc 1 = [] := by
  decide +kernel

theorem witness_filters :
    let req := Query.mk 1 .prevent 2 3
    let f := desire 1 2 3
    let s := source 1 3
    let alt := extend ⟨1, 3, .karman⟩
    let unrelated : List Mark := [⟨s, .sup⟩, ⟨alt, .ting⟩, ⟨source 2 3, .compound⟩]
    case? req f unrelated = some .abl ∧
    case? req f (⟨s, .compound⟩ :: unrelated) = none ∧
    Paradigm.analyze "yava" .masc "yavebhyaḥ" = [(.dat, .pl), (.abl, .pl)] ∧
    readings req f unrelated "yava" .masc "yavebhyaḥ" = [(.abl, .pl)] ∧
    readings req f (⟨s, .compound⟩ :: unrelated) "yava" .masc "yavebhyaḥ" = [] := by
  decide +kernel

end Panini.Derivation.CaseDomains
