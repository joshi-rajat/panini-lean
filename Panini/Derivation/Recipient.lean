import Panini.Derivation.CaseRealization
import Panini.Batch.B008

/-!
# A source, an intended recipient and an object in one nominal paradigm

For a given analysis, can the proposed group be named in a single
dependent expression? Require positive evidence for *every* individual.
Repeated mentions do not increase the count. An action may have other
dependents. The query concerns just one common relation of this group,
still unexpressed in the sense of 2.3.1, with no competing constructions.
In particular there is no passive marker expressing this object.

The input specifies the pivot, action attachment, lexical senses,
speaker's intention and which individuals a noun is meant to name.
We assume a valid ordinary masculine or neuter short-a nominal, as in
Grammar.Paradigm, with both permitted stops at pause. The morphological
guard checks spelling only. A separate singular procedure handles hotṛ.
A failed query makes no claim about the cases licensed by other analyses.

The event tests follow the Kāśikā and Nyāsa on the individual rules
linked below. We extend the earlier Roles interface to unexpressed
nonspatial sources directly by 2.3.28. B025.placeCases has a narrower
spatial input. No fictitious point of departure is required here.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.13.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.28.htm
-/

namespace Panini.Derivation.Recipient

open Batch Grammar Integration
open B063 (Case Count)
open Paradigm (Cell Gender)

/-- Direct exchanges between distinct speakers. IDs identify the first
utterance and the one answered. Times and each local control graph are
given separately. The response is a promise or ritual encouragement. -/
structure Exchange where
  prior : B015.Scene
  later : B015.Scene
  utterance : Nat
  repliesTo : Nat
  start : Nat
  answer : Nat
  speaker : Nat
  act : B015.Initiation
  reply : B015.Answer
  particle : String

inductive Reading where
  | event (e : B014.Event Nat) (fs : List (B014.Fact Nat))
  | dialogue (d : Exchange)

def Reading.role : Reading → B014.Role
  | .event e _ => B014.designation e.verb
  | .dialogue _ => .sampradana

def Reading.hit (q : Reading) (x : Nat) : Bool :=
  match q with
  | .event e fs => decide ((x, q.role) ∈ B014.resolve e fs)
  | .dialogue d =>
    decide (d.utterance = d.repliesTo ∧ d.speaker ≠ x ∧
      B015.baseAgent d.later d.speaker = some .kartr ∧
      B015.priorRole d.prior d.start d.answer x d.act d.reply d.particle = some .sampradana)

def row : B014.Role → Case
  | .apadana => .abl
  | .sampradana => .dat
  | .karman => .acc

def rows : B014.Role → List Case
  | .apadana => [.abl]
  | .sampradana => (B024.roleCases .sampradana .plain).map Roles.localRow
  | .karman => (B024.roleCases .karman .plain).map Roles.localRow

theorem rows_eq (r : B014.Role) : rows r = [row r] := by cases r <;> rfl

def size (xs : List Nat) : Nat := xs.eraseDups.length

def choice (q : Reading) (xs : List Nat) : Roles.Choices :=
  CaseRealization.fixed (if xs.all q.hit then rows q.role else [])

def realize (q : Reading) (xs : List Nat) (stem : String) (g : Gender) :
    List (Cell × String) :=
  CaseRealization.generate (choice q xs) stem g (size xs)

def spell (q : Reading) (xs : List Nat) (stem : String) (g : Gender) : List String :=
  (realize q xs stem g).map Prod.snd

def infer (q : Reading) (xs : List Nat) (stem : String) (g : Gender) (w : String) :
    List Cell :=
  (CaseRealization.analyze (choice q xs) stem g w).filter fun cn =>
    decide (NumberCase.number? (size xs) = some cn.2)

-- connects: Panini.Batch.B014 | Panini.Batch.B024 | role_iff | The ordinary object and recipient rows apply only after testing the whole group.
-- coverage: 2.3.28 | role_iff | An unexpressed apādāna receives the fifth case for every positively evidenced member.
-- coverage: 2.3.13 | role_iff | An unexpressed sampradāna receives the fourth case under the same group test.
-- coverage: 2.3.2 | role_iff | Ordinary unexpressed karman has the second case in this fragment.
theorem role_iff (q : Reading) (xs : List Nat) (n : B026.Count) (c : Case) :
    c ∈ choice q xs n ↔ (∀ x ∈ xs, q.hit x = true) ∧ c = row q.role := by
  unfold choice CaseRealization.fixed
  rw [rows_eq, ← List.all_eq_true]
  cases xs.all q.hit <;> simp

-- connects: Panini.Derivation.CaseRealization | Panini.Integration.NumberCase | infer_iff | Search all cells then require the number independently computed from the distinct referents.
theorem infer_iff (q : Reading) (xs : List Nat) (stem w : String) (g : Gender)
    (c : Case) (n : Count) :
    (c,n) ∈ infer q xs stem g w ↔ ((c,n),w) ∈ realize q xs stem g := by
  simp [infer, realize, CaseRealization.generate_iff, and_comm]

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B014 | spell_iff | Both possible pause spellings remain available wherever source case requires them.
theorem spell_iff (q : Reading) (xs : List Nat) {stem b : String}
    (hb : Retroflex.base? stem = some b) (g : Gender) (w : String) :
    w ∈ spell q xs stem g ↔ (∀ x ∈ xs, q.hit x = true) ∧
      ∃ n, NumberCase.number? (size xs) = some n ∧ w ∈ Paradigm.forms b g (row q.role) n := by
  simp only [spell, List.mem_map, Prod.exists, realize,
    CaseRealization.generate_iff, CaseRealization.mem_analyze,
    Paradigm.analyze, hb, Paradigm.mem_search_iff, role_iff]
  constructor
  · rintro ⟨_, n, _, ⟨hn, hw, hx, rfl⟩, rfl⟩
    exact ⟨hx, n, hn, hw⟩
  · rintro ⟨hx, n, hn, hw⟩
    exact ⟨_, n, w, ⟨hn, hw, hx, rfl⟩, rfl⟩

theorem failure (q : Reading) (xs : List Nat) (stem : String) (g : Gender) :
    spell q xs stem g = [] ↔ Retroflex.base? stem = none ∨ size xs = 0 ∨
      ∃ x ∈ xs, q.hit x = false := by
  cases hb : Retroflex.base? stem with
  | none => simp [spell, realize, CaseRealization.generate, hb]
  | some b =>
    rw [List.eq_nil_iff_forall_not_mem]
    cases hn : NumberCase.number? (size xs) with
    | none =>
      have hz : NumberCase.number? 0 = none := rfl
      simp [spell_iff q xs hb, (NumberCase.count_iff _).1.mp hn, hz]
    | some n =>
      have nz : size xs ≠ 0 := by
        intro h
        rw [h] at hn
        contradiction
      simp only [spell_iff q xs hb, hn, Option.some.injEq, exists_eq_left']
      constructor
      · intro h
        right
        right
        apply Classical.byContradiction
        intro hx
        have all : ∀ x ∈ xs, q.hit x = true := by
          intro x he
          cases hhit : q.hit x
          · exact (hx ⟨x, he, hhit⟩).elim
          · rfl
        exact h _ ⟨all, Paradigm.form_mem b g _ n⟩
      · rintro (h | hz | ⟨x, he, hx⟩)
        · contradiction
        · contradiction
        · exact fun _ h => by simpa [hx] using h.1 x he

/-! ## Which distinctions are audible? -/

private theorem cells (g : Gender) (r s : B014.Role) (n m : Count) :
    (row s, m) ∈ Paradigm.readings g (row r) n ↔
      m = n ∧ (r = s ∨ (n ≠ .sg ∧ r ≠ .karman ∧ s ≠ .karman)) := by
  cases g <;> cases r <;> cases s <;> cases n <;> cases m <;> decide

/-- Given a spelling produced for any one of the three roles, test
another analysis of the same stem, even with a different candidate group.
Only a switch between non-singular recipient and source can be inaudible.
The number is always recoverable in this three-row subsystem. -/
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B014 | hearing | Recover role up to the dative and ablative merger and recover the number without supplying it to the analyzer.
theorem hearing (q : Reading) (xs : List Nat) {stem b w : String}
    (hb : Retroflex.base? stem = some b) {g : Gender} {n : Count}
    (r : B014.Role) (hw : w ∈ Paradigm.forms b g (row r) n) :
    w ∈ spell q xs stem g ↔ (∀ x ∈ xs, q.hit x = true) ∧
      NumberCase.number? (size xs) = some n ∧
      (r = q.role ∨ (n ≠ .sg ∧ r ≠ .karman ∧ q.role ≠ .karman)) := by
  rw [spell_iff q xs hb]
  simp only [← Paradigm.mem_search_iff, Paradigm.search_exact hw, cells]
  constructor
  · rintro ⟨ha, _, hn, rfl, h⟩
    exact ⟨ha, hn, h⟩
  · rintro ⟨ha, hn, h⟩
    exact ⟨ha, n, hn, rfl, h⟩

-- connects: Panini.Batch.B014 | Panini.Grammar.Paradigm | singular | For either gender the observed singular uniquely identifies a role and requires an actual matching fact in the supplied collection.
theorem singular (e : B014.Event Nat) (fs : List (B014.Fact Nat)) (x : Nat)
    {stem b w : String} (hb : Retroflex.base? stem = some b) {g : Gender}
    (r : B014.Role) (hw : w ∈ Paradigm.forms b g (row r) .sg) :
    w ∈ spell (.event e fs) [x] stem g ↔ ∃ f ∈ fs, B014.assign e f = some (x,r) := by
  rw [hearing _ _ hb r hw]
  have one : NumberCase.number? (size [x]) = some .sg := rfl
  simp [one, Reading.hit, Reading.role, B014.resolve, List.mem_filterMap]
  constructor
  · rintro ⟨h, rfl⟩
    exact h
  · rintro ⟨f, hf, ha⟩
    have eq := ((B014.assign_iff _ _ _ _).mp ha).2.2
    exact ⟨⟨f, hf, by rw [eq]; exact ha⟩, eq.symm⟩

/-- Evidence is directed. The point of reference can be at either end.
An occurrence attached to a noun or a different action never suffices. -/
def evidence (fs : List (B014.Fact Nat)) (i x y : Nat) (rel : B014.Relation) : Prop :=
  ∃ f ∈ fs, f.head = .action i ∧ f.first = x ∧ f.second = y ∧ f.relation = rel

section Events

variable {stem b w : String} {g : Gender} (hb : Retroflex.base? stem = some b)
  (i p x : Nat) (fs : List (B014.Fact Nat))

include hb

/-!
The student is the pivot in regulated learning. In the next two
constructions it is the product or the thing first seen at its origin.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.29.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.30.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.31.htm
-/

-- coverage: 1.4.29 | teacher | The singular ablative needs an instructor of this student in a regulated study event.
theorem teacher (regulated : Bool) (hw : w ∈ Paradigm.forms b g .abl .sg) :
    w ∈ spell (.event ⟨i, .learn regulated, p⟩ fs) [x] stem g ↔
      regulated = true ∧ evidence fs i x p .instructs := by
  rw [singular _ _ _ hb .apadana hw]
  cases regulated
  · simp only [Bool.false_eq_true, false_and, iff_false, not_exists, not_and]
    intro f _
    rw [B014.assign_iff]
    cases f.relation <;> simp [B014.orientation]
  · simp only [true_and, evidence]
    apply exists_congr
    intro f
    rw [B014.assign_iff]
    cases f.relation <;> simp [B014.orientation, B014.designation, and_comm, and_left_comm]

-- coverage: 1.4.30 | born | Jan in the material-origin reading selects the source of this product.
-- coverage: 1.4.31 | born | Pra-bhū instead selects the first place of appearance.
theorem born (appearance : Bool) (hw : w ∈ Paradigm.forms b g .abl .sg) :
    w ∈ spell (.event ⟨i, if appearance then .praBhu else .jan, p⟩ fs) [x] stem g ↔
      evidence fs i x p (if appearance then .firstSiteOf else .materialOf) := by
  rw [singular _ _ _ hb .apadana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases appearance <;> cases f.relation <;>
    simp [B014.orientation, B014.designation, and_comm, and_left_comm]

/-!
For giving we take the prospective owner and the gift, as in the
Kāśikā's narrow dadāti reading. For pleasing, the stimulus is the pivot.
The remaining tests here distinguish an intended addressee and a lender
with money still outstanding, using simple loans measured in whole units.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.32.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.33.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.34.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.35.htm
-/

-- coverage: 1.4.32 | owner_or_experiencer | For giving the dative requires planned ownership of the particular gift.
-- coverage: 1.4.33 | owner_or_experiencer | With a pleasing stimulus the same spelling requires a liking relation to that stimulus.
theorem owner_or_experiencer (giving : Bool) (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.event ⟨i, if giving then .give else .please, p⟩ fs) [x] stem g ↔
      evidence fs i x p (if giving then .plannedOwnership else .likes) := by
  rw [singular _ _ _ hb .sampradana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases giving <;> cases f.relation <;>
    simp [B014.orientation, B014.designation, and_comm, and_left_comm]

-- coverage: 1.4.34 | communication | With ślāgh, hnu, sthā and śap the dative needs the intended audience of this act.
theorem communication (v : B014.DisclosureVerb) (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.event ⟨i, .disclose v, p⟩ fs) [x] stem g ↔
      evidence fs i p x (.informs true) := by
  rw [singular _ _ _ hb .sampradana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, B014.designation]
  rename_i intent
  cases intent <;> simp [B014.orientation, and_comm, and_left_comm]

def balance : B014.Relation → Nat
  | .lends principal repaid => principal - repaid
  | _ => 0

-- coverage: 1.4.35 | lender | Dhāri licenses the dative only if a positive balance remains on some matching loan.
theorem lender (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.event ⟨i, .dhari, p⟩ fs) [x] stem g ↔
      ∃ f ∈ fs, f.head = .action i ∧ f.first = x ∧ f.second = p ∧ 0 < balance f.relation := by
  rw [singular _ _ _ hb .sampradana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, B014.designation, balance]
  rename_i principal repaid
  have hbal : 0 < principal - repaid ↔ repaid < principal := by omega
  by_cases h : repaid < principal <;> simp [h, hbal, and_comm, and_left_comm]

/-!
We take spṛh in the ordinary desire reading without a competing
īpsitatama analysis. For 1.4.39 the semantic target is the person whose
fortune is examined, who need not be the person asking the question.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.39.htm
-/

-- coverage: 1.4.36 | longing | The desired thing receives dative, excluding a mere location of the desire.
theorem longing (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.event ⟨i, .sprh, p⟩ fs) [x] stem g ↔ evidence fs i p x .wants := by
  rw [singular _ _ _ hb .sampradana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, B014.designation]

-- coverage: 1.4.39 | divination | For rādh and īkṣ the dative identifies the subject of the fortune inquiry.
theorem divination (v : B014.InquiryVerb) (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.event ⟨i, .inquire v, p⟩ fs) [x] stem g ↔
      evidence fs i p x (.asksAbout true) := by
  rw [singular _ _ _ hb .sampradana hw]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, B014.designation]
  rename_i fortune
  cases fortune <;> simp [B014.orientation, and_comm, and_left_comm]

end Events

/-!
## Keeping the endpoint fixed

The lexical hostility reading requires actual anger directed at the
candidate. In the prefix test we vary only the attachment of a preverb.
See the Kāśikā's distinction between jealousy motivated by anger and
anxiety about a wife, and its examples with abhi.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.38.htm
-/

def anger (i p : Nat) (fs : List (B014.Fact Nat)) (v : B014.HostileVerb)
    (pre : Bool) : Reading := .event ⟨i, .hostile v pre, p⟩ fs

theorem anger_hit (i p : Nat) (fs : List (B014.Fact Nat)) (v : B014.HostileVerb)
    (pre : Bool) (x : Nat) :
    (anger i p fs v pre).hit x = true ↔ evidence fs i p x .resents := by
  simp only [anger, Reading.hit, decide_eq_true_eq, B014.resolve, List.mem_filterMap]
  apply exists_congr
  intro f
  rw [B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, Reading.role]

-- coverage: 1.4.37 | anger_effect | The anger target of four lexically specified verbs receives the dative outside the two prefixed exceptions.
-- coverage: 1.4.38 | anger_effect | For prefixed krudh and druh the same target must instead have an accusative spelling at every number.
-- connects: Panini.Batch.B014 | Panini.Grammar.Paradigm | anger_effect | No number or gender merger in the modeled paradigm erases the change induced by this prefix.
theorem anger_effect (i p : Nat) (fs : List (B014.Fact Nat)) (v : B014.HostileVerb)
    (pre : Bool) (xs : List Nat) {stem b dat acc : String} {g : Gender} {n : Count}
    (hb : Retroflex.base? stem = some b) (hn : NumberCase.number? (size xs) = some n)
    (hd : dat ∈ Paradigm.forms b g .dat n) (ha : acc ∈ Paradigm.forms b g .acc n) :
    let ws := spell (anger i p fs v pre) xs stem g
    let targets := ∀ x ∈ xs, evidence fs i p x .resents
    (dat ∈ ws ↔ targets ∧ (pre = false ∨ v = .irsya ∨ v = .asuya)) ∧
    (acc ∈ ws ↔ targets ∧ pre = true ∧ (v = .krudh ∨ v = .druh)) := by
  dsimp only
  rw [hearing _ _ hb .sampradana hd, hearing _ _ hb .karman ha]
  simp only [anger_hit, hn]
  cases pre <;> cases v <;> simp [anger, Reading.role, B014.designation]

/-- A different contrast. In the prevention analysis the pivot is the
one restrained and the same desired endpoint is the source from which it
is kept. We adopt B014's reading of īpsita for this comparison.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.27.htm -/
theorem same_wishes (i p : Nat) (fs : List (B014.Fact Nat)) (x : Nat) :
    (Reading.event ⟨i, .sprh, p⟩ fs).hit x =
    (Reading.event ⟨i, .prevent, p⟩ fs).hit x := by
  rw [Bool.eq_iff_iff]
  simp only [Reading.hit, Reading.role, B014.designation, decide_eq_true_eq,
    B014.resolve, List.mem_filterMap]
  apply exists_congr
  intro f
  rw [B014.assign_iff, B014.assign_iff]
  cases f.relation <;> simp [B014.orientation, B014.designation]

-- connects: Panini.Batch.B014 | Panini.Integration.NumberCase | ambiguity_iff | In the prevention and longing analyses the word alone can distinguish the role exactly for a single referent.
theorem ambiguity_iff (i p : Nat) (fs : List (B014.Fact Nat)) (xs : List Nat)
    {stem b w : String} {g : Gender} (hb : Retroflex.base? stem = some b)
    (hw : w ∈ spell (.event ⟨i, .sprh, p⟩ fs) xs stem g) :
    w ∈ spell (.event ⟨i, .prevent, p⟩ fs) xs stem g ↔ 2 ≤ size xs := by
  obtain ⟨hit, n, hn, hw⟩ := (spell_iff _ _ hb g w).mp hw
  rw [hearing _ _ hb .sampradana hw]
  simp only [same_wishes] at hit
  have distinct : n ≠ .sg ↔ 2 ≤ size xs := by
    cases n
    · have hs := (NumberCase.count_iff _).2.1.mp hn
      simp [hs]
    · have hd := (NumberCase.count_iff _).2.2.1.mp hn
      simp [hd]
    · have hp := (NumberCase.count_iff _).2.2.2.mp hn
      simp [show 2 ≤ size xs by omega]
  simp [hit, hn, distinct, Reading.role, B014.designation]
  exact fun _ => hit

/-!
## Recipient of a second utterance

The first speaker requests or recites independently, and another person
promises or responds with an encouraging recitation. We check the two
local graphs, chronology and explicit link. These are direct reply
scenes, with no overheard or indirect requests. We use IAST for the
preverbs, including ā after marker removal.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.40.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.41.htm
-/

def connected (d : Exchange) (x : Nat) : Prop :=
  d.utterance = d.repliesTo ∧ d.speaker ≠ x ∧
    (d.speaker ∈ d.later.participants ∧ ∀ y, (y, d.speaker) ∉ d.later.controls) ∧
    d.start < d.answer ∧ x ∈ d.prior.participants ∧ ∀ y, (y,x) ∉ d.prior.controls

def response (d : Exchange) : Prop :=
  match d.reply with
  | .shru => d.act = .request ∧ (d.particle = "prati" ∨ d.particle = "ā")
  | .gr => d.act = .recitation ∧ (d.particle = "anu" ∨ d.particle = "prati")

theorem dialogue_hit (d : Exchange) (x : Nat) :
    (Reading.dialogue d).hit x = true ↔ connected d x ∧ response d := by
  obtain ⟨s, t, u, j, a, b, y, k, r, p⟩ := d
  cases k <;> cases r <;>
    simp [Reading.hit, B015.independent_agent, B015.priorRole,
      connected, response, and_assoc]
  all_goals by_cases h : p = "prati" <;> simp [h]

-- connects: Panini.Batch.B015 | Panini.Grammar.Paradigm | promise | The dative form for one individual must be supported by the prior speaker's role in the linked request.
-- coverage: 1.4.40 | promise | The earlier independent requester is the dative recipient of a promise with prati or ā and śru.
theorem promise (d : Exchange) (x : Nat) {stem b w : String} {g : Gender}
    (hb : Retroflex.base? stem = some b) (hw : w ∈ Paradigm.forms b g .dat .sg) :
    w ∈ spell (.dialogue { d with reply := .shru }) [x] stem g ↔
      connected d x ∧ d.act = .request ∧ (d.particle = "prati" ∨ d.particle = "ā") := by
  rw [hearing _ _ hb .sampradana hw]
  have one : NumberCase.number? (size [x]) = some .sg := rfl
  simp [dialogue_hit, one, Reading.role, response, connected]

/-!
For the attested hotṛ example, take the singular dative citation through
marker analysis. The surviving e follows unchanged ṛ in this weak slot,
so the internal junction gives re. The adapter covers only this ending.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.110.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

def dativeR (base citation : String) : List String :=
  if citation = "ṅe" then
    let taught := [B008.Phone.c (.stop .velar .nasal), B008.oral .e]
    let output := B008.surface (.affix false true) taught
    (B176.decline (.vocalicR base) (.ngit .dat)).flatMap fun f =>
      if output = [B008.oral .e] ∧ f.ending = "e" ∧ f.last = "ṛ" ∧ f.aug = "" then
        (B126.junction true ⟨.internal, .nominal, some 0⟩ [] (.p .«ṛ») (.p .e) []).map
          fun tail => f.base ++ String.mk (tail.map fun a => B175.code a.radical)
      else []
  else []

-- connects: Panini.Batch.B008 | Panini.Batch.B126 | weak_dative | Removing initial ṅ of ṅe makes a vowel available to the internal yaṇ operation.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | weak_dative | The dative of the vocalic ṛ class changes ṛ to r before e.
-- coverage: 6.1.77 | weak_dative | Internal contact of ṛ with the surviving e of the singular dative.
theorem weak_dative (base citation : String) :
    dativeR base citation = if citation = "ṅe" then [base ++ "re"] else [] := by
  unfold dativeR
  split <;> rfl

def reciter (d : Exchange) (x : Nat) : List String :=
  if d.reply = .gr then
    (Roles.citations (choice (.dialogue d) [x]) (size [x])).flatMap fun pair =>
      dativeR "hot" pair.2
  else []

-- connects: Panini.Batch.B015 | Panini.Grammar.Roles | reciter_iff | Only an eligible preceding independent reciter can supply the dative citation realized as hotre.
-- coverage: 1.4.41 | reciter_iff | For a response with gṛṇāti, hotre requires anu or prati and the prior reciter in a linked exchange.
theorem reciter_iff (d : Exchange) (x : Nat) (w : String) :
    w ∈ reciter d x ↔ connected d x ∧ d.reply = .gr ∧ d.act = .recitation ∧
      (d.particle = "anu" ∨ d.particle = "prati") ∧ w = "hotre" := by
  have one : NumberCase.number? (size [x]) = some .sg := rfl
  have aux (q : Reading) (hq : q.role = .sampradana) :
      w ∈ (Roles.citations (choice q [x]) (size [x])).flatMap
        (fun pair => dativeR "hot" pair.2) ↔ q.hit x = true ∧ w = "hotre" := by
    cases hy : q.hit x <;>
      simp [Roles.citations, choice, CaseRealization.fixed, one, hq, rows_eq, row,
        hy, weak_dative, B063.sup]
  unfold reciter
  split
  · rename_i hr
    rw [aux _ rfl, dialogue_hit]
    simp [response, hr, and_assoc]
  · rename_i hr
    simp [hr]

/-! ## Controls with distractors -/

def lessons : List (B014.Fact Nat) :=
  [⟨.action 3, 5, .instructs, 1⟩,
   ⟨.action 4, 5, .plannedOwnership, 8⟩,
   ⟨.noun 3, 6, .instructs, 1⟩,
   ⟨.action 3, 6, .instructs, 2⟩,
   ⟨.action 4, 6, .plannedOwnership, 9⟩]

theorem teacher_and_gift :
    let study := Reading.event ⟨3, .learn true, 1⟩ lessons
    let gift := Reading.event ⟨4, .give, 8⟩ lessons
    spell study [5,5] "upādhyāya" .masc = ["upādhyāyāt", "upādhyāyād"] ∧
    spell gift [5] "upādhyāya" .masc = ["upādhyāyāya"] ∧
    spell study [5,6] "upādhyāya" .masc = [] ∧
    spell gift [6] "upādhyāya" .masc = [] ∧
    spell (.event ⟨3, .learn false, 1⟩ lessons) [5] "upādhyāya" .masc = [] ∧
    spell study [] "upādhyāya" .masc = [] := by decide

theorem same_form :
    let fs : List (B014.Fact Nat) :=
      [⟨.action 3, 2, .wants, 4⟩, ⟨.action 3, 2, .wants, 5⟩,
       ⟨.action 3, 2, .wants, 6⟩, ⟨.action 3, 2, .locatedAt, 7⟩]
    let wish := Reading.event ⟨3, .sprh, 2⟩ fs
    let bar := Reading.event ⟨3, .prevent, 2⟩ fs
    spell wish [4,5,4] "phala" .neuter = ["phalābhyām"] ∧
    spell bar [4,5] "phala" .neuter = ["phalābhyām"] ∧
    spell wish [4,5,6] "phala" .neuter = ["phalebhyaḥ"] ∧
    spell bar [4,5,6] "phala" .neuter = ["phalebhyaḥ"] ∧
    spell wish [7] "vana" .neuter = [] ∧
    infer wish [4,5] "phala" .neuter "phalābhyām" = [(.dat,.du)] ∧
    infer bar [4,5] "phala" .neuter "phalābhyām" = [(.abl,.du)] ∧
    infer wish [4] "phala" .neuter "phalābhyām" = [] := by decide +kernel

theorem anger_and_loan :
    let fs : List (B014.Fact Nat) :=
      [⟨.action 8, 2, .resents, 3⟩, ⟨.action 9, 3, .lends 100 90, 2⟩,
       ⟨.action 9, 4, .lends 100 100, 2⟩]
    spell (anger 8 2 fs .krudh false) [3] "devadatta" .masc = ["devadattāya"] ∧
    spell (anger 8 2 fs .krudh true) [3] "devadatta" .masc = ["devadattam"] ∧
    spell (.event ⟨9, .dhari, 2⟩ fs) [3] "devadatta" .masc = ["devadattāya"] ∧
    spell (.event ⟨9, .dhari, 2⟩ fs) [4] "yajñadatta" .masc = [] := by decide

def exchange : Exchange :=
  { prior := { participants := [2,3], controls := [(2,3)] }
    later := { participants := [4,5], controls := [(4,5)] }
    utterance := 8, repliesTo := 8, start := 20, answer := 21, speaker := 4
    act := .recitation, reply := .gr, particle := "anu" }

theorem exchanges :
    reciter exchange 2 = ["hotre"] ∧ reciter exchange 3 = [] ∧
    reciter { exchange with particle := "prati" } 2 = ["hotre"] ∧
    reciter { exchange with particle := "ā" } 2 = [] ∧
    reciter { exchange with speaker := 5 } 2 = [] ∧
    reciter { exchange with repliesTo := 7 } 2 = [] ∧
    reciter { exchange with answer := 20 } 2 = [] ∧
    reciter { exchange with reply := .shru } 2 = [] ∧
    spell (.dialogue { exchange with act := .request, reply := .shru, particle := "ā" })
      [2] "devadatta" .masc = ["devadattāya"] ∧
    spell (.dialogue { exchange with act := .request, reply := .shru })
      [2] "devadatta" .masc = [] := by decide

end Panini.Derivation.Recipient
