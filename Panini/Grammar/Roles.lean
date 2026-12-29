import Panini.Batch.B015
import Panini.Batch.B024
import Panini.Batch.B026
import Panini.Batch.B061
import Panini.Integration.NumberCase
import Panini.Integration.Direct

/-!
# From a participant in an action to an inflected noun

We query a separately mentioned, non-vocative noun with exactly one
relation at issue. If another exponent expresses that relation, we assume
only the stem's intrinsic content remains. We then ask B026 for the case.
An absent role, an unsupported construction or a failed analysis does not
by itself license the nominative. See the contrast between kaṭaṃ karoti
and kriyate kaṭaḥ in the Kāśikā on 2.3.1 and the Laghu on 2.3.2.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm

The input supplies the event analysis, participant identities, construal
and count. We compute local choices, without parsing sentences or checking
whether a given noun fits a verb's meaning. All rows retain their original
sup citations. Only a unique direct case of an ordinary neuter short-a
count noun enters Direct's spelling procedure, with Fruit's input guard.
-/

namespace Panini.Grammar.Roles

open Panini.Batch Panini.Integration

abbrev Choices := B026.Count → List B063.Case

def localRow : B024.Vibhakti → B063.Case
  | .acc => .acc
  | .ins => .instr
  | .dat => .dat
  | .abl => .abl
  | .loc => .loc

def nominalRow : B026.Vibhakti → B063.Case
  | .nom => .nom
  | .acc => .acc
  | .ins => .instr
  | .dat => .dat
  | .abl => .abl
  | .gen => .gen
  | .loc => .loc

/-- The fallback is restricted to a *known* role whose relation has
already been expressed. B024's full list of alternatives survives otherwise. -/
def rows (marks : List B024.Mark) (slot : B024.Slot) (use : B024.ObjectUse) : Choices :=
  fun n =>
    if B024.expressed marks slot then
      (B026.nominal [.stem, .gender, .number] n).toList.map fun w => nominalRow w.ending.row
    else (B024.assign marks slot use).map localRow

-- coverage: 2.3.1 | nominative_iff | Test the same event, participant and role with a non-sup exponent on an independent noun.
-- coverage: 2.3.46 | nominative_iff | Only intrinsic nominal content remains here after the one relation is expressed elsewhere.
-- connects: Panini.Batch.B024 | Panini.Batch.B026 | nominative_iff | Expressing a known relation suppresses its local case and leaves the first case for this bare nominal.
theorem nominative_iff (marks : List B024.Mark) (slot : B024.Slot)
    (use : B024.ObjectUse) (n : B026.Count) :
    .nom ∈ rows marks slot use n ↔
      ∃ m ∈ marks, m.slot = slot ∧ m.via ≠ .sup := by
  rw [← B024.expressed_iff]
  unfold rows
  cases h : B024.expressed marks slot with
  | true => exact ⟨fun _ => rfl, fun _ => List.mem_cons_self⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map, iff_false]
    rintro ⟨r, _, hr⟩
    cases r <;> contradiction

-- coverage: 2.3.2 | accusative_iff | Among the modeled object uses only an unexpressed object outside purposive ellipsis admits the accusative.
-- connects: Panini.Batch.B024 | Panini.Batch.B026 | accusative_iff | The nominal branch never reintroduces a suppressed accusative.
theorem accusative_iff (marks : List B024.Mark) (e x : Nat) (use : B024.ObjectUse)
    (n : B026.Count) :
    .acc ∈ rows marks ⟨e, x, .karman⟩ use n ↔
      B024.expressed marks ⟨e, x, .karman⟩ = false ∧ use ≠ .subordinate true false := by
  rw [← B024.object_accusative_iff]
  unfold rows
  split
  · rename_i h
    simp [B024.assign, h, B026.nominal, B026.links, B026.inflect, nominalRow]
  · rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, eq⟩
      cases a <;> first | contradiction | exact ha
    · intro h
      exact ⟨.acc, h, rfl⟩

theorem ordinary_object (marks : List B024.Mark) (e x : Nat) (n : B026.Count) :
    rows marks ⟨e, x, .karman⟩ .plain n =
      [if B024.expressed marks ⟨e, x, .karman⟩ then .nom else .acc] := by
  cases h : B024.expressed marks ⟨e, x, .karman⟩ <;>
    simp only [rows, B024.assign, h] <;> rfl

/-! ## Active target of a lexical relation

We use B014's analyzed edge, which can change role with a prefix. The
queried target is unexpressed and has no special object construction.
The source role is deliberately outside this interface to B024.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.38.htm .
-/

def edgeRows (event : B014.Event Nat) (fact : B014.Fact Nat) (x : Nat) : Choices :=
  fun n =>
    match B014.assign event fact with
    | some (q, .karman) =>
      if q = x then rows [] ⟨event.token, q, .karman⟩ .plain n else []
    | some (q, .sampradana) =>
      if q = x then rows [] ⟨event.token, q, .sampradana⟩ .plain n else []
    | _ => []

-- coverage: 2.3.13 | edge_rows_iff | A successful unexpressed recipient designation gives the dative for the designated participant.
-- connects: Panini.Batch.B014 | Panini.Batch.B024 | edge_rows_iff | Resolve a semantic edge before assigning accusative or dative to the target.
theorem edge_rows_iff (event : B014.Event Nat) (fact : B014.Fact Nat) (x : Nat)
    (n : B026.Count) :
    (edgeRows event fact x n = [.acc] ↔ B014.assign event fact = some (x, .karman)) ∧
    (edgeRows event fact x n = [.dat] ↔ B014.assign event fact = some (x, .sampradana)) := by
  unfold edgeRows
  cases B014.assign event fact with
  | none => simp
  | some p =>
    obtain ⟨q, r⟩ := p
    by_cases h : q = x <;> cases r <;>
      simp [h, rows, B024.assign, B024.expressed, B024.roleCases, B024.objectCases,
        B024.optionalDative, localRow]

-- coverage: 1.4.37 | hostility | A matching anger target has dative outside the two prefixed exceptions in the four-root sample.
-- coverage: 1.4.38 | hostility | A prefix on krudh or druh changes the matching target to an object and thus accusative here.
-- connects: Panini.Batch.B014 | Panini.Batch.B024 | hostility | Both lexical branches are checked with the same action token, pivot and endpoint.
theorem hostility (e a x : Nat) (v : B014.HostileVerb) (pre : Bool)
    (fact : B014.Fact Nat) (n : B026.Count) :
    let q := edgeRows ⟨e, .hostile v pre, a⟩ fact x n
    let hit := fact.head = .action e ∧ fact.relation = .resents ∧
      fact.first = a ∧ fact.second = x
    (q = [.acc] ↔ hit ∧ pre = true ∧ (v = .krudh ∨ v = .druh)) ∧
    (q = [.dat] ↔ hit ∧ (pre = false ∨ v = .irsya ∨ v = .asuya)) := by
  obtain ⟨g, p, rel, y⟩ := fact
  simp only [(edge_rows_iff _ _ _ _).1, (edge_rows_iff _ _ _ _).2, B014.prefixedException,
    B014.directedAnger, and_assoc, and_self]

/-! ## A single finite predicate

Active and passive here specify whether the finite ending expresses
the agent or the object. We check that reading with B061 before marking
the corresponding occurrence in B024. A process reading is outside this
two-way contrast. No choice of verbal pada or surface verb is inferred.
See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm .
-/

inductive Voice where
  | active | passive
  deriving DecidableEq, Repr

def Voice.denotes : Voice → B061.Role
  | .active => .agent
  | .passive => .object

def finiteMark? (u : B061.Use) (e actor : Nat) (v : Voice) : Option B024.Mark :=
  if v.denotes ∈ B061.readings u .lakara then
    match v with
    | .active => some ⟨⟨e, actor, .kartr⟩, .ting⟩
    | .passive => u.objectId.map fun x => ⟨⟨e, x, .karman⟩, .ting⟩
  else none

-- coverage: 3.4.69 | finite_mark_iff | A finite agent reading is available. The competing object reading requires a transitive use.
-- connects: Panini.Batch.B061 | Panini.Batch.B024 | finite_mark_iff | Only a licensed finite reading supplies a mark of expression. The process reading is excluded.
theorem finite_mark_iff (u : B061.Use) (e a : Nat) (v : Voice) :
    (finiteMark? u e a v).isSome = true ↔ v = .active ∨ u.objectId.isSome = true := by
  cases v <;> simp [finiteMark?, B061.lakaraReadings, Voice.denotes]
  cases u.objectId <;> simp

def finiteRows (u : B061.Use) (e actor : Nat) (v : Voice) (x : Nat)
    (r : B024.Role) : Choices :=
  fun n =>
    match finiteMark? u e actor v with
    | none => []
    | some m => rows [m] ⟨e, x, r⟩ .plain n

def Voice.objectCase : Voice → B160.Direct
  | .active => .acc
  | .passive => .nom

-- connects: Panini.Batch.B061 | Panini.Batch.B026 | finite_object | Changing just the finite reading changes the object row from second to first.
theorem finite_object (u : B061.Use) (e a x : Nat) (hx : u.objectId = some x)
    (v : Voice) (n : B026.Count) :
    finiteRows u e a v x .karman n = [NumberCase.directCase v.objectCase] := by
  cases v <;> simp [finiteRows, finiteMark?, Voice.denotes, B061.lakaraReadings, hx,
    ordinary_object, B024.expressed, Voice.objectCase, NumberCase.directCase]

/-- The control graph is supplied for the same event. We only query the
participant identified by the caller as the agent. -/
def agentRows (u : B061.Use) (e a : Nat) (s : B015.Scene) (v : Voice) : Choices :=
  if B015.baseAgent s a = some .kartr then finiteRows u e a v a .kartr
  else fun _ => []

-- coverage: 1.4.54 | agent_rows | Only a participant without an incoming control edge qualifies as the agent in the supplied graph.
-- coverage: 2.3.18 | agent_rows | An unexpressed agent of a transitive passive takes instrumental in this ordinary construction.
-- connects: Panini.Batch.B015 | Panini.Batch.B024 | agent_rows | Pass independent agents through the expression test, retaining passive instrumental.
theorem agent_rows (u : B061.Use) (e a x : Nat) (s : B015.Scene) (hx : u.objectId = some x)
    (v : Voice) (n : B026.Count) :
    agentRows u e a s v n = [if v = .active then .nom else .instr] ↔
      a ∈ s.participants ∧ ∀ y, (y, a) ∉ s.controls := by
  unfold agentRows
  rw [← B015.independent_agent]
  split
  · rename_i h
    cases v <;> simp [h, finiteRows, finiteMark?, Voice.denotes, B061.lakaraReadings, hx,
      rows, B024.expressed, B024.assign, B024.roleCases, localRow, B026.nominal,
      B026.links, B026.inflect, nominalRow]
  · rename_i h
    simp [h]

/-! ## From goals to object status

We restrict the event inventory to simple eating and seeing, with an
ordinary direct object. We test one candidate at a time. Ties and the
choice of an object for a more complex passive are left open. B015 treats
rank zero as undesired, and tests for the verb's characteristic effect.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
-/

inductive Action where
  | eat | see
  deriving DecidableEq, Repr

def Action.event : Action → B015.Event
  | .eat => .eat
  | .see => .see

def Action.transitive (x : Nat) : Action → B061.Use
  | .eat => ⟨"ad", some x, .ingestion, false⟩
  | .see => ⟨"dṛś", some x, .other, false⟩

structure Target where
  token : Nat
  action : Action
  scene : B015.Pursuit
  candidate : Nat

def Target.Eligible (t : Target) : Prop :=
  let f := t.scene
  let x := t.candidate
  let rank := f.wish f.actor
  x ∈ f.affected ∧
    ((0 < rank x ∧ ∀ y ∈ f.affected, rank y ≤ rank x) ∨
     (rank x = 0 ∧ f.effect x = B015.normalEffect t.action.event))

-- coverage: 1.4.49 | eligible_iff | An affected participant with a positive intention rank qualifies exactly when maximal for this actor.
-- coverage: 1.4.50 | eligible_iff | An affected participant of rank zero must undergo the normal effect of eating or seeing.
theorem eligible_iff (t : Target) :
    B015.direct t.action.event t.scene t.candidate = some .karman ↔ t.Eligible := by
  by_cases h : 0 < t.scene.wish t.scene.actor t.candidate
  · rw [B015.intended_object _ _ _ h]
    simp [Target.Eligible, h, Nat.ne_of_gt h]
  · have hz : t.scene.wish t.scene.actor t.candidate = 0 := by omega
    rw [B015.unintended_object _ _ _ hz]
    simp [Target.Eligible, hz]

def objectRows (t : Target) (v : Voice) : Choices :=
  if B015.direct t.action.event t.scene t.candidate = some .karman then
    finiteRows (t.action.transitive t.candidate) t.token t.scene.actor v t.candidate .karman
  else fun _ => []

-- connects: Panini.Batch.B015 | Panini.Batch.B061 | object_rows_iff | Both finite readings require a successful semantic object analysis before case assignment.
theorem object_rows_iff (t : Target) (v : Voice) (n : B026.Count) :
    objectRows t v n = [NumberCase.directCase v.objectCase] ↔ t.Eligible := by
  unfold objectRows
  rw [← eligible_iff]
  split
  · rename_i h
    exact iff_of_true (finite_object _ _ _ _ (by cases t.action <;> rfl) _ _) h
  · rename_i h
    simp [h]

theorem not_eligible (t : Target) (v : Voice) (h : ¬t.Eligible) (n : B026.Count) :
    objectRows t v n = [] := by
  rw [objectRows, if_neg (mt (eligible_iff t).mp h)]

/-! ## Choosing a number and retaining the derivation

The table interface returns every case and its citation even when no
spelling procedure is available. We decline to choose a single history
for several competing cases.
-/

def nominalCount : B063.Count → B026.Count
  | .sg => .singular
  | .du => .dual
  | .pl => .plural

def citations (q : Choices) (k : Nat) : List (B063.Case × String) :=
  match NumberCase.number? k with
  | none => []
  | some n => (q (nominalCount n)).map fun c => (c, B063.sup c n)

-- coverage: 4.1.2 | mem_citations | Each selected case receives the corresponding sup citation at the supplied ordinary count.
-- connects: Panini.Batch.B026 | Panini.Integration.NumberCase | mem_citations | Retain exactly the available rows and the independently predicted affix for each.
theorem mem_citations (q : Choices) (k : Nat) (c : B063.Case) (x : String) :
    (c, x) ∈ citations q k ↔
      NumberCase.predict? c k = some x ∧
      ∃ n, NumberCase.number? k = some n ∧ c ∈ q (nominalCount n) := by
  rw [NumberCase.predict_eq]
  cases h : NumberCase.number? k <;> simp [citations, h, and_assoc]
  constructor
  · rintro ⟨_, ha, rfl, hx⟩
    exact ⟨hx, ha⟩
  · rintro ⟨hx, ha⟩
    exact ⟨c, ha, rfl, hx⟩

def onlyDirect? : List B063.Case → Option B160.Direct
  | [.nom] => some .nom
  | [.acc] => some .acc
  | _ => none

theorem onlyDirect_iff (cs : List B063.Case) (d : B160.Direct) :
    onlyDirect? cs = some d ↔ cs = [NumberCase.directCase d] := by
  match cs with
  | [] => simp [onlyDirect?]
  | [c] => cases c <;> cases d <;> decide
  | c :: c' :: rest => cases c <;> simp [onlyDirect?]

structure Result where
  row : B160.Direct
  citation : String
  path : Direct.History
  deriving DecidableEq, Repr

def Result.word (r : Result) : String := r.path.surface

def run? (q : Choices) (stem : String) (k : Nat) : Option Result := do
  let n ← NumberCase.number? k
  let d ← onlyDirect? (q (nominalCount n))
  let x ← NumberCase.predict? (NumberCase.directCase d) k
  let h ← Direct.history? stem d k
  return ⟨d, x, h⟩

/-- The expected record reads the citation from Direct's initial affix.
The program instead predicts the citation from the count and row. -/
def expected (base : String) (d : B160.Direct) (n : Fruit.Number) : Result :=
  ⟨d, (Direct.initial d n).citation, Direct.history base d n⟩

private theorem affix_at (d : B160.Direct) (k : Nat) (n : Fruit.Number)
    (hn : Fruit.number? k = some n) :
    NumberCase.predict? (NumberCase.directCase d) k = some (Direct.initial d n).citation := by
  rw [NumberCase.predict_eq, NumberCase.number_eq_fruit, hn]
  cases d <;> cases n <;> rfl

-- connects: Panini.Integration.NumberCase | Panini.Integration.Direct | run_iff | An exact history with matching initial citation is returned precisely for an accepted stem, valid count and unique direct row.
theorem run_iff (q : Choices) (stem : String) (k : Nat) (r : Result) :
    run? q stem k = some r ↔
      ∃ base n, Fruit.base? stem = some base ∧ Fruit.number? k = some n ∧
        q (nominalCount (NumberCase.toCount n)) = [NumberCase.directCase r.row] ∧
        r = expected base r.row n := by
  rcases r with ⟨d, x, path⟩
  rw [run?, NumberCase.number_eq_fruit]
  cases hn : Fruit.number? k with
  | none => simp
  | some n =>
    cases hs : onlyDirect? (q (nominalCount (NumberCase.toCount n))) with
    | none => simp [← onlyDirect_iff, hs]
    | some d' =>
      cases hb : Fruit.base? stem with
      | none => simp [hs, affix_at _ k n hn, Direct.history?, hb]
      | some base =>
        simp [hs, affix_at _ k n hn, Direct.history?, hb, hn, expected, ← onlyDirect_iff]
        by_cases he : d' = d
        · subst d'
          simp [eq_comm]
        · simp [he]

-- connects: Panini.Integration.NumberCase | Panini.Integration.Direct | certified | Every successful result has the predicted original citation and passes the separate history replay test.
theorem certified (q : Choices) (stem : String) (k : Nat) (r : Result)
    (ok : run? q stem k = some r) :
    (NumberCase.directCase r.row, r.citation) ∈ citations q k ∧
    r.citation = r.path.initial.citation ∧
    ∃ base n, Fruit.base? stem = some base ∧ Fruit.number? k = some n ∧
      Direct.check base r.row n r.path = true := by
  obtain ⟨base, n, hb, hn, hc, he⟩ := (run_iff _ _ _ _).mp ok
  have hp : r.path = Direct.history base r.row n := congrArg Result.path he
  have hx : r.citation = (Direct.initial r.row n).citation := congrArg Result.citation he
  refine ⟨(mem_citations _ _ _ _).mpr ?_, ?_, base, n, hb, hn, (Direct.check_iff _ _ _ _).mpr hp⟩
  · rw [hx]
    refine ⟨affix_at _ k n hn, NumberCase.toCount n, ?_, ?_⟩
    · rw [NumberCase.number_eq_fruit, hn]; rfl
    · rw [hc]; exact List.mem_cons_self
  · rw [hp, hx]; rfl

-- connects: Panini.Batch.B015 | Panini.Integration.Direct | object_result_iff | With valid morphological inputs the expected history is obtained exactly for participants satisfying the semantic test.
theorem object_result_iff (t : Target) (v : Voice) {stem base : String}
    (hb : Fruit.base? stem = some base) {k : Nat} {n : Fruit.Number} (hn : Fruit.number? k = some n) :
    run? (objectRows t v) stem k = some (expected base v.objectCase n) ↔ t.Eligible := by
  rw [run_iff]
  simp only [hb, hn, Option.some.injEq, exists_eq_left', expected]
  simp [object_rows_iff]

theorem object_success_iff (t : Target) (v : Voice) (stem : String) (k : Nat) :
    (run? (objectRows t v) stem k).isSome = true ↔
      t.Eligible ∧ (Fruit.base? stem).isSome = true ∧ k ≠ 0 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨_, n, hb, hn, hc, _⟩ := (run_iff _ _ _ _).mp hr
    refine ⟨?_, by simp [hb], ?_⟩
    · by_cases he : t.Eligible
      · exact he
      rw [not_eligible t v he] at hc
      contradiction
    · rintro rfl
      contradiction
  · rintro ⟨ht, hs, hk⟩
    obtain ⟨base, hb⟩ := Option.isSome_iff_exists.mp hs
    have h : NumberCase.number? k ≠ none := mt (NumberCase.count_iff k).1.mp hk
    rw [NumberCase.number_eq_fruit] at h
    cases hn : Fruit.number? k with
    | none => simp [hn] at h
    | some n => exact ⟨_, (object_result_iff t v hb hn).mpr ht⟩

/-- An active and a passive account of the same eligible target differ
at attachment. Their replacements, later steps and spelling coincide. -/
-- connects: Panini.Batch.B061 | Panini.Integration.Direct | active_passive | Varying the expressed role distinguishes the derivations even when the complete words agree.
-- connects: Panini.Batch.B024 | Panini.Integration.NumberCase | active_passive | Active object and passive object require different original affixes at every valid count.
theorem active_passive (t : Target) (ht : t.Eligible) {stem base : String}
    (hb : Fruit.base? stem = some base) {k : Nat} {n : Fruit.Number} (hn : Fruit.number? k = some n) :
    ∃ a p, run? (objectRows t .active) stem k = some a ∧
      run? (objectRows t .passive) stem k = some p ∧
      a.row = .acc ∧ p.row = .nom ∧ a.citation ≠ p.citation ∧ a.path ≠ p.path ∧
      a.path.replacement = p.path.replacement ∧ a.path.steps = p.path.steps ∧ a.word = p.word := by
  refine ⟨_, _, (object_result_iff t .active hb hn).mpr ht,
    (object_result_iff t .passive hb hn).mpr ht, rfl, rfl, ?_, ?_,
    (Direct.replacement_eq_iff base base .acc .nom n n).mpr rfl,
    (Direct.steps_eq_iff base base .acc .nom n n).mpr rfl,
    (Direct.form_eq_iff base base .acc .nom n n).mpr ⟨rfl, rfl⟩⟩
  · intro he
    exact (by decide : B160.Direct.acc ≠ .nom)
      ((Direct.citation_eq_iff .acc .nom n n).mp he).1
  · intro he
    exact (by decide : B160.Direct.acc ≠ .nom)
      ((Direct.history_eq_iff base base .acc .nom n n).mp he).2.1

/-- Disambiguate a spelling without supplying the stem or count. If a
case choice is still open we return no *unique* reading for that row. -/
def resolve (q : Choices) (word : String) : List (String × B160.Direct × Fruit.Number) :=
  (Direct.reconstruct word).filter fun (_, d, n) =>
    onlyDirect? (q (nominalCount (NumberCase.toCount n))) == some d

-- connects: Panini.Batch.B015 | Panini.Integration.Direct | resolve_object | Semantic and finite-voice evidence reduces the two reconstructed analyses of a generated form to one.
theorem resolve_object (t : Target) (ht : t.Eligible) (v : Voice)
    {stem base : String} (hb : Fruit.base? stem = some base) (d : B160.Direct) (n : Fruit.Number) :
    resolve (objectRows t v) (Direct.form base d n) = [(stem, v.objectCase, n)] := by
  rw [resolve, Direct.reconstruct_form hb]
  simp only [List.filter_cons, List.filter_nil, (object_rows_iff t v _).mpr ht]
  cases v <;> rfl

/-- Oblique and competing cases remain inspectable in citations. Neither
is silently reduced to an arbitrary direct spelling. -/
theorem unsupported (q : Choices) (stem : String) (k : Nat)
    (h : ∀ n d, q n ≠ [NumberCase.directCase d]) : run? q stem k = none := by
  cases hr : run? q stem k with
  | none => rfl
  | some r =>
    obtain ⟨_, _, _, _, hc, _⟩ := (run_iff _ _ _ _).mp hr
    exact (h _ _ hc).elim

-- coverage: 2.3.12 | motion_alternatives | Both rows for an unexpressed bodily destination outside the traversed path survive number choice.
-- connects: Panini.Batch.B024 | Panini.Integration.NumberCase | motion_alternatives | Preserve both admissible affixes and refuse a unique direct spelling.
theorem motion_alternatives (e x : Nat) (stem : String) (k : Nat) (n : B063.Count)
    (hn : NumberCase.number? k = some n) :
    let q := rows [] ⟨e, x, .karman⟩ (.motion true false)
    citations q k = [(.acc, B063.sup .acc n), (.dat, B063.sup .dat n)] ∧
    run? q stem k = none := by
  dsimp only
  constructor
  · rw [citations, hn]; rfl
  · apply unsupported
    intro _ d
    change [B063.Case.acc, .dat] ≠ [NumberCase.directCase d]
    simp

/-! ## Controls

Item 4 is the actor's highest ranked goal. Item 5 has a lower positive
rank. Item 6 is unwanted but actually ingested. Item 7 only accompanies
the meal. A different observer's ranking has no bearing on this query.
-/

def meal (x : Nat) : Target :=
  ⟨16, .eat,
    ⟨3, [4, 5, 6, 7],
      fun a y => if a = 3 then (if y = 4 then 8 else if y = 5 then 2 else 0) else 10,
      fun y => if y = 7 then .accompanying else .ingested⟩, x⟩

theorem meal_examples :
    (run? (objectRows (meal 4) .active) "phala" 2).map (fun r => (r.citation, r.word)) =
      some ("auṭ", "phale") ∧
    (run? (objectRows (meal 4) .passive) "phala" 2).map (fun r => (r.citation, r.word)) =
      some ("au", "phale") ∧
    (run? (objectRows (meal 6) .active) "phala" 1).map Result.word = some "phalam" ∧
    resolve (objectRows (meal 6) .passive) "phalāni" = [("phala", .nom, .plural)] ∧
    resolve (objectRows (meal 6) .active) "phalāni" = [("phala", .acc, .plural)] ∧
    resolve (objectRows (meal 4) .passive) "phali" = [] ∧
    run? (objectRows (meal 5) .active) "phala" 2 = none ∧
    run? (objectRows (meal 7) .passive) "phala" 2 = none ∧
    run? (objectRows (meal 4) .active) "phala" 0 = none ∧
    run? (objectRows (meal 4) .passive) "patra" 3 = none := by decide +kernel

theorem case_controls :
    let fact : B014.Fact Nat := ⟨.action 11, 1, .resents, 2⟩
    let anger := fun pre => edgeRows ⟨11, .hostile .krudh pre, 1⟩ fact 2
    let obj : B024.Slot := ⟨11, 2, .karman⟩
    citations (anger false) 2 = [(.dat, "bhyām")] ∧
    citations (anger true) 2 = [(.acc, "auṭ")] ∧
    citations (edgeRows ⟨12, .hostile .krudh true, 1⟩ fact 2) 2 = [] ∧
    citations (rows [⟨obj, .sup⟩] obj .plain) 1 = [(.acc, "am")] ∧
    citations (rows [⟨obj, .krt⟩] obj .plain) 1 = [(.nom, "su")] ∧
    citations (rows [⟨⟨12, 2, .karman⟩, .ting⟩] obj .plain) 1 = [(.acc, "am")] ∧
    finiteMark? {root := "ās"} 11 1 .passive = none ∧
    citations (agentRows {root := "ad", objectId := some 2} 11 1
      {participants := [1, 2], controls := [(1, 2)]} .passive) 1 = [(.instr, "ṭā")] := by
  decide +kernel

end Panini.Grammar.Roles
