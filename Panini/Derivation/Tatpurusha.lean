import Panini.Batch.B006
import Panini.Batch.B020
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B027
import Panini.Grammar.Compound

/-!
# Case selection, licensing and member order in a binary tatpuruṣa

The caller supplies two analysed stems denoting different referents,
their tokens and a dependency graph. The governor is nominative in the
expanded phrase. The two independent genitive readings assume a genitive
input. For kṛt heads we compute the case of a specific dependent. Other
links give the remaining arguments, with at most one agent and one object
of a given governor. We assume the stem keys match the selected senses.

The comparison is restricted to the genitive route of 2.2.8–17 and the
three kta examples of 2.1.32 in B020. An unjoined option retains the
phrase in this local analysis. It says nothing about licensing under
other rules. There is no aluk, accent, final stem adjustment, inflection
or sandhi. In particular the exceptional pair is still rājan + danta.

Sources are the Kāśikā on the relevant rules, in particular
https://www.ashtadhyayi.com/kashika/6 (2.1.32),
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/द्वितीयः_पादः
and https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः .
We follow the reading of 2.2.14 restricted to 2.3.66 as discussed at
https://ashtadhyayi.github.io/sutra-details/?sutra=2.2.14 .
For the two cases of the agent with passive tavya see
https://sanskritvidya.com/panini/2/3/71 .
-/

namespace Panini.Derivation.Tatpurusha

open Batch

structure Input where
  dep : String
  head : String
  dependentId : Nat
  governorId : Nat
  graph : B018.Dependencies
  other : List B027.Link := []
  depNumber : B018.Vacana := .eka
  headNumber : B018.Vacana := .eka

inductive Reading where
  | possessor
  | selection (criterion : B022.Criterion)
  | actionObject
  | akaObject (livelihood : Bool)
  | trcObject
  | pastAgent | pastInstrument | presentAgent | placeAgent
  | tavyaAgent
  deriving DecidableEq, Repr

def row : B027.Vibhakti → Fin 7
  | .acc => 1 | .instr => 2 | .dat => 3 | .gen => 5

def dependent (q : Input) (k : B027.Vibhakti) : B018.Word :=
  ⟨q.dependentId, q.dep, .sup (B018.selectSup (row k) q.depNumber)⟩

def governor (q : Input) : B018.Word :=
  ⟨q.governorId, q.head, .sup (B018.selectSup 0 q.headNumber)⟩

def linked (q : Input) : Bool :=
  B018.linked q.graph (dependent q .gen) (governor q)

theorem link_iff (q : Input) :
    linked q = true ↔ q.dependentId ≠ q.governorId ∧
      ((q.dependentId, q.governorId) ∈ q.graph ∨
       (q.governorId, q.dependentId) ∈ q.graph) := by
  simp [linked, B018.linked, dependent, governor]

def mark (q : Input) (h : B027.Head) (role : B027.Role) :=
  B027.markKrt h ⟨q.governorId, role⟩ q.other

def casesFor (q : Input) : Reading → List B027.Vibhakti
  | .possessor | .selection _ => [.gen]
  | .actionObject => mark q .action .object
  | .akaObject _ => mark q (.aka false) .object
  | .trcObject => mark q .trc .object
  | .pastAgent => mark q (.kta .pastPatient) .agent
  | .pastInstrument => mark q (.kta .pastPatient) .instrument
  | .presentAgent => mark q (.kta .presentPatient) .agent
  | .placeAgent => mark q (.kta .intransitivePlace) .agent
  | .tavyaAgent => mark q .tavya .agent

/-- The ordinary action noun admits both slots. Competition requires an
agent link to the very same governor as the object under consideration. -/
def bothEligible (q : Input) : Bool :=
  B027.candidate .action .agent && B027.candidate .action .object &&
    q.other.contains ⟨q.governorId, .agent⟩

-- coverage: 2.3.66 | competition_iff | With an ordinary action noun a same-governor agent competes for the genitive and is displaced to the instrumental.
theorem competition_iff (q : Input) :
    casesFor q .actionObject = [.gen] ∧
    (bothEligible q = true ↔ (⟨q.governorId, .agent⟩ : B027.Link) ∈ q.other) ∧
    (bothEligible q = true →
      B027.markKrt .action ⟨q.governorId, .agent⟩
        (⟨q.governorId, .object⟩ :: q.other) = [.instr]) := by
  refine ⟨rfl, ?_, fun _ => (B027.local_competition _ _).1.mpr List.mem_cons_self⟩
  simp [bothEligible, B027.candidate, B027.openRole]

/-! ## Case-specific analysis

In 2.2.16–17 the aka head is agentive and outside the special future
domain. For present patient kta we use the esteem reading. Referent
labels 0 and 1 below encode the distinctness assumption independently
of the token identifiers.
-/

def governed (q : Input) (form : B022.Form) (meaning : B022.Sense)
    (relation : B022.Relation) (use : B022.Use := .usual) :=
  B022.readings (B022.basic q.dep 0) ⟨q.head, 1, form, meaning⟩ relation use

def genitiveOptions (q : Input) : Reading → List (Option B022.Members)
  | .possessor => governed q .simple .ordinary .possession
  | .selection byWhat => governed q .simple .ordinary (.fromGroup byWhat)
  | .actionObject => governed q .otherKrt .action (.patient (bothEligible q))
  | .akaObject livelihood =>
    governed q .aka .agent (.patient false) (if livelihood then .livelihood else .usual)
  | .trcObject => governed q .trc .agent (.patient false)
  | .presentAgent => governed q .kta .esteem .agent
  | .placeAgent => governed q .kta .location .agent
  | .tavyaAgent => governed q .tavya .ordinary .agent
  | .pastAgent | .pastInstrument => []

def derivative : Reading → B020.Ending
  | .pastAgent | .pastInstrument => .kta
  | .tavyaAgent => .tavya
  | _ => .other

def frame (q : Input) : Reading → B020.Frame
  | .pastAgent | .tavyaAgent => .action (some q.dependentId) none
  | .pastInstrument => .action none (some q.dependentId)
  | _ => .ordinary

/-- Only the selected kta senses may take the 2.1.32 route. The tavya
alternative also reaches the instrumental test with its own head type. -/
def instrumentalPair (q : Input) (r : Reading) : B020.Pair :=
  { first := q.dep, second := q.head, leftCase := .ins
    leftId := q.dependentId, rightId := q.governorId
    ending := derivative r, frame := frame q r }

def options (q : Input) (r : Reading) : B027.Vibhakti → List (Option B022.Members)
  | .gen => genitiveOptions q r
  | .instr =>
    if 32 ∈ B020.grounds (instrumentalPair q r) then [none, some (q.dep, q.head)]
    else [none]
  | .acc | .dat => []

-- coverage: 2.1.32 | instrumental_iff | The three sampled kta heads with agent or instrument license the instrumental compound, excluding the passive tavya alternative.
-- connects: Panini.Batch.B027 | Panini.Batch.B020 | instrumental_iff | Case selection feeds the agent or tool test for the same dependent of the same participle.
theorem instrumental_iff (q : Input) (r : Reading) :
    (.instr ∈ casesFor q r ∧ 32 ∈ B020.grounds (instrumentalPair q r)) ↔
      (r = .pastAgent ∨ r = .pastInstrument) ∧
        q.head ∈ ["hata", "nirbhinna", "chinna"] := by
  rw [B020.mem_grounds]
  cases r <;> simp [casesFor, mark, B027.markKrt, B027.openRole,
    B027.candidate, B027.competingObject, B027.choices, B020.caseTest, B020.conditions,
    B020.instrumental, B020.participant, instrumentalPair, derivative, frame]

/-! ## Order and internal deletion

The compound rules cite the dependent in the nominative (ṣaṣṭhī, or
the agent/instrument pair), with the partner supplied by supā. This is
distinct from its genitive or instrumental in the expansion. See
https://sanskritvidya.com/panini/2/2/31 for the exceptional danta case.
-/

def dependentMember (k : B027.Vibhakti) : B006.Member :=
  ⟨[0], .nom, fun _ => match k with
    | .acc => .acc | .instr => .instr | .dat => .dat | .gen => .gen⟩

def headMember : B006.Member := ⟨[1], .instr, id⟩

def depFirstByCitation (k : B027.Vibhakti) : Bool :=
  B006.upasarjana .priorPlacement (dependentMember k) headMember

/-- The two source words retain their sup occurrences. A joined branch
also carries the ordered lexical stems after internal sup deletion. -/
structure Result where
  dependentWord : B018.Word
  headWord : B018.Word
  members : Option B023.Pair
  deriving DecidableEq, Repr

def stripAndOrder (k : B027.Vibhakti) (d h : B018.Word) : Option B023.Pair := do
  let [x] ← Grammar.Compound.interior d | none
  let [y] ← Grammar.Compound.interior h | none
  return B023.dependentOrder y x (if depFirstByCitation k then .right else .left)

def emit (q : Input) (k : B027.Vibhakti) (raw : Option B022.Members) : Result :=
  let d := dependent q k
  let h := governor q
  ⟨d, h, raw.bind (fun p => stripAndOrder k {d with stem := p.1} {h with stem := p.2})⟩

def derive (q : Input) (r : Reading) : List Result :=
  if linked q then
    (casesFor q r).flatMap (fun k => (options q r k).map (emit q k))
  else []

/-- Independent descriptions of an unjoined and a joined answer. -/
def phrase (q : Input) (k : B027.Vibhakti) : Result :=
  ⟨dependent q k, governor q, none⟩

def ordered (q : Input) : B023.Pair :=
  if (q.dep, q.head) = ("danta", "rājan") then (q.head, q.dep) else (q.dep, q.head)

def compound (q : Input) (k : B027.Vibhakti) : Result :=
  ⟨dependent q k, governor q, some (ordered q)⟩

-- coverage: 1.2.43 | ordered_members | The nominatively cited dependent receives upasarjana status for placement independently of its expansion case.
-- coverage: 2.2.30 | ordered_members | In the genitive and instrumental constructions the dependent precedes its partner outside the sampled reversal.
-- coverage: 2.4.71 | ordered_members | Sup occurrences retained in the source words disappear from the ordered compound members.
-- connects: Panini.Batch.B006 | Panini.Batch.B023 | ordered_members | The upasarjana test on the citation selects the input side in dependentOrder.
-- connects: Panini.Grammar.Compound | Panini.Batch.B023 | ordered_members | Only the two surviving stems reach the order computation.
theorem ordered_members (q : Input) (k : B027.Vibhakti) :
    depFirstByCitation k = true ∧
    B006.upasarjana .priorPlacement headMember (dependentMember k) = false ∧
    stripAndOrder k (dependent q k) (governor q) = some (ordered q) ∧
    emit q k (some (q.dep, q.head)) = compound q k := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- One independent specification including every phrase alternative,
the provenance of each position and the output order. -/
def expected (q : Input) : Reading → List Result
  | .possessor => [phrase q .gen, compound q .gen]
  | .selection _ | .trcObject | .presentAgent | .placeAgent => [phrase q .gen]
  | .actionObject =>
      if (⟨q.governorId, .agent⟩ : B027.Link) ∈ q.other then [phrase q .gen]
      else [phrase q .gen, compound q .gen]
  | .akaObject true => [compound q .gen]
  | .akaObject false =>
      if q.head ∈ B022.yajakaList then [phrase q .gen, compound q .gen]
      else [phrase q .gen]
  | .pastAgent | .pastInstrument =>
      if q.head ∈ ["hata", "nirbhinna", "chinna"] then
        [phrase q .instr, compound q .instr]
      else [phrase q .instr]
  | .tavyaAgent => [phrase q .gen, phrase q .instr]

private theorem past_exact (q : Input) (r : Reading)
    (h : r = .pastAgent ∨ r = .pastInstrument) :
    (casesFor q r).flatMap (fun k => (options q r k).map (emit q k)) = expected q r := by
  have hc : casesFor q r = [.instr] := by rcases h with rfl | rfl <;> rfl
  have hi := instrumental_iff q r
  simp only [hc, List.mem_singleton, and_self, h, true_and] at hi
  rw [hc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, options, hi]
  rcases h with rfl | rfl <;> rw [expected] <;> split <;> rfl

private theorem ordinary_aka (q : Input) :
    options q (.akaObject false) .gen =
      if q.head ∈ B022.yajakaList then [none, some (q.dep, q.head)] else [none] := by
  by_cases h : q.head ∈ B022.yajakaList
  · rw [if_pos h]
    exact B022.yajaka_exception _ _ h
  · rw [if_neg h]
    exact (B022.head_agent _ _ h).1

-- coverage: 2.2.8 | complete | A linked simple possession pair has both the separate and the compound reading.
-- coverage: 2.2.10 | complete | Group selection retains only the separate genitive phrase.
-- coverage: 2.2.11 | complete | The tavya genitive is excluded from compounding in the restricted comparison.
-- coverage: 2.2.12 | complete | Present kta of esteem keeps its agent genitive separate.
-- coverage: 2.2.13 | complete | Intransitive locative kta keeps its agent genitive separate.
-- coverage: 2.3.71 | complete | Both agent cases survive for passive tavya as separate phrases.
-- connects: Panini.Batch.B027 | Panini.Batch.B022 | complete | Each candidate genitive enters the appropriate relation and head restrictions without losing the second tavya case.
-- connects: Panini.Batch.B022 | Panini.Batch.B023 | complete | Each licensed genitive branch reaches the order calculation with lexical identity preserved.
theorem complete (q : Input) (r : Reading) :
    derive q r = if linked q then expected q r else [] := by
  rw [derive]
  split
  · cases r with
    | pastAgent => exact past_exact q _ (.inl rfl)
    | pastInstrument => exact past_exact q _ (.inr rfl)
    | akaObject livelihood =>
      cases livelihood with
      | true => rfl
      | false =>
        change (options q (.akaObject false) .gen).map (emit q .gen) ++ [] = _
        rw [ordinary_aka, expected]
        split <;> rfl
    | actionObject =>
      change (options q .actionObject .gen).map (emit q .gen) ++ [] = _
      rw [options, genitiveOptions, expected]
      split
      · rename_i h
        rw [(competition_iff q).2.1.mpr h]
        rfl
      · rename_i h
        have h' : bothEligible q = false :=
          Bool.not_eq_true _ |>.mp (fun he => h ((competition_iff q).2.1.mp he))
        rw [h']
        rfl
    | tavyaAgent =>
      have h : 32 ∉ B020.grounds (instrumentalPair q .tavyaAgent) := by
        intro hh
        have bad := (instrumental_iff q .tavyaAgent).mp
          ⟨List.mem_cons_of_mem _ List.mem_cons_self, hh⟩
        simp at bad
      have hc : casesFor q .tavyaAgent = [.gen, .instr] := rfl
      simp only [hc, List.flatMap_cons, List.flatMap_nil, options, if_neg h]
      rfl
    | trcObject =>
      have ht : options q .trcObject .gen = [none] := by
        simp [options, genitiveOptions, governed, B022.readings, B022.genitive,
          B022.basic, B022.agentPolicy, B022.headRestriction]
      have hc : casesFor q .trcObject = [.gen] := rfl
      simp only [hc, List.flatMap_cons, List.flatMap_nil, ht]
      rfl
    | _ => rfl
  · rfl

/-! ## Inverting the analysis -/

/-- Exact linguistic conditions for a compound in this fragment,
independent of the order in which the procedures run. -/
def licensed (q : Input) : Reading → Prop
  | .possessor => True
  | .actionObject => (⟨q.governorId, .agent⟩ : B027.Link) ∉ q.other
  | .akaObject occupation => occupation = true ∨ q.head ∈ B022.yajakaList
  | .pastAgent | .pastInstrument => q.head ∈ ["hata", "nirbhinna", "chinna"]
  | _ => False

def compounds (q : Input) (r : Reading) : List B023.Pair :=
  (derive q r).filterMap Result.members

-- coverage: 2.2.9 | compound_iff | The sampled yājakādi agent nouns admit a compound in ordinary use even with agentive aka.
-- coverage: 2.2.14 | compound_iff | An object of the ordinary action noun compounds only without the competing same-governor agent.
-- coverage: 2.2.16 | compound_iff | Agentive tṛc has no object-genitive compound here, while ordinary agentive aka requires a lexical exception.
theorem compound_iff (q : Input) (r : Reading) (p : B023.Pair) :
    p ∈ compounds q r ↔ linked q = true ∧ licensed q r ∧ p = ordered q := by
  rw [compounds, complete]
  by_cases hl : linked q = true
  · rw [if_pos hl]
    cases r with
    | akaObject occupation =>
      cases occupation <;> simp [expected, hl, licensed, compound, phrase] <;>
        split <;> simp_all [compound, phrase] <;> exact eq_comm
    | _ =>
      simp [expected, hl, licensed, compound, phrase] <;>
        split <;> simp_all [compound, phrase] <;> exact eq_comm
  · simp [hl]

/-- Lack of a phrase is diagnostic only on connected inputs. -/
-- coverage: 2.2.17 | compulsory_iff | Agentive aka with an occupation reading alone forces compounding among the represented readings.
theorem compulsory_iff (q : Input) (r : Reading) :
    (derive q r ≠ [] ∧ ∀ a ∈ derive q r, a.members ≠ none) ↔
      linked q = true ∧ r = .akaObject true := by
  rw [complete]
  by_cases hl : linked q = true
  · rw [if_pos hl]
    cases r with
    | akaObject occupation =>
      cases occupation <;> simp [expected, hl, compound, phrase] <;>
        split <;> simp [compound, phrase]
    | _ =>
      simp [expected, hl, compound, phrase] <;>
        split <;> simp [compound, phrase]
  · simp [hl]

-- coverage: 2.2.31 | reverse_iff | For distinct stem keys, a head-first output requires independent licensing and exactly the danta subordinate of rājan in the one-entry table.
theorem reverse_iff (q : Input) (r : Reading) (different : q.dep ≠ q.head) :
    (q.head, q.dep) ∈ compounds q r ↔
      linked q = true ∧ licensed q r ∧ q.dep = "danta" ∧ q.head = "rājan" := by
  rw [compound_iff]
  have ord : ordered q = B023.dependentOrder q.dep q.head .left := rfl
  rw [ord, eq_comm (a := (q.head, q.dep)), B023.rajadanta_reversal _ _ different]

/-! ## The governor identifier matters even with the same two stems -/

def withAgent (q : Input) (i : Nat) : Input := {q with other := [⟨i, .agent⟩]}

-- coverage: 2.3.65 | agent_locality | The object keeps genitive in isolation and with an independently supplied agent, even when its compound is blocked.
-- connects: Panini.Batch.B027 | Panini.Batch.B022 | agent_locality | The token-local competitor blocks genitive compounding despite an unchanged object case.
theorem agent_locality (q : Input) (i : Nat) (hl : linked q = true) :
    casesFor {q with other := []} .actionObject = [.gen] ∧
    casesFor (withAgent q i) .actionObject = [.gen] ∧
    (ordered q ∈ compounds (withAgent q i) .actionObject ↔ i ≠ q.governorId) := by
  refine ⟨rfl, rfl, ?_⟩
  have hl' : linked (withAgent q i) = true := hl
  rw [compound_iff, and_iff_right hl', and_iff_left (show ordered q = ordered (withAgent q i) from rfl)]
  simp [licensed, withAgent, ne_comm]

/-- No decision procedure supplied with only the resulting case choices
can tell whether the two fixed words may be compounded. -/
theorem case_alone_insufficient (q : Input) (hl : linked q = true) :
    ¬ ∃ test : List B027.Vibhakti → Bool, ∀ i,
      test (casesFor (withAgent q i) .actionObject) = true ↔
        ordered q ∈ compounds (withAgent q i) .actionObject := by
  rintro ⟨test, ok⟩
  have yes := ok (q.governorId + 1)
  have no := ok q.governorId
  rw [(agent_locality _ _ hl).2.1, (agent_locality _ _ hl).2.2] at yes no
  exact (no.mp (yes.mpr (by omega))) rfl

/-! ## Recovering the original sup positions and checking sample outputs -/

-- connects: Panini.Batch.B027 | Panini.Batch.B018 | recover_source | Every branch retains the original dependent case selected by markKrt or supplied for a simple genitive, and both number columns.
theorem recover_source (q : Input) (r : Reading) (x : Result) (h : x ∈ derive q r) :
    ∃ k ∈ casesFor q r,
      B018.classify x.dependentWord.ending = some (.nominal (row k), q.depNumber) ∧
      B018.classify x.headWord.ending = some (.nominal 0, q.headNumber) := by
  unfold derive at h
  split at h
  · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨raw, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨k, hk, B018.classifyMember (.nominal (row k)) q.depNumber,
      B018.classifyMember (.nominal 0) q.headNumber⟩
  · contradiction

def sample (d h : String) : Input :=
  { dep := d, head := h, dependentId := 2, governorId := 5, graph := [(5, 2)] }

/-- The dependent is plural with a genitive source (sup index 17).
Neither the source readings nor internal deletion license the reversal
with a different head. -/
theorem rajadanta :
    let teeth := {sample "danta" "rājan" with depNumber := B018.Vacana.bahu}
    let d : B018.Word := ⟨2, "danta", .sup 17⟩
    let h : B018.Word := ⟨5, "rājan", .sup 0⟩
    derive teeth .possessor = [⟨d, h, none⟩, ⟨d, h, some ("rājan", "danta")⟩] ∧
    compounds teeth (.selection .kind) = [] ∧
    compounds {teeth with graph := []} .possessor = [] ∧
    compounds (sample "rājan" "puruṣa") .possessor = [("rājan", "puruṣa")] := by decide

theorem agent_controls :
    let craft := sample "danta" "lekhaka"
    let listed := sample "brāhmaṇa" "yājaka"
    derive craft (.akaObject false) = [phrase craft .gen] ∧
    derive craft (.akaObject true) = [compound craft .gen] ∧
    derive listed (.akaObject false) = [phrase listed .gen, compound listed .gen] ∧
    compounds (sample "odana" "bhojana") .actionObject = [("odana", "bhojana")] ∧
    compounds (withAgent (sample "odana" "bhojana") 5) .actionObject = [] ∧
    compounds (withAgent (sample "odana" "bhojana") 9) .actionObject =
      [("odana", "bhojana")] := by decide

theorem participle_controls :
    let obligation := sample "devadatta" "kartavya"
    compounds (sample "ahi" "hata") .pastAgent = [("ahi", "hata")] ∧
    compounds (sample "nakha" "nirbhinna") .pastInstrument = [("nakha", "nirbhinna")] ∧
    compounds (sample "rājan" "pūjita") .presentAgent = [] ∧
    compounds (sample "devadatta" "āsita") .placeAgent = [] ∧
    derive obligation .tavyaAgent = [phrase obligation .gen, phrase obligation .instr] := by
  decide

end Panini.Derivation.Tatpurusha
