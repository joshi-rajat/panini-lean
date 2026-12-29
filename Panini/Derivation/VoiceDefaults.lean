import Panini.Batch.B008
import Panini.Grammar.Personal

/-!
# From the grounds for ātmanepada to the actual personal ending

We start with the role expressed by an already licensed lakāra, its
agreement and disambiguated lexical material. Process is impersonal.
In the agent reading the exchange ledger and linked expressions refer
to this verb alone. Distinct agents may perform each other's tasks.
The result of a purchase is a separate issue from reciprocal tasks.

Unprefixed edh, śī, bhū and ordinary kṛ are the four teachings of B008.
We add the ḍukrīñ of 1.3.18. Only the relevant accents are retained.
For viś and ji we use the residual agent class of the Kāśikā before
the specified prefix rules. The open control stands for an otherwise
unmarked agent use with no independent grant. We omit the vārttikas
on hasādi, hṛ and paraspara, kṛ with special meanings or preverbs,
and further lexical exceptions. Prefix lists are nearest first.

Numbering follows the pinned text. Sources for this interpretation
include the Kāśikā on the following rules.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
-/

namespace Panini.Derivation.VoiceDefaults

open Panini.Batch
open B018 (Pada)
open Grammar.Personal (Mood Agreement grantSlot imperson from12 to61 token suffix)

inductive Verb where
  | edh | shi | bhu | kr
  | enter (left : List B009.Left)
  | buy (left : List B009.Left)
  | win (left : List B009.Left)
  | ordinary
  deriving DecidableEq, Repr

def dukrin : List B008.Phone :=
  [.c (.stop .retroflex .voiced), B008.oral .u, .c (.stop .velar .voiceless),
   .c .r, B008.oral .ii, .c (.stop .palatal .nasal)]

/-- An absent teaching indicates no relevant marker in this fragment. -/
def teaching : Verb → Option (List B008.Phone)
  | .edh => some B008.edha
  | .shi => some B008.shiNg
  | .bhu => some B008.bhu
  | .kr => some B008.dukrn
  | .buy _ => some dukrin
  | _ => none

def pieces (v : Verb) := (teaching v).toList.flatMap (B008.analyse .root)

def fixedMarker (v : Verb) := (pieces v).any B008.middleSignal

def nya (v : Verb) :=
  (pieces v).contains (.marker (.c (.stop .palatal .nasal)))

-- coverage: 1.3.12 | marker_classes | An anudātta it or ṅ gives edh and śī a fixed grant, while ñ in kṛ or krī is distinct.
theorem marker_classes (v : Verb) :
    (fixedMarker v = true ↔ v = .edh ∨ v = .shi) ∧
    (nya v = true ↔ v = .kr ∨ ∃ left, v = .buy left) := by
  cases v <;> simp [fixedMarker, nya, pieces, teaching] <;> decide

-- coverage: 1.3.9 | buy_markers | Both initial ḍu and final ñ disappear from krī. The surviving phones alone lose the ñ condition.
theorem buy_markers (left : List B009.Left) :
    B008.surface .root dukrin =
      [.c (.stop .velar .voiceless), .c .r, B008.oral .ii] ∧
    nya (.buy left) = true ∧
    (B008.analyse .root (B008.surface .root dukrin)).contains
      (.marker (.c (.stop .palatal .nasal))) = false := by
  exact ⟨rfl, rfl, rfl⟩

def root : Verb → B009.Root
  | .enter _ => .vish
  | .buy _ => .kriBuy
  | .win _ => .ji
  | _ => .other

def frame : Verb → B009.Frame
  | .enter left | .buy left | .win left => {left}
  | _ => {}

inductive Reading where
  | process
  | patient (agreement : Agreement)
  | agent (agreement : Agreement) (event : B009.Event) (fruit : B012.Fruit)

def controller : Reading → Agreement
  | .process => imperson
  | .patient a | .agent a .. => a

def construction : Reading → B009.Construction
  | .process => .bhava
  | .patient a => .karman (grantSlot a)
  | .agent a e _ => .agent (grantSlot a) e

def grant (v : Verb) (r : Reading) :=
  B009.offer (root v) (frame v) (construction r)

def fruit : Reading → B012.Fruit
  | .agent _ _ f => f
  | _ => .other

/-!
A positive grant in 13–19 takes its series from the forward scope
of 12. The tone and the inclusive upper bound are supplied, as in
B008. We only consume the first part of the scope here. When both
reciprocity and a prefix license the same ending, we cite reciprocity.
The semantic tests themselves are run by B009.offer.
-/

def heading : B008.Heading Pada := ⟨.atmane, .svarita, 12, 77⟩

def site (v : Verb) : Reading → Nat
  | .process | .patient _ => 13
  | .agent _ e _ => if B009.reciprocal e then 14 else
    match v with
    | .enter _ => 17
    | .buy _ => 18
    | .win _ => 19
    | _ => 14

def fallback (v : Verb) (f : B012.Fruit) : List Pada :=
  (B012.realize (if nya v then .fruitDependent else .residual) f).map from12

def dispatch (h : B008.Heading Pada) (v : Verb) (r : Reading) : List Pada :=
  if (grant v r).isSome then B008.inherited (site v r) [h]
  else if fixedMarker v then [h.term]
  else fallback v (fruit r)

def choices := dispatch heading

-- coverage: 1.3.11 | scope_test | For a positive grant in the fragment a supplied heading reaches it exactly under svarita and strict-start inclusive-end scope.
-- connects: Panini.Batch.B008 | Panini.Batch.B009 | scope_test | A granted underlying ending still requires a series from the forward scope. Failure to transmit that heading produces no series.
theorem scope_test (h : B008.Heading Pada) (v : Verb) (r : Reading)
    (hg : (grant v r).isSome = true) (d : Pada) :
    d ∈ dispatch h v r ↔ h.term = d ∧ h.tone = .svarita ∧
      h.start < site v r ∧ site v r ≤ h.stop := by
  simp [dispatch, hg, B008.inherited_iff]

theorem inherited_series (v : Verb) (r : Reading) :
    B008.inherited (site v r) [heading] = [.atmane] := by
  cases r with
  | agent a e f => cases h : B009.reciprocal e <;> cases v <;> simp only [site, h] <;> rfl
  | _ => rfl

def mandatory (v : Verb) (r : Reading) := (grant v r).isSome || fixedMarker v

-- connects: Panini.Batch.B008 | Panini.Batch.B012 | normal_form | A transmitted lexical grant or fixed marker takes precedence over the independent beneficiary or residual computation.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | normal_form | A positive earlier offer preempts even the optional two-series reading of a linked benefit word.
theorem normal_form (v : Verb) (r : Reading) :
    choices v r = if mandatory v r then [.atmane] else fallback v (fruit r) := by
  unfold choices dispatch mandatory
  rw [inherited_series]
  cases (grant v r).isSome <;> cases fixedMarker v <;> rfl

/-! ## Characterizing the source of a grant without running the selector -/

def Exchange (e : B009.Event) : Prop :=
  (∃ i j, i ≠ j ∧ (i,j) ∈ e.tasks ∧ (j,i) ∈ e.tasks) ∧
  e.motion = false ∧ e.violence = false ∧ .itaretara ∉ e.linked ∧ .anyonya ∉ e.linked

def Nearest (left : List B009.Left) (p : B009.Preverb) : Prop :=
  ∃ n rest, left = List.replicate n .augment ++ .upasarga p :: rest

def PrefixGrant : Verb → Prop
  | .enter left => Nearest left .ni
  | .buy left => Nearest left .pari ∨ Nearest left .vi ∨ Nearest left .ava
  | .win left => Nearest left .vi ∨ Nearest left .para
  | _ => False

theorem prefix_iff (v : Verb) :
    B009.lexical (root v) (frame v) = true ↔ PrefixGrant v := by
  cases v <;> simp [B009.lexical, B009.independent, B009.conditioned_iff,
    B009.samSeries, root, frame, PrefixGrant, Nearest, B009.preverb_iff]

-- coverage: 1.3.14 | agent_offer | The exchange grant requires two distinct agents each performing the other's task. Prefix grants remain independent.
-- coverage: 1.3.17 | agent_offer | For viś only the closest ni preverb behind verbal augments gives the prefix grant.
-- coverage: 1.3.18 | agent_offer | For krī in an exchange of goods the independent grant uses pari, vi or ava.
-- coverage: 1.3.19 | agent_offer | For ji the independent grant uses vi or parā as a preverb, excluding separate words.
-- connects: Panini.Batch.B009 | Panini.Grammar.Personal | agent_offer | Exchange and preverb conditions precisely identify the grant and its retained agreement slot.
theorem agent_offer (v : Verb) (a : Agreement) (e : B009.Event) (f : B012.Fruit)
    (ending : B009.Ending) :
    grant v (.agent a e f) = some ending ↔
      (Exchange e ∨ PrefixGrant v) ∧ ending.slot = grantSlot a := by
  rw [grant, construction, B009.agent_iff, B009.reciprocal_iff, prefix_iff, Exchange]

-- coverage: 1.3.13 | nonagent | Patient agreement is preserved and process has third singular, both in the middle for every admitted lexical analysis.
-- connects: Panini.Batch.B009 | Panini.Batch.B008 | nonagent | The two nonagent offers acquire their unique series from the supplied ātmanepada heading.
theorem nonagent (v : Verb) (a : Agreement) :
    grant v .process = some .ta ∧ choices v .process = [.atmane] ∧
    grant v (.patient a) = some (B009.ending (grantSlot a)) ∧
    choices v (.patient a) = [.atmane] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def Earlier (v : Verb) (e : B009.Event) : Prop :=
  Exchange e ∨ PrefixGrant v ∨ v = .edh ∨ v = .shi

theorem earlier_iff (v : Verb) (a : Agreement) (e : B009.Event) (f : B012.Fruit) :
    mandatory v (.agent a e f) = true ↔ Earlier v e := by
  have ho : (grant v (.agent a e f)).isSome = true ↔ Exchange e ∨ PrefixGrant v := by
    rw [Option.isSome_iff_exists]
    constructor
    · rintro ⟨ending, h⟩
      exact ((agent_offer v a e f ending).mp h).1
    · intro h
      refine ⟨B009.ending (grantSlot a), (agent_offer ..).mpr ⟨h, ?_⟩⟩
      exact (B009.ending_iff _ _).mp rfl
  rw [mandatory, Bool.or_eq_true, ho, (marker_classes v).1, or_assoc, Earlier]

private theorem without_exchange (v : Verb) (a : Agreement) (e : B009.Event)
    (f : B012.Fruit) (no : B009.reciprocal e = false) :
    choices v (.agent a e f) = choices v (.agent a {} f) := by
  rw [normal_form, normal_form]
  simp [mandatory, grant, construction, B009.offer, no, fruit,
    show B009.reciprocal {} = false by rfl]

-- coverage: 1.3.15 | blocked_exchange | Motion and violence remove exactly the exchange route, preserving fixed markers, prefix grants and beneficiary conditions.
-- coverage: 1.3.16 | blocked_exchange | A linked itaretara or anyonya similarly removes the exchange route alone.
theorem blocked_exchange (v : Verb) (a : Agreement) (e : B009.Event) (f : B012.Fruit)
    (h : e.motion = true ∨ e.violence = true ∨ .itaretara ∈ e.linked ∨ .anyonya ∈ e.linked) :
    choices v (.agent a e f) = choices v (.agent a {} f) := by
  have no : B009.reciprocal e = false := by
    rcases h with hm | hv | hi | ha <;> simp_all [B009.reciprocal]
  exact without_exchange v a e f no

-- coverage: 1.3.14 | exchange_changes | An admissible task exchange changes the choice exactly when the corresponding plain use did not already require the middle.
theorem exchange_changes (v : Verb) (a : Agreement) (e : B009.Event) (f : B012.Fruit) :
    choices v (.agent a e f) ≠ choices v (.agent a {} f) ↔
      Exchange e ∧ choices v (.agent a {} f) ≠ [.atmane] := by
  by_cases he : Exchange e
  · have hh := (earlier_iff v a e f).mpr (.inl he)
    rw [normal_form v (.agent a e f), if_pos hh, and_iff_right he, ne_comm]
  · have h : B009.reciprocal e = false := Bool.eq_false_iff.mpr (mt (B009.reciprocal_iff e).mp he)
    simp [without_exchange v a e f h, he]

/-!
## Two independent grounds for krī

For ḍukrīñ the Kāśikā on 1.3.18 explicitly notes that 1.3.72 already
accounts for an intended result for the agent. The prefix grants
therefore matter even with a different beneficiary. The linked-word
option of 1.3.77 belongs to the benefit route only. For its interaction
with independent grants we follow the restricted scope stated in the
Nyāsa on 1.3.77.
-/

-- coverage: 1.3.72 | alternatives | The two ñit roots of this sample add an agent-benefit route to the earlier grounds.
-- coverage: 1.3.77 | alternatives | Both series arise exactly when a linked word shows agent benefit for a ñit root with no independent grant.
-- coverage: 1.3.78 | alternatives | The parasmai series alone requires absence of an earlier grant and of any applicable benefit route.
-- connects: Panini.Batch.B008 | Panini.Batch.B009 | alternatives | Distinguish fixed, beneficiary-sensitive and unmarked roots after role, preverb and exchange tests.
-- connects: Panini.Batch.B009 | Panini.Batch.B012 | alternatives | Nonagent and independently licensed agent offers both suppress the two-way option.
theorem alternatives (v : Verb) (r : Reading) :
    (.atmane ∈ choices v r ↔ mandatory v r = true ∨ nya v = true ∧ fruit r ≠ .other) ∧
    (choices v r = [.parasmai] ↔
      mandatory v r = false ∧ (nya v = false ∨ fruit r = .other)) ∧
    (choices v r = [.parasmai, .atmane] ↔
      mandatory v r = false ∧ nya v = true ∧ fruit r = .byWord) := by
  rw [normal_form]
  unfold fallback
  cases mandatory v r <;> cases nya v <;> cases fruit r <;> decide

theorem middle_agent_iff (v : Verb) (a : Agreement) (e : B009.Event) (f : B012.Fruit) :
    .atmane ∈ choices v (.agent a e f) ↔
      Earlier v e ∨ (v = .kr ∨ ∃ left, v = .buy left) ∧ f ≠ .other := by
  rw [(alternatives ..).1, earlier_iff, (marker_classes v).2, fruit]

-- coverage: 1.3.18 | buying_iff | Outside reciprocal work it is precisely a pari, vi or ava prefix that secures middle krī with a different beneficiary or suppresses the linked-word option.
theorem buying_iff (left : List B009.Left) (a : Agreement) (e : B009.Event)
    (he : ¬ Exchange e) :
    let ask := fun f => choices (.buy left) (.agent a e f)
    let pref := Nearest left .pari ∨ Nearest left .vi ∨ Nearest left .ava
    ask .agent = [.atmane] ∧
    (ask .other = [.atmane] ↔ pref) ∧
    (ask .byWord = [.parasmai, .atmane] ↔ ¬ pref) := by
  have shape (f : B012.Fruit) :
      mandatory (.buy left) (.agent a e f) = true ↔
        Nearest left .pari ∨ Nearest left .vi ∨ Nearest left .ava := by
    simp [earlier_iff, Earlier, PrefixGrant, he]
  have hn : nya (.buy left) = true := rfl
  dsimp only
  by_cases hp : Nearest left .pari ∨ Nearest left .vi ∨ Nearest left .ava
  · simp [normal_form, fun f => (shape f).mpr hp, hp]
  · have hm (f : B012.Fruit) : mandatory (.buy left) (.agent a e f) = false :=
      Bool.eq_false_iff.mpr (mt (shape f).mp hp)
    simp [normal_form, hm, hp, fallback, hn, fruit, B012.realize, B012.byFruit, from12]

-- connects: Panini.Batch.B008 | Panini.Batch.B011 | kr_ordinary | The analysed ñ in ordinary kṛ and the independent beneficiary test yield the same middle choice, unaffected by incidental payments.
-- connects: Panini.Batch.B011 | Panini.Batch.B012 | kr_ordinary | Agreement for an unprefixed kṛ without a linked benefit word.
theorem kr_ordinary (a : Agreement) (f : B011.Frame) (l : B011.Lakara)
    (payments : List Nat) :
    let result := if f.beneficiary = f.actor then B012.Fruit.agent else .other
    choices .kr (.agent a {} result) =
      (B012.select .agent (.simple .kr .bare) result).map from12 ∧
    (.atmane ∈ choices .kr (.agent a {} result) ↔
      B011.choose .kr { f with paid := payments } (.finite l) = .atmane) := by
  dsimp only
  rw [B011.principal_fruit f l payments .kr (by simp)]
  by_cases h : f.beneficiary = f.actor
  · simp only [h, if_true]
    exact ⟨rfl, by change Pada.atmane ∈ [Pada.atmane] ↔ True; decide⟩
  · simp only [h, if_false]
    exact ⟨rfl, by change Pada.atmane ∈ [Pada.parasmai] ↔ False; decide⟩

/-!
## Ordered assignment and recovery

We supply an ordered enumeration of grammatical slots and separately
obtain the affixes from the la assignment of B061. The order below
is the one stated in the Kāśikā on the tiṅ triplets. The project's
numbers for person and number are one higher than on this site.
The two coordinates are kept fixed when comparing the ordinary laṭ
and loṭ series. The output strings are suffix material at the stage of
Personal.realize, before stem-dependent adjustments or sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.78.htm
-/

def coordinates : List Agreement :=
  ([.prathama, .madhyama, .uttama] : List B018.Person).flatMap fun person =>
    ([.eka, .dvi, .bahu] : List B018.Vacana).map fun number => ⟨person, number⟩

def ordered (m : Mood) (d : Pada) :=
  B008.assign coordinates
    (B061.assignedSeries (if m = .lat then .lat else .lot) (to61 d))

def citation (m : Mood) (a : Agreement) (d : Pada) : Option String :=
  (ordered m d).bind (List.lookup a)

-- coverage: 1.3.10 | ordered_assignment | Matching the nine coordinates in order to the independently assigned endings recovers their exact names in both series.
-- coverage: 1.4.101 | ordered_assignment | Each series restarts the order of three persons after the preceding nine positions.
-- coverage: 1.4.102 | ordered_assignment | Within each person triplet singular, dual and plural have the same order.
-- coverage: 3.4.78 | ordered_assignment | In laṭ and loṭ the ordered input table and the assigned token agree for all eighteen marked tiṅ names.
-- connects: Panini.Batch.B008 | Panini.Batch.B061 | ordered_assignment | Use the equal-enumeration operation on the array of assigned names and both grammatical coordinates.
-- connects: Panini.Batch.B008 | Panini.Batch.B018 | ordered_assignment | Independent lookup of the aligned pair agrees with the finite index computed from the person and number.
-- connects: Panini.Grammar.Personal | Panini.Batch.B018 | ordered_assignment | The underlying token identifies the same marked name as the position in the tiṅ inventory.
theorem ordered_assignment (m : Mood) (a : Agreement) (d : Pada) :
    citation m a d = (token m a d).affix.map B061.Ending.citation ∧
    citation m a d = some (B018.tingNames.get (B018.selectTing d a.person a.number)) := by
  rcases a with ⟨p,n⟩
  cases m <;> cases d <;> cases p <;> cases n <;> exact ⟨rfl,rfl⟩

theorem unequal_block (m : Mood) (d : Pada) (xs : List Agreement) :
    B008.assign xs (B061.assignedSeries (if m = .lat then .lat else .lot) (to61 d)) = none ↔
      xs.length ≠ 9 := by
  rw [B008.unequal_rejected]
  cases m <;> cases d <;> rfl

structure Output where
  source : String
  material : String
  deriving DecidableEq, Repr

def endings (m : Mood) (v : Verb) (r : Reading) : List Output :=
  (choices v r).filterMap fun d =>
    (citation m (controller r) d).map fun c => ⟨c, suffix m (controller r) d⟩

def output (m : Mood) (a : Agreement) (d : Pada) : Output :=
  ⟨B018.tingNames.get (B018.selectTing d a.person a.number), suffix m a d⟩

-- connects: Panini.Batch.B008 | Panini.Grammar.Personal | endings_eq | No available series is lost between ordered assignment and ordinary personal suffix realization.
theorem endings_eq (m : Mood) (v : Verb) (r : Reading) :
    endings m v r = (choices v r).map (output m (controller r)) := by
  unfold endings
  simp only [fun d => (ordered_assignment m (controller r) d).2, Option.map_some]
  simp [output, Function.comp_def]

-- connects: Panini.Batch.B009 | Panini.Grammar.Personal | recover | Given agreement and mood, the realized ending identifies membership in the chosen series independently of the marked citation.
theorem recover (m : Mood) (v : Verb) (r : Reading) (d : Pada) :
    suffix m (controller r) d ∈ (endings m v r).map Output.material ↔ d ∈ choices v r := by
  rw [endings_eq, List.map_map, List.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩
    change suffix m (controller r) p = suffix m (controller r) d at he
    have h := Grammar.Personal.series_separated m (controller r)
    have hd : p = d := by cases p <;> cases d <;> first | rfl | exact (h he).elim | exact (h he.symm).elim
    exact hd ▸ hp
  · exact fun h => ⟨d,h,rfl⟩

theorem recover_middle (m : Mood) (v : Verb) (a : Agreement) (e : B009.Event)
    (f : B012.Fruit) :
    suffix m a .atmane ∈ (endings m v (.agent a e f)).map Output.material ↔
      Earlier v e ∨ (v = .kr ∨ ∃ left, v = .buy left) ∧ f ≠ .other :=
  (recover m v (.agent a e f) .atmane).trans (middle_agent_iff v a e f)

def readSlot (s : B009.Slot) : Agreement :=
  ⟨match s.person with
    | .prathama => .prathama | .madhyama => .madhyama | .uttama => .uttama,
   match s.number with
    | .singular => .eka | .dual => .dvi | .plural => .bahu⟩

-- connects: Panini.Batch.B009 | Panini.Grammar.Personal | granted_ending | The exact ending emitted upstream recovers the assigned personal slot for every role, including impersonal third singular.
theorem granted_ending (m : Mood) (v : Verb) (r : Reading) (e : B009.Ending)
    (hg : grant v r = some e) :
    endings m v r = [output m (readSlot e.slot) .atmane] := by
  have hs : e.slot = grantSlot (controller r) := by
    cases r with
    | process => exact ((B009.nonagent_endings (root v) (frame v) (grantSlot imperson) e).1.mp hg)
    | patient a => exact ((B009.nonagent_endings (root v) (frame v) (grantSlot a) e).2.mp hg)
    | agent a ev f => exact ((agent_offer v a ev f e).mp hg).2
  have hslot (a : Agreement) : readSlot (grantSlot a) = a := by
    rcases a with ⟨p,n⟩
    cases p <;> cases n <;> rfl
  rw [endings_eq, normal_form, mandatory, hg, hs, hslot]
  rfl

/-!
## A separate check on ni and viś

Take a single analysed modifier or none. The comparison uses ni and pra,
each either a preverb or a relational particle. The ordinary finite
test may look past augments belonging to the verb. The desiderative
model receives the same modifier, with no augment in the modifier list.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
-/

inductive ContextWord where
  | bare | ni | pra | relationNi | relationPra
  deriving DecidableEq, Repr

def before : ContextWord → List B009.Left
  | .bare => []
  | .ni => [.upasarga .ni]
  | .pra => [.upasarga .pra]
  | .relationNi => [.karmapravacaniya .ni]
  | .relationPra => [.karmapravacaniya .pra]

def modifiers : ContextWord → List B011.Modifier
  | .bare => []
  | .ni => [.upasarga .ni]
  | .pra => [.upasarga .pra]
  | .relationNi => [.relational .ni]
  | .relationPra => [.relational .pra]

-- coverage: 1.3.62 | vis_san | On single-modifier viś the desiderative preserves the ni preverb condition, excluding relational ni.
-- connects: Panini.Batch.B009 | Panini.Batch.B011 | vis_san | After skipping verbal augments the preverb grant agrees exactly with the desiderative choice.
theorem vis_san (w : ContextWord) (n : Nat) (a : Agreement) (f : B012.Fruit) :
    let v := Verb.enter (List.replicate n .augment ++ before w)
    .atmane ∈ choices v (.agent a {} f) ↔
      B011.choose .vis {modifiers := modifiers w} .san = .atmane := by
  have hskip : B009.preverb (List.replicate n .augment ++ before w) =
      B009.preverb (before w) := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, B009.preverb] using ih
  have no : ¬Exchange {} := by
    intro h
    obtain ⟨i,j,_,hi,_⟩ := h.1
    contradiction
  dsimp only
  rw [middle_agent_iff, B011.vis_keeps_ni_condition]
  simp only [Earlier, no, PrefixGrant, Nearest, ← B009.preverb_iff, hskip,
    reduceCtorEq, exists_const, false_and, or_false, false_or]
  cases w <;> decide

theorem controls :
    let a : Agreement := ⟨.prathama, .eka⟩
    let e : B009.Event := { tasks := [(3,4), (4,3)] }
    let u : Reading := .agent a {} .other
    let d : Agreement := ⟨.prathama, .dvi⟩
    endings .lat .edh u = [⟨"ta","te"⟩] ∧
    endings .lat .bhu u = [⟨"tip","ti"⟩] ∧
    endings .lat (.buy [.upasarga .vi]) u = [⟨"ta","te"⟩] ∧
    endings .lat (.buy []) (.agent a {} .byWord) = [⟨"tip","ti"⟩, ⟨"ta","te"⟩] ∧
    endings .lat (.win [.upasarga .para]) u = [⟨"ta","te"⟩] ∧
    endings .lat (.win [.separateWord, .upasarga .para]) u = [⟨"tip","ti"⟩] ∧
    endings .lat .ordinary (.agent d e .other) = [⟨"ātām","āte"⟩] ∧
    endings .lat .ordinary (.agent d {e with linked := [.anyonya]} .other) = [⟨"tas","tas"⟩] ∧
    endings .lat .ordinary (.agent d {e with motion := true} .other) = [⟨"tas","tas"⟩] ∧
    endings .lat .ordinary (.patient d) = [⟨"ātām","āte"⟩] ∧
    endings .lat .ordinary .process = [⟨"ta","te"⟩] := by decide

end Panini.Derivation.VoiceDefaults
