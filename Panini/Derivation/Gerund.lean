import Panini.Batch.B023
import Panini.Batch.B058
import Panini.Batch.B059
import Panini.Batch.B060
import Panini.Batch.B128
import Panini.Batch.B161
import Panini.Batch.B181
import Panini.Integration.Direct

/-!
# What is repeated in a gerund construction?

The input describes an earlier episode and a continuation. Both intervals
are closed and the entire earlier episode must precede the continuation.
This limits the test domain. It does not decide simultaneous readings.

* In the vid example the domain lists people known to the agent and the
  record lists those fed. In the distributive viś example the domain lists
  the houses under discussion and the record lists those entered. We ask
  for nonempty coverage, allowing other participants and duplicates.
* In the action reading each record entry denotes one entry into a house.
  This reading counts acts, even with one repeated object. A nonempty list
  encodes one occurrence plus B058's extra occurrences. No inference of
  habitual meaning from raw observations is claimed. The speaker chooses
  the focus, which determines what the identifiers mean.

The output stops before the finite continuation and external sandhi.
The lexical items, object role, ordinary register, prefix analysis and
graded verbal bases are supplied. Only the specified readings are tested.
No ordinary paraphrases are enumerated when a distributive reading fails.

Kāśikā and Nyāsa, especially the question why 56 repeats an existing
license when ktvā too remains possible, and the two sites of doubling.
* https://avg-sanskrit.org/sutras/3-4-21.html
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.29.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.56.htm
* https://sanskritdictionary.com/panini/2-2-21
-/
namespace Panini.Derivation.Gerund

open Batch

structure Episode where
  earlier : B058.Event
  later : B058.Event
  domain : List Nat
  acts : List Nat

inductive Focus where
  | known | houses | action
  deriving Repr, DecidableEq

def Complete (e : Episode) : Prop :=
  e.domain ≠ [] ∧ ∀ x ∈ e.domain, x ∈ e.acts

def eligible (e : Episode) : Bool := B059.coversAll e.domain e.acts

theorem eligible_iff (e : Episode) : eligible e = true ↔ Complete e :=
  B059.coversAll_iff _ _

/-- Only the viś readings project to the scene of 3.4.56. -/
def scene (e : Episode) : Focus → B060.Scene
  | .houses => if eligible e then .allTargets else .ordinary
  | .action => if 2 ≤ e.acts.length then .repeatedAction else .ordinary
  | .known => .ordinary

def entering (s : B060.Scene) : B060.Nominal :=
  { form := .acc, role := .object, root := .vis, preverb := .anuPra, scene := s }

/-- The input to 2.2.20–21 is a list of endings actually prescribed in
the presence of this upapada. The independent ktvā of 21–22 stays out. -/
def compoundOptions (n : Nat) (available : List B023.Ending) : List Bool :=
  match B023.upapadaForce (.indecl n available .namul) with
  | none => []
  | some .required => [true]
  | some .optional => [true, false]

def entryOptions (s : B060.Scene) : List B060.Repetition :=
  let x := entering s
  let endings := (B060.nominalChoices x).map fun
    | .namul => B023.Ending.namul
    | .ktva => .ktva
    | .tumun => .tumun
  (compoundOptions 56 endings).filterMap (B060.repetition x)

-- coverage: 2.2.21 | entryOptions_eq | The accusative upapada permits both structures only when the viś reading supplies ṇamul.
-- coverage: 3.4.56 | entryOptions_eq | With geha the omitted repetition in the compound contrasts with noun or action doubling outside it.
-- connects: Panini.Batch.B060 | Panini.Batch.B023 | entryOptions_eq | The actual nominal affix list feeds the optional compound decision and each branch determines a repetition site.
theorem entryOptions_eq (s : B060.Scene) :
    entryOptions s = match s with
      | .allTargets => [.neither, .noun]
      | .repeatedAction => [.neither, .verb]
      | _ => [] := by
  cases s <;> decide

def knownOptions (e : Episode) : List String :=
  let ws := B059.forms "brāhmaṇa" .object .vidKnow (some (.other "bhuj"))
    (.distribution e.domain e.acts)
  let options := compoundOptions 29 (ws.map fun _ => .namul)
  if true ∈ options then ws else []

-- coverage: 3.4.29 | known_iff | The single vid meaning know with brāhmaṇa as object requires every known participant to be fed.
-- coverage: 2.2.20 | known_iff | Only the compound is licensed at 29 when this distributive vid route supplies ṇamul.
-- connects: Panini.Batch.B059 | Panini.Batch.B023 | known_iff | A successful vid computation supplies the sole ending, which requires compounding outside the later optional range.
theorem known_iff (e : Episode) :
    (knownOptions e = ["brāhmaṇavedam"] ↔ Complete e) ∧
    (compoundOptions 29 ((B059.forms "brāhmaṇa" .object .vidKnow (some (.other "bhuj"))
      (.distribution e.domain e.acts)).map fun _ => .namul) = [true] ↔ Complete e) := by
  rw [← eligible_iff]
  unfold knownOptions eligible
  simp only [B059.forms, B059.pairedBase, B059.independent]
  cases B059.coversAll e.domain e.acts <;> decide

/-! ## Realization

We retain the edition's spelling difference between the compound
गेहानुप्रविशम् and free अनुप्रवेशम् in the Kāśikā ad 56 linked above.
This transcribes that witness and posits no productive grade alternation.
The a + a junction alone goes through the SLP1 kernel. The lexical
continuation is in IAST. The noun uses the neuter geha paradigm. -/

def house : String := Integration.Direct.form "geh" .acc .singular

def joinAtA (left right : String) : String :=
  let vowel := B128.homogeneous [] .a .short .a .short []
  left ++ String.mk (vowel.map fun c => if c = 'A' then 'ā' else c) ++ right

-- coverage: 6.1.101 | joinAtA_eq | The short a pair inside geha plus anu contracts to ā with arbitrary IAST flanks.
theorem joinAtA_eq (l r : String) : joinAtA l r = l ++ "ā" ++ r := by
  unfold joinAtA
  rw [(B128.homogeneous_contracts [] [] .a .short .short).1]
  rfl

/-- B181 needs syllables. The accent tags are inert here, as only spelling
and the āmreḍita flag are read. The lexical split is ge + ham. -/
def nounTokens : List B181.Token :=
  B181.emit .nominal .distributed
    [⟨house.take 2, .anudatta⟩, ⟨house.drop 2, .anudatta⟩] false

def spell (t : B181.Token) : String := String.join (B181.bare t.form)

-- coverage: 8.1.4 | distributed_noun | Two copies of the accusative singular when the houses are distributed.
-- coverage: 8.1.2 | distributed_noun | The second geham alone carries the āmreḍita designation.
-- connects: Panini.Integration.Direct | Panini.Batch.B181 | distributed_noun | Inflect the free object geha before applying distributive repetition.
theorem distributed_noun :
    nounTokens.map spell = ["geham", "geham"] ∧
    nounTokens.map B181.Token.amredita = [false, true] := by decide

abbrev Words := List String

def entryWords : B060.Repetition → Words
  | .neither => [joinAtA "geh" "nupraviśam"]
  | .noun => nounTokens.map spell ++ ["anupraveśam"]
  | .verb => [house, "anupraveśam", "anupraveśam"]

/-- The verbal doubling is prescribed by the gerund readings themselves.
B181's finite-verb branch is inapplicable here. -/
inductive Route where
  | prior | frequent | known | entry
  deriving Repr, DecidableEq

structure Path where
  route : Route
  words : Words
  deriving Repr, DecidableEq

/-- Only the inner pra + viś formation is sent through B161. The outer
anu is fixed. The stem and the spelling of the lyap result are lexical. -/
def generalWords : B058.Realization → Option Path
  | .single .ktva =>
    if "lyap" ∈ B161.absolutiveChoices .ordinary (some .pra) "ktvā"
    then some ⟨.prior, [house, "anupraviśya"]⟩ else none
  | .twice .ktva =>
    if "lyap" ∈ B161.absolutiveChoices .ordinary (some .pra) "ktvā"
    then some ⟨.frequent, [house, "anupraviśya", "anupraviśya"]⟩ else none
  | .twice .namul => some ⟨.frequent, [house, "anupraveśam", "anupraveśam"]⟩
  | _ => none

def general (e : Episode) : List Path :=
  match e.acts with
  | [] => []
  | _ :: more =>
    (B058.sequenceForms e.earlier e.later (.plain more.length)).filterMap generalWords

def viaObject (e : Episode) (f : Focus) : List Path :=
  if B058.prior e.earlier e.later then
    match f with
    | .known => (knownOptions e).map fun w => ⟨.known, [w]⟩
    | _ => (entryOptions (scene e f)).map fun site => ⟨.entry, entryWords site⟩
  else []

def paths (e : Episode) (f : Focus) : List Path :=
  viaObject e f ++ if f = .action then general e else []

def outputs (e : Episode) (f : Focus) : List Words :=
  ((paths e f).map Path.words).eraseDups

def knownWord : Words := ["brāhmaṇavedam"]
def compound : Words := ["gehānupraviśam"]
def distributed : Words := ["geham", "geham", "anupraveśam"]
def repeated : Words := ["geham", "anupraveśam", "anupraveśam"]
def once : Words := ["geham", "anupraviśya"]
def often : Words := ["geham", "anupraviśya", "anupraviśya"]

-- coverage: 3.4.21 | general_eq | One entry licenses the plain earlier-action gerund exactly under strict same-agent precedence.
-- coverage: 3.4.22 | general_eq | A positive count of additional entries yields both repeated ṇamul and repeated ktvā realized as lyap.
-- coverage: 7.1.37 | general_eq | The inner pra plus viś licenses ordinary lyap for the selected ktvā on each temporal route.
-- connects: Panini.Batch.B058 | Panini.Batch.B161 | general_eq | Event order and occurrence count control how many instances of the ordinary prefixed absolutive occur.
theorem general_eq (e : Episode) :
    general e = if B058.prior e.earlier e.later then
      match e.acts with
      | [] => []
      | [_] => [⟨.prior, once⟩]
      | _ :: _ :: _ => [⟨.frequent, repeated⟩, ⟨.frequent, often⟩]
    else [] := by
  unfold general
  by_cases h : B058.prior e.earlier e.later
  · rw [if_pos h]
    match e.acts with
    | [] => rfl
    | [_] => simp only [B058.sequenceForms, if_pos h]; rfl
    | _ :: _ :: _ => simp only [B058.sequenceForms, if_pos h]; rfl
  · simp only [B058.sequenceForms, if_neg h]
    cases e.acts <;> rfl

/-! ## Forward and inverse characterization -/

theorem known_eq (e : Episode) :
    knownOptions e = if eligible e then ["brāhmaṇavedam"] else [] := by
  unfold knownOptions eligible
  simp only [B059.forms, B059.pairedBase, B059.independent]
  cases B059.coversAll e.domain e.acts <;> rfl

-- connects: Panini.Batch.B059 | Panini.Batch.B060 | viaObject_eq | The same nonempty finite coverage test grounds vid and the distributive scene of viś, while repeated viś counts acts.
-- connects: Panini.Batch.B060 | Panini.Batch.B181 | viaObject_eq | Only the uncombined distributive choice generates the doubled object geham.
-- connects: Panini.Batch.B060 | Panini.Batch.B128 | viaObject_eq | Both viś readings select the same internal merger in the compound branch.
theorem viaObject_eq (e : Episode) (f : Focus) :
    viaObject e f = if B058.prior e.earlier e.later then
      match f with
      | .known => if eligible e then [⟨.known, knownWord⟩] else []
      | .houses => if eligible e then [⟨.entry, compound⟩, ⟨.entry, distributed⟩] else []
      | .action => if 2 ≤ e.acts.length then [⟨.entry, compound⟩, ⟨.entry, repeated⟩] else []
    else [] := by
  unfold viaObject
  split
  · cases f with
    | known => rw [known_eq]; cases eligible e <;> rfl
    | houses =>
      simp only [entryOptions_eq, scene]
      cases eligible e <;> rfl
    | action =>
      by_cases n : 2 ≤ e.acts.length <;> simp only [entryOptions_eq, scene, n,
        if_false, if_true] <;> rfl
  · rfl

-- connects: Panini.Batch.B058 | Panini.Batch.B060 | repeated_paths | Under iteration 22 and 56 converge on the same free ṇamul words, only 56 gives the compound and only 22 retains the ktvā alternative.
theorem repeated_paths (e : Episode) :
    paths e .action = [⟨.entry, compound⟩, ⟨.entry, repeated⟩,
      ⟨.frequent, repeated⟩, ⟨.frequent, often⟩] ↔
    e.earlier.actor = e.later.actor ∧ e.earlier.finish < e.later.start ∧
      2 ≤ e.acts.length := by
  rw [paths, viaObject_eq, if_pos rfl, general_eq]
  by_cases h : B058.prior e.earlier e.later
  · simp only [if_pos h, h.1, h.2, and_self, true_and]
    match e.acts with
    | [] => decide
    | [_] => simp
    | _ :: _ :: _ => simp
  · simp only [if_neg h]
    simp
    exact fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim

/-- A description in terms of participants, time and whole uninflected
input records. This specification has no affix or compound computation. -/
def ReadingOf (e : Episode) (f : Focus) (w : Words) : Prop :=
  e.earlier.actor = e.later.actor ∧ e.earlier.finish < e.later.start ∧
    match f with
    | .known => Complete e ∧ w = knownWord
    | .houses => Complete e ∧ (w = compound ∨ w = distributed)
    | .action =>
      (e.acts.length = 1 ∧ w = once) ∨
      (2 ≤ e.acts.length ∧ (w = compound ∨ w = repeated ∨ w = often))

theorem outputs_eq (e : Episode) (f : Focus) :
    outputs e f = if B058.prior e.earlier e.later then
      match f with
      | .known => if eligible e then [knownWord] else []
      | .houses => if eligible e then [compound, distributed] else []
      | .action =>
        match e.acts with
        | [] => []
        | [_] => [once]
        | _ :: _ :: _ => [compound, repeated, often]
    else [] := by
  rw [outputs, paths, viaObject_eq, general_eq]
  by_cases h : B058.prior e.earlier e.later
  · simp only [if_pos h]
    cases f with
    | known => cases eligible e <;> rfl
    | houses => cases eligible e <;> rfl
    | action =>
      simp only [if_pos rfl]
      match e.acts with
      | [] => rfl
      | [_] => rfl
      | _ :: _ :: _ => rw [if_pos (by simp)]; rfl
  · simp [h]; rfl

theorem outputs_iff (e : Episode) (f : Focus) (w : Words) :
    w ∈ outputs e f ↔ ReadingOf e f w := by
  unfold ReadingOf
  rw [outputs_eq, ← and_assoc]
  change _ ↔ B058.prior e.earlier e.later ∧ _
  by_cases h : B058.prior e.earlier e.later
  · simp only [if_pos h, h, true_and]
    cases f with
    | known | houses => simp only [← eligible_iff]; cases eligible e <;> simp
    | action =>
      match e.acts with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => simp
  · simp [h]

def analyze (e : Episode) (w : Words) : List Focus :=
  [Focus.known, .houses, .action].filter fun f => decide (w ∈ outputs e f)

theorem analyze_iff (e : Episode) (w : Words) (f : Focus) :
    f ∈ analyze e w ↔ ReadingOf e f w := by
  rw [analyze, List.mem_filter, decide_eq_true_eq, outputs_iff]
  have hall : f ∈ [Focus.known, .houses, .action] := by cases f <;> decide
  exact and_iff_right hall

/-- A single connected utterance is compatible with both focuses precisely
when all relevant houses were entered and there were at least two entries.
The entries need not concern different houses. -/
theorem ambiguous_iff (e : Episode) (w : Words) :
    (.houses ∈ analyze e w ∧ .action ∈ analyze e w) ↔
      B058.prior e.earlier e.later ∧ Complete e ∧ 2 ≤ e.acts.length ∧ w = compound := by
  rw [analyze_iff, analyze_iff]
  constructor
  · rintro ⟨⟨a, t, all, hw⟩, ⟨_, _, h⟩⟩
    refine ⟨⟨a, t⟩, all, ?_⟩
    rcases hw with rfl | rfl <;>
      rcases h with ⟨_, h⟩ | ⟨n, h | h | h⟩
    all_goals first | exact ⟨n, rfl⟩ | exfalso; revert h; decide
  · rintro ⟨⟨a, t⟩, all, n, rfl⟩
    exact ⟨⟨a, t, all, .inl rfl⟩, ⟨a, t, .inr ⟨n, .inl rfl⟩⟩⟩

theorem blocked (e : Episode) (f : Focus)
    (h : e.earlier.actor ≠ e.later.actor ∨ e.later.start ≤ e.earlier.finish) :
    outputs e f = [] := by
  have hn : ¬ B058.prior e.earlier e.later :=
    fun ⟨a, t⟩ => h.elim (fun h' => h' a) (fun h' => Nat.not_lt_of_ge h' t)
  rw [outputs_eq, if_neg hn]

theorem missing_object (e : Episode) (x : Nat) (hx : x ∈ e.domain) (hn : x ∉ e.acts) :
    outputs e .known = [] ∧ outputs e .houses = [] := by
  have bad : eligible e ≠ true := fun h => hn (((eligible_iff e).mp h).2 x hx)
  simp [outputs_eq, bad]

private def sample (domain acts : List Nat) : Episode :=
  ⟨⟨1, 0, 4, by decide⟩, ⟨1, 5, 6, by decide⟩, domain, acts⟩

example : outputs (sample [3, 4] [4, 3]) .known = [["brāhmaṇavedam"]] ∧
    outputs (sample [3, 4] [4, 3]) .houses =
      [["gehānupraviśam"], ["geham", "geham", "anupraveśam"]] ∧
    outputs (sample [3, 4] [4, 3]) .action =
      [["gehānupraviśam"], ["geham", "anupraveśam", "anupraveśam"],
        ["geham", "anupraviśya", "anupraviśya"]] := by decide

example : analyze (sample [3, 4] [4, 3]) compound = [.houses, .action] ∧
    analyze (sample [3, 4] [4, 3]) repeated = [.action] ∧
    analyze (sample [3, 4] [4, 3]) distributed = [.houses] ∧
    analyze (sample [3, 4] [3, 3]) compound = [.action] ∧
    analyze (sample [3, 4] [4, 3]) ["geham", "anupraveśam"] = [] := by decide

example : outputs (sample [3, 4] [3]) .action = [["geham", "anupraviśya"]] ∧
    outputs (sample [3, 4] [3, 3]) .known = [] ∧
    outputs (sample [] [3]) .houses = [] ∧
    outputs (sample [3] []) .action = [] ∧
    outputs {sample [3] [3, 3] with later := ⟨2, 5, 6, by decide⟩} .action = [] ∧
    outputs {sample [3] [3, 3] with later := ⟨1, 4, 6, by decide⟩} .houses = [] := by decide

end Panini.Derivation.Gerund
