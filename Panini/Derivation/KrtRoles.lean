import Panini.Batch.B015
import Panini.Batch.B027
import Panini.Batch.B060
import Panini.Batch.B159
import Panini.Derivation.LocativeCompounds
import Panini.Derivation.VerbalCompound
import Panini.Derivation.VerbalDomains
import Panini.Grammar.Roles
import Panini.Grammar.Visarga

/-!
# What a kṛt word denotes and what its dependents disclose

Two inverse problems in 3.4.67–76. First, identify possible referents
of lexicalized words from facts about an event. A threat points from
the source to the endangered participant. An intended ownership edge
points from the recipient to the gift. A distinct event or a noun
attachment is immaterial. The goghna epithet requires eligibility for
the honour, with no claim about an actual killing. The three fear
terms are fixed uṇādi entries. A caller supplies any ordinary uṇādi
word as nonexceptional, since the bhīmādi group is larger than this sample.

Second, compare ordinary finite kṛ with kṛt heads through their
case frames. The output is a list of words before external sandhi.
Use one male agent, at most one overt masculine object, and masculine
predicate agreement with either. Process and place nouns are neuter.
For the place reading we show the agent alone as a dependent, as in
the examples under 2.3.68. No predictions about additional dependents,
absolute uses of the transitive roots, possession readings of bhukta,
accent, non-past kta, or the interpretation of arbitrary names.

Kāśikā and Nyāsa on the readings and examples
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.67.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.68.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.69.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.74.htm
* https://sanskritdictionary.com/panini/3-4-75
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm

Participants, dependents and stem operations
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Derivation.KrtRoles

open Batch Grammar
open B061 (Role)

/-! ## The fixed recipient and source lexicon -/

inductive Name where
  | dasha | goghna | bhima | bhisma | bhayanaka
  deriving DecidableEq, Repr

def Name.noun : Name → B061.Noun
  | .dasha => .dasha | .goghna => .goghna
  | .bhima => .unadi "bhīma" | .bhisma => .unadi "bhīṣma" | .bhayanaka => .unadi "bhayānaka"

/-- The stipulated ṭak of goghna is supplied here, independent of
the different conditions on productive han compounds. -/
def Name.stem (n : Name) : String :=
  match n.noun with
  | .dasha => "dāś" ++ "a"
  | .goghna => "go" ++ VerbalCompound.iast (VerbalCompound.member .tak)
  | .unadi w => w

def Name.word (n : Name) (num : B063.Count) :=
  Paradigm.form (String.mk n.stem.toList.dropLast) .masc .nom num

def Name.gift : Name → Bool
  | .dasha | .goghna => true
  | _ => false

def Name.event (n : Name) (i pivot : Nat) : B014.Event Nat :=
  ⟨i, if n.gift then .give else .hazard .fear, pivot⟩

def Name.target (n : Name) : B014.Role :=
  if n.gift then .sampradana else .apadana

def bridge : B014.Role → Role
  | .apadana => .source | .sampradana => .recipient | .karman => .object

def candidates (rs : List (Nat × B014.Role)) : List (Role × Nat) :=
  rs.map fun (x,r) => (bridge r, x)

def eligible (n : Name) (honoured : List Nat) (x : Nat) : Bool :=
  decide (n ≠ .goghna ∨ x ∈ honoured)

def named (n : Name) (i pivot : Nat) (fs : List (B014.Fact Nat)) (honoured : List Nat) :=
  let args := candidates (B014.resolve (n.event i pivot) fs)
  (B061.referents n.noun args).filter (eligible n honoured)

theorem target_iff (n : Name) (r : B014.Role) :
    B061.selected n.noun (bridge r) = true ↔ r = n.target := by
  cases n <;> cases r <;> decide

theorem selected_iff (n : Name) (rs : List (Nat × B014.Role)) (x : Nat) :
    x ∈ B061.referents n.noun (candidates rs) ↔ (x,n.target) ∈ rs := by
  simp only [B061.referents, candidates, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨⟨y,r⟩, hy, rfl⟩,hr⟩, rfl⟩
    change B061.selected n.noun (bridge r) = true at hr
    rw [← (target_iff ..).mp hr]
    exact hy
  · intro hx
    exact ⟨_, ⟨⟨_,hx,rfl⟩,(target_iff n n.target).mpr rfl⟩,rfl⟩

def Name.relation (n : Name) : B014.Relation :=
  if n.gift then .plannedOwnership else .threatens

private theorem fact_iff (n : Name) (i pivot x : Nat) (f : B014.Fact Nat) :
    B014.assign (n.event i pivot) f = some (x,n.target) ↔
      f = ⟨.action i,x,n.relation,pivot⟩ := by
  rcases f with ⟨g,y,r,z⟩
  unfold Name.event Name.target Name.relation
  cases n.gift <;> cases r <;> simp [B014.assign_iff, B014.orientation, B014.designation,
    and_comm, and_left_comm, and_assoc]

-- coverage: 1.4.25 | named_iff | A threatening source must point to the endangered participant of this very action.
-- coverage: 1.4.32 | named_iff | Intended ownership is anchored to the specified gift.
-- coverage: 3.4.73 | named_iff | Dāśa and goghna select a recipient with the extra honoured-guest condition for goghna.
-- coverage: 3.4.74 | named_iff | The three fixed fear terms select only the source role from event-linked facts.
-- connects: Panini.Batch.B014 | Panini.Batch.B061 | named_iff | Lexical selection requires an actual role recovered from the correct event, orientation and pivot.
theorem named_iff (n : Name) (i pivot x : Nat) (fs : List (B014.Fact Nat)) (hs : List Nat) :
    x ∈ named n i pivot fs hs ↔
      ⟨.action i,x,n.relation,pivot⟩ ∈ fs ∧ (n ≠ .goghna ∨ x ∈ hs) := by
  simp [named, List.mem_filter, selected_iff, eligible, B014.resolve, List.mem_filterMap,
    fact_iff]

/-- For a supplied ordinary uṇādi noun these same resolved roles
only pass the exclusion screen when they are objects. This is a
screen on possible roles, not a prescription of a word's meaning. -/
-- coverage: 3.4.75 | ordinary_iff | Among resolved object, source and recipient edges only the object is available for an ordinary uṇādi entry.
-- connects: Panini.Batch.B014 | Panini.Batch.B061 | ordinary_iff | The ordinary uṇādi filter cannot refer to a recipient or source in an event graph.
theorem ordinary_iff (s : String) (h : s ∉ ["bhīma","bhīṣma","bhayānaka"])
    (e : B014.Event Nat) (fs : List (B014.Fact Nat)) (x : Nat) :
    x ∈ B061.referents (.unadi s) (candidates (B014.resolve e fs)) ↔
      ∃ f ∈ fs, B014.assign e f = some (x,.karman) := by
  rw [B061.residualUnadi _ h]
  simp only [candidates, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨y,r,hm,rfl,rfl⟩,hs,hr,_⟩
    cases r with
    | apadana => exact (hs rfl).elim
    | sampradana => exact (hr rfl).elim
    | karman => exact List.mem_filterMap.mp hm
  · intro h₁
    exact ⟨.object,⟨x,.karman,List.mem_filterMap.mpr h₁,rfl,rfl⟩, by decide⟩

def names : List Name := [.dasha,.goghna,.bhima,.bhisma,.bhayanaka]

def readName (word : String) : List (Name × B063.Count) :=
  (names.flatMap fun n => [tup n .sg,tup n .du,tup n .pl]).filter fun p =>
    p.1.word p.2 == word
where tup (n : Name) (c : B063.Count) := (n,c)

-- connects: Panini.Derivation.VerbalCompound | Panini.Grammar.Paradigm | name_inverse | The stipulated ṭak member and the other four stems remain distinct across all fifteen nominatives.
theorem name_inverse (n : Name) (k : B063.Count) :
    readName (n.word k) = [(n,k)] := by
  cases n <;> cases k <;> decide +kernel

def who (word : String) (i pivot : Nat) (fs : List (B014.Fact Nat)) (hs : List Nat) :=
  (readName word).flatMap fun (n,_) => named n i pivot fs hs

theorem who_iff (n : Name) (k : B063.Count) (i p x : Nat) (fs : List (B014.Fact Nat))
    (hs : List Nat) :
    x ∈ who (n.word k) i p fs hs ↔
      ⟨.action i,x,n.relation,p⟩ ∈ fs ∧ (n ≠ .goghna ∨ x ∈ hs) := by
  simp [who, name_inverse, named_iff]

/-- Each edge is scoped to the participant group in a nominative.
The group number is already known. The input may repeat evidence. -/
def evidence : List (B014.Fact Nat) :=
  [⟨.action 3,5,.plannedOwnership,7⟩, ⟨.action 3,6,.plannedOwnership,7⟩,
   ⟨.action 3,8,.threatens,7⟩, ⟨.noun 3,9,.threatens,7⟩,
   ⟨.action 4,9,.threatens,7⟩, ⟨.action 3,7,.threatens,9⟩]

example : who "dāśaḥ" 3 7 evidence [5] = [5,6] ∧
    who "goghnaḥ" 3 7 evidence [5] = [5] ∧
    who "goghnaḥ" 3 7 evidence [] = [] ∧
    who "bhīṣmaḥ" 3 7 evidence [] = [8] ∧
    who "bhayānakaḥ" 3 7 evidence [] = [8] ∧
    who "bhīmaḥ" 3 7 evidence [] = [8] := by decide +kernel

/-! ## From semantic readings to realized dependencies -/

inductive Head where
  | maker | finite | duty | made (onset : Bool)
  | sing | sit | go | eat
  deriving DecidableEq, Repr

/-- The representative roles are independent of participant numbering.
For the two-argument sample we include an understood object even when
its lexical expression is omitted from a place reading. -/
def use (x : Nat) : Head → B061.Use
  | .maker | .finite | .duty => ⟨"kṛ", some x, .other, false⟩
  | .made b => ⟨"kṛ", some x, .other, b⟩
  | .sing => ⟨"gā", some x, .other, false⟩
  | .sit => ⟨"ās", none, .fixed, false⟩
  | .go => ⟨"yā", some x, .motion, false⟩
  | .eat => ⟨"bhuj", some x, .ingestion, false⟩

def agentDefault : List Role :=
  (B060.complete .krt []).filterMap fun r =>
    if r = .agent then some .agent else none

/-- Use the unspecified-statement default for ṇvul alone.
A failed lexical or participant test never reopens that default. -/
def meanings (x : Nat) (h : Head) : List Role :=
  let u := use x h
  match h with
  | .maker => agentDefault
  | .finite => B061.readings u .lakara
  | .duty => (VerbalDomains.obligationStem .tavya).toList.flatMap fun s =>
      B061.readings u (.krtya s)
  | .sing => (LocativeCompounds.yatHeads .ga).flatMap fun s =>
      B061.readings u (.krtya s)
  | _ => B061.readings u .kta

-- coverage: 3.4.67 | readings_eq | Only the unspecified ṇvul statement starts with the general agent default.
-- coverage: 3.4.68 | readings_eq | The actual yat derivative geya adds the agent reading to the object reading.
-- coverage: 3.4.69 | readings_eq | Finite kṛ with a single object admits both agent and object.
-- coverage: 3.4.70 | readings_eq | Ordinary transitive kartavya and past kṛta have only an object reading.
-- coverage: 3.4.71 | readings_eq | The initial past phase adds an agent reading to transitive prakṛta.
-- coverage: 3.4.72 | readings_eq | Motion yā and intransitive sitting add the agent. Ordinary transitive eating lacks it.
-- connects: Panini.Batch.B060 | Panini.Batch.B061 | readings_eq | A default on an unspecified statement is contrasted with explicit non-agent and added agent paths.
-- connects: Panini.Derivation.LocativeCompounds | Panini.Batch.B061 | readings_eq | The spelling returned by the gā plus yat computation is the key to lexical role selection.
-- connects: Panini.Derivation.VerbalDomains | Panini.Batch.B061 | readings_eq | Deriving the duty and song kṛtyas distinguishes the ordinary from the exceptional role pattern.
theorem readings_eq (x : Nat) (h : Head) :
    meanings x h = match h with
      | .maker => [.agent]
      | .finite | .sing | .made true => [.object,.agent]
      | .made false | .duty => [.object]
      | .sit => [.process,.agent,.locus]
      | .go => [.object,.agent,.locus]
      | .eat => [.object,.locus] := by
  cases h with
  | made b => cases b <;> rfl
  | _ => rfl

/-- No dependency edges between participants are assumed.
Only the actor and the independently identified object can support a
site. The token identifiers are local to this one event. -/
structure Frame where
  actor : Nat
  patient : Nat
  site : Nat
  locations : List (Nat × Nat)

def Frame.scene (f : Frame) (h : Head) : B015.Scene :=
  {participants := [f.actor], controls := [], objects := (use f.patient h).objectId.toList,
    locations := f.locations}

def Frame.support (f : Frame) (h : Head) := B015.supports (f.scene h) f.site

def Frame.who (f : Frame) (h : Head) : Role → Option Nat
  | .agent => some f.actor
  | .object => (use f.patient h).objectId
  | .locus => some f.site
  | _ => none

def choices (f : Frame) (h : Head) :=
  (meanings f.patient h).filter fun r => r != .locus || f.support h

theorem support_iff (f : Frame) (h : Head) :
    f.support h = true ↔ (f.actor,f.site) ∈ f.locations ∨
      (h ≠ .sit ∧ (f.patient,f.site) ∈ f.locations) := by
  have hw : f.support h = true ↔
      ∃ y, (y,f.site) ∈ f.locations ∧ (y = f.actor ∨ (h ≠ .sit ∧ y = f.patient)) := by
    cases h <;> simp [Frame.support, Frame.scene, B015.supports, B015.baseAgent,
      use, List.any_eq_true, Prod.exists, ← and_assoc]
  rw [hw]
  constructor
  · rintro ⟨y,hy,rfl | ⟨h₁,rfl⟩⟩
    · exact .inl hy
    · exact .inr ⟨h₁,hy⟩
  · rintro (ha|⟨h₁,hp⟩)
    · exact ⟨_,ha,.inl rfl⟩
    · exact ⟨_,hp,.inr ⟨h₁,rfl⟩⟩

-- coverage: 1.4.45 | place_iff | A locus must support the actor or, when present, the object of this action.
-- coverage: 3.4.76 | place_iff | The kta place reading of ās, yā and bhuj additionally requires a supported site.
-- connects: Panini.Batch.B015 | Panini.Batch.B061 | place_iff | A meaning which permits locus kta is restricted to actual supports in the participant graph.
theorem place_iff (f : Frame) (h : Head) :
    .locus ∈ choices f h ↔ (h = .sit ∨ h = .go ∨ h = .eat) ∧
      ((f.actor,f.site) ∈ f.locations ∨ (h ≠ .sit ∧ (f.patient,f.site) ∈ f.locations)) := by
  rw [choices, List.mem_filter, readings_eq, ← support_iff]
  cases h with
  | made b => cases b <;> simp
  | _ => simp

/-! ## Case frames and spellings

Slots in the local case calculation have canonical indices. They
identify an occurrence by its role, regardless of which individual
fills it. The output of Frame.who above resolves the actual individual.
-/

def expression (h : Head) (r : Role) : List B024.Mark :=
  let via := if h = .finite then B024.Exponent.ting else .krt
  match r with
  | .agent => [⟨⟨0,1,.kartr⟩,via⟩]
  | .object => [⟨⟨0,2,.karman⟩,via⟩]
  | _ => []

def casesOf (g : B027.Head) (r : B027.Role) : List B063.Case :=
  (B027.markKrt g ⟨0,r⟩ []).map fun
    | .gen => .gen | .instr => .instr | .acc => .acc | .dat => .dat

/-- The place reading of yāta and bhukta uses the same genitive
as in the Kāśikā on 2.3.68. Only the sitting case uses B027's
intransitive place noun model. Tavya supplies the passive kṛtya
case pattern also for geya when the latter denotes the object. -/
def actorCases (h : Head) (r : Role) : List B063.Case :=
  match h, r with
  | .sit, .locus => casesOf (.kta .intransitivePlace) .agent
  | _, .locus => [.gen]
  | .duty, .object | .sing, .object => casesOf .tavya .agent
  | _, _ => Roles.rows (expression h r) ⟨0,1,.kartr⟩ .plain .singular

def patientCases (h : Head) (r : Role) : List B063.Case :=
  match h, r with
  | .sit, _ | _, .locus => []
  | .maker, .agent => casesOf (.aka false) .object
  | .sing, .agent => casesOf .geya .object
  | _, _ => Roles.rows (expression h r) ⟨0,2,.karman⟩ .plain .singular

-- coverage: 2.3.68 | case_split | The genitive distinguishes a place of sitting from the instrumental of the process reading.
-- coverage: 2.3.69 | case_split | The niṣṭhā agent reading of prakṛta has accusative for its object, the patient reading instrumental for the agent.
-- coverage: 2.3.71 | case_split | A passive kṛtya offers two agent cases. In agentive geya the object has genitive alone.
-- connects: Panini.Batch.B027 | Panini.Grammar.Roles | case_split | The kṛt-specific dependent cases are compared with the ordinary roles after marking an expressed relation.
theorem case_split :
    actorCases .sit .locus = [.gen] ∧ actorCases .sit .process = [.instr] ∧
    patientCases (.made true) .agent = [.acc] ∧
    actorCases (.made true) .object = [.instr] ∧
    actorCases .duty .object = [.gen,.instr] ∧
    patientCases .sing .agent = [.gen] ∧ actorCases .sing .object = [.gen,.instr] ∧
    patientCases .sing .object = [.nom] := by decide

/-- Carry out the two substitutions in bhuj before the unaugmented
kta of eating. The O-marked homonym with n does not enter this use. -/
def eaten : List String :=
  (B187.forms (B187.participle "Buj") ⟨['B','u'],'j',['t','a']⟩).filterMap fun xs =>
    match xs with
    | ['B','u','g','t','a'] => some ("bhu" ++ Visarga.iast (B200.before .velar true false .t) ++ "ta")
    | _ => none

def maker : String :=
  VerbalCompound.iast (B170.strengthen (.ordinary .nit) "kf".toList ++
    B159.glideAffix true ['v','u'])

-- coverage: 7.1.1 | stem_changes | The stipulated nasal vu of ṇvul supplies aka in kāraka.
-- coverage: 7.2.115 | stem_changes | The ṇ marker of ṇvul produces ār in the kṛ derivative.
-- coverage: 8.2.30 | stem_changes | Final j of bhuj becomes g before the dental stop of kta.
-- coverage: 8.4.55 | stem_changes | The resulting g in bhugta devoices before t.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | stem_changes | Intermediate velarization and the following khar operation yield bhukta.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | stem_changes | The expanded ṇvul residue follows the strengthened root.
theorem stem_changes :
    maker = "kāraka" ∧
    B187.forms (B187.participle "Buj") ⟨['B','u'],'j',['t','a']⟩ = ["Bugta".toList] ∧
    eaten = ["bhukta"] := by decide

/-- Supply the kta inputs kṛ, ās with iṭ, and yā. Pra marks
the illustrative initial phase in this particular vocabulary. -/
def stems : Head → List String
  | .maker => [maker]
  | .finite => []
  | .duty => (VerbalDomains.obligationStem .tavya).toList
  | .sing => LocativeCompounds.yatHeads .ga
  | .made b => [(if b then "pra" else "") ++ "kṛ" ++ "ta"]
  | .sit => ["ās" ++ "i" ++ "ta"]
  | .go => ["yā" ++ "ta"]
  | .eat => eaten

def headWords (h : Head) (r : Role) : List String :=
  if h = .finite then
    VerbalDomains.finiteHead (if r = .agent then .tip else .ta)
  else
    (stems h).map fun s =>
      Paradigm.form (String.mk s.toList.dropLast)
        (if r = .process ∨ r = .locus then .neuter else .masc) .nom .sg

def patientBase : Head → String
  | .sing => "ślok" | .eat => "odan" | .go => "grām"
  | _ => "kaṭ"

def dependents (h : Head) (r : Role) : List String :=
  (patientCases h r).map fun c => Paradigm.form (patientBase h) .masc c .sg

abbrev Phrase := List String

private def realize (h : Head) (r : Role) : List Phrase :=
  (actorCases h r).flatMap fun c =>
    let a := Paradigm.form "devadatt" .masc c .sg
    (headWords h r).map fun word => a :: (dependents h r ++ [word])

def phrases (f : Frame) (h : Head) (r : Role) : List Phrase :=
  if r ∈ choices f h then realize h r else []

-- connects: Panini.Derivation.VerbalDomains | Panini.Grammar.Roles | finite_words | Realize both finite voices with the corresponding agent and patient cases on the same kṛ event.
-- connects: Panini.Derivation.VerbalDomains | Panini.Batch.B027 | finite_words | Changing to the passive obligation preserves nominative object marking and adds genitive as an alternative agent case.
theorem finite_words (f : Frame) :
    phrases f .finite .agent = [["devadattaḥ","kaṭam","karoti"]] ∧
    phrases f .finite .object = [["devadattena","kaṭaḥ","kriyate"]] ∧
    phrases f .maker .agent = [["devadattaḥ","kaṭasya","kārakaḥ"]] ∧
    phrases f .duty .object =
      [["devadattasya","kaṭaḥ","kartavyaḥ"], ["devadattena","kaṭaḥ","kartavyaḥ"]] ∧
    phrases f .duty .agent = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem initial_phase (f : Frame) (b : Bool) :
    phrases f (.made b) .agent =
      (if b then [["devadattaḥ","kaṭam","prakṛtaḥ"]] else []) ∧
    phrases f (.made b) .object =
      [["devadattena","kaṭaḥ", if b then "prakṛtaḥ" else "kṛtaḥ"]] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem song (f : Frame) :
    phrases f .sing .agent = [["devadattaḥ","ślokasya","geyaḥ"]] ∧
    phrases f .sing .object =
      [["devadattasya","ślokaḥ","geyaḥ"], ["devadattena","ślokaḥ","geyaḥ"]] :=
  ⟨rfl,rfl⟩

/-! ## Recovering the reading and its actual participant

Use a finite spelling index before checking whether the proposed site
is supported in this particular event. Every available realization has
a distinct head and role pair as its origin in this sample. A head word
alone would be insufficient.
-/

def heads : List Head :=
  [.maker, .finite, .duty, .made false, .made true, .sing, .sit, .go, .eat]

def index : List (Head × Role) :=
  heads.flatMap fun h => (meanings 0 h).map (h, ·)

def classify (w : Phrase) :=
  index.find? fun (h,r) => w ∈ realize h r

set_option maxHeartbeats 1000000 in
theorem recognize (h : Head) :
    ∀ r ∈ meanings 0 h, ∀ w ∈ realize h r, classify w = some (h,r) := by
  cases h with
  | made b => cases b <;> decide +kernel
  | _ => decide +kernel

def analyse (f : Frame) (w : Phrase) : Option (Head × Role × Option Nat) := do
  let (h,r) ← classify w
  guard (w ∈ phrases f h r)
  return (h,r,f.who h r)

theorem recover (f : Frame) (h : Head) (r : Role) (w : Phrase)
    (hw : w ∈ phrases f h r) : classify w = some (h,r) := by
  unfold phrases at hw
  split at hw
  · rename_i hr
    have hm := (List.mem_filter.mp hr).1
    rw [readings_eq] at hm
    have hz : r ∈ meanings 0 h := by rwa [readings_eq]
    exact recognize h r hz w hw
  · contradiction

theorem analyse_iff (f : Frame) (w : Phrase) (h : Head) (r : Role) (x : Option Nat) :
    analyse f w = some (h,r,x) ↔ w ∈ phrases f h r ∧ x = f.who h r := by
  constructor
  · unfold analyse
    cases classify w with
    | none => simp
    | some hr =>
      rcases hr with ⟨h',r'⟩
      by_cases hx : w ∈ phrases f h' r'
      · simp [guard,hx]
        rintro rfl rfl rfl
        exact ⟨hx,rfl⟩
      · simp [guard,hx]; intro hh; cases hh
  · rintro ⟨hw,rfl⟩
    simp [analyse, recover f h r w hw, guard, hw]

/-- Two surviving analyses cannot disagree on head or role even
between events. The actual individual can still vary with the event. -/
theorem unique {f g : Frame} {w : Phrase} {h k : Head} {r s : Role} {x y : Option Nat}
    (a : analyse f w = some (h,r,x)) (b : analyse g w = some (k,s,y)) :
    h = k ∧ r = s := by
  have ha := recover f h r w ((analyse_iff ..).mp a).1
  have hb := recover g k s w ((analyse_iff ..).mp b).1
  exact Prod.mk.inj (Option.some.inj (ha.symm.trans hb))

-- connects: Panini.Batch.B015 | Panini.Batch.B027 | sitting_inverse | Instrumental always recovers process here, while a genitive requires a supported site and returns precisely its identity.
theorem sitting_inverse (f : Frame) :
    analyse f ["devadattena","āsitam"] = some (.sit,.process,none) ∧
    (analyse f ["devadattasya","āsitam"] = some (.sit,.locus,some f.site) ↔
      (f.actor,f.site) ∈ f.locations) := by
  rw [analyse_iff, analyse_iff]
  have hp : Role.process ∈ choices f .sit := by simp [choices, readings_eq]
  have hl : Role.locus ∈ choices f .sit ↔ (f.actor,f.site) ∈ f.locations := by
    rw [place_iff]; simp
  constructor
  · rw [phrases, if_pos hp]
    exact ⟨List.mem_cons_self, rfl⟩
  · simp only [phrases, hl]
    split
    · exact iff_of_true ⟨List.mem_cons_self, rfl⟩ (by assumption)
    · simp_all

theorem place_words (f : Frame) (h : Head) (hh : h = .sit ∨ h = .go ∨ h = .eat) :
    phrases f h .locus =
      if f.support h then
        [["devadattasya", if h = .sit then "āsitam" else if h = .go then "yātam" else "bhuktam"]]
      else [] := by
  simp only [phrases, place_iff, ← support_iff]
  simp only [hh, true_and]
  split
  · rcases hh with rfl | rfl | rfl <;> rfl
  · rfl

def sample : Frame := ⟨1,2,3,[(2,3)]⟩

example : analyse sample ["devadattasya","āsitam"] = none ∧
    analyse sample ["devadattasya","bhuktam"] = some (.eat,.locus,some 3) ∧
    analyse sample ["devadattena","odanaḥ","bhuktaḥ"] = some (.eat,.object,some 2) ∧
    analyse sample ["devadattaḥ","odanam","bhuktaḥ"] = none ∧
    analyse sample ["devadattaḥ","grāmam","yātaḥ"] = some (.go,.agent,some 1) ∧
    analyse sample ["devadattena","grāmaḥ","yātaḥ"] = some (.go,.object,some 2) ∧
    analyse sample ["devadattaḥ","kaṭam","kṛtaḥ"] = none := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.KrtRoles
