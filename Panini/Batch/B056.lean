import Std

/-!
# Aṣṭādhyāyī 3.3.144–163, restricted choices of verbal formation

The alternatives in a list apply at one verbal position. An empty list
means that this fragment supplies no formation. All cues are analysed
before sandhi. We assume an ordinary non-counterfactual context and do
not implement the lṛṅ interactions with 3.3.139–141, the supplementary
yadā/yadi provision under 3.3.147, or rules from 3.3.164 onward.

Text, rows 1101–1120 of the pinned sūtrapāṭha
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The examples, scopes of inherited conditions and exceptions follow
the Kāśikāvṛtti on 3.3.144–163 and the Nyāsa on 3.3.146, 148, 154,
158–159 and 162. In particular, only yac ca and yatra carry over to
149–150, and only loṭ carries over from 161–162 to 163.
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/तृतीयोऽध्यायः/तृतीयः_पादः
-/

namespace Panini.Batch.B056

inductive Form where
  | lin | lrt | lat | lot | tumun | krtya
  deriving DecidableEq, Repr

def optativeFuture : List Form := [.lin, .lrt]

/-!
## 3.3.144–151

A cue is one complete, relevant upapada, written as a list of lexical
tokens, or [] when absent. The caller resolves existential readings of
asti etc. and uses only ordinary residual cues outside these lists.
The interrogatives are limited to three nominative examples. The
sequence kim kila is a unit. A lone kila is no such unit.
-/

abbrev Cue := List String

def interrogatives : List Cue := [["कः"], ["कतरः"], ["कतमः"]]
def existentialCues : List Cue :=
  [["किम्", "किल"], ["अस्ति"], ["भवति"], ["विद्यते"]]
def narrowCues : List Cue := [["जातु"], ["यद्"]]
def sharedCues : List Cue := [["यद्", "च"], ["यत्र"]]

inductive Objection where
  | disbelief | intolerance
  deriving DecidableEq, Repr

inductive Attitude where
  | censure | object (reason : Objection) | wonder
  deriving DecidableEq, Repr

/-- First resolve the two cues shared by all three contexts. Then
apply the more local exceptions to the defaults for each context. -/
def react (a : Attitude) (u : Cue) : List Form :=
  if u ∈ sharedCues then [.lin]
  else match a with
    | .censure => if u ∈ interrogatives then optativeFuture else []
    | .object _ =>
      if u ∈ existentialCues then [.lrt]
      else if u ∈ narrowCues then [.lin]
      else if u ∈ [["यदा"], ["यदि"]] then []
      else optativeFuture
    | .wonder => if u = ["यदि"] then [] else [.lrt]

-- coverage: 3.3.144 | censureKim | Three nominative interrogatives under censure yield liṅ and lṛṭ without laṭ
theorem censureKim (u : Cue) (h : u ∈ interrogatives) :
    react .censure u = [.lin, .lrt] ∧ Form.lat ∉ react .censure u := by
  simp [interrogatives] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 3.3.145 | objectionDefault | Both options survive with and without an interrogative for either sense outside the marked cues
theorem objectionDefault (r : Objection) (u : Cue)
    (h₁ : u ∉ sharedCues) (h₂ : u ∉ existentialCues)
    (h₃ : u ∉ narrowCues) (h₄ : u ∉ [["यदा"], ["यदि"]]) :
    react (.object r) u = [.lin, .lrt] := by
  simp [react, h₁, h₂, h₃, h₄, optativeFuture]

theorem withAndWithoutKim (r : Objection) :
    react (.object r) ["कः"] = react (.object r) [] ∧
    react (.object r) [] = [.lin, .lrt] ∧ react .censure [] = [] := by
  cases r <;> decide

-- coverage: 3.3.146 | futureOnly | For either objection only kim kila as a unit and the three existential examples force lṛṭ alone
theorem futureOnly (r : Objection) (u : Cue) :
    react (.object r) u = [.lrt] ↔ u ∈ existentialCues := by
  by_cases h : u ∈ existentialCues
  · simp [existentialCues] at h
    rcases h with rfl | rfl | rfl | rfl <;> cases r <;> decide
  · by_cases hs : u ∈ sharedCues
    · simp [react, hs, h]
    · by_cases hn : u ∈ narrowCues
      · simp [react, hs, h, hn]
      · simp only [react, if_neg hs, if_neg h, if_neg hn]
        split <;> simp [optativeFuture, h]

theorem kilaAlone (r : Objection) :
    Form.lin ∈ react (.object r) ["किल"] ∧
    Form.lin ∉ react (.object r) ["किम्", "किल"] := by
  cases r <;> decide

-- coverage: 3.3.147 | narrowException | Jātu and yad remove lṛṭ for both objections without carrying liṅ into the wonder rule
theorem narrowException (r : Objection) (u : Cue) (h : u ∈ narrowCues) :
    react (.object r) u = [.lin] ∧ react .wonder u = [.lrt] := by
  simp [narrowCues] at h
  rcases h with rfl | rfl <;> cases r <;> decide

-- coverage: 3.3.148 | sharedException | Both yac ca and yatra remove the future in both objection senses
theorem sharedException (r : Objection) (u : Cue) (h : u ∈ sharedCues) :
    react (.object r) u = [.lin] ∧ Form.lrt ∉ react (.object r) u := by
  simp [react, h]

-- coverage: 3.3.149 | censureException | Exactly the two shared cues give liṅ alone under censure in this fragment
theorem censureException (u : Cue) :
    react .censure u = [.lin] ↔ u ∈ sharedCues := by
  by_cases h : u ∈ sharedCues
  · simp [react, h]
  · by_cases hi : u ∈ interrogatives <;> simp [react, h, hi, optativeFuture]

-- coverage: 3.3.150 | wonderException | Wonder selects liṅ just with yac ca or yatra within this fragment
theorem wonderException (u : Cue) :
    Form.lin ∈ react .wonder u ↔ u ∈ sharedCues := by
  by_cases h : u ∈ sharedCues
  · simp [react, h]
  · by_cases hy : u = ["यदि"]
    · subst u
      decide
    · simp [react, h, hy]

-- coverage: 3.3.151 | wonderRemainder | The residual lṛṭ domain excludes yadi as well as yac ca and yatra
theorem wonderRemainder (u : Cue) :
    Form.lrt ∈ react .wonder u ↔ u ∉ sharedCues ∧ u ≠ ["यदि"] := by
  by_cases h : u ∈ sharedCues
  · simp [react, h]
  · by_cases hy : u = ["यदि"]
    · subst u
      decide
    · simp [react, h, hy]

theorem wonderMinimalPairs :
    react .wonder ["यद्"] = [.lrt] ∧ react .wonder ["यद्", "च"] = [.lin] ∧
    react .wonder ["यदि"] = [] ∧ react .wonder ["आश्चर्यम्"] = [.lrt] := by
  decide

/-!
## 3.3.152–155

Assurance, a disclosed wish without a governing desire verb, and
confidence in ability are separate readings of the construction.
The following lists contain the relevant co-occurring tokens only.
For 154, the sense of sufficiency must be understood with alam unspoken.
For 155, the exclusion is the word yad, distinct from yadi in 151.
The complement is prospective, so the fallback is lṛṭ.
https://sanskritdictionary.com/panini/3-3-154
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.155.htm
-/

inductive Reading where
  | assurance | question | concealment
  deriving DecidableEq, Repr

def emphatic (word : String) (sense : Reading) : List Form :=
  if word ∈ ["उत", "अपि"] ∧ sense = .assurance then [.lin] else []

-- coverage: 3.3.152 | assuredParticle | Uta and api require the common bāḍham sense for this liṅ license
theorem assuredParticle (word : String) (sense : Reading) :
    Form.lin ∈ emphatic word sense ↔
      (word = "उत" ∨ word = "अपि") ∧ sense = .assurance := by
  unfold emphatic
  split <;> simp_all

theorem otherReadings :
    emphatic "उत" .question = [] ∧ emphatic "अपि" .concealment = [] := by
  decide

def disclose (spoken : Bool) (words : List String) : List Form :=
  if spoken = true ∧ "कच्चित्" ∉ words then [.lin] else []

-- coverage: 3.3.153 | wishWithoutKaccit | In the simple wish construction disclosure gives liṅ unless kaccit is present
theorem wishWithoutKaccit (spoken : Bool) (words : List String) :
    Form.lin ∈ disclose spoken words ↔ spoken = true ∧ "कच्चित्" ∉ words := by
  unfold disclose
  split <;> simp_all

def expectationVerbs : List String := ["सम्भावयामि", "अवकल्पयामि", "श्रद्दधे"]

def capability (sufficient : Bool) (governor : String) (words : List String) :
    List Form :=
  if sufficient = true ∧ "अलम्" ∉ words then
    if governor ∈ expectationVerbs ∧ "यद्" ∉ words then optativeFuture
    else [.lin]
  else []

-- coverage: 3.3.154 | implicitAbility | Liṅ persists across governor choices precisely for sufficient ability with alam unspoken
theorem implicitAbility (sufficient : Bool) (governor : String) (words : List String) :
    Form.lin ∈ capability sufficient governor words ↔
      sufficient = true ∧ "अलम्" ∉ words := by
  unfold capability
  split
  · split <;> simp_all [optativeFuture]
  · simp_all

-- coverage: 3.3.155 | optionalExpectation | A future alternative requires inherited ability, a sampled expectation verb, and absence of yad
theorem optionalExpectation (sufficient : Bool) (governor : String) (words : List String) :
    Form.lrt ∈ capability sufficient governor words ↔
      (sufficient = true ∧ "अलम्" ∉ words) ∧
      (governor ∈ expectationVerbs ∧ "यद्" ∉ words) := by
  unfold capability
  split
  · split <;> simp_all [optativeFuture]
  · simp_all

theorem abilityContrasts :
    capability true "सम्भावयामि" [] = [.lin, .lrt] ∧
    capability true "सम्भावयामि" ["यद्"] = [.lin] ∧
    capability true "सम्भावयामि" ["अलम्"] = [] ∧
    capability false "" ["प्रायेण"] = [] := by
  decide

/-!
## 3.3.156

An ordered edge identifies cause and consequence by clause indices.
Only the case of two prospective events is treated. The projection
onto a given position makes no assertion about mixed pairs of forms.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.156.htm
-/

def causal (future : Nat → Bool) (edge : Nat × Nat) (target : Nat) : List Form :=
  if future edge.1 = true ∧ future edge.2 = true then
    if target = edge.1 ∨ target = edge.2 then optativeFuture else []
  else []

-- coverage: 3.3.156 | causalPositions | Both future clause positions of a given causal link get liṅ alongside lṛṭ and unrelated clauses do not
theorem causalPositions (future : Nat → Bool) (x y i : Nat) :
    (Form.lin ∈ causal future (x, y) i ∧ Form.lrt ∈ causal future (x, y) i) ↔
      (future x = true ∧ future y = true) ∧ (i = x ∨ i = y) := by
  unfold causal
  split
  · split <;> simp_all [optativeFuture]
  · simp_all

/-!
## 3.3.157–160

We take a desire construction in which the wish is made known.
Co-reference uses participant indices supplied for the two predicates.
The verb of desire and the desired action are different targets.
The sampled finite paradigms are third-person singular citations from
the Kāśikā on 160. No personal endings are computed here.
-/

inductive Lexeme where
  | ishDesire | kamDesire | vashDesire | bhujEat | adhiStudy
  deriving DecidableEq, Repr

structure Predicate where
  verb : Lexeme
  agent : Nat
  deriving DecidableEq, Repr

def desirePair : Lexeme → Option (String × String)
  | .ishDesire => some ("इच्छति", "इच्छेत्")
  | .kamDesire => some ("कामयते", "कामयेत")
  | .vashDesire => some ("वष्टि", "उश्यात्")
  | _ => none

/-- Rule 158 replaces the pair of 157 and 159 restores only liṅ. -/
def complement (head action : Predicate) : List Form :=
  if (desirePair head.verb).isSome then
    if head.agent = action.agent then [.tumun, .lin]
    else [.lin, .lot]
  else []

-- coverage: 3.3.157 | distinctAgents | Liṅ and loṭ coexist exactly for a sampled desire governor with a different agent
theorem distinctAgents (head action : Predicate) :
    (Form.lin ∈ complement head action ∧ Form.lot ∈ complement head action) ↔
      (desirePair head.verb).isSome = true ∧ head.agent ≠ action.agent := by
  unfold complement
  split
  · split <;> simp_all
  · simp_all

-- coverage: 3.3.158 | controlledInfinitive | Tumun is available precisely under a sampled desire verb with shared agent
theorem controlledInfinitive (head action : Predicate) :
    Form.tumun ∈ complement head action ↔
      (desirePair head.verb).isSome = true ∧ head.agent = action.agent := by
  unfold complement
  split
  · split <;> simp_all
  · simp_all

-- coverage: 3.3.159 | restoredOptative | Every controlled tumun choice has a liṅ alternative and excludes loṭ
theorem restoredOptative (head action : Predicate)
    (h : Form.tumun ∈ complement head action) :
    Form.lin ∈ complement head action ∧ Form.lot ∉ complement head action := by
  obtain ⟨hroot, hsame⟩ := (controlledInfinitive head action).mp h
  simp [complement, hroot, hsame]

theorem controlContrast (i j : Nat) (hne : i ≠ j) :
    complement ⟨.ishDesire, i⟩ ⟨.bhujEat, i⟩ = [.tumun, .lin] ∧
    complement ⟨.ishDesire, i⟩ ⟨.bhujEat, j⟩ = [.lin, .lot] ∧
    complement ⟨.bhujEat, i⟩ ⟨.adhiStudy, i⟩ = [] := by
  simp [complement, desirePair, hne]

def matrix (present : Bool) (head : Predicate) : List (Form × String) :=
  match present, desirePair head.verb with
  | true, some (indicative, optative) => [(.lat, indicative), (.lin, optative)]
  | _, _ => []

-- coverage: 3.3.160 | matrixOption | Present desire verbs alone have paired laṭ and liṅ citations at the matrix position
theorem matrixOption (present : Bool) (head : Predicate) :
    (matrix present head).map Prod.fst = [.lat, .lin] ↔
      present = true ∧ (desirePair head.verb).isSome = true := by
  cases present <;> cases hp : desirePair head.verb <;> simp [matrix, hp]

theorem separatePositions (i : Nat) :
    matrix true ⟨.ishDesire, i⟩ = [(.lat, "इच्छति"), (.lin, "इच्छेत्")] ∧
    Form.tumun ∉ (matrix true ⟨.ishDesire, i⟩).map Prod.fst ∧
    Form.tumun ∈ complement ⟨.ishDesire, i⟩ ⟨.bhujEat, i⟩ := by
  simp [matrix, complement, desirePair]

/-!
## 3.3.161–163

For a transitive paradigm, an active finite output uses a nominative
agent and accusative patient. The sampled gerundive construction uses
an instrumental agent and nominative patient. Supply case forms and
agreement-compatible words as input. Word order is fixed for display.
The two invitations correspond to obligatory nimantraṇa and voluntary
āmantraṇa. Praiṣa (commission) is distinguished from vidhi (injunction).
The final example follows the mat-making illustration at 3.3.163.
https://sanskritdictionary.com/panini/3-3-161
-/

inductive Force where
  | injunction | summons | invitation | respectfulRequest | deliberation | plea
  | commission | permission | properTime | statement
  deriving DecidableEq, Repr

structure Paradigm where
  agentNom : String
  agentInst : String
  patientAcc : String
  patientNom : String
  optative : String
  imperative : String
  gerundives : List String
  deriving Repr

abbrev Utterance := Form × List String

def prescriptions (f : Force) (p : Paradigm) : List Utterance :=
  let command : Utterance := (.lot, [p.agentNom, p.patientAcc, p.imperative])
  match f with
  | .injunction | .summons | .invitation | .respectfulRequest | .deliberation | .plea =>
    [(.lin, [p.agentNom, p.patientAcc, p.optative]), command]
  | .commission | .permission | .properTime =>
    command :: p.gerundives.map fun w => (.krtya, [p.agentInst, p.patientNom, w])
  | .statement => []

-- coverage: 3.3.161 | activeOptative | Six speech acts select an active transitive liṅ construction with the supplied paradigm
theorem activeOptative (f : Force) (p : Paradigm) :
    (Form.lin, [p.agentNom, p.patientAcc, p.optative]) ∈ prescriptions f p ↔
      f ∈ [.injunction, .summons, .invitation, .respectfulRequest, .deliberation, .plea] := by
  cases f <;> simp [prescriptions]

-- coverage: 3.3.162 | activeImperative | Every active liṅ utterance in this fragment has a loṭ variant retaining both arguments
theorem activeImperative (f : Force) (p : Paradigm) (s : List String)
    (h : (Form.lin, s) ∈ prescriptions f p) :
    s = [p.agentNom, p.patientAcc, p.optative] ∧
    (Form.lot, [p.agentNom, p.patientAcc, p.imperative]) ∈ prescriptions f p := by
  cases f <;> simp [prescriptions] at h ⊢ <;> exact h

-- coverage: 3.3.163 | gerundiveAlternative | Only the three praiṣa senses pair loṭ with each supplied gerundive in the passive case frame
theorem gerundiveAlternative (f : Force) (p : Paradigm) (w : String) :
    ((Form.krtya, [p.agentInst, p.patientNom, w]) ∈ prescriptions f p ∧
     (Form.lot, [p.agentNom, p.patientAcc, p.imperative]) ∈ prescriptions f p) ↔
      f ∈ [.commission, .permission, .properTime] ∧ w ∈ p.gerundives := by
  cases f <;> simp [prescriptions]

def matMaking : Paradigm :=
  ⟨"भवान्", "भवता", "कटम्", "कटः", "कुर्यात्", "करोतु",
    ["करणीयः", "कर्तव्यः", "कृत्यः", "कार्यः"]⟩

theorem matMakingContrast :
    (Form.lot, ["भवान्", "कटम्", "करोतु"]) ∈ prescriptions .permission matMaking ∧
    (Form.krtya, ["भवता", "कटः", "कार्यः"]) ∈ prescriptions .permission matMaking ∧
    (Form.krtya, ["भवान्", "कटम्", "कार्यः"]) ∉ prescriptions .permission matMaking ∧
    (Form.krtya, ["भवता", "कटः", "कार्यः"]) ∉ prescriptions .injunction matMaking := by
  decide

end Panini.Batch.B056
