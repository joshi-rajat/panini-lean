import Panini.Derivation.Gerund
import Panini.Batch.B025
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Grammar.Phonemes
import Panini.Grammar.Paradigm

/-!
# Which information survives ṇamul compounding?

This fragment generates only the local ṇamul route. We assume compatible
actions and agency and do not decide the availability of independent ktvā.
The root of the following predicate may be supplied even when the predicate
is participial. Early inputs are analysed combining forms and roles. Later
inputs are selected examples with their relevant case and semantic facts.
The output is IAST. Separate words are cited individually at pause with
one space between them. There is no external sandhi or accent.

Kāśikā and Nyāsa, especially the beginning of the anuprayoga restriction,
the two dependencies of mūlaka, and the two different kṛṣ entries

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.40.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.41.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.42.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.43.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.44.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.45.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.46.htm
* https://sanskritvidya.com/panini/3/4/47
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.21.htm
-/

namespace Panini.Derivation.NamulCases

open Batch Grammar

/-! ## Before upadaṃś

For each reading the root, the sense and the ordinal of the relevant
prescription travel together. The noun, its slot and the next root are
independent. We require a nonempty, already appropriate combining form
where the grammar leaves the noun open. The ordinary naś of jīva and
comparative naś are distinct analyses of one root.
-/

inductive Early where
  | nourish | bind | knot | perish | carry | dry | fill | deposit | compareLoss
  deriving DecidableEq, Repr

def Early.root : Early → B059.Verb
  | .nourish => .pus
  | .bind | .knot => .bandh
  | .perish | .compareLoss => .nas
  | .carry => .vah
  | .dry => .sus
  | .fill => .pur
  | .deposit => .niDha

def Early.sense : Early → B059.Reading
  | .knot => .name
  | .deposit | .compareLoss => .comparison
  | _ => .ordinary

def Early.rule : Early → Nat
  | .nourish => 40
  | .bind => 41
  | .knot => 42
  | .perish | .carry => 43
  | .dry | .fill => 44
  | .deposit | .compareLoss => 45

def Early.slp : Early → String
  | .nourish => "puz"
  | .bind | .knot => "banD"
  | .perish | .compareLoss => "naS"
  | .carry => "vah"
  | .dry => "Suz"
  | .fill => "pUr"
  | .deposit => "niDA"

/-- The ṇ marker supplies vṛddhi on an eligible base. The short ik
before a single final consonant instead takes guṇa. The ā-final
ni-dhā uses the y augment of 7.3.33 directly. -/
def grade (base : String) : List Char :=
  let xs := B170.strengthen (.ordinary .nit) base.toList
  if xs.getLast? = some 'A' then B172.perform xs (.augment 'y')
  else B175.regular xs .simple {kind := .ardha, first := 'a', rest := ['m']}

def stem (base : String) := Phonemes.slpToIAST? (String.mk (grade base))

def lexical (p : Early) (w : String) (s : B059.Slot) :=
  B059.pairedBase w s p.root p.sense

-- connects: Panini.Batch.B059 | Panini.Batch.B170 | graded_agreement | Every eligible early base has the independently graded spelling, including nāś and vāh.
-- connects: Panini.Batch.B059 | Panini.Batch.B175 | graded_agreement | The light penult in puṣ and śuṣ contrasts with long ū in pūr.
theorem graded_agreement (p : Early) (w : String) (s : B059.Slot) (b : String)
    (h : lexical p w s = some b) : stem p.slp = some b := by
  cases p <;> cases s <;> simp [lexical, Early.root, Early.sense, B059.pairedBase] at h
  all_goals try replace h := h.2
  all_goals subst b <;> rfl

def earlyShapes (p : Early) (w : String) (s : B059.Slot) (next : Option B059.Verb) :=
  let available := if w ≠ "" ∧ next = some p.root then
    (lexical p w s).toList.map fun _ => B023.Ending.namul else []
  Gerund.compoundOptions p.rule available

def early (p : Early) (w : String) (s : B059.Slot) (next : Option B059.Verb) :=
  (earlyShapes p w s next).filterMap fun joined =>
    if joined then (stem p.slp).map (B059.joinForm w) else none

-- coverage: 2.2.20 | early_exact | The selected readings with ṇamul alone require a compound before the optional range.
-- coverage: 3.4.46 | early_exact | Every eligible 40–45 construction requires the same following root and reconstructs the B059 output, including the comparison readings.
-- connects: Panini.Batch.B059 | Panini.Batch.B023 | early_exact | Lexical selection and the repeated-root test feed obligatory upapada compounding.
theorem early_exact (p : Early) (w : String) (s : B059.Slot) (next : Option B059.Verb)
    (hw : w ≠ "") (b : String) (h : lexical p w s = some b) :
    earlyShapes p w s next = (if next = some p.root then [true] else []) ∧
    early p w s next = B059.forms w s p.root next p.sense ∧
    (early p w s next ≠ [] ↔ next = some p.root) := by
  have hs : earlyShapes p w s next = (if next = some p.root then [true] else []) := by
    by_cases he : next = some p.root <;> simp [earlyShapes, hw, h, he] <;> cases p <;> rfl
  refine ⟨hs, ?_⟩
  have hg := graded_agreement p w s b h
  unfold lexical at h
  simp only [early, hs, hg, B059.forms, h]
  by_cases he : next = some p.root <;> simp [he]

theorem early_absent (p : Early) (w : String) (s : B059.Slot)
    (next : Option B059.Verb) (h : lexical p w s = none) :
    early p w s next = [] := by
  simp [early, earlyShapes, h, Gerund.compoundOptions, B023.upapadaForce]

theorem early_iff (p : Early) (w : String) (s : B059.Slot) (next : Option B059.Verb)
    (z : String) :
    z ∈ early p w s next ↔ w ≠ "" ∧ next = some p.root ∧
      ∃ b, lexical p w s = some b ∧ z = B059.joinForm w b := by
  by_cases hw : w = ""
  · simp [hw, early, earlyShapes, Gerund.compoundOptions, B023.upapadaForce]
  cases h : lexical p w s with
  | none => simp [early_absent p w s next h]
  | some b =>
    rw [(early_exact p w s next hw b h).2.1]
    unfold lexical at h
    by_cases he : next = some p.root <;> simp [B059.forms, h, hw, he]

-- coverage: 3.4.40 | nourishing | Instrumental puṣ with seven terms of self, possession, kin and wealth requires a second puṣ.
theorem nourishing (w : String) (s : B059.Slot) (n : Option B059.Verb) :
    w ++ "poṣam" ∈ early .nourish w s n ↔
    n = some .pus ∧ s = .instrument ∧ w ∈ ["sva","ātma","go","pitṛ","mātṛ","dhana","rai"] := by
  rw [early_iff]
  by_cases hw : w = "" <;> cases s <;> simp [lexical, Early.root, Early.sense,
    B059.pairedBase, B059.joinForm, String.append_assoc, hw, and_assoc]

-- coverage: 3.4.41 | knots | The ordinary binding requires a locus, irrespective of which nonempty combining form is given.
-- coverage: 3.4.42 | knots | The three conventional names are available in the absence of a locus.
theorem knots (w : String) (s : B059.Slot) (n : Option B059.Verb) :
    (w ++ "bandham" ∈ early .bind w s n ↔
      w ≠ "" ∧ n = some .bandh ∧ s = .locus) ∧
    (w ++ "bandham" ∈ early .knot w .other n ↔
      n = some .bandh ∧ w ∈ ["krauñca","mayūrikā","aṭṭālikā"]) := by
  simp only [early_iff]
  by_cases hw : w = "" <;> cases s <;> simp [lexical, Early.root, Early.sense,
    B059.pairedBase, B059.joinForm, String.append_assoc, hw, and_assoc]

-- coverage: 3.4.43 | agent_pairs | Jīva and puruṣa take naś and vah respectively as agents with matching continuations.
-- coverage: 3.4.44 | agent_pairs | The same ūrdhva agent can take either śuṣ or pūr, distinguished by the following predicate.
theorem agent_pairs (w : String) (s : B059.Slot) (n : Option B059.Verb) :
    ("jīvanāśam" ∈ early .perish w s n ↔
      w = "jīva" ∧ s = .agent ∧ n = some .nas) ∧
    ("puruṣavāham" ∈ early .carry w s n ↔
      w = "puruṣa" ∧ s = .agent ∧ n = some .vah) ∧
    ("ūrdhvaśoṣam" ∈ early .dry w s n ↔
      w = "ūrdhva" ∧ s = .agent ∧ n = some .sus) ∧
    ("ūrdhvapūram" ∈ early .fill w s n ↔
      w = "ūrdhva" ∧ s = .agent ∧ n = some .pur) := by
  simp only [early_iff]
  cases s <;> simp [lexical, Early.root, Early.sense, B059.pairedBase, B059.joinForm,
    and_assoc]
  refine ⟨?_,?_,?_,?_⟩ <;> constructor
  all_goals first
    | rintro ⟨_,hn,hw,_⟩; exact ⟨hw,hn⟩
    | rintro ⟨rfl,rfl⟩; decide

-- coverage: 3.4.45 | comparisons | The object comparison with ni-dhā and the agent comparison with naś yield different verbal members under the same repetition test.
theorem comparisons (w : String) (s : B059.Slot) (n : Option B059.Verb) :
    (w ++ "nidhāyam" ∈ early .deposit w s n ↔
      w ≠ "" ∧ n = some .niDha ∧ s = .object) ∧
    (w ++ "nāśam" ∈ early .compareLoss w s n ↔
      w ≠ "" ∧ n = some .nas ∧ s = .agent) := by
  simp only [early_iff]
  cases s <;> simp [lexical, Early.root, Early.sense, B059.pairedBase,
    B059.joinForm, String.append_assoc]

/-! ## From upadaṃś onward

Each example identifies one relation under test. Failure of that relation
does not preclude another semantic analysis of the same words. Under 47
the vegetable is the object of upa-daṃś and its instrumental depends on
the act of eating. The stick under 48 uses tāḍ, avoiding the special
competition involving han discussed by the Kāśikā at 37. The opening in
52 is construed as the unexpressed spatial source of a removal.
-/

inductive Later where
  | radish | ginger | stick | sides | pen | palm | hair | hands | fingers | opening
  deriving DecidableEq, Repr

def Later.noun : Later → String
  | .radish => "mūlaka"
  | .ginger => "ārdraka"
  | .stick => "daṇḍa"
  | .sides => "pārśva"
  | .pen => "vraja"
  | .palm => "pāṇi"
  | .hair => "keśa"
  | .hands => "hasta"
  | .fingers => "dvyaṅgula"
  | .opening => "randhra"

def Later.rule : Later → Nat
  | .radish | .ginger => 47
  | .stick => 48
  | .sides | .pen | .palm => 49
  | .hair | .hands => 50
  | .fingers => 51
  | .opening => 52

structure Evidence where
  mainInstrument : Bool := false
  injury : Bool := false
  struck : Option Nat := none
  driven : Option Nat := none
  upa : Bool := true
  drawing : Bool := true
  scene : B060.Scene := .ordinary
  start : Nat := 0
  finish : Nat := 0
  site : Nat := 0
  expressed : Bool := false
  deriving DecidableEq, Repr

def caseTag : B063.Case → B060.CaseForm
  | .acc => .acc
  | .instr => .inst
  | .abl => .abl
  | .loc => .loc
  | _ => .other

def Evidence.departure (e : Evidence) : Bool :=
  decide (.abl ∈ B025.placeCases (.depart e.start e.finish) e.site e.expressed)

def rootOf (i : Later) (e : Evidence) : B060.Root :=
  match i with
    | .sides => B060.Root.pid
    | .pen => .rudh
    | .palm => if e.drawing then .krsDraw else .krsPlough
    | .hair | .hands => .grah
    | .stick => .tad
    | .fingers | .opening => .krsDraw
    | _ => .other
def preverbOf (i : Later) (e : Evidence) : B060.Preverb :=
  match i with
    | .sides | .pen | .palm => if e.upa then B060.Preverb.upa else .bare
    | .opening | .fingers => .other
    | _ => .bare

def facts (i : Later) (c : B063.Case) (e : Evidence) : B060.Nominal :=
  { form := caseTag c, scene := e.scene, root := rootOf i e, preverb := preverbOf i e,
    role := if i = .opening ∧ e.departure then .source else .other,
    harmsLiving := e.injury, patient := e.struck, nextPatient := e.driven }

def accompaniment (noun : String) (c : B063.Case) (e : Evidence) : List String :=
  let slot := if c = .instr ∧ e.mainInstrument then B059.Slot.mainThird else .other
  B059.forms noun slot (.dams (if e.upa then "upa" else "")) (some (.other "bhuj"))

def enabled (i : Later) (c : B063.Case) (e : Evidence) : Bool :=
  let x := facts i c e
  match i with
  | .radish | .ginger => !(accompaniment i.noun c e).isEmpty
  | .stick => B060.enabled x .injury
  | .sides | .pen | .palm => B060.enabled x .upa
  | .hair | .hands => B060.enabled x .proximity
  | .fingers => B060.enabled x .length
  | .opening => decide (c = .abl) && B060.enabled x .hurriedSource

def shapes (i : Later) (c : B063.Case) (e : Evidence) :=
  Gerund.compoundOptions i.rule (if enabled i c e then [.namul] else [])

-- coverage: 2.2.21 | two_shapes | All six later prescriptions in this sample permit both upapada compound and separate words whenever the local conditions hold.
-- connects: Panini.Batch.B060 | Panini.Batch.B023 | two_shapes | A successful case and semantic test supplies ṇamul to the optional compound rule.
theorem two_shapes (i : Later) (c : B063.Case) (e : Evidence) :
    shapes i c e = if enabled i c e then [true,false] else [] := by
  unfold shapes
  split <;> cases i <;> rfl

def eitherCase (c : B063.Case) := c = .instr ∨ c = .loc

-- coverage: 3.4.47 | main_case | Both instrumental singulars require upa and the instrumental relation with eating.
theorem main_case (c : B063.Case) (e : Evidence) :
    (enabled .radish c e = true ↔ c = .instr ∧ e.mainInstrument ∧ e.upa) ∧
    (enabled .ginger c e = true ↔ c = .instr ∧ e.mainInstrument ∧ e.upa) := by
  simp only [enabled, accompaniment]
  cases c <;> cases e.mainInstrument <;> cases e.upa <;> decide

-- coverage: 3.4.48 | shared_patient | The stick analysis requires injury to a living being and an actual common referent, not merely two absent patients.
theorem shared_patient (c : B063.Case) (e : Evidence) :
    enabled .stick c e = true ↔ c = .instr ∧ e.injury = true ∧
      ∃ x, e.struck = some x ∧ e.driven = some x := by
  cases c <;> simp [enabled, facts, B060.enabled, B060.shared_iff, caseTag, and_assoc]

-- coverage: 3.4.49 | three_roots | The two common cases and upa are required on all three roots. Only the palm example also depends on the choice of kṛṣ.
theorem three_roots (c : B063.Case) (e : Evidence) :
    (enabled .sides c e = true ↔ eitherCase c ∧ e.upa) ∧
    (enabled .pen c e = true ↔ eitherCase c ∧ e.upa) ∧
    (enabled .palm c e = true ↔ eitherCase c ∧ e.upa ∧ e.drawing) := by
  simp only [enabled, facts, B060.enabled, rootOf, preverbOf]
  cases c <;> by_cases hu : e.upa = true <;> by_cases hd : e.drawing = true <;>
    simp [caseTag, eitherCase, hu, hd]

-- coverage: 3.4.50 | contact_or_length | Physical closeness licenses both cases in the hair and hand examples.
-- coverage: 3.4.51 | contact_or_length | Linear extent licenses the same two cases in the two-finger example with ud rather than upa.
theorem contact_or_length (c : B063.Case) (e : Evidence) :
    (enabled .hands c e = true ↔ eitherCase c ∧ e.scene = .closeContact) ∧
    (enabled .hair c e = true ↔ eitherCase c ∧ e.scene = .closeContact) ∧
    (enabled .fingers c e = true ↔ eitherCase c ∧ e.scene = .linearMeasure) := by
  cases c <;> simp [enabled, facts, B060.enabled, caseTag, eitherCase]

-- coverage: 3.4.52 | hurried_removal | The hasty removal from an opening has an unexpressed departure point in the ordinary ablative construction.
-- connects: Panini.Batch.B025 | Panini.Batch.B060 | hurried_removal | Only the queried departure point supplies the required source reading in this restricted scene.
theorem hurried_removal (c : B063.Case) (e : Evidence) :
    enabled .opening c e = true ↔ c = .abl ∧ e.scene = .haste ∧
      e.expressed = false ∧ e.start ≠ e.finish ∧ e.site = e.start := by
  simp [enabled, facts, B060.enabled, Evidence.departure, B025.departure_source]

/-! ## Spelling and case recovery

Use the supplied effective bases tāḍ and upadaṃś. The other stems in
this set use the same grade computation as the early ones. Ut in the
measure example already has its voiceless contact spelling. Pāṇi has
two supplied i-stem cells from the commentary. The short-a examples
pass through the regular paradigm. At the ablative pause we take its
first citation in t. We give pārśva dual and keśa and hasta plural,
following the cited examples. The measurement is one two-finger unit.
-/

def body (i : Later) : Option String := do
  match i with
  | .radish | .ginger => return "upadaṃśam"
  | .stick => return (← stem "tAq") ++ "am"
  | .sides => return "upa" ++ (← stem "pIq") ++ "am"
  | .pen => return "upa" ++ (← stem "ruD") ++ "am"
  | .palm => return "upa" ++ (← stem "kfz") ++ "am"
  | .hands | .hair => return (← stem "grah") ++ "am"
  | .fingers => return "ut" ++ (← stem "kfz") ++ "am"
  | .opening => return "apa" ++ (← stem "kfz") ++ "am"

def compound (i : Later) : List String :=
  (body i).toList.flatMap fun right =>
    let left := i.noun.dropRight 1
    match i.noun.toList.getLast?, right.toList with
    | some 'a', 'u' :: rest =>
      B127.realize left (.internal .short) (.plain .u) (String.mk rest)
    | some 'a', 'a' :: rest => [Gerund.joinAtA left (String.mk rest)]
    | some 'i', 'u' :: _ =>
      [left ++ String.mk ((B126.beforeVowel (.p .i)).map (fun p => B175.code p.radical)) ++ right]
    | _, _ => [i.noun ++ right]

def Later.number : Later → B063.Count
  | .sides => .du
  | .hair | .hands => .pl
  | _ => .sg

def Later.gender : Later → Paradigm.Gender
  | .sides | .fingers | .opening | .radish | .ginger => .neuter
  | _ => .masc

def caseWord (i : Later) (c : B063.Case) : Option String :=
  if i = .palm then
    match c with
    | .instr => some "pāṇinā"
    | .loc => some "pāṇau"
    | _ => none
  else some (Paradigm.form (i.noun.dropRight 1) i.gender c i.number)

def separate (i : Later) (c : B063.Case) : List String :=
  (caseWord i c).toList.flatMap fun left =>
    (body i).toList.map fun right => left ++ " " ++ right

def outputs (i : Later) (c : B063.Case) (e : Evidence) :=
  (shapes i c e).flatMap fun joined => if joined then compound i else separate i c

theorem outputs_exact (i : Later) (c : B063.Case) (e : Evidence) :
    outputs i c e =
    if enabled i c e then compound i ++ separate i c else [] := by
  rw [outputs, two_shapes]
  cases enabled i c e <;> simp

-- connects: Panini.Batch.B059 | Panini.Grammar.Paradigm | accompaniment_agreement | The graded instrumental endings with dental n and retroflex ṇ agree with the two separate spellings.
-- connects: Panini.Batch.B059 | Panini.Batch.B127 | accompaniment_agreement | Internal a plus u gives the same two compounds as the nominal selection model.
theorem accompaniment_agreement (c : B063.Case) (e : Evidence) :
    outputs .radish c e = accompaniment "mūlaka" c e ∧
    outputs .ginger c e = accompaniment "ārdraka" c e := by
  obtain ⟨m, _, _, _, u, _⟩ := e
  cases c <;> cases m <;> cases u <;> exact ⟨rfl,rfl⟩

def candidates : Later → List B063.Case
  | .radish | .ginger | .stick => [.instr]
  | .opening => [.abl]
  | _ => [.instr,.loc]

theorem case_bound (i : Later) (c : B063.Case) (e : Evidence) :
    enabled i c e = true → c ∈ candidates i := by
  have h₁ := main_case c e
  have h₂ := three_roots c e
  have h₃ := contact_or_length c e
  cases i <;> simp only [h₁.1, h₁.2, h₂.1, h₂.2.1, h₂.2.2,
    h₃.1, h₃.2.1, h₃.2.2, shared_patient, hurried_removal] <;>
    simp [candidates, eitherCase] <;> intros <;> assumption

def decode (i : Later) (w : String) : List B063.Case :=
  (candidates i).filter fun c => decide (w ∈ compound i ++ separate i c)

def recover (i : Later) (e : Evidence) (w : String) :=
  (decode i w).filter fun c => enabled i c e

theorem recover_iff (i : Later) (e : Evidence) (c : B063.Case) (w : String) :
    c ∈ recover i e w ↔ w ∈ outputs i c e := by
  rw [outputs_exact]
  cases h : enabled i c e with
  | false => simp [recover, h]
  | true => simp [recover, decode, h, case_bound i c e h]

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B127 | decoding | Before the semantic filters every separate spelling identifies its case, and the compounds retain all candidate cases.
theorem decoding (i : Later) :
    (compound i).map (decode i) = [candidates i] ∧
    ∀ c ∈ candidates i, (separate i c).map (decode i) = [[c]] := by
  cases i <;> decide

theorem available_together (i : Later) (c d : B063.Case) (e : Evidence)
    (h : enabled i c e = true) (hd : d ∈ candidates i) : enabled i d e = true := by
  have hm (k : B063.Case) := main_case k e
  have hr (k : B063.Case) := three_roots k e
  have ht (k : B063.Case) := contact_or_length k e
  cases i <;> simp [candidates, eitherCase, (hm _).1, (hm _).2,
    (hr _).1, (hr _).2.1, (hr _).2.2, (ht _).1, (ht _).2.1, (ht _).2.2,
    shared_patient, hurried_removal] at h hd ⊢ <;> exact ⟨hd, h.2⟩

-- connects: Panini.Batch.B060 | Panini.Grammar.Paradigm | recovery_exact | Every successful branch realizes two spellings. The first permits the entire licensed case list, the second singles out the input case.
theorem recovery_exact (i : Later) (c : B063.Case) (e : Evidence) :
    (outputs i c e).map (recover i e) =
      if enabled i c e then [candidates i, [c]] else [] := by
  rw [outputs_exact]
  split
  · rename_i h
    have hh (w : String) : recover i e w = decode i w := by
      apply List.filter_eq_self.mpr
      exact fun d hd => available_together i c d e h (List.mem_filter.mp hd).1
    rw [show recover i e = decode i from funext hh, List.map_append,
      (decoding i).1, (decoding i).2 c (case_bound i c e h)]
    rfl
  · rfl

theorem output_count (i : Later) (c : B063.Case) (e : Evidence) :
    (outputs i c e).length = if enabled i c e then 2 else 0 := by
  rw [← List.length_map (f := recover i e), recovery_exact]
  split <;> rfl

theorem same_cattle (a b : Nat) (injury : Bool) :
    let e : Evidence := {injury := injury, struck := some a, driven := some b}
    outputs .stick .instr e =
      if injury ∧ a = b then ["daṇḍatāḍam", "daṇḍena tāḍam"] else [] := by
  dsimp only
  rw [outputs_exact]
  simp only [shared_patient, true_and, Option.some.injEq, exists_eq_left', eq_comm (a := b)]
  split <;> rfl

theorem later_examples :
    outputs .ginger .instr {mainInstrument := true} =
      ["ārdrakopadaṃśam","ārdrakeṇa upadaṃśam"] ∧
    outputs .sides .loc {} = ["pārśvopapīḍam","pārśvayoḥ upapīḍam"] ∧
    outputs .pen .instr {} = ["vrajoparodham","vrajena uparodham"] ∧
    outputs .palm .loc {} = ["pāṇyupakarṣam","pāṇau upakarṣam"] ∧
    outputs .palm .loc {drawing := false} = [] ∧
    outputs .hair .instr {scene := .closeContact} = ["keśagrāham","keśaiḥ grāham"] ∧
    outputs .fingers .loc {scene := .linearMeasure} =
      ["dvyaṅgulotkarṣam","dvyaṅgule utkarṣam"] ∧
    outputs .opening .abl {scene := .haste, finish := 1} =
      ["randhrāpakarṣam","randhrāt apakarṣam"] ∧
    outputs .opening .abl {scene := .haste, finish := 1, site := 1} = [] := by decide

/-! ## One spelling on both sides of the repetition boundary

In the two citation contexts the compound hastagrāham is identical.
The first is grasping with one's hand, followed by gṛhṇāti. In the
second, the combatants come into close contact, followed by yudhyante.
These are alternative hypotheses about a fragment before its continuation.
Only the two attested contexts are considered here.
-/

inductive Continuation where
  | grasps | fights
  deriving DecidableEq, Repr

def Continuation.root : Continuation → B059.Verb
  | .grasps => .grah
  | .fights => .other "yudh"

def repeatedHand (v : Continuation) :=
  let xs := B059.forms Later.hands.noun .instrument .grah (some v.root)
  (Gerund.compoundOptions 39 (xs.map fun _ => .namul)).flatMap fun joined =>
    if joined then xs else []

def handReadings (v : Continuation) (w : String) : List B063.Case :=
  match v with
  | .grasps => if w ∈ repeatedHand v then [.instr] else []
  | .fights => recover .hands {scene := .closeContact} w

-- coverage: 3.4.39 | one_spelling | Grasping by hand admits the compound with repeated grah. The separately licensed contact reading also admits the free instrumental and locative.
-- connects: Panini.Batch.B059 | Panini.Batch.B060 | one_spelling | The identical compound can precede the other root in the contact scene despite failing the earlier repetition test.
theorem one_spelling (v : Continuation) :
    (repeatedHand v ≠ [] ↔ v = .grasps) ∧
    handReadings v "hastagrāham" =
      (if v = .grasps then [.instr] else [.instr,.loc]) ∧
    handReadings v "hastaiḥ grāham" =
      (if v = .grasps then [] else [.instr]) ∧
    handReadings v "hasteṣu grāham" =
      (if v = .grasps then [] else [.loc]) := by
  cases v <;> decide

end Panini.Derivation.NamulCases
