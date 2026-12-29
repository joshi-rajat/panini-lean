import Panini.Grammar.Personal

/-!
# When a personal ending reveals who benefits

The input supplies one analysed kartari use, identities of the participants,
the principal beneficiary and any linked word expressing benefit to the
agent. The latter is distinct from mithyā, which qualifies the performance.
Incidental payments are recorded in the B011 frame. The same agent controls
the semantic tests, pronoun agreement and number. Outputs are Personal's
intermediate laṭ and loṭ endings, including any separate augment, before
combination with the stem. No lexical analysis or complete words are claimed.

Scope follows the Kāśikā at the links below. Use yujir yoge with the two
prefixes named in the sūtra or bare, omitting the vārttika extension.
Bhuj is rudh-class. For the ṇic comparison assume the same lexical root and
an action of the agent-located kind described at 67. Its action identifier
abstracts away from the added causation. The two uses of lī are the div and
krī entries cited at 70. The kṛ causative is transitive recitation, with the
count of performances as input. Assume these lexical readings are licensed,
ordinary register, one relevant pronoun at most and no other competing rule.

For 67–70 only the other-benefiting examples are in scope. This avoids
generalizing the fruit rule to, e.g., intransitives subject to 1.3.88.
The linked-word option of 77 concerns the fruit-dependent grant. We model
independent local grants as obligatory, and state that precedence explicitly
in the decision theorem. A failed scope test gives no analysis here.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.88.htm
-/

namespace Panini.Derivation.VoiceBeneficiary

open Batch
open Grammar.Personal (Party Mood Agreement controller suffix from12)

structure Scene where
  agent : Party
  beneficiary : Nat
  expressed : Bool := false
  paid : List Nat := []
  associate : Option B018.Associate := none
  deriving Repr

def Scene.frame (s : Scene) : B011.Frame :=
  {actor := s.agent.id, beneficiary := s.beneficiary, paid := s.paid}

def Scene.fruit (s : Scene) : B012.Fruit :=
  if s.beneficiary = s.agent.id then
    if s.expressed then .byWord else .agent
  else .other

inductive Prefix where
  | bare | pra | upa
  deriving DecidableEq, Repr

def Prefix.modifiers : Prefix → List B011.Modifier
  | .bare => []
  | .pra => [.upasarga .pra]
  | .upa => [.upasarga .upa]

inductive Comparison where
  | see | remember | longFor
  deriving DecidableEq, Repr

inductive LiSense where
  | honour | humiliate | deceive | ordinary
  deriving DecidableEq, Repr

def LiSense.sense : LiSense → B011.Sense
  | .honour => .honour
  | .humiliate => .humiliation
  | .deceive => .deception
  | .ordinary => .ordinary

inductive Reading where
  | yuj (pre : Prefix) (args : List B011.Argument)
  | ksnu (sam : Bool) (args : List B011.Argument)
  | bhuj (protection : Bool)
  | compare (kind : Comparison) (old : B011.PlainUse) (act : Nat) (args : List B011.Argument)
  | bhi (source : Nat)
  | viSmi (source : Nat)
  | grdh (deception : Bool)
  | vanc (deception : Bool)
  | li (divClass : Bool) (sense : LiSense)
  | recite (mithya : Bool) (times : Nat)
  | yaj | su | kr
  | vad (apa : Bool)
  deriving Repr

def inScope (s : Scene) (r : Reading) : Bool :=
  (!s.expressed || s.beneficiary == s.agent.id) &&
    match r with
    | .compare .. | .bhi .. | .viSmi .. | .grdh .. | .vanc .. | .li .. =>
      s.beneficiary != s.agent.id
    | .recite _ n => n != 0
    | _ => true

def plain (m : Mood) (r : B011.Root) (f : B011.Frame) : B012.Basis :=
  let env := if m == .lat then B011.Lakara.lat else .lot
  if B011.localGround r f (.finite env) then .fixedMiddle
  else if (B011.mark r).isSome then .fruitDependent else .residual

def causal (r : B011.Root) (f : B011.Frame) (old : Option B011.PlainUse := none) :
    B012.Basis :=
  if old.any (fun before => B011.transfer before f) || B011.specialNi r f then
    .fixedMiddle
  else .fruitDependent

def basis (m : Mood) (s : Scene) : Reading → B012.Basis
  | .yuj p args => plain m .yuj {s.frame with modifiers := p.modifiers, args}
  | .ksnu sam args => plain m .ksnu
      {s.frame with modifiers := if sam then [.upasarga .sam] else [], args}
  | .bhuj protect => plain m .bhujRudh
      {s.frame with sense := if protect then .protection else .consumption}
  | .compare k old act args => causal (if k = .see then .drs else .smr)
      { s.frame with
        action := act
        args := args
        sense := if k = .longFor then .longingRecollection else .ordinary } (some old)
  | .bhi z => causal .bhi {s.frame with sense := .fear z}
  | .viSmi z => causal .smi {s.frame with modifiers := [.upasarga .vi], sense := .wonder z}
  | .grdh d => causal .grdh {s.frame with sense := if d then .deception else .ordinary}
  | .vanc d => causal .vanc {s.frame with sense := if d then .deception else .ordinary}
  | .li divClass i => causal (if divClass then .liDiv else .liKry) {s.frame with sense := i.sense}
  | .recite bad n => causal .kr
      {s.frame with modifiers := if bad then [.mithya] else [], occurrences := n}
  | .yaj => plain m .yaj s.frame
  | .su => plain m .su s.frame
  | .kr => plain m .kr s.frame
  | .vad apa => B012.simpleBasis .vad (if apa then .apa else .bare)

def series (m : Mood) (s : Scene) (r : Reading) : List B018.Pada :=
  if inScope s r then (B012.realize (basis m s r) s.fruit).map from12 else []

def texts (m : Mood) (s : Scene) (r : Reading) : List String :=
  match controller s.agent s.associate with
  | none => []
  | some a => (series m s r).map (suffix m a)


/-! ## Check both projections against the single-choice procedure -/

def unspoken (f : B011.Frame) : B012.Fruit :=
  if f.beneficiary = f.actor then .agent else .other

def translate : B011.Pada → B012.Pada
  | .atmane => .atmane
  | .parasmai => .parasmai

-- connects: Panini.Batch.B011 | Panini.Batch.B012 | plain_agrees | Before the linked-word option the basis of each simple frame recovers its original finite decision.
theorem plain_agrees (m : Mood) (r : B011.Root) (f : B011.Frame) :
    B012.realize (plain m r f) (unspoken f) =
      [translate (B011.choose r f (.finite (if m == .lat then .lat else .lot)))] := by
  unfold plain B011.choose
  simp only [B011.licensed, B011.base, B011.forAgent]
  by_cases g : B011.localGround r f (.finite (if m == .lat then .lat else .lot)) = true <;>
    by_cases d : (B011.mark r).isSome = true <;> by_cases h : f.beneficiary = f.actor <;>
    simp_all only [Bool.not_eq_true] <;> simp [*, unspoken, B012.realize, B012.byFruit, translate]

-- connects: Panini.Batch.B011 | Panini.Batch.B012 | causal_agrees | The ordinary ṇic choice includes the prior-role comparison, the special sense and the fruit rule.
theorem causal_agrees (r : B011.Root) (f : B011.Frame) (old : Option B011.PlainUse) :
    B012.realize (causal r f old) (unspoken f) =
      [translate (B011.choose r f (.ni old))] := by
  unfold causal B011.choose
  simp only [B011.licensed]
  by_cases g : (old.any (fun before => B011.transfer before f) || B011.specialNi r f) = true <;>
    by_cases h : f.beneficiary = f.actor <;>
    simp_all only [Bool.not_eq_true] <;> simp [*, unspoken, B012.realize, B012.byFruit, translate]

/-- A ground independent of who benefits. -/
def Independent (actor : Nat) : Reading → Prop
  | .yuj p args => p ≠ .bare ∧
      ¬∃ x ∈ args, x.role = .object ∧ x.sacrificialVessel = true
  | .ksnu sam _ => sam = true
  | .bhuj protect => protect = false
  | .compare k old act args => old.action = act ∧
      (∃ x ∈ old.args, x.role = .object ∧ x.who = actor) ∧
      (∀ x ∈ args, x.role = .object → x.who = actor) ∧ k ≠ .longFor
  | .bhi z | .viSmi z => z = actor
  | .grdh d | .vanc d => d = true
  | .li _ i => i ≠ .ordinary
  | .recite bad n => bad = true ∧ 2 ≤ n
  | _ => False

instance (actor : Nat) (r : Reading) : Decidable (Independent actor r) := by
  cases r <;> unfold Independent <;> infer_instance

def sensitive : Reading → Bool
  | .ksnu .. | .bhuj .. => false
  | .vad apa => apa
  | _ => true

private theorem object_imp (x : B011.Argument) (i : Nat) :
    (¬x.role = .object ∨ x.who = i) ↔ (x.role = .object → x.who = i) := by
  by_cases h : x.role = .object <;> simp [h]

-- connects: Panini.Batch.B011 | Panini.Batch.B012 | decision | The obligatory lexical tests and the apa-vad contrast are separated from all fruit-dependent grants.
theorem decision (m : Mood) (s : Scene) (r : Reading) :
    basis m s r = if Independent s.agent.id r then .fixedMiddle
      else if sensitive r then .fruitDependent else .residual := by
  cases r with
  | yuj p args =>
    cases p <;> simp [basis, plain, B011.localGround, B011.mark, B011.Frame.preverbs,
      Prefix.modifiers, Independent, sensitive]
  | ksnu sam args => cases sam <;> rfl
  | bhuj protect => cases protect <;> rfl
  | compare k old act args =>
    cases k <;> simp [basis, causal, B011.transfer, B011.specialNi, Option.any,
      Scene.frame, Independent, sensitive, object_imp, and_assoc]
  | bhi z | viSmi z =>
    simp [basis, causal, B011.specialNi, Scene.frame, Independent, sensitive, Option.any]
  | grdh d | vanc d => cases d <;> rfl
  | li c i => cases c <;> cases i <;> rfl
  | recite bad n =>
    cases bad <;> simp [basis, causal, Option.any, B011.specialNi, Independent, sensitive]
  | vad apa => cases apa <;> rfl
  | _ => rfl


variable {s : Scene} {a : Agreement}

/-- A single agent analysis is shared between the lexical decision and
the output ending. In particular, an explicit word is not itself a grant. -/
-- connects: Panini.Batch.B012 | Panini.Grammar.Personal | texts_eq | Each realized choice uses the very same agreement, including both linked-word alternatives.
-- coverage: 1.3.77 | texts_eq | A linked word signalling self-benefit allows two suffixes on the fruit-dependent path.
theorem texts_eq (m : Mood) (r : Reading)
    (h : controller s.agent s.associate = some a) :
    texts m s r = if inScope s r then
      if Independent s.agent.id r then [suffix m a .atmane]
      else if sensitive r = true ∧ s.beneficiary = s.agent.id then
        if s.expressed then [suffix m a .parasmai, suffix m a .atmane]
        else [suffix m a .atmane]
      else [suffix m a .parasmai]
    else [] := by
  rw [texts,h]
  simp only [series, decision]
  by_cases hg : inScope s r = true
  · by_cases hi : Independent s.agent.id r
    · simp [hg, hi, B012.realize, from12]
    by_cases hb : s.beneficiary = s.agent.id <;> cases hf : sensitive r <;>
      cases he : s.expressed <;>
      simp [hg, hi, hb, hf, he, Scene.fruit, B012.realize, B012.byFruit, from12]
  · simp [hg]

-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | middle_iff | Exact inverse test for the observable laṭ or loṭ middle suffix at the selected controller.
-- coverage: 1.3.64 | middle_iff | With pra or upa a sacrificial vessel as object cancels the independent yuj route, retaining the beneficiary route.
-- coverage: 1.3.65 | middle_iff | For kṣṇu the attached sam test survives arbitrary argument lists.
-- coverage: 1.3.66 | middle_iff | Protection excludes the rudh-class bhuj middle of this two-sense sample.
-- coverage: 1.3.68 | middle_iff | For other-benefiting causative bhī and vi-smi the source of fear or wonder must be the agent.
-- coverage: 1.3.69 | middle_iff | For other-benefiting causative gṛdh and vañc the operative sense is deception.
-- coverage: 1.3.70 | middle_iff | In both lī classes the other-benefiting causative requires honour, humiliation or deception.
-- coverage: 1.3.71 | middle_iff | In transitive kṛ recitation linked mithyā and a repeated performance give a middle independently of the beneficiary.
-- coverage: 1.3.72 | middle_iff | For bare yaj, su and kṛ the intended beneficiary controls the realized middle.
-- coverage: 1.3.73 | middle_iff | With vad the fruit-dependent middle requires apa.
-- coverage: 1.3.74 | middle_iff | The supplied transitive ṇic kṛ reading retains the agent-benefit ground even without repetition.
theorem middle_iff (m : Mood) (r : Reading)
    (h : controller s.agent s.associate = some a) :
    suffix m a .atmane ∈ texts m s r ↔ inScope s r = true ∧
      (Independent s.agent.id r ∨ sensitive r = true ∧ s.beneficiary = s.agent.id) := by
  rw [texts_eq m r h]
  have ne := Grammar.Personal.series_separated m a
  (repeat' split) <;> simp_all

-- coverage: 1.3.78 | active_iff | For these agent uses the residual option requires no obligatory grant and no unexpressed fruit-dependent middle.
theorem active_iff (m : Mood) (r : Reading)
    (h : controller s.agent s.associate = some a) :
    suffix m a .parasmai ∈ texts m s r ↔ inScope s r = true ∧
      ¬Independent s.agent.id r ∧
      ((sensitive r = true ∧ s.beneficiary = s.agent.id) → s.expressed = true) := by
  rw [texts_eq m r h]
  have ne := Ne.symm (Grammar.Personal.series_separated m a)
  (repeat' split) <;> simp_all

theorem branches (m : Mood) (s : Scene) (r : Reading) :
    (texts m s r).length = 2 ↔ s.agent.count ≠ 0 ∧ inScope s r = true ∧
      ¬Independent s.agent.id r ∧ sensitive r = true ∧
      s.beneficiary = s.agent.id ∧ s.expressed = true := by
  simp only [ne_eq, ← Grammar.Personal.controller_missing s.agent s.associate]
  cases h : controller s.agent s.associate with
  | none => simp [texts,h]
  | some a =>
    rw [texts_eq m r h]
    (repeat' split) <;> simp_all

theorem missing (m : Mood) (s : Scene) (r : Reading) :
    texts m s r = [] ↔ s.agent.count = 0 ∨ inScope s r = false := by
  rw [← Grammar.Personal.controller_missing]
  cases h : controller s.agent s.associate with
  | none => simp [texts,h]
  | some a =>
    rw [texts_eq m r h]
    (repeat' split) <;> simp_all

theorem no_duplicates (m : Mood) (s : Scene) (r : Reading) : (texts m s r).Nodup := by
  cases h : controller s.agent s.associate with
  | none => simp [texts,h]
  | some a =>
    rw [texts_eq m r h]
    have ne := Ne.symm (Grammar.Personal.series_separated m a)
    (repeat' split) <;> simp [ne]

theorem payment_irrelevant (m : Mood) (s : Scene) (r : Reading) (fees : List Nat) :
    texts m {s with paid := fees} r = texts m s r := by
  simp [texts, series, decision, inScope, Scene.fruit]


/-! ## Inference from observed endings -/

def intended (s : Scene) (who : Nat) : Scene :=
  {s with beneficiary := who, expressed := false}

/-- With no separate word for self-benefit, exactly one kind of
semantic change can alter the output for two in-scope readings. -/
theorem distinguish_iff (m : Mood) (s : Scene) (r : Reading) (who : Nat)
    (own : inScope (intended s s.agent.id) r = true)
    (other : inScope (intended s who) r = true) :
    texts m (intended s s.agent.id) r ≠ texts m (intended s who) r ↔
      s.agent.count ≠ 0 ∧ ¬Independent s.agent.id r ∧ sensitive r = true ∧
        who ≠ s.agent.id := by
  simp only [ne_eq, ← Grammar.Personal.controller_missing s.agent s.associate]
  cases h : controller s.agent s.associate with
  | none => simp [texts,intended,h]
  | some a =>
    rw [texts_eq (s := intended s s.agent.id) m r h,
      texts_eq (s := intended s who) m r h, own, other]
    have ne := Grammar.Personal.series_separated m a
    by_cases hi : Independent s.agent.id r <;> cases hs : sensitive r <;>
      by_cases eq : who = s.agent.id <;> simp [intended, ne, hi, hs, eq]

private theorem se_slot (a : Agreement) (d : B018.Pada) :
    suffix .lat a d = "se" ↔ a = ⟨.madhyama,.eka⟩ ∧ d = .atmane := by
  rcases a with ⟨p,n⟩
  cases p <;> cases n <;> cases d <;> decide

private theorem se_iff (s : Scene) (r : Reading) :
    "se" ∈ texts .lat s r ↔
      controller s.agent s.associate = some ⟨.madhyama,.eka⟩ ∧
      inScope s r = true ∧
      (Independent s.agent.id r ∨ sensitive r = true ∧ s.beneficiary = s.agent.id) := by
  cases h : controller s.agent s.associate with
  | none => simp [texts,h]
  | some a =>
    by_cases ha : a = ⟨.madhyama,.eka⟩
    · subst a
      change suffix .lat ⟨.madhyama,.eka⟩ .atmane ∈ texts .lat s r ↔ _
      simp only [middle_iff .lat r h, true_and]
    · simp [texts,h,se_slot,ha]

/-- A single laṭ ending recovers both the earlier object's identity
and the agreement of the new agent. No initial slot is given. -/
-- connects: Panini.Batch.B011 | Panini.Batch.B018 | transfer_se | The former object of the same action must be the participant named by the second-person associate.
-- connects: Panini.Batch.B011 | Panini.Grammar.Personal | transfer_se | A unique observable ending forces transferred agency, the longing exclusion and a singleton controller.
-- coverage: 1.3.67 | transfer_se | In other-benefiting dṛś and smṛ frames the second singular middle requires the former object as new agent, no independent new object and no ādhyāna.
theorem transfer_se (s : Scene) (k : Comparison) (old : B011.PlainUse)
    (act : Nat) (args : List B011.Argument) :
    "se" ∈ texts .lat s (.compare k old act args) ↔
      (∃ t, s.associate = some ⟨.yusmad, s.agent.id, t⟩) ∧
      s.agent.count = 1 ∧ s.expressed = false ∧ s.beneficiary ≠ s.agent.id ∧
      old.action = act ∧ (∃ x ∈ old.args, x.role = .object ∧ x.who = s.agent.id) ∧
      (∀ x ∈ args, x.role = .object → x.who = s.agent.id) ∧ k ≠ .longFor := by
  have person : B018.Person.madhyama = B018.agree s.agent.id s.associate ↔
      ∃ t, s.associate = some ⟨.yusmad, s.agent.id, t⟩ := by
    cases s.associate with
    | none => simp [B018.agree]
    | some p =>
      rcases p with ⟨p,i,t⟩
      by_cases h : i = s.agent.id <;> cases p <;> simp [B018.agree,h]
  rw [se_iff, Grammar.Personal.controller_iff, person]
  by_cases hb : s.beneficiary = s.agent.id <;>
    simp [inScope, hb, Grammar.Personal.CountFits, Independent, sensitive, and_assoc]


/-- For prefixed yuj an exceptional object can make a genuinely
two-way output possible. Under the independent grant the extra word
does not introduce a second ending. -/
-- connects: Panini.Batch.B011 | Panini.Batch.B012 | yuj_two | The object exception exposes exactly the cases in which the linked-word option is visible with pra or upa.
theorem yuj_two (m : Mood) (s : Scene) (p : Prefix) (args : List B011.Argument)
    (hp : p ≠ .bare) :
    (texts m s (.yuj p args)).length = 2 ↔
      s.agent.count ≠ 0 ∧ s.beneficiary = s.agent.id ∧ s.expressed = true ∧
      ∃ x ∈ args, x.role = .object ∧ x.sacrificialVessel = true := by
  rw [branches]
  by_cases h : s.beneficiary = s.agent.id <;>
    simp [inScope, Independent, sensitive, h, hp, and_assoc, and_left_comm, and_comm]

/-! ## Fixed contrasts

The actor of the first frame receives a fee for someone else's purpose.
The unspoken pronoun refers to that actor. -/

def paidActor : Scene :=
  {agent := ⟨7,1⟩, beneficiary := 8, paid := [7],
   associate := some ⟨.yusmad,7,.understood⟩}

def signalled : Scene := {paidActor with beneficiary := 7, expressed := true}

def vessel : B011.Argument := ⟨9,.object,.implicitArg,true⟩

theorem vessel_contrasts :
    texts .lat paidActor (.yuj .pra [vessel]) = ["si"] ∧
    texts .lat paidActor (.yuj .upa [{vessel with role := .instrument}]) = ["se"] ∧
    texts .lot signalled (.yuj .pra [vessel]) = ["hi","sva"] ∧
    texts .lot signalled (.yuj .pra [{vessel with sacrificialVessel := false}]) = ["sva"] := by
  decide

theorem transfer_contrasts :
    let old : B011.PlainUse := ⟨11,[⟨7,.object,.second,false⟩]⟩
    texts .lat paidActor (.compare .see old 11 []) = ["se"] ∧
    texts .lat paidActor (.compare .see old 12 []) = ["si"] ∧
    texts .lat paidActor (.compare .see old 11 [vessel]) = ["si"] ∧
    texts .lat paidActor (.compare .longFor old 11 []) = ["si"] ∧
    texts .lat {paidActor with associate := none} (.compare .see old 11 []) = ["te"] := by
  decide

theorem causal_contrasts :
    texts .lot paidActor (.bhi 7) = ["sva"] ∧
    texts .lot paidActor (.viSmi 8) = ["hi"] ∧
    texts .lot paidActor (.vanc true) = ["sva"] ∧
    texts .lot paidActor (.li false .deceive) = ["sva"] ∧
    texts .lot paidActor (.li true .ordinary) = ["hi"] ∧
    texts .lot paidActor (.recite true 1) = ["hi"] ∧
    texts .lot paidActor (.recite true 2) = ["sva"] ∧
    texts .lot signalled (.recite false 1) = ["hi","sva"] := by
  decide

theorem principal_contrasts :
    texts .lat paidActor .yaj = ["si"] ∧
    texts .lat (intended paidActor 7) .yaj = ["se"] ∧
    texts .lat signalled .yaj = ["si","se"] ∧
    texts .lat signalled (.vad true) = ["si","se"] ∧
    texts .lat signalled (.vad false) = ["si"] ∧
    texts .lat signalled (.bhuj true) = ["si"] ∧
    texts .lat paidActor (.ksnu true [⟨10,.object,.second,false⟩]) = ["se"] := by
  decide

theorem exclusions :
    texts .lat {paidActor with expressed := true} .kr = [] ∧
    texts .lat {paidActor with agent := ⟨7,0⟩} .su = [] ∧
    texts .lat paidActor (.recite true 0) = [] ∧
    texts .lat signalled (.bhi 7) = [] := by
  decide

end Panini.Derivation.VoiceBeneficiary
