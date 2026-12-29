import Std

/-!
# Compound order and local case selection, 2.2.38 and 2.3.1–19

Text and inherited terms follow the project's sūtrapāṭha, entries 22038–23019.
The readings and contrasts are from the Kāśikā-vṛtti, especially
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.2.38.htm
and the entries for 2.3.1–19 in https://www.ashtadhyayi.com/kashika/8 .
Individual commentary pages are cited below where a qualification matters.

The input is a semantic analysis. The functions do not parse a sentence or
inflect a stem. A list contains the alternatives contributed by this fragment.
An empty list means no local prescription. In particular, there is no attempt
to infer a nominative from a suppressed kāraka case. The scope test of 2.3.1
is on kāraka relations. We consider separately a single measure or a single
upapada relation, without resolving conflicts with other rules of the pāda.
-/

namespace Panini.Batch.B024

/-! ## 2.2.38 — optional ordering of a qualifier -/

/-- A sample of the kaḍāra group in the Kāśikā. Use stem strings before sandhi. -/
def kadaraSample : List String :=
  ["कडार", "काण", "खञ्ज", "गौर", "वृद्ध", "पिङ्गल", "तनु"]

/-- Input already has the qualifier first. Only the optional exchange is modeled. -/
def compoundOrders (karmadharaya : Bool) (quality head : String) :
    List (String × String) :=
  let base := (quality, head)
  if karmadharaya = true ∧ quality ∈ kadaraSample then
    [base, (head, quality)]
  else [base]

-- coverage: 2.2.38 | reverse_order_iff | Exchange of two distinct stems in a qualifier-first input, for seven sampled adjectives.
theorem reverse_order_iff {q h : String} (hne : q ≠ h) (kd : Bool) :
    (h, q) ∈ compoundOrders kd q h ↔ kd = true ∧ q ∈ kadaraSample := by
  unfold compoundOrders
  dsimp
  split <;> simp_all

example : compoundOrders true "कडार" "जैमिनि" =
    [("कडार", "जैमिनि"), ("जैमिनि", "कडार")] ∧
    compoundOrders false "कडार" "पुरुष" = [("कडार", "पुरुष")] := by decide

/-! ## Kāraka relations

For the four kinds of expression and the restriction to the relation at
issue, see the Kāśikā and Nyāsa on 2.3.1 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.1.htm .
An ordinary sup marking on a co-referring expression is a negative control.
-/

inductive Vibhakti where
  | acc | ins | dat | abl | loc
  deriving DecidableEq, Repr

inductive Role where
  | karman | sampradana | kartr | karana
  deriving DecidableEq, Repr

/-- Occurrences are identified by event, participant and role. -/
structure Slot where
  event : Nat
  participant : Nat
  role : Role
  deriving DecidableEq, Repr

inductive Exponent where
  | ting | krt | taddhita | compound | sup
  deriving DecidableEq, Repr

structure Mark where
  slot : Slot
  via : Exponent
  deriving DecidableEq, Repr

def expressed (ms : List Mark) (s : Slot) : Bool :=
  ms.any fun m => decide (m.slot = s ∧ m.via ≠ .sup)

theorem expressed_iff (ms : List Mark) (s : Slot) :
    expressed ms s = true ↔ ∃ m ∈ ms, m.slot = s ∧ m.via ≠ .sup := by
  simp [expressed]

/-!
For 2.3.17, compare the two stems (manyate, manute) and the examples
in https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.17.htm .
Only the comparison object is under consideration, never the person addressed.
Use the Kāśikā's qualification of the animate/inanimate test for the listed
lexical exceptions. The sample is deliberately closed.
-/

inductive Comparison where
  | straw | chaff | jackal | crow | dog | boat | food
  deriving DecidableEq, Repr

def inanimate : Comparison → Bool
  | .jackal | .crow | .dog => false
  | _ => true

def comparisonAllowsDative : Comparison → Bool
  | .boat | .food => false
  | .dog => true
  | c => inanimate c

inductive ThinkingStem where
  | manyate | manute
  deriving DecidableEq, Repr

/-- A travelled path is distinguished from a destination, even if the latter
is itself a road reached from off that road. In the final constructor, the
object belongs to the subordinate verb, which may be unspoken. -/
inductive ObjectUse where
  | plain
  | hu (vedic : Bool)
  | motion (bodily travelledPath : Bool)
  | thinking (stem : ThinkingStem) (disdain : Bool) (term : Comparison)
  | subordinate (goalOfMainAction overtVerb : Bool)
  deriving DecidableEq, Repr

def optionalDative : ObjectUse → Bool
  | .motion true false => true
  | .thinking .manyate true term => comparisonAllowsDative term
  | _ => false

/-- 2.3.14 replaces the accusative. The alternatives of 2.3.3, 12 and 17
retain it. Object-specific features are ignored for all other roles. -/
def objectCases (u : ObjectUse) : List Vibhakti :=
  if u = .subordinate true false then [.dat]
  else if u = .hu true then [.acc, .ins]
  else if optionalDative u then [.acc, .dat]
  else [.acc]

def roleCases (r : Role) (u : ObjectUse) : List Vibhakti :=
  match r with
  | .karman => objectCases u
  | .sampradana => [.dat]
  | .kartr | .karana => [.ins]

def assign (ms : List Mark) (s : Slot) (u : ObjectUse) : List Vibhakti :=
  if expressed ms s then [] else roleCases s.role u

theorem roleCases_nonempty (r : Role) (u : ObjectUse) : roleCases r u ≠ [] := by
  cases r <;> simp [roleCases]
  unfold objectCases
  repeat' split
  all_goals simp

-- coverage: 2.3.1 | suppressed_iff | A role receives no local case exactly when the same event, participant and role are expressed by one of four non-sup sources.
theorem suppressed_iff (ms : List Mark) (s : Slot) (u : ObjectUse) :
    assign ms s u = [] ↔ ∃ m ∈ ms, m.slot = s ∧ m.via ≠ .sup := by
  rw [← expressed_iff]
  simp [assign, roleCases_nonempty]

theorem sup_irrelevant (ms : List Mark) (s t : Slot) (u : ObjectUse) :
    assign (⟨t, .sup⟩ :: ms) s u = assign ms s u := by
  simp [assign, expressed]

-- coverage: 2.3.2 | object_accusative_iff | Within five object uses, accusative survives all alternatives except purposive ellipsis, subject to the expression test.
theorem object_accusative_iff (ms : List Mark) (e x : Nat) (u : ObjectUse) :
    .acc ∈ assign ms ⟨e, x, .karman⟩ u ↔
    expressed ms ⟨e, x, .karman⟩ = false ∧ u ≠ .subordinate true false := by
  simp only [assign, roleCases, objectCases]
  repeat' split
  all_goals simp_all

-- coverage: 2.3.3 | instrumental_object_iff | Among the sampled object contexts only Vedic hu admits the instrumental, alongside the accusative.
theorem instrumental_object_iff (u : ObjectUse) :
    (.ins ∈ objectCases u ↔ u = .hu true) ∧
    (.ins ∈ objectCases u → .acc ∈ objectCases u) := by
  unfold objectCases
  repeat' split
  all_goals simp_all

/-- See the physical motion and path contrasts at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm . -/
-- coverage: 2.3.12 | motion_choices | The unexpressed motion object takes optional dative only for bodily motion and a non-traversed target.
theorem motion_choices (bodily path : Bool) :
    let cs := objectCases (.motion bodily path)
    .acc ∈ cs ∧ (.dat ∈ cs ↔ bodily = true ∧ path = false) := by
  cases bodily <;> cases path <;> decide

-- coverage: 2.3.13 | giving_roles | In a giving event, an active finite marker for the agent leaves dative for the recipient and accusative for the object.
theorem giving_roles (e giver gift recipient : Nat) :
    let ms : List Mark := [⟨⟨e, giver, .kartr⟩, .ting⟩]
    assign ms ⟨e, recipient, .sampradana⟩ .plain = [.dat] ∧
    assign ms ⟨e, gift, .karman⟩ .plain = [.acc] ∧
    assign ms ⟨e, giver, .kartr⟩ .plain = [] := by
  simp [assign, expressed, roleCases, objectCases, optionalDative]

-- coverage: 2.3.14 | ellipsis_contrast | Only the object of an omitted goal verb loses the default accusative to dative. The instrument is unaffected.
theorem ellipsis_contrast (goal overt : Bool) :
    let u := ObjectUse.subordinate goal overt
    (roleCases .karman u = [.dat] ↔ goal = true ∧ overt = false) ∧
    (roleCases .karman u = [.acc] ↔ goal = false ∨ overt = true) ∧
    roleCases .karana u = [.ins] := by
  cases goal <;> cases overt <;> decide

-- coverage: 2.3.17 | thinking_contrast | Optional dative for a contemptuous comparison with manyate, using a seven-item sample with the commentary's lexical exceptions.
theorem thinking_contrast (v : ThinkingStem) (disdain : Bool) (c : Comparison) :
    let cs := objectCases (.thinking v disdain c)
    .acc ∈ cs ∧ (.dat ∈ cs ↔ v = .manyate ∧ disdain = true ∧
      (c = .straw ∨ c = .chaff ∨ c = .dog)) := by
  cases v <;> cases disdain <;> cases c <;> decide

-- coverage: 2.3.18 | passive_roles | A finite marker for the object leaves instrumental on both agent and instrument while barring object case.
theorem passive_roles (e patient agent tool : Nat) (u : ObjectUse) :
    let ms : List Mark := [⟨⟨e, patient, .karman⟩, .ting⟩]
    assign ms ⟨e, agent, .kartr⟩ u = [.ins] ∧
    assign ms ⟨e, tool, .karana⟩ u = [.ins] ∧
    assign ms ⟨e, patient, .karman⟩ u = [] := by
  simp [assign, expressed, roleCases]

/-! ## Measures and intervals, 2.3.5–7

For an extent, the input specifies a nonempty partition into cells, each
marked true if covered throughout. Empty or partly covered spans receive
no local case. Result attainment is separate from the cessation of work.
For an interval the endpoints are kāraka occurrences, potentially two
actions by the very same person. The two choices are available for either
axis, as discussed at https://ashtadhyayi.com/sutraani/2/3/7 .
-/

def guarded (condition : Bool) (cs : List Vibhakti) : List Vibhakti :=
  if condition then cs else []

@[simp] theorem guarded_mem (c : Vibhakti) (p : Bool) (cs : List Vibhakti) :
    c ∈ guarded p cs ↔ p = true ∧ c ∈ cs := by
  cases p <;> simp [guarded]

inductive Dimension where
  | time | distance | weight
  deriving DecidableEq, Repr

inductive MeasureUse where
  | extent (cells : List Bool) (ended attained : Bool)
  | interval (left right : Slot)
  deriving Repr

def measure (d : Dimension) (use : MeasureUse) : List Vibhakti :=
  guarded (decide (d ≠ .weight)) <|
    match use with
    | .extent cells ended attained =>
        guarded (decide (cells ≠ []) && cells.all id)
          [if ended && attained then .ins else .acc]
    | .interval left right =>
        guarded (decide (left ≠ right)) [.loc, .abl]

-- coverage: 2.3.5 | extent_accusative_iff | All cells in a nonempty time or distance span must be covered, with no completion yielding the intended result.
theorem extent_accusative_iff (d : Dimension) (cells : List Bool) (ended attained : Bool) :
    .acc ∈ measure d (.extent cells ended attained) ↔
      d ≠ .weight ∧ cells ≠ [] ∧ (∀ b ∈ cells, b = true) ∧
      ¬(ended = true ∧ attained = true) := by
  cases ended <;> cases attained <;> simp [measure, and_assoc]

-- coverage: 2.3.6 | extent_instrumental_iff | Ending and result attainment together replace the accusative for a fully covered time or distance measure.
theorem extent_instrumental_iff (d : Dimension) (cells : List Bool) (ended attained : Bool) :
    .ins ∈ measure d (.extent cells ended attained) ↔
      d ≠ .weight ∧ cells ≠ [] ∧ (∀ b ∈ cells, b = true) ∧
      ended = true ∧ attained = true := by
  cases ended <;> cases attained <;> simp [measure, and_assoc]

example : measure .time (.extent [true, false, true] true true) = [] ∧
    measure .time (.extent [true, true] true false) = [.acc] ∧
    measure .time (.extent [true, true] true true) = [.ins] := by decide

-- coverage: 2.3.7 | interval_choices_iff | Both locative and ablative for a time or distance interval between distinct role occurrences.
theorem interval_choices_iff (d : Dimension) (a b : Slot) (c : Vibhakti) :
    c ∈ measure d (.interval a b) ↔
      d ≠ .weight ∧ a ≠ b ∧ (c = .loc ∨ c = .abl) := by
  simp [measure]

example : measure .time (.interval ⟨1, 7, .kartr⟩ ⟨2, 7, .kartr⟩) = [.loc, .abl] ∧
    measure .distance (.interval ⟨3, 7, .kartr⟩ ⟨3, 8, .karman⟩) = [.loc, .abl] := by
  decide

/-! ## Local dependencies and purpose expressions

For 2.3.8–11 the particle and its reading are both needed. We recognize
only a selection of the combinations in 1.4.84, 87–90, 92 and 97. See also
https://ashtadhyayi.com/vasu_english/8 and the Kāśikā on 2.3.10 at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.10.htm .

The dependent is the nominal linked to the governor, identified by token
index. For excess it is the standard, for lordship one selected relatum,
and for substitution or repayment the original item. Thus the case is not
propagated to both participants. A lexical input denotes an indeclinable
in the relevant usage. In particular, alam requires the sufficiency sense
discussed in the Nyāsa on https://ashtadhyayi.com/sutraani/2/3/16 .
-/

inductive Particle where
  | anu | prati | pari | upa | adhi | apa | ang
  deriving DecidableEq, Repr

inductive Sense where
  | indication | excess | lordship | exclusion | limit | substitution | repayment
  deriving DecidableEq, Repr

def recognized : Particle → Sense → Bool
  | .anu, .indication | .prati, .indication | .pari, .indication
  | .upa, .excess | .adhi, .lordship
  | .apa, .exclusion | .pari, .exclusion | .ang, .limit
  | .prati, .substitution | .prati, .repayment => true
  | _, _ => false

def particleCase : Sense → Vibhakti
  | .excess | .lordship => .loc
  | .exclusion | .limit | .substitution | .repayment => .abl
  | _ => .acc

inductive Governor where
  | lexical (word : String) (sufficiency : Bool)
  | particle (p : Particle) (s : Sense)
  | derivative (actionNoun infinitivalPurpose : Bool)
  | companion (word : String) (principal : Nat)
  deriving Repr

def govern (g : Governor) (dependent target : Nat) : List Vibhakti :=
  guarded (decide (dependent = target)) <|
    match g with
    | .lexical w sufficesHere =>
        guarded (decide (w ∈ ["अन्तरा", "अन्तरेण"])) [.acc] ++
        guarded (decide (w ∈ ["नमः", "स्वस्ति", "स्वाहा", "स्वधा", "वषट्"] ∨
          w = "अलम्" ∧ sufficesHere = true)) [.dat]
    | .particle p s => guarded (recognized p s) [particleCase s]
    | .derivative action purpose => guarded (action && purpose) [.dat]
    | .companion w principal =>
        guarded (decide (dependent ≠ principal ∧ w ∈ ["सह", "सार्धम्"])) [.ins]

theorem unrelated_token (g : Governor) {d x : Nat} (h : d ≠ x) :
    govern g d x = [] := by
  simp [govern, h, guarded]

-- coverage: 2.3.4 | antara_iff | Only the linked nominal takes the local accusative with antarā or antareṇa in the lexical fragment.
theorem antara_iff (w : String) (suff : Bool) (d x : Nat) :
    .acc ∈ govern (.lexical w suff) d x ↔ d = x ∧ (w = "अन्तरा" ∨ w = "अन्तरेण") := by
  simp [govern]

-- coverage: 2.3.8 | particle_accusative_iff | Default accusative for the linked indication reading of anu, prati or pari, with the modeled exceptions excluded.
theorem particle_accusative_iff (p : Particle) (s : Sense) (d x : Nat) :
    .acc ∈ govern (.particle p s) d x ↔
      d = x ∧ s = .indication ∧ (p = .anu ∨ p = .prati ∨ p = .pari) := by
  simp only [govern, guarded_mem, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases p <;> cases s <;> decide

-- coverage: 2.3.9 | particle_locative_iff | Linked standard of excess with upa or the selected side of an adhi lordship relation.
theorem particle_locative_iff (p : Particle) (s : Sense) (d x : Nat) :
    .loc ∈ govern (.particle p s) d x ↔
      d = x ∧ ((p = .upa ∧ s = .excess) ∨ (p = .adhi ∧ s = .lordship)) := by
  simp only [govern, guarded_mem, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases p <;> cases s <;> decide

-- coverage: 2.3.10 | particle_ablative_iff | Exclusion with apa or pari and a limit with āṅ receive ablative, distinguished from pari as an indicator and from the two prati cases.
theorem particle_ablative_iff (p : Particle) (s : Sense) (d x : Nat) :
    .abl ∈ govern (.particle p s) d x ↔ d = x ∧
      (((p = .apa ∨ p = .pari) ∧ s = .exclusion) ∨
       (p = .ang ∧ s = .limit) ∨
       (p = .prati ∧ (s = .substitution ∨ s = .repayment))) := by
  simp only [govern, guarded_mem, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases p <;> cases s <;> decide

example : govern (.particle .pari .indication) 2 2 = [.acc] ∧
    govern (.particle .pari .exclusion) 2 2 = [.abl] ∧
    govern (.particle .pari .repayment) 2 2 = [] := by decide

-- coverage: 2.3.11 | prati_original_iff | With prati only the original linked term in a substitution or repayment gets this ablative.
theorem prati_original_iff (s : Sense) (original x : Nat) :
    .abl ∈ govern (.particle .prati s) original x ↔
      original = x ∧ (s = .substitution ∨ s = .repayment) := by
  simp [particle_ablative_iff]

-- coverage: 2.3.15 | action_noun_iff | A derivative receives this dative only as a linked action noun with infinitival purpose.
theorem action_noun_iff (action purpose : Bool) (d x : Nat) :
    .dat ∈ govern (.derivative action purpose) d x ↔
      d = x ∧ action = true ∧ purpose = true := by
  simp [govern]

-- coverage: 2.3.16 | lexical_dative_iff | Dative with six normalized indeclinables, restricting alam to sufficiency and requiring actual linkage.
theorem lexical_dative_iff (w : String) (suff : Bool) (d x : Nat) :
    .dat ∈ govern (.lexical w suff) d x ↔ d = x ∧
      (w ∈ ["नमः", "स्वस्ति", "स्वाहा", "स्वधा", "वषट्"] ∨
       w = "अलम्" ∧ suff = true) := by
  simp [govern]

example : govern (.lexical "अलम्" false) 1 1 = [] ∧
    govern (.lexical "अलम्" true) 1 1 = [.dat] ∧
    govern (.lexical "नमः" false) 1 2 = [] := by decide

-- coverage: 2.3.19 | companion_iff | Saha and sārdham license the local instrumental only on the linked nonprincipal participant.
theorem companion_iff (w : String) (principal d x : Nat) :
    .ins ∈ govern (.companion w principal) d x ↔
      d = x ∧ d ≠ principal ∧ (w = "सह" ∨ w = "सार्धम्") := by
  simp [govern]

end Panini.Batch.B024
