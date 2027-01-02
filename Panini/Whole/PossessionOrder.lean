import Panini.Certified.PossessiveClasses
import Panini.Certified.SecondaryQualities
import Panini.Certified.TemporalScope
import Panini.Certified.FirstMembers
import Panini.Certified.Feminines
import Panini.Grammar.Phonemes

/-!
# From an observed relation to a secondary derivative

Use the derivative branch of 4.1.82. In the first calculation the same
instances may support two different paraphrases, 'has appeared' (36)
and 'is present' (94). Compare these readings for the same cohort before
and after onset. A conventional designation is a separate request.
Keep the special contributions of 106–114 and 127, including both
marked īra suffixes and the open arśas group. Only a technical valac
feeds 6.3.118. In particular a prescribed stem ending in vala is already
a whole word. We keep the source span for such a stipulation.

The lexical and semantic readings follow the Kāśikā and the notes in
Certified.PossessiveClasses, Possession, TemporalScope and FirstMembers.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
The scope is a comparison of contributions in this range. Assume
independent lexical analysis, including a specific conventional sense
when requested. No decision about independent restrictions, e.g. the
rasādi restriction, other competing grants, general stem phonology,
accent realization or inflection. Use unambiguous segmentations of the
shared phone inventory. Quotations below are separately normalized.
-/

namespace Panini.Whole.PossessionOrder

open Certified Batch
open B106 (Vibhakti)
open B126 (Phone Form)
open Possession (gate Appropriate)

structure Site where
  front : Form
  last : Phone
  source : Vibhakti := .nom
  target : Vibhakti := .gen
  aspect : Possession.Aspect := .explicitBeing
  before : List Nat := []
  after : List Nat
  animate : Bool := false
  records : List PossessiveClasses.Citation := []
  designation : Bool := false
  protruding : Bool := false
  feature : TemporalScope.Feature := .other
  senses : List TemporalScope.Usage := []
  deficientPart : Bool := false
  colour : Bool := false

def Site.span (x : Site) := x.front ++ [x.last]
def spell (v : Form) := Integration.Nasal.spell (v.map Grammar.Phonemes.from126)
def Site.word (x : Site) := spell x.span
def Site.code (x : Site) := Grammar.Phonemes.slp (x.span.map Grammar.Phonemes.from126)
def Site.support (x : Site) : Possession.Support :=
  ⟨x.source,x.target,x.after.length,x.aspect⟩

def Site.onset (x : Site) : PossessiveClasses.Onset :=
  ⟨x.code,x.source,x.target,x.animate,x.before.length,x.after.length,x.records,.itac⟩

def Site.quality (x : Site) : TemporalScope.Quality := ⟨x.word,x.feature⟩
def Site.group (x : Site) : TemporalScope.OpenGroup :=
  ⟨x.word,x.senses,x.deficientPart,x.colour⟩
def Site.naming (x : Site) : Possession.Naming := ⟨x.word,x.designation⟩

def Newly (x : Site) :=
  x.source = .nom ∧ x.target = .gen ∧ x.before = [] ∧ x.after ≠ [] ∧
    ((x.code = "garBa" ∧ x.animate = false) ∨
     (x.code ≠ "garBa" ∧ (x.code ∈ PossessiveClasses.listed ∨
      PossessiveClasses.Evidence (PossessiveClasses.emergenceExamples ++ x.records)
        x.code .emergence (PossessiveClasses.junction x.code) "ita".toList)))

private theorem present (ns : List Nat) : 0 < ns.length ↔ ns ≠ [] := by
  cases ns <;> simp

theorem onset_iff (x : Site) : PossessiveClasses.emerges x.onset = true ↔ Newly x := by
  rw [PossessiveClasses.exactEmerges.iff_spec]
  simp [PossessiveClasses.EmergesSpec, Site.onset, Newly, present]

/-- Each grant checks the same positive existential paraphrase. -/
def grants {α β : Type} (x : Site) (f : α → List β) (a : α) :=
  gate (Possession.supported x.support) (f a)

theorem grants_iff {α β : Type} [DecidableEq β] (x : Site) (f : α → List β)
    (a : α) (b : β) : b ∈ grants x f a ↔ Possession.offer f ⟨x.support,a,b⟩ = true := by
  simp only [grants, Possession.offer, List.contains_iff_mem]

inductive Plan where
  | itac | ac | suffix (a : B107.Operation) | stipulated (w : String)
  deriving DecidableEq, Repr

def descriptive (x : Site) :=
  grants x Possession.teeth ⟨x.word,x.protruding⟩ ++
  grants x TemporalScope.ra x.quality ++ grants x Possession.hair x.word ++
  grants x Possession.ira x.word ++ grants x TemporalScope.vala x.quality

def Added (x : Site) (a : B107.Operation) :=
  (x.protruding = true ∧ x.word = "danta" ∧ a = .urac) ∨
  TemporalScope.Ra x.quality a ∨
  (x.word = "keśa" ∧ (a = .va ∨ a = .ini ∨ a = .than)) ∨
  (x.word = "kāṇḍa" ∧ a = .iran) ∨ (x.word = "aṇḍa" ∧ a = .irac) ∨
  TemporalScope.Valac x.quality a

private theorem additions (x : Site) (a : B107.Operation) (h : a ≠ .matup) :
    a ∈ descriptive x ↔ Appropriate x.support ∧ Added x a := by
  simp only [descriptive,List.mem_append,grants_iff,Possession.exactTeeth.iff_spec,
    TemporalScope.exactRa.iff_spec,Possession.exactHair.iff_spec,Possession.exactIra.iff_spec,
    TemporalScope.exactValac.iff_spec,Possession.scope]
  simp only [h,or_false,Added,and_or_left,or_assoc]

def definedNames (x : Site) :=
  grants x Possession.fixedMa x.naming ++ grants x Possession.nameVa x.naming ++
  grants x Possession.nameVala x.naming

def Naming (x : Site) (a : B107.Operation) :=
  ((x.word = "dyu" ∨ x.word = "dru") ∧ a = .ma) ∨
  ((x.word = "gāṇḍī" ∨ x.word = "ajaga" ∨ x.word = "gāṇḍi") ∧ a = .va) ∨
  ((x.word = "danta" ∨ x.word = "śikhā") ∧ a = .valac)

def Fixed (x : Site) (w : String) :=
  (x.word = "jyotis" ∧ w = "jyotsna") ∨ (x.word = "tamas" ∧ w = "tamisra") ∨
  (x.word = "śṛṅga" ∧ w = "śṛṅgiṇa") ∨
  (x.word = "ūrj" ∧ (w = "ūrjasvin" ∨ w = "ūrjasvala")) ∨
  (x.word = "go" ∧ w = "gomin") ∨
  (x.word = "mala" ∧ (w = "malina" ∨ w = "malīmasa"))

private theorem names (x : Site) (a : B107.Operation) :
    a ∈ definedNames x ↔ Appropriate x.support ∧ x.designation = true ∧ Naming x a := by
  simp only [definedNames,List.mem_append,grants_iff,Possession.exactMa.iff_spec,
    Possession.exactBow.iff_spec,Possession.exactNamedVala.iff_spec,Possession.scope,
    Site.naming,Naming,and_or_left,or_assoc]

/-- Count matup once, even where two local lists already contain it.
The open ac lookup can contribute alongside a separate lexical grant. -/
def choose (x : Site) : List Plan :=
  if x.designation then
    (definedNames x).map Plan.suffix ++
    (grants x Possession.prescribed x.naming).map Plan.stipulated
  else
    gate (PossessiveClasses.emerges x.onset) [.itac] ++
    gate (Possession.test Possession.ordinary ⟨x.support,.matup⟩) [.suffix .matup] ++
    ((descriptive x).filter (· != .matup)).map Plan.suffix ++
    gate (Possession.offer TemporalScope.arshas ⟨x.support,x.group,"ac"⟩) [.ac]

def Licensed (x : Site) : Plan → Prop
  | .itac => x.designation = false ∧ Newly x
  | .ac => x.designation = false ∧ Appropriate x.support ∧ TemporalScope.Arshas x.group "ac"
  | .stipulated w => x.designation = true ∧ Appropriate x.support ∧ Fixed x w
  | .suffix a => Appropriate x.support ∧
      if x.designation then Naming x a else a = .matup ∨ Added x a

theorem choose_iff (x : Site) (p : Plan) : p ∈ choose x ↔ Licensed x p := by
  cases h : x.designation
  · rw [choose, if_neg (by simp [h])]
    cases p with
    | suffix a =>
      by_cases e : a = .matup
      · simp only [h,Licensed,Possession.gate_iff,List.mem_append,Possession.exactMatup.iff_spec]
        simp [e]
      · simp only [h,Licensed,Possession.gate_iff,List.mem_append,Possession.exactMatup.iff_spec]
        simp [e,additions x a e]
    | _ =>
      simp only [h,Licensed,Possession.gate_iff,List.mem_append,
        TemporalScope.exactArshas.iff_spec,Possession.scope]
      simp [onset_iff]
  · cases p <;> simp only [choose,h,Licensed] <;>
      simp only [if_true,List.mem_append,List.mem_map,names,
        grants_iff,Possession.exactStipulated.iff_spec,Possession.scope,Site.naming] <;>
      simp [h,Fixed]

/-- In a fresh cohort with a non-incidental mode of presentation,
the same observations also support the possession paraphrase. -/
theorem onset_and_possession (x : Site) (h : .itac ∈ choose x) :
    .suffix .matup ∈ choose x ↔ x.aspect ≠ .incidental := by
  rw [choose_iff, Licensed] at h
  obtain ⟨d,s,t,_,n,_⟩ := h
  rw [choose_iff, Licensed]
  cases e : x.aspect <;> simp [d,Appropriate,Site.support,s,t,present,n,e]

/-! ## The new junction. Only the selected affix can trigger 6.3.118. -/

def proposal (x : Site) :=
  x.front ++ [(FirstMembers.longVowel x.last).getD x.last]

def attach (x : Site) (p : Plan) : FirstMembers.Focus :=
  {key := x.word, front := x.front, last := x.last,
   following := if p = .suffix .valac then .suffix "valac" else .other}

def prepare (x : Site) (p : Plan) :=
  if FirstMembers.lengthen FirstMembers.valac ⟨attach x p,proposal x⟩
  then proposal x else x.span

def Change (x : Site) (p : Plan) (z : Form) :=
  p = .suffix .valac ∧ x.word ≠ "utsāha" ∧ x.word ≠ "bhrātṛ" ∧ x.word ≠ "pitṛ" ∧
  ∃ v, z = x.front ++ [v] ∧ FirstMembers.Grade x.last v

private theorem unique (x : Site) (p : Plan) (z : Form) (h : Change x p z) :
    z = proposal x := by
  obtain ⟨_,_,_,_,v,rfl,g⟩ := h
  unfold proposal
  generalize x.last = l at *
  rcases g with ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ | ⟨rfl|rfl,rfl⟩ |
    ⟨rfl|rfl|rfl,rfl⟩ | ⟨h,rfl⟩ <;> try rfl
  simp at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem prepare_iff (x : Site) (p : Plan) (z : Form) :
    prepare x p = z ↔ Change x p z ∨ ((¬ ∃ w, Change x p w) ∧ z = x.span) := by
  have check : FirstMembers.lengthen FirstMembers.valac ⟨attach x p,proposal x⟩ = true ↔
      Change x p (proposal x) := by
    rw [FirstMembers.exactValac.iff_spec]
    by_cases e : p = .suffix .valac <;>
      simp [FirstMembers.Valac,FirstMembers.Long,attach,Change,e,and_assoc,and_comm,and_left_comm]
  unfold prepare
  split
  next hh =>
    have h := check.mp hh
    exact ⟨fun e => .inl (e ▸ h),fun
      | .inl g => (unique x p z g).symm
      | .inr g => (g.1 ⟨_,h⟩).elim⟩
  next hh =>
    have h := mt check.mpr hh
    have none : ¬ ∃ w, Change x p w := by
      rintro ⟨w,g⟩
      exact h (unique x p w g ▸ g)
    exact ⟨fun e => .inr ⟨none,e.symm⟩,fun
      | .inl g => (none ⟨_,g⟩).elim
      | .inr g => g.2.symm⟩

def results (x : Site) := (choose x).map fun p => (p,prepare x p)

-- connects: Panini.Certified.Possession | Panini.Certified.TemporalScope | results_iff | Both valac grants feed the same lengthening step. The conventional and descriptive requests yield different marked alternatives.
theorem results_iff (x : Site) (p : Plan) (z : Form) :
    (p,z) ∈ results x ↔ Licensed x p ∧
      (Change x p z ∨ ((¬ ∃ w, Change x p w) ∧ z = x.span)) := by
  simp only [results,List.mem_map,Prod.mk.injEq,choose_iff,prepare_iff]
  exact ⟨fun ⟨_,h,rfl,g⟩ => ⟨h,g⟩,fun ⟨h,g⟩ => ⟨_,h,rfl,g⟩⟩

private def tooth : Site :=
  {front := [.p .d,.p .a,.p .n,.p .t],last := .p .a,after := [2],protruding := true}

example : choose tooth = [.suffix .matup,.suffix .urac] ∧
    results {tooth with designation := true} = [(.suffix .valac,tooth.front ++ [.aa])] ∧
    choose {tooth with after := []} = [] := by decide

private def plough : Site :=
  {front := [.p .k,.p .«ṛ»,.p .«ṣ»],last := .p .i,after := [3],feature := .cultivation}

example : results plough =
    [(.suffix .matup,plough.span),(.suffix .valac,plough.front ++ [.ii])] ∧
    choose {plough with feature := .other} = [.suffix .matup] := by decide

private def blossom : Site :=
  {front := [.p .p,.p .u,.p .«ṣ»,.p .p],last := .p .a,after := [1]}

example : choose blossom = [.itac,.suffix .matup] ∧
    choose {blossom with before := [1]} = [.suffix .matup] ∧
    choose {blossom with aspect := .incidental} = [.itac] ∧
    choose {blossom with target := .loc} = [.suffix .matup] := by decide

private def strength : Site :=
  {front := [.uu,.p .r],last := .p .j,after := [1],designation := true}

example : results strength =
    [(.stipulated "ūrjasvin",strength.span),(.stipulated "ūrjasvala",strength.span)] := by
  decide

private def honey : Site :=
  {front := [.p .m,.p .a,.p .dh],last := .p .u,after := [2],feature := .sweetTaste}

/-- Synthetic dictionary contrast. Only an entry with the same
attribute identity extends the available lexical alternatives. -/
example : choose honey = [.suffix .matup,.suffix .ra] ∧
    choose {honey with feature := .storedSubstance} = [.suffix .matup] ∧
    choose {honey with senses := [⟨"madhu",.attribute 7⟩,⟨"madhu",.bearer 7⟩]} =
      [.suffix .matup,.suffix .ra,.ac] ∧
    choose {honey with senses := [⟨"madhu",.attribute 7⟩,⟨"madhu",.bearer 1⟩]} =
      [.suffix .matup,.suffix .ra] := by decide

/-! ## A text bearing a quoted expression, 5.2.59–62

Use the containment reading and lists in SecondaryQualities.Passage,
with the precedence of B105.passage. This extends the worked examples
of Whole.Appetite to visibility for arbitrary normalized quotes. Test each quote in its own right. An exceptional mention
elsewhere in the same lesson cannot suppress cha on the current quote.
-/

namespace Text
open SecondaryQualities.Passage
open B105 (Ending)

structure Book where
  kind : Genre
  body : List String
  source : Vibhakti := .nom
  target : Vibhakti := .loc
  aspect : Possession.Aspect := .explicitBeing

def ask (b : Book) (q : List String) (r : Ending) : Query :=
  ⟨b.kind,q,b.body,b.source,b.target,r,b.aspect⟩

def exceptions (b : Book) (q : List String) : List Ending :=
  gate (check [.chapter,.lesson] (fun s => gate (vimuktaWords.contains s) [.aN])
    (ask b q .aN)) [.aN] ++
  gate (check [.chapter,.lesson] (fun s => gate (gosadaWords.contains s) [.vun])
    (ask b q .vun)) [.vun]

def ordinary (b : Book) (q : List String) :=
  [Ending.cha,.deletedCha].filter fun r =>
    check [.chapter,.lesson] (fun _ => [.cha,.deletedCha]) (ask b q r)

def select (b : Book) (q : List String) : List Ending :=
  gate (check [.sukta,.saman] (fun _ => [.cha]) (ask b q .cha)) [.cha] ++
    (if exceptions b q = [] then ordinary b q else exceptions b q)

def Quoted (b : Book) (q : List String) :=
  Possession.Appropriate ⟨b.source,b.target,1,b.aspect⟩ ∧ q ≠ [] ∧
    ∃ l r, l ++ (q ++ r) = b.body

def Teaching (b : Book) (q : List String) :=
  Quoted b q ∧ (b.kind = .chapter ∨ b.kind = .lesson)

def Extra (q : List String) (r : Ending) :=
  (Vimukta (String.join q) ∧ r = .aN) ∨ (Gosada (String.join q) ∧ r = .vun)

theorem exceptions_iff (b : Book) (q : List String) (r : Ending) :
    r ∈ exceptions b q ↔ Teaching b q ∧ Extra q r := by
  simp only [exceptions,List.mem_append,Possession.gate_iff,exactVimukta.iff_spec,
    exactGosada.iff_spec,Lesson,Mention,ask,List.mem_singleton,Teaching,Quoted,
    Extra,and_true,and_assoc,and_or_left]

theorem ordinary_iff (b : Book) (q : List String) (r : Ending) :
    r ∈ ordinary b q ↔ Teaching b q ∧ (r = .cha ∨ r = .deletedCha) := by
  simp only [ordinary,List.mem_filter,exactOptionalLoss.iff_spec]
  simp [Teaching,Quoted,Lesson,Mention,ask,and_left_comm]

def Allowed (b : Book) (q : List String) (r : Ending) :=
  (Quoted b q ∧ (b.kind = .sukta ∨ b.kind = .saman) ∧ r = .cha) ∨
  (Teaching b q ∧ (Extra q r ∨
    (¬ Vimukta (String.join q) ∧ ¬ Gosada (String.join q) ∧ (r = .cha ∨ r = .deletedCha))))

private theorem free (b : Book) (q : List String) (h : Teaching b q) :
    exceptions b q = [] ↔ ¬ Vimukta (String.join q) ∧ ¬ Gosada (String.join q) := by
  constructor
  · intro e
    exact ⟨fun v => (show Ending.aN ∉ exceptions b q by simp [e])
      ((exceptions_iff _ _ _).mpr ⟨h,.inl ⟨v,rfl⟩⟩),
      fun g => (show Ending.vun ∉ exceptions b q by simp [e])
      ((exceptions_iff _ _ _).mpr ⟨h,.inr ⟨g,rfl⟩⟩)⟩
  · rintro ⟨v,g⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r m
    rcases (exceptions_iff _ _ _).mp m with ⟨_,⟨e,_⟩|⟨e,_⟩⟩
    · exact v e
    · exact g e

theorem select_iff (b : Book) (q : List String) (r : Ending) :
    r ∈ select b q ↔ Allowed b q r := by
  simp only [select,List.mem_append,Possession.gate_iff,exactHymn.iff_spec,Allowed]
  apply or_congr
  · simp [Quoted,ask,Mention,and_assoc]
  · have union : r ∈ (if exceptions b q = [] then ordinary b q else exceptions b q) ↔
        r ∈ exceptions b q ∨ (exceptions b q = [] ∧ r ∈ ordinary b q) := by
      split <;> rename_i e <;> simp [e]
    rw [union,exceptions_iff,ordinary_iff]
    by_cases h : Teaching b q
    · simp [h,free b q h,and_assoc]
    · simp [h]

/-- Preserve the quotation as a witness when recovering from a marked
ending. The lookup is relative to the proposed segmentations. -/
def recover (b : Book) (qs : List (List String)) (r : Ending) :=
  qs.filter fun q => (select b q).contains r

theorem recover_iff (b : Book) (qs : List (List String)) (r : Ending) (q : List String) :
    q ∈ recover b qs r ↔ q ∈ qs ∧ Allowed b q r := by
  simp only [recover,List.mem_filter,List.contains_iff_mem,select_iff]

private def lesson : Book :=
  {kind := .lesson,body := ["vimukta","iṣe","tvā","dīrghajīvita"]}

example : select lesson ["vimukta"] = [.aN] ∧ select lesson ["iṣe","tvā"] = [.vun] ∧
    select lesson ["dīrghajīvita"] = [.cha,.deletedCha] ∧
    recover lesson [["vimukta"],["iṣe","tvā"],["dīrghajīvita"]] .deletedCha =
      [["dīrghajīvita"]] ∧
    select {lesson with kind := .saman} ["iṣe","tvā"] = [.cha] ∧
    select lesson ["iṣe","dīrghajīvita"] = [] ∧
    select {lesson with target := .acc} ["vimukta"] = [] := by decide

end Text
end Panini.Whole.PossessionOrder

namespace Panini.Whole.PossessionOrder.People

open Certified Batch Possession
open B106 (Vibhakti)

/-! ## Whose designation fits the account? 5.2.80, 84–91

A single recorded action, its day and its object are given. Compare
the available descriptions for each possible person. Use B106.Event
and Act.past for the action vocabulary, including the first member of
a pūrva compound. As in B106, compare days and consider only actions
that have occurred by the reference day. The object case in the
study/meal paraphrase and the nominative of the completed action in
88 are different positions. We form candidates for both the bare and
compound reading instead of assuming one parse.

For the independent observation of the event take the subcase where
the actor is a party, in addition to any other listed parties. A trail
edge gives the follower and the owner of the tracks. Search and
opposition have the same orientation and may hold independently.
Keep the accented citation śrotriyan as in Possession.student. Explicit
-in and -ika forms here are intermediate stems on short-a bases,
before subsequent sound changes. See B106.agentAffixes and B107.realize
and the Kāśikā on 85–91, especially the end of the register restriction
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.91.htm
-/

structure Scene where
  event : B106.Event
  today : Nat
  objectCase : Vibhakti := .nom
  actorCase : Vibhakti := .instr
  actionCase : Vibhakti := .nom
  register : B106.Register := .common
  counterpart : Nat
  departures : List (Nat × String) := []
  opposition : List (Nat × Nat) := []
  searches : List (Nat × Nat) := []
  trails : List (Nat × Nat) := []
  parties : List Nat := []
  observers : List Nat := []
  designation : Bool := true

def agent (x : Scene) (n : Nat) : Agent := ⟨x.event.actor,n,x.actorCase⟩

def meal (x : Scene) (n : Nat) : Offering :=
  ⟨agent x n,x.event.object,x.objectCase,x.event.act == .eat,x.event.day,x.today⟩

def prior (x : Scene) (n : Nat) (compound : Bool) : Earlier :=
  ⟨agent x n,x.event.act.past,x.event.day,x.today,
    if compound then [x.event.act.past,"pūrva"] else ["pūrva"]⟩

def completed (x : Scene) (n : Nat) : Accomplished :=
  ⟨agent x n,x.event.act.past,x.actionCase,x.event.act.past⟩

def actors (x : Scene) (n : Nat) : List String :=
  gate (decide (x.event.day ≤ x.today)) (
    student ⟨x.event,x.objectCase,n⟩ ++
    gate (test dinner ⟨meal x n,.ini⟩) ["śrāddhin"] ++
    gate (test dinner ⟨meal x n,.«ṭhan»⟩) ["śrāddhika"] ++
    gate (test (earlier false) ⟨prior x n false,.ini⟩) ["pūrvin"] ++
    gate (test (earlier true) ⟨prior x n true,.ini⟩) [x.event.act.past ++ "pūrvin"] ++
    gate (test accomplishment ⟨completed x n,.ini⟩)
      [B106.replaceA x.event.act.past "in"])

def Actor (x : Scene) (n : Nat) (w : String) :=
  x.event.day ≤ x.today ∧ n = x.event.actor ∧
    ((x.event.act = .study ∧ x.event.object = "chandas" ∧ x.objectCase = .acc ∧
        (w = "śrotriyan" ∨ w = "chāndasa")) ∨
     (x.actorCase = .instr ∧
       ((x.event.object = "śrāddha" ∧ x.objectCase = .nom ∧ x.event.act = .eat ∧
         x.event.day = x.today ∧ (w = "śrāddhin" ∨ w = "śrāddhika")) ∨
        (x.event.day < x.today ∧ (w = "pūrvin" ∨ w = x.event.act.past ++ "pūrvin")) ∨
        (x.actionCase = .nom ∧ x.event.act.past ∈ doneWords ∧
          w = x.event.act.past.dropRight 1 ++ "in"))))

private theorem listedAct (s : String) :
    (∃ w ∈ doneWords, s = w ∧ s = w) ↔ s ∈ doneWords := by
  exact ⟨fun ⟨w,h,e,_⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl,rfl⟩⟩

theorem actors_iff (x : Scene) (n : Nat) (w : String) : w ∈ actors x n ↔ Actor x n w := by
  have study := exactStudent.iff_spec ⟨⟨x.event,x.objectCase,n⟩,w⟩
  rw [test_iff] at study
  simp only [actors,gate_iff,List.mem_append,List.mem_singleton,study,exactDinner.iff_spec,
    exactPrior.iff_spec,exactPriorCompound.iff_spec,exactIshta.iff_spec,earlierReading,
    meal,agent,prior,completed,listedAct,decide_eq_true_eq,beq_iff_eq,Actor,B106.replaceA]
  by_cases who : n = x.event.actor
  · by_cases c : x.actorCase = .instr <;>
      simp [who,c,and_assoc,and_or_left,or_assoc]
  · simp [who,Ne.symm who]

def followed (x : Scene) (n : Nat) :=
  (x.trails.filter (fun edge => edge.1 == n)).map Prod.snd

private theorem followed_iff (x : Scene) (n m : Nat) :
    m ∈ followed x n ↔ (n,m) ∈ x.trails := by
  simp only [followed,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨(n,m),⟨h,rfl⟩,rfl⟩

def roles (x : Scene) (n : Nat) : List String :=
  gate (test eager ⟨⟨"ud",n,x.departures⟩,.kan,"utka"⟩) ["utka"] ++
  opponents ⟨x.register,x.opposition,n,x.counterpart⟩ ++
  trail ⟨x.register,x.searches,n,x.counterpart,followed x n⟩ ++
  gate (test witness ⟨⟨"sākṣāt",x.designation,x.event.actor :: x.parties,
    x.observers,n⟩,.ini,"sākṣin"⟩) ["sākṣin"]

def Role (x : Scene) (n : Nat) (w : String) :=
  ((n,"manas") ∈ x.departures ∧ w = "utka") ∨
  (x.register = .vedic ∧ (n,x.counterpart) ∈ x.opposition ∧
    (w = "paripanthin" ∨ w = "pariparin")) ∨
  ((n,x.counterpart) ∈ x.searches ∧ (n,x.counterpart) ∈ x.trails ∧ w = "anupadin") ∨
  (x.designation = true ∧ n ∈ x.observers ∧ n ≠ x.event.actor ∧ n ∉ x.parties ∧ w = "sākṣin")

theorem roles_iff (x : Scene) (n : Nat) (w : String) : w ∈ roles x n ↔ Role x n w := by
  have rival := exactRival.iff_spec ⟨⟨x.register,x.opposition,n,x.counterpart⟩,w⟩
  have seeker := exactSeeker.iff_spec ⟨⟨x.register,x.searches,n,x.counterpart,followed x n⟩,w⟩
  rw [test_iff] at rival seeker
  simp only [roles,gate_iff,List.mem_append,exactEager.iff_spec,exactWitness.iff_spec,
    rival,seeker,followed_iff]
  simp [Role,and_assoc,or_assoc]

/-- Recover a common bearer, keeping every matching person. The person
cannot change midway through a set of observations. -/
def identify (x : Scene) (people : List Nat) (words : List String) :=
  people.filter fun n =>
    let options := actors x n ++ roles x n
    words.all options.contains

theorem identify_iff (x : Scene) (people : List Nat) (words : List String) (n : Nat) :
    n ∈ identify x people words ↔ n ∈ people ∧ ∀ w ∈ words, Actor x n w ∨ Role x n w := by
  simp only [identify,List.mem_filter,List.all_eq_true,List.contains_iff_mem,List.mem_append,
    actors_iff,roles_iff]

/-- A participant cannot be both the named witness and the actor in
this transaction, even if the actor directly observed it. -/
theorem witness_excluded (x : Scene) (n : Nat) (w : String)
    (a : w ∈ actors x n) : "sākṣin" ∉ roles x n := by
  have e := ((actors_iff x n w).mp a).2.1
  rw [roles_iff]
  simp [Role,e]

private def feast : Scene :=
  {event := ⟨1,.eat,"śrāddha",8⟩,today := 8,counterpart := 7,
   observers := [1,2],trails := [(1,8),(2,7)],searches := [(1,7),(2,7)],
   opposition := [(2,7)],departures := [(2,"manas")]}

example : actors feast 1 = ["śrāddhin","śrāddhika"] ∧
    actors {feast with today := 9} 1 = ["pūrvin","bhuktapūrvin"] ∧
    identify feast [1,2] ["śrāddhin","sākṣin"] = [] ∧
    identify feast [1,2] ["anupadin","sākṣin","utka"] = [2] ∧
    identify feast [1,2] ["pariparin"] = [] ∧
    identify {feast with register := .vedic} [1,2] ["pariparin","anupadin"] = [2] := by decide

example : actors {feast with event := ⟨1,.study,"chandas",8⟩,objectCase := .acc} 1 =
    ["śrotriyan","chāndasa","adhītin"] := by decide

end Panini.Whole.PossessionOrder.People

namespace Panini.Whole.PossessionOrder.Explanation

open Certified Batch Possession
open B106 (Vibhakti)

/-! ## A proposed explanation with a possibly syncretic sup

Recover every compatible source case from the technical sup inventory,
then test that same case in the explanation. We compare the three
source-dependent analyses of a disease name (81), the four locative
interpretations of kṣetriyac (92), and instrumental or genitive
explanations of indriya (93). These are alternative hypotheses about
a designation. A failed or absent explanation leaves the conventional
sense-organ name intact. The caller supplies the lexical parts and
their proposed contextual interpretation. The disease result is the
affix on the input, the two stipulations keep their accent information.

See Certified.Feminines for the 21 pre-replacement slots. The kāla
reading of 81 is an ordinal, and the imposed source case varies with
the reading. The lexicalized account of 93 follows TemporalScope.Named.
https://sanskritvidya.com/panini/5/2/81
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
-/

structure Source where
  parts : List String
  basis : Feminines.Basis := .stem
  ending : String
  disease : Bool := false
  designation : Bool := false
  connection : Connection := .other
  locus : Field := .other
  treatment : Treatment := .other
  organ : Bool := false
  gloss : String := ""

def project : B063.Case → Vibhakti
  | .nom => .nom | .acc => .acc | .instr => .instr | .gen => .gen | .loc => .loc
  | .dat | .abl => .other

def casesOf (s : Source) :=
  let w := String.join s.parts
  (B063.allCells.filter fun cn =>
    Feminines.inflect ⟨s.basis,w,cn.1,cn.2,w,s.ending⟩).map fun cn => project cn.1

def Compatible (s : Source) (c : Vibhakti) :=
  ∃ k n, Feminines.Nominal s.basis ∧ s.ending = B063.sup k n ∧ project k = c

theorem cases_iff (s : Source) (c : Vibhakti) : c ∈ casesOf s ↔ Compatible s c := by
  simp only [casesOf,List.mem_map,List.mem_filter,Feminines.exactSup.iff_spec,
    Feminines.isInflection,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨⟨k,n⟩,⟨_,h,e⟩,rfl⟩
    exact ⟨k,n,h,e,rfl⟩
  · rintro ⟨k,n,h,e,rfl⟩
    exact ⟨(k,n),⟨by cases k <;> cases n <;> decide,h,e⟩,rfl⟩

inductive Result where
  | regular (a : B106.Affix)
  | field (w : String)
  | faculty (name : TemporalScope.Name)
  deriving DecidableEq

def direct (s : Source) (c : Vibhakti) :=
  (diseaseName ⟨c,s.connection,s.disease,s.designation⟩).map Result.regular ++
  (fieldName ⟨s.parts,c,s.locus,s.treatment⟩).map Result.field

def Direct (s : Source) (c : Vibhakti) (r : Result) :=
  (s.disease = true ∧ s.designation = true ∧
    ((s.connection = .ordinalTime ∧ c = .loc) ∨ (s.connection = .cause ∧ c = .instr) ∨
     (s.connection = .effect ∧ c = .nom)) ∧ r = .regular .kan) ∨
  (s.parts = ["para","kṣetra"] ∧ c = .loc ∧
    ((s.locus = .laterBody ∧ s.treatment = .diseaseUncurableHere) ∨
     (s.locus = .transferredBody ∧ s.treatment = .poisonAfterTransfer) ∨
     (s.locus = .cropField ∧ s.treatment = .weedsToRemove) ∨
     (s.locus = .anotherSpouse ∧ s.treatment = .adultererToRestrain)) ∧
    r = .field "kṣetriyac")

theorem direct_iff (s : Source) (c : Vibhakti) (r : Result) :
    r ∈ direct s c ↔ Direct s c r := by
  have ill (a : B106.Affix) :=
    exactIllness.iff_spec ⟨⟨c,s.connection,s.disease,s.designation⟩,a⟩
  have field (w : String) := exactField.iff_spec ⟨⟨s.parts,c,s.locus,s.treatment⟩,w⟩
  simp only [test_iff] at ill field
  cases r <;> simp [direct,Direct,ill,field]

def supports (s : Source) :=
  gate (s.parts == ["indra"]) ((casesOf s).map fun c => (c,s.gloss))

def names (s : Source) :=
  (casesOf s).flatMap (direct s) ++
  (TemporalScope.faculty ⟨s.organ,supports s⟩).map Result.faculty

def Gloss (s : Source) (c : Vibhakti) :=
  (c = .gen ∧ s.gloss = "liṅga") ∨ (c = .instr ∧
    (s.gloss = "dṛṣṭa" ∨ s.gloss = "sṛṣṭa" ∨ s.gloss = "juṣṭa" ∨ s.gloss = "datta"))

def Named (s : Source) (r : Result) :=
  (∃ c, Compatible s c ∧ Direct s c r) ∨
  (s.organ = true ∧ (r = .faculty ⟨"indriya",3,none⟩ ∨
    ∃ c, s.parts = ["indra"] ∧ Compatible s c ∧ Gloss s c ∧
      r = .faculty ⟨"indriya",3,some (c,s.gloss)⟩))

private theorem explanations (s : Source) (r : Result) :
    r ∈ (TemporalScope.faculty ⟨s.organ,supports s⟩).map Result.faculty ↔
    s.organ = true ∧ (r = .faculty ⟨"indriya",3,none⟩ ∨
    ∃ c, s.parts = ["indra"] ∧ Compatible s c ∧ Gloss s c ∧
      r = .faculty ⟨"indriya",3,some (c,s.gloss)⟩) := by
  have fac (y : TemporalScope.Name) :=
    TemporalScope.exactFaculty.iff_spec ⟨⟨s.organ,supports s⟩,y⟩
  simp only [CompoundGender.check_iff,TemporalScope.Named] at fac
  simp only [List.mem_map,fac]
  simp only [supports,gate_iff,List.mem_map,beq_iff_eq,cases_iff]
  have gloss (c : Vibhakti) :
      ((c,s.gloss) = (Vibhakti.gen,"liṅga") ∨ (c,s.gloss) = (.instr,"dṛṣṭa") ∨
       (c,s.gloss) = (.instr,"sṛṣṭa") ∨ (c,s.gloss) = (.instr,"juṣṭa") ∨
       (c,s.gloss) = (.instr,"datta")) ↔ Gloss s c := by
    simp [Gloss,and_or_left]
  constructor
  · rintro ⟨_,⟨o,rfl|⟨_,⟨k,c,h,rfl⟩,g,rfl⟩⟩,rfl⟩
    · exact ⟨o,.inl rfl⟩
    · exact ⟨o,.inr ⟨c,k,h,(gloss c).mp g,rfl⟩⟩
  · rintro ⟨o,rfl|⟨c,k,h,g,rfl⟩⟩
    · exact ⟨_,⟨o,.inl rfl⟩,rfl⟩
    · exact ⟨_,⟨o,.inr ⟨_,⟨k,c,h,rfl⟩,(gloss c).mpr g,rfl⟩⟩,rfl⟩

-- connects: Panini.Certified.Feminines | Panini.Certified.TemporalScope | names_iff | Sup syncretism can license an explicit explanation of indriya while loss of its supporting case leaves the conventional name.
theorem names_iff (s : Source) (r : Result) : r ∈ names s ↔ Named s r := by
  simp only [names,List.mem_append,List.mem_flatMap,explanations,cases_iff,direct_iff,Named]

private def organ : Source :=
  {parts := ["indra"],ending := "os",organ := true,gloss := "liṅga"}

example : names organ = [.faculty ⟨"indriya",3,none⟩,
      .faculty ⟨"indriya",3,some (.gen,"liṅga")⟩] ∧
    names {organ with ending := "ṅi"} = [.faculty ⟨"indriya",3,none⟩] ∧
    names {organ with basis := .other} = [.faculty ⟨"indriya",3,none⟩] := by decide

private def field : Source :=
  {parts := ["para","kṣetra"],ending := "os",locus := .cropField,treatment := .weedsToRemove}

private def fever : Source :=
  {parts := ["viṣapuṣpa"],ending := "bhyām",disease := true,
   designation := true,connection := .cause}

example : names field = [.field "kṣetriyac"] ∧ names {field with ending := "ṅas"} = [] ∧
    names fever = [.regular .kan] ∧ names {fever with ending := "su"} = [] := by decide

end Panini.Whole.PossessionOrder.Explanation
