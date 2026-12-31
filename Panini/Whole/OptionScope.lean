import Panini.Whole.CompoundEnd
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.StemOptions

/-!
# The case ending outside a compound with optional ṭac

Start with a formed compound. Resolve the internal samāsānta competition
with CompoundEnd, including its bare alternatives. The head for 1.1.41
is the *whole* resulting compound. Its final short a is read from the
surviving suffix, falling back to the stem only on the bare branch.
It is never inferred from an operation number or supplied as a feature.

Kāśikā 5.4.107–112, especially antargiram beside antargiri and the
contrast between obligatory śarad and optional samidh:
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
Kāśikā on the compound designation and its luk consequence:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
Nyāsa distinguishes blocking luk from providing am. Kāśikā's bahulam
keeps the three obligatory locatives distinct from the instrumental.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm

The supplied SLP1 keys, compound classification, gender of the last
member, use in 2.4.84 and one external sup slot are analysed inputs.
A river-compound reading is semantic. A member named nadī alone does
not establish it. We inherit the ordinary bha junction and exclusions
of CompoundEnd. The relevant interface assumes no intervening change
to the short-a test. A bare long ī, for instance, stays outside the
short-a class even after shortening. The trace records the junction
before any such later spelling changes. Outputs are slots before
ordinary inflection and external phonology. We do not license case
assignment, other sources of avyaya, or formations outside this family.
-/

namespace Panini.Whole.OptionScope

open Certified
open Batch.B161 (Case Count Sup source)
open Batch.B008 (oral)
open CompoundEnd (Ground Edge Reading)

structure Request where
  kind : CompoundsFinal.Kind
  left : String
  right : String
  earlier : List String := []
  rightNeuter : Bool := false
  inner : List PronounScope.Layer := []
  use : StemOptions.Use := .other
  slot : Case
  number : Count := .sg

def node (x : Request) : CompoundEnd.Input :=
  { f := { kind := x.kind, left := x.left, right := x.right, earlier := x.earlier,
           rightNeuter := x.rightNeuter } }

def layer : CompoundsFinal.Kind → PronounScope.Layer
  | .avyayi => .compound .avyayibhava
  | .tat | .dvigu => .compound .tatpurusa
  | .bahu => .compound .bahuvrihi
  | .dvandva => .compound .dvandva
  | .other => .other

def marked (x : Request) (e : Edge) :=
  let result := (CompoundEnd.present (node x) e).1
  PronounScope.via .byCompound (x.inner ++ [layer result.kind])

theorem marked_iff (x : Request) (e : Edge) :
    marked x e = true ↔ x.kind = .avyayi := by
  have kind : (CompoundEnd.present (node x) e).1.kind = x.kind := by
    cases h : e.affix <;> simp [CompoundEnd.present,h,CompoundsFinal.attach,
      CompoundsFinal.bare,node]
  unfold marked
  simp only [kind,PronounScope.exactAvyayibhava.iff_spec,PronounScope.compoundSpec,
    ← List.getLast?_eq_some_iff,List.getLast?_concat,Option.some.injEq]
  cases x.kind <;> simp [layer]

def short (r : Reading) :=
  match r.ending.getLast? with
  | some p => p == oral .a
  | none => r.body.getLast? == some 'a'

def FinalA (r : Reading) : Prop :=
  (∃ front, r.ending = front ++ [oral .a]) ∨
    (r.ending = [] ∧ ∃ front, r.body = front ++ ['a'])

theorem short_iff (r : Reading) : short r = true ↔ FinalA r := by
  unfold short FinalA
  rw [← List.getLast?_eq_some_iff,← List.getLast?_eq_some_iff,
    ← List.getLast?_eq_none_iff]
  cases r.ending.getLast? <;> simp

def grCase : Case → RootChanges.GrCase
  | .nom => .first
  | .acc => .second
  | .ins => .third
  | .dat => .fourth
  | .abl => .fifth
  | .gen => .sixth
  | .loc => .seventh

def count : Count → RootChanges.Number
  | .sg => .sg
  | .du => .du
  | .pl => .pl

def target (x : Request) : RootChanges.Suffix :=
  .sup (grCase x.slot) (count x.number)

def ordinary (x : Request) (e : Edge) (r : Reading) :=
  RootChanges.avyayaBase
    ⟨if marked x e then .avyayibhava else .other,short r,target x,.luk⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | general_iff | Only designation of the entire selected compound proposes luk at its next sup, regardless of its inner layers.
theorem general_iff (x : Request) (e : Edge) (r : Reading) :
    ordinary x e r = true ↔ x.kind = .avyayi := by
  rw [ordinary,RootChanges.exactAvyaya.iff_spec,← marked_iff x e]
  cases marked x e <;> simp [RootChanges.avyayaSpec,target]

/-- Consulted only inside the branch in which 1.1.41 licenses 2.4.82. -/
def special (x : Request) (r : Reading) (a : RootChanges.Operation) :=
  RootChanges.compoundStep ⟨.avyayibhava,short r,target x,a⟩

theorem special_iff (x : Request) (r : Reading) (a : RootChanges.Operation) :
    special x r a = true ↔ FinalA r ∧
      ((x.slot = .abl ∧ a = .retain) ∨ (x.slot ≠ .abl ∧ a = .am)) := by
  have fifth (c : Case) : grCase c = .fifth ↔ c = .abl := by cases c <;> decide
  rw [special,RootChanges.exactCompound.iff_spec]
  simp [RootChanges.compoundSpec,target,short_iff,fifth]

/-- 2.4.84 observes just the final short a. Project that one phone
from the realized edge and test retention of this very slot. -/
def vary (x : Request) (r : Reading) :=
  let window : Batch.B123.Text := if short r then [.vow .a] else []
  StemOptions.adverbialRun
    ⟨.avyayibhava,x.use,window,x.slot,x.number,source x.slot x.number⟩

def Variable (x : Request) :=
  x.slot = .ins ∨ (x.slot = .loc ∧ x.use = .other)

theorem vary_iff (x : Request) (r : Reading) :
    vary x r = true ↔ FinalA r ∧ Variable x := by
  unfold vary
  rw [← short_iff]
  cases h : short r
  · simp [StemOptions.exactAdverbial.iff_spec,StemOptions.AdverbialChoice]
  · simp only [StemOptions.exactAdverbial.iff_spec,StemOptions.AdverbialChoice,
      Variable]
    cases x.slot <;> simp
    cases x.use <;> cases x.number <;> decide

inductive Act where
  | luk | replace | keep
  deriving DecidableEq, Repr

def kept (x : Request) : Act × Option Sup := (.keep,some (source x.slot x.number))

def finish (x : Request) (e : Edge) (r : Reading) : List (Act × Option Sup) :=
  if ordinary x e r then
    if special x r .retain then [kept x]
    else if special x r .am then
      (.replace,some .am) :: (if vary x r then [kept x] else [])
    else [(.luk,none)]
  else []

/-- Relational criterion on the actual phones and the proposed edit.
The edit remains distinguishable when the incoming slot is itself am. -/
def Endpoint (x : Request) (r : Reading) (a : Act) (o : Option Sup) : Prop :=
  match a with
  | .luk => ¬ FinalA r ∧ o = none
  | .replace => FinalA r ∧ x.slot ≠ .abl ∧ o = some .am
  | .keep => FinalA r ∧ (x.slot = .abl ∨ Variable x) ∧ o = some (source x.slot x.number)

private theorem guard_mem {α : Type} (p : Bool) (l : List α) (y : α) :
    y ∈ (if p then l else []) ↔ p = true ∧ y ∈ l := by
  cases p <;> simp

-- connects: Panini.Certified.RootChanges | Panini.Certified.StemOptions | finish_iff | Resolve the short-a veto against luk before testing the two variable cases and fixed locatives on the same slot.
theorem finish_iff (x : Request) (e : Edge) (r : Reading) (a : Act) (o : Option Sup) :
    (a,o) ∈ finish x e r ↔ x.kind = .avyayi ∧ Endpoint x r a o := by
  rw [finish,guard_mem,general_iff]
  apply and_congr_right
  intro _
  by_cases h : FinalA r
  · by_cases b : x.slot = .abl
    · have k : special x r .retain = true := (special_iff ..).mpr ⟨h,.inl ⟨b,rfl⟩⟩
      rw [if_pos k]
      cases a <;> simp [kept,Endpoint,h,b]
    · have k : special x r .retain ≠ true := by simp [special_iff,b]
      have m : special x r .am = true := (special_iff ..).mpr ⟨h,.inr ⟨b,rfl⟩⟩
      rw [if_neg k,if_pos m,List.mem_cons,guard_mem,vary_iff]
      cases a <;> simp [kept,Endpoint,h,b]
  · have k : special x r .retain ≠ true := by simp [special_iff,h]
    have m : special x r .am ≠ true := by simp [special_iff,h]
    rw [if_neg k,if_neg m]
    cases a <;> simp [Endpoint,h]

structure Trace where
  ground : Ground
  edge : Edge
  reading : Reading
  act : Act
  deriving DecidableEq, Repr

abbrev Start := (Ground × Edge × Unit) × Reading

def continueAt (x : Request) (s : Start) : List (Trace × Option Sup) :=
  (finish x s.1.2.1 s.2).map fun (a,o) => (⟨s.1.1,s.1.2.1,s.2,a⟩,o)

def run (x : Request) :=
  (CompoundEnd.grammar.run (node x)).flatMap (continueAt x)

def Derivation (x : Request) (t : Trace) (o : Option Sup) :=
  CompoundEnd.Evidence (node x) t.ground (CompoundEnd.present (node x) t.edge) ∧
  CompoundEnd.Free (node x) t.ground ∧
  CompoundEnd.Realization t.edge t.reading ∧
  x.kind = .avyayi ∧ Endpoint x t.reading t.act o

theorem handoff (x : Request) (g : Ground) (e : Edge) (r : Reading)
    (a : Act) (o : Option Sup) :
    (⟨g,e,r,a⟩,o) ∈ run x ↔
    ((g,e,()),r) ∈ CompoundEnd.grammar.run (node x) ∧
    x.kind = .avyayi ∧ Endpoint x r a o := by
  rw [← finish_iff]
  simp only [run,continueAt,List.mem_flatMap,List.mem_map,Prod.exists,
    Prod.mk.injEq,Trace.mk.injEq]
  constructor
  · rintro ⟨_,_,⟨⟩,_,h,_,_,k,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨g,e,(),r,h,a,o,k,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

-- connects: Panini.Whole.CompoundEnd | Panini.Certified.PronounScope | complete | The selected inner ending and its marker-free realization feed the designation and the outer case competition on that same compound.
theorem complete (x : Request) (t : Trace) (o : Option Sup) :
    (t,o) ∈ run x ↔ Derivation x t o := by
  rcases t with ⟨g,e,r,a⟩
  rw [handoff,CompoundEnd.complete]
  simp only [Derivation,and_assoc]

/-- Every licensed internal branch has a continuation, including an
optional omission even when the attached result also succeeds. -/
theorem continues (x : Request) (g : Ground) (e : Edge) (r : Reading)
    (h : ((g,e,()),r) ∈ CompoundEnd.grammar.run (node x)) :
    x.kind = .avyayi ↔ ∃ a o, (⟨g,e,r,a⟩,o) ∈ run x := by
  constructor
  · intro k
    by_cases f : FinalA r
    · by_cases b : x.slot = .abl
      · exact ⟨.keep,_,(handoff ..).mpr ⟨h,k,f,.inl b,rfl⟩⟩
      · exact ⟨.replace,_,(handoff ..).mpr ⟨h,k,f,b,rfl⟩⟩
    · exact ⟨.luk,none,(handoff ..).mpr ⟨h,k,f,rfl⟩⟩
  · rintro ⟨a,o,m⟩
    exact ((handoff ..).mp m).2.1

def Domain (x : Request) := x.kind = .avyayi ∧ CompoundEnd.Domain (node x)

theorem progress (x : Request) :
    Domain x ↔ ∃ t o, Derivation x t o := by
  constructor
  · rintro ⟨k,d⟩
    obtain ⟨g,e,w⟩ := (CompoundEnd.progress _).mp d
    have m := (CompoundEnd.complete _ g e (CompoundEnd.spell e)).mpr
      ⟨w.1,w.2,(CompoundEnd.spell_iff _ _).mp rfl⟩
    obtain ⟨a,o,h⟩ := (continues x _ _ _ m).mp k
    exact ⟨_,o,(complete ..).mp h⟩
  · rintro ⟨t,o,ev,_,_,k,_⟩
    exact ⟨k,t.ground,_,ev⟩

def grammar : Pass Request Trace (Option Sup) :=
  ⟨Domain,Derivation,run,complete,progress⟩

theorem productive (x : Request) : Domain x ↔ run x ≠ [] :=
  grammar.productive x

private theorem limited (x : Request) (s : Start) : (continueAt x s).length ≤ 2 := by
  rw [continueAt,List.length_map]
  unfold finish
  split
  · split
    · simp
    · split
      · split <;> simp
      · simp
  · simp

/-- CompoundEnd enumerates at most nineteen junctions. Each uses one
finite case decision with at most two answers. Auxiliary scans traverse
the finite input lists, without recursion back to selection. -/
theorem bound (x : Request) : (run x).length ≤ 38 := by
  have budget (ss : List Start) :
      (ss.flatMap (continueAt x)).length ≤ 2 * ss.length := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have m := limited x s
      omega
  exact Nat.le_trans (budget _) (Nat.mul_le_mul_left 2 (CompoundEnd.bound (node x)))

/-- The short vowel here comes from a surviving marker-free ṭac.
No choice of the outer case, even the ablative, can restore luk. -/
theorem attached_survives {x : Request} {t : Trace} {o : Option Sup}
    (h : (t,o) ∈ run x) (m : t.edge.affix = some .tac) :
    t.act ≠ .luk ∧ o ≠ none := by
  obtain ⟨_,_,w,_,z⟩ := (complete ..).mp h
  have f : FinalA t.reading := by
    have eq := (CompoundEnd.spell_iff ..).mpr w
    rw [← eq]
    exact .inl ⟨[],by simp [CompoundEnd.spell,m,CompoundEnd.sole_vowel]⟩
  cases ha : t.act <;> simp [Endpoint,ha,f] at z ⊢
  · simp [z.2]
  · simp [z.2]

def mountainPlus (x : Request) (a : Act) : Trace :=
  let e := CompoundEnd.extension (node x) .mountain
  ⟨.mountain,e,CompoundEnd.spell e,a⟩

def mountainBare (x : Request) : Trace :=
  ⟨.mountain,CompoundEnd.unchanged (node x),⟨x.right.toList,[]⟩,.luk⟩

/-- A *single* request has all three outcomes exactly in the two
variable environments of a giri compound. This quantifies over all
numbers, earlier members, inner designations and left members. -/
-- connects: Panini.Whole.CompoundEnd | Panini.Certified.StemOptions | three_way | The suffixed giri branch allows am or retention where the bare alternative loses the same slot.
theorem three_way (x : Request) :
    (mountainPlus x .replace,some .am) ∈ run x ∧
    (mountainPlus x .keep,some (source x.slot x.number)) ∈ run x ∧
    (mountainBare x,none) ∈ run x ↔
    x.kind = .avyayi ∧ x.right = "giri" ∧ Variable x := by
  let i := node x
  have enabled : CompoundEnd.enabled i .mountain = true ↔
      x.kind = .avyayi ∧ x.right = "giri" := by
    simp [CompoundEnd.enabled,CompoundTails.rightIs,i,node]
  have free : CompoundEnd.Free i .mountain := by
    simp [CompoundEnd.Free,CompoundEnd.Better]
  have adv : FinalA (CompoundEnd.spell (CompoundEnd.extension i .mountain)) :=
    .inl ⟨[],by simp [CompoundEnd.spell,CompoundEnd.extension,CompoundEnd.sole_vowel]⟩
  have no (hr : x.right = "giri") : ¬ FinalA ⟨x.right.toList,[]⟩ := by
    rw [← short_iff,hr]
    decide
  have pair : ((Ground.mountain,CompoundEnd.extension i .mountain,()),
      CompoundEnd.spell (CompoundEnd.extension i .mountain)) ∈ CompoundEnd.grammar.run i ↔
      x.kind = .avyayi ∧ x.right = "giri" := by
    rw [CompoundEnd.attached_criterion,enabled,and_iff_left free]
  have bare : ((Ground.mountain,CompoundEnd.unchanged i,()),⟨x.right.toList,[]⟩) ∈
      CompoundEnd.grammar.run i ↔ x.kind = .avyayi ∧ x.right = "giri" := by
    change ((Ground.mountain,CompoundEnd.unchanged i,()),⟨i.f.right.toList,[]⟩) ∈
      CompoundEnd.grammar.run i ↔ _
    rw [CompoundEnd.bare_criterion,enabled]
    simp [CompoundEnd.optional,free]
  constructor
  · rintro ⟨a,b,_⟩
    obtain ⟨p,k,_,ne,_⟩ := (handoff x .mountain _ _ .replace _).mp a
    obtain ⟨_,_,_,v,_⟩ := (handoff x .mountain _ _ .keep _).mp b
    exact ⟨k,(pair.mp p).2,v.resolve_left ne⟩
  · rintro ⟨k,r,v⟩
    have b : x.slot ≠ .abl := by
      rcases v with ins | ⟨loc,_⟩
      · simp [ins]
      · simp [loc]
    have p := pair.mpr ⟨k,r⟩
    exact ⟨(handoff x .mountain _ _ .replace _).mpr ⟨p,k,adv,b,rfl⟩,
      (handoff x .mountain _ _ .keep _).mpr ⟨p,k,adv,.inr v,rfl⟩,
      (handoff x .mountain _ _ .luk _).mpr ⟨bare.mpr ⟨k,r⟩,k,no r,rfl⟩⟩

/-- In particular, a stop-final member on the obligatory list cannot
recover the omitted ṭac by requesting disappearance of the outer sup. -/
theorem stop_luk (x : Request) :
    (⟨.stop,CompoundEnd.unchanged (node x),⟨x.right.toList,[]⟩,.luk⟩,none) ∈ run x ↔
    x.kind = .avyayi ∧ CompoundTails.Jhay x.right ∧
      ¬ (x.right = "jarA" ∨ CompoundSuffixes.OrdinaryAutumn (node x).f) := by
  rw [handoff]
  have old := CompoundEnd.stop_choice (node x)
  constructor
  · exact fun m => old.mp m.1
  · rintro ⟨k,j,v⟩
    refine ⟨old.mpr ⟨k,j,v⟩,k,?_,rfl⟩
    obtain ⟨p,c,h,hc⟩ := j
    have ne : c ≠ 'a' := by
      rintro rfl
      revert hc
      decide
    rw [← short_iff,h]
    simp [short,ne]

private def sample : Request :=
  { kind := .avyayi,left := "antar",right := "giri",slot := .ins }

theorem example_run :
    run sample =
      [(⟨.mountain,⟨"giri",some .tac,none⟩,⟨"gir".toList,[oral .a]⟩,.replace⟩,some .am),
       (⟨.mountain,⟨"giri",some .tac,none⟩,⟨"gir".toList,[oral .a]⟩,.keep⟩,some .TA),
       (⟨.mountain,⟨"giri",none,none⟩,⟨"giri".toList,[]⟩,.luk⟩,none)] := by
  decide

theorem case_controls :
    grammar.outputs {sample with slot := .abl} = [some .ngasi,none] ∧
    grammar.outputs {sample with slot := .nom} = [some .am,none] ∧
    grammar.outputs {sample with slot := .loc} = [some .am,some .ngi,none] := by
  decide

theorem competition_controls :
    grammar.outputs {sample with left := "upa",right := "samiD",slot := .nom} =
      [some .am,none] ∧
    grammar.outputs {sample with left := "upa",right := "Sarad",slot := .nom} =
      [some .am] ∧
    grammar.outputs {sample with
      left := "upa",right := "carman",slot := .nom,rightNeuter := true} = [some .am,none] ∧
    grammar.outputs {sample with left := "upa",right := "rAjan",slot := .nom} =
      [some .am] := by
  decide

/-- Synthetic changes isolate the fixed-locative veto and the outer
compound test. No independent claim of lexical attestation. -/
theorem negative_controls :
    grammar.outputs {sample with use := .prosperity,slot := .loc} = [some .am,none] ∧
    grammar.outputs {sample with use := .prosperity,slot := .ins} =
      [some .am,some .TA,none] ∧
    grammar.outputs {sample with
      kind := .bahu,left := "tri",right := "mUrDan",inner := [.compound .avyayibhava]} = [] ∧
    grammar.outputs {sample with right := "hari"} = [] := by
  decide

end Panini.Whole.OptionScope
