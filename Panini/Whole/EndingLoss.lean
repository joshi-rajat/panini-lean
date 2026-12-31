import Panini.Whole.Arguments
import Panini.Whole.Pass
import Panini.Whole.AdhyaCopy
import Panini.Certified.Particles
import Panini.Certified.CompoundScope
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.StemOptions
import Panini.Certified.Declension
import Panini.Certified.Sandhi

/-!
# The locative of prosperity and the locative of proximity

Kāśikā takes upa with the genitive in the sense of nearness and su
with the genitive in the sense of abundance. Nyāsa on 2.4.84 explicitly
traces sumadram to this latter formation. On 1.1.41 it traces upāgni
to the former. We derive the locative restriction from that same sense
and the case from the role of the whole in a second, external relation.
Neither indeclinability, short a, the outer case nor an option flag is
an input. The alternative to am can leave a real ṭā for 7.1.12.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm

Use the prādi route alone for the particle, ordinary unexpressed
agent, instrument or locus for the singular external slot, and the
effective nominal am for the a + am contact in ordinary speech.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm

The input supplies resolved lexical uses, token and unit identities,
semantic priority, inner genitive number and an independent external
argument with expression records. Assume ordinary nonpronominal
a- or i-stems in IAST, internal sup loss, no samāsānta, no other
change at the right edge and no special case construction. The output
is the right member with its outer junction, before joining the two
members, retroflexion or external sandhi. It retains the technical
slot after 2.4.84 as a trace. No inference of referents, register or
lexical plausibility, no claim about other uses or the verbal rules
2.4.81 and 2.4.85.
-/

namespace Panini.Whole.EndingLoss
open Batch Certified
open CaseAssignment (Argument Unexpressed)
open B161 (Sup source)

inductive Reading where
  | near | abundance
  deriving DecidableEq, Repr

structure Input where
  particle : String
  reading : Reading
  reference : Certified.Particles.Reference := .nonSubstantial
  principal : Bool := true
  stem : String
  number : B018.Vacana
  left : Nat
  right : Nat
  leftUnit : Nat
  rightUnit : Nat
  outer : Argument

def Fits (x : Input) : Prop :=
  (x.particle = "upa" ∧ x.reading = .near) ∨
  (x.particle = "su" ∧ x.reading = .abundance)

def Formable (x : Input) : Prop :=
  Fits x ∧ x.reference = .nonSubstantial ∧ x.principal ∧
  x.left ≠ x.right ∧ x.leftUnit = x.rightUnit ∧
  (∃ p, x.stem.toList = p ++ ['a'] ∨ x.stem.toList = p ++ ['i'])

def External (a : Argument) : Prop :=
  Unexpressed a ∧ (a.target.role = .agent ∨ a.target.role = .instrument ∨
    a.target.role = .locus)

def Domain (x : Input) := Formable x ∧ External x.outer

def nipata (x : Input) :=
  Certified.Particles.classifyPradi
    {item := .lexeme x.particle, reference := x.reference,
     action := ⟨0,.other "",false⟩, related := [], result := [.nipata]}

def particle (x : Input) :=
  PronounScope.lexical ⟨⟨[],if nipata x then [x.particle] else []⟩,x.particle⟩

-- connects: Panini.Certified.Particles | Panini.Certified.PronounScope | particle_iff | A contextual prādi occurrence fills the nipāta source for the indeclinable first member.
theorem particle_iff (x : Input) :
    particle x = true ↔ x.particle ∈ B015.pradi ∧ x.reference = .nonSubstantial := by
  have n : nipata x = true ↔ x.particle ∈ B015.pradi ∧
      x.reference = .nonSubstantial := by
    simp [nipata,Certified.Particles.exactPradi.iff_spec,
      Certified.Particles.pradiSpec,Certified.Particles.pradi]
  rw [← n,particle,PronounScope.exactLexical.iff_spec]
  cases nipata x <;> simp [PronounScope.lexicalSpec]

def terms (x : Input) : CompoundScope.Pair :=
  ⟨⟨⟨x.left,x.particle,.sup 0⟩,x.leftUnit,x.left,0,particle x⟩,
   ⟨⟨x.right,x.stem,.sup (B018.selectSup 5 x.number)⟩,x.rightUnit,x.right,0,false⟩⟩

def joint (x : Input) : CompoundScope.Outcome :=
  .compound .avyayibhava (terms x).members

def proposal (x : Input) : CompoundScope.Adverb :=
  ⟨⟨terms x,joint x⟩,match x.reading with
    | .near => .proximity
    | .abundance => .excessProsperity,x.principal⟩

def admit (x : Input) :=
  ((x.particle == "upa" && x.reading == .near) ||
   (x.particle == "su" && x.reading == .abundance)) &&
  (x.stem.toList.getLast? == some 'a' || x.stem.toList.getLast? == some 'i') &&
  CompoundScope.adverbRun (proposal x)

-- connects: Panini.Certified.PronounScope | Panini.Certified.CompoundScope | formation | First-member designation, genitive support and semantic priority license a new ordered avyayībhāva.
theorem formation (x : Input) : admit x = true ↔ Formable x := by
  have related : CompoundScope.Related (terms x) ↔
      x.left ≠ x.right ∧ x.leftUnit = x.rightUnit := by
    simp [CompoundScope.Related,CompoundScope.Subanta,terms,eq_comm (a := x.rightUnit)]
  have sense : CompoundScope.adverbSpec (proposal x) ↔
      particle x = true ∧ x.principal ∧ (x.left ≠ x.right ∧ x.leftUnit = x.rightUnit) := by
    cases h : x.reading <;>
      simp [CompoundScope.adverbSpec,proposal,h,CompoundScope.mainMeaning,
        related,joint,show (terms x).x.indeclinable = particle x from rfl]
  simp only [admit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.getLast?_eq_some_iff,CompoundScope.exactSenses.iff_spec,sense,particle_iff,
    Formable,Fits,exists_or]
  constructor
  · exact fun ⟨⟨f,s⟩,⟨_,r⟩,p,d,u⟩ => ⟨f,r,p,d,u,s⟩
  · rintro ⟨f,r,p,d,u,s⟩
    refine ⟨⟨f,s⟩,⟨?_,r⟩,p,d,u⟩
    rcases f with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] <;> decide

inductive Slot where
  | means | place
  deriving DecidableEq, Repr

def Slot.c : Slot → B161.Case
  | .means => .ins
  | .place => .loc

def Slot.target : Slot → RootChanges.Suffix
  | .means => .sup .third .sg
  | .place => .sup .seventh .sg

def slot? (a : Argument) : Option Slot :=
  if Arguments.ordinary (Cases.canonical a .sg .instr) then some .means
  else if Arguments.ordinary (Cases.canonical a .sg .loc) then some .place
  else none

def row (a : Argument) : Slot := if a.target.role = .locus then .place else .means

theorem slot_iff (a : Argument) (c : Slot) :
    slot? a = some c ↔ External a ∧ c = row a := by
  have fixed (v : B063.Case) :
      Arguments.ordinary (Cases.canonical a .sg v) = true ↔
        (Unexpressed a ∧ v = Arguments.row a.target.role) ∨
        (¬Unexpressed a ∧ v = .nom) := by
    rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
    rfl
  by_cases h : Unexpressed a <;> cases r : a.target.role <;>
    simp [slot?,fixed,h,r,Arguments.row,External,row,eq_comm]

structure Site where
  form : CompoundScope.Outcome
  reading : Reading
  slot : Slot

def prepare (x : Input) : Option Site :=
  if admit x then (slot? x.outer).map fun c => ⟨joint x,x.reading,c⟩ else none

def site (x : Input) : Site := ⟨joint x,x.reading,row x.outer⟩

-- connects: Panini.Whole.Arguments | Panini.Certified.CompoundScope | prepare_iff | The case of the new compound is licensed separately from its member's internal genitive.
theorem prepare_iff (x : Input) (s : Site) :
    prepare x = some s ↔ Domain x ∧ s = site x := by
  by_cases h : Formable x
  · simp only [prepare,formation,h,if_true,Option.map_eq_some',slot_iff,
      Domain,true_and,site]
    constructor
    · rintro ⟨_,⟨e,rfl⟩,rfl⟩
      exact ⟨e,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨_,⟨e,rfl⟩,rfl⟩
  · simp [prepare,formation,h,Domain]

def Site.body (s : Site) : List Char :=
  match s.form with
  | .compound _ [_,w] => w.stem.toList
  | _ => []

def marked (s : Site) :=
  let layer : PronounScope.Layer := match s.form with
    | .compound .avyayibhava _ => .compound .avyayibhava
    | _ => .other
  PronounScope.via .byCompound [layer]

def boundary (s : Site) (op : RootChanges.Operation) : RootChanges.Boundary :=
  ⟨if marked s then .avyayibhava else .other,
   s.body.getLast? == some 'a',s.slot.target,op⟩

def Short (x : Input) : Prop := ∃ front, x.stem.toList = front ++ ['a']

def Variable (x : Input) : Prop :=
  x.outer.target.role ≠ .locus ∨ x.reading = .near

def original (x : Input) : Sup := source (row x.outer).c .sg

-- connects: Panini.Certified.PronounScope | Panini.Certified.RootChanges | ordinary | Independently of the particle's own label, designation of the completed compound feeds the general external luk.
theorem ordinary (s : Site) :
    RootChanges.avyayaBase (boundary s .luk) = true ↔
      ∃ ws, s.form = .compound .avyayibhava ws := by
  have m : marked s = true ↔ ∃ ws, s.form = .compound .avyayibhava ws := by
    unfold marked
    rw [PronounScope.exactAvyayibhava.iff_spec,PronounScope.compoundSpec,
      ← List.getLast?_eq_some_iff]
    cases s.form with
    | compound k ws => cases k <;> simp
    | independent ws => simp
  rw [← m,RootChanges.exactAvyaya.iff_spec]
  cases h : marked s <;> cases c : s.slot <;>
    simp [RootChanges.avyayaSpec,boundary,h,c,Slot.target]

def retain (s : Site) : Bool :=
  let window : B123.Text := if s.body.getLast? == some 'a' then [.vow .a] else []
  let use : StemOptions.Use := if s.reading == .abundance then .prosperity else .other
  StemOptions.adverbialRun
    ⟨.avyayibhava,use,window,s.slot.c,.sg,source s.slot.c .sg⟩

theorem veto (x : Input) :
    RootChanges.compoundStep (boundary (site x) .am) = true ↔ Short x := by
  have m : marked (site x) = true := rfl
  have b : (site x).body = x.stem.toList := rfl
  rw [RootChanges.exactCompound.iff_spec]
  simp only [boundary,m,if_true,b,RootChanges.compoundSpec,beq_iff_eq,
    List.getLast?_eq_some_iff,Short]
  cases c : (site x).slot <;> simp [Slot.target]

theorem retain_iff (x : Input) :
    retain (site x) = true ↔ Short x ∧ Variable x := by
  have b : (site x).body = x.stem.toList := rfl
  have f : (site x).body.getLast? == some 'a' ↔ Short x := by
    rw [beq_iff_eq,b,List.getLast?_eq_some_iff,Short]
  by_cases a : Short x
  · by_cases r : x.outer.target.role = .locus <;> cases u : x.reading <;>
      simp [retain,StemOptions.exactAdverbial.iff_spec,StemOptions.AdverbialChoice,
        f,a,Variable,show (site x).slot = row x.outer from rfl,
        show (site x).reading = x.reading from rfl,row,r,u,Slot.c,source]
  · simp [retain,StemOptions.exactAdverbial.iff_spec,StemOptions.AdverbialChoice,f,a]

def endings (s : Site) : List (Option Sup) :=
  if RootChanges.avyayaBase (boundary s .luk) then
    if RootChanges.compoundStep (boundary s .am) then
      some .am :: (if retain s then [some (source s.slot.c .sg)] else [])
    else [none]
  else []

def Licensed (x : Input) (t : Option Sup) :=
  (¬ Short x ∧ t = none) ∨
  (Short x ∧ (t = some .am ∨ (Variable x ∧ t = some (original x))))

-- connects: Panini.Certified.RootChanges | Panini.Certified.StemOptions | endings_iff | Apply the short-a veto before offering retention, carrying the sense of the same compound into the locative exception.
theorem endings_iff (x : Input) (t : Option Sup) :
    t ∈ endings (site x) ↔ Licensed x t := by
  have k : RootChanges.avyayaBase (boundary (site x) .luk) = true :=
    (ordinary _).mpr ⟨(terms x).members,rfl⟩
  have o : source (site x).slot.c .sg = original x := rfl
  by_cases a : Short x <;> by_cases v : Variable x <;>
    simp [endings,k,veto,retain_iff,Licensed,a,v,o]

/-- Retained ṭā feeds 7.1.12. The initial i of ina and the marker-free i
of ṅi supply the same vowel contact. The am branch is resolved separately. -/
def grade (stem : List Char) : Bool :=
  Sandhi.basicGuna ⟨Sandhi.basic .a,Sandhi.basic .i,
    stem.getLast? == some 'a',[Sandhi.basic .e]⟩

theorem grade_iff (x : Input) : grade x.stem.toList = true ↔ Short x := by
  rw [grade,Sandhi.exactGuna.iff_spec,Sandhi.Guna]
  simp only [beq_iff_eq,List.getLast?_eq_some_iff,Short]
  exact and_iff_left ⟨rfl,.i,rfl,List.Mem.head _⟩

def ina (s : Site) :=
  Declension.ShortA.run .triple ⟨s.body,none,s.slot.c,.sg,.replace "ina"⟩

def spell (s : Site) (t : Option Sup) : Option (List Char) :=
  match t with
  | none => some s.body
  | some .am =>
    if s.body.getLast? == some 'a' &&
        Sandhi.accusative ⟨Adhya.meet [Sandhi.basic .a],.am,false⟩ then
      some (s.body ++ ['m']) else none
  | some .TA =>
    if ina s && grade s.body then some (s.body.dropLast ++ ['e','n','a']) else none
  | some .ngi =>
    if grade s.body then some (s.body.dropLast ++ ['e']) else none
  | _ => none

def Realization (x : Input) (t : Option Sup) (out : List Char) : Prop :=
  match t with
  | none => out = x.stem.toList
  | some .am => out = x.stem.toList ++ ['m']
  | some .TA => out = x.stem.toList.dropLast ++ ['e','n','a']
  | some .ngi => out = x.stem.toList.dropLast ++ ['e']
  | _ => False

-- connects: Panini.Certified.Declension | Panini.Certified.Sandhi | spelling | Only a retained instrumental feeds ina and hence the ena junction, while retained locative i gives e alone.
theorem spelling (x : Input) (t : Option Sup) (h : Licensed x t) (out : List Char) :
    spell (site x) t = some out ↔ Realization x t out := by
  have b : (site x).body = x.stem.toList := rfl
  rcases h with ⟨_,rfl⟩ | ⟨a,rfl | ⟨_,rfl⟩⟩
  · simp [spell,Realization,b,eq_comm]
  · have k : Sandhi.accusative ⟨Adhya.meet [Sandhi.basic .a],.am,false⟩ = true :=
      (Sandhi.exactAm.iff_spec _).mpr ((Adhya.short _).mpr rfl)
    have f : x.stem.toList.getLast? = some 'a' := List.getLast?_eq_some_iff.mpr a
    simp only [spell,Realization,b,k,f,beq_self_eq_true,Bool.true_and,if_true,Option.some.injEq]
    exact eq_comm
  · have c : (site x).slot = row x.outer := rfl
    have g := (grade_iff x).mpr a
    cases r : row x.outer with
    | means =>
      have i : ina (site x) = true := by
        rw [ina,Declension.orderedObliques.iff_spec,Declension.ShortA.triple]
        exact ⟨a,rfl,.inl ⟨by rw [c,r]; rfl,rfl⟩⟩
      simp only [original,r,Slot.c,source,spell,Realization,i,b,g,Bool.true_and,if_true,
        Option.some.injEq]
      exact eq_comm
    | place =>
      simp only [original,r,Slot.c,source,spell,Realization,b,g,if_true,Option.some.injEq]
      exact eq_comm

def finish (s : Site) : List (Option Sup × List Char) :=
  (endings s).filterMap fun t => (spell s t).map fun o => (t,o)

def run (x : Input) := (prepare x).toList.flatMap finish

def Evidence (x : Input) (t : Option Sup) (out : List Char) :=
  Domain x ∧ Licensed x t ∧ Realization x t out

-- connects: Panini.Whole.Arguments | Panini.Certified.StemOptions | complete | Resolve the role of the whole before allowing instrumental or locative retention and computing the visible junction.
theorem complete (x : Input) (t : Option Sup) (out : List Char) :
    (t,out) ∈ run x ↔ Evidence x t out := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,prepare_iff,finish,
    List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,_,e,_,p,rfl,rfl⟩
    have l := (endings_iff x _).mp e
    exact ⟨d,l,(spelling x _ l _).mp p⟩
  · rintro ⟨d,l,r⟩
    exact ⟨site x,⟨d,rfl⟩,t,(endings_iff x t).mpr l,out,
      (spelling x t l out).mpr r,rfl,rfl⟩

theorem continues (x : Input) (d : Domain x) (t : Option Sup)
    (h : t ∈ endings (site x)) : ∃ out, (t,out) ∈ run x := by
  have l := (endings_iff x t).mp h
  suffices ∃ out, Realization x t out by
    obtain ⟨o,r⟩ := this
    exact ⟨o,(complete x t o).mpr ⟨d,l,r⟩⟩
  rcases l with ⟨_,rfl⟩ | ⟨_,rfl | ⟨_,rfl⟩⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · unfold original
    cases row x.outer <;> exact ⟨_,rfl⟩

/-- Recover the scope of optionality directly from the outer role and the
original reading. Internal genitive number never controls this choice. -/
theorem retention_iff (x : Input) :
    (∃ out, (some (original x),out) ∈ run x) ↔
      Domain x ∧ Short x ∧ (x.outer.target.role ≠ .locus ∨ x.reading = .near) := by
  have diff : original x ≠ .am := by unfold original; cases row x.outer <;> decide
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨d,l,_⟩ := (complete ..).mp h
    exact ⟨d,by simpa [Licensed,diff,Variable] using l⟩
  · rintro ⟨d,a,v⟩
    exact continues x d _ ((endings_iff ..).mpr (.inr ⟨a,.inr ⟨v,rfl⟩⟩))

/-- The empty trace is a successful derivation on the i-final member,
distinct from failure of the compound or its outer case. -/
theorem deletion_iff (x : Input) (out : List Char) :
    (none,out) ∈ run x ↔ Domain x ∧
      (∃ p, x.stem.toList = p ++ ['i']) ∧ out = x.stem.toList := by
  rw [complete,Evidence]
  apply and_congr_right
  intro d
  have a : Short x ∨ (∃ p, x.stem.toList = p ++ ['i']) :=
    exists_or.mp d.1.2.2.2.2.2
  have k : ¬ Short x ↔ ∃ p, x.stem.toList = p ++ ['i'] := by
    refine ⟨a.resolve_left,?_⟩
    rw [Short,← List.getLast?_eq_some_iff,← List.getLast?_eq_some_iff]
    intro i
    rw [i]
    decide
  simp [Licensed,k,Realization]

theorem progress (x : Input) : Domain x ↔ ∃ t out, Evidence x t out := by
  constructor
  · intro d
    by_cases h : Short x
    · exact ⟨some .am,_,d,.inr ⟨h,.inl rfl⟩,rfl⟩
    · exact ⟨none,_,d,.inl ⟨h,rfl⟩,rfl⟩
  · rintro ⟨_,_,d,_⟩
    exact d

def grammar : Pass Input (Option Sup) (List Char) :=
  ⟨Domain,Evidence,run,complete,progress⟩

theorem productive (x : Input) : Domain x ↔ run x ≠ [] := grammar.productive x

/-- A single formation and at most two case tests yield at most one site.
Each of its two possible endings has at most one realization. Lexical,
expression and spelling scans are structural on finite lists. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  cases prepare x with
  | none => simp
  | some s =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply Nat.le_trans (List.length_filterMap_le _ _)
    unfold endings
    split
    · split
      · split <;> simp
      · simp
    · simp

private def pot : Input :=
  {particle := "upa",reading := .near,stem := "kumbha",number := .eka,
   left := 1,right := 2,leftUnit := 8,rightUnit := 8,outer := ⟨⟨4,3,.locus⟩,[]⟩}

private def madra : Input :=
  {pot with particle := "su",reading := .abundance,stem := "madra",number := .bahu}

theorem locatives :
    run pot = [(some .am,"kumbham".toList),(some .ngi,"kumbhe".toList)] ∧
    run madra = [(some .am,"madram".toList)] ∧
    run {pot with stem := "agni"} = [(none,"agni".toList)] := by decide

/-- The instrumental comparison for madra varies just the external role.
It is a control for the scope of the fixed locative, without a claim that
this particular instrumental context is attested. -/
theorem instrumentals :
    run {pot with outer := ⟨⟨4,3,.instrument⟩,[]⟩} =
      [(some .am,"kumbham".toList),(some .TA,"kumbhena".toList)] ∧
    run {madra with outer := ⟨⟨4,3,.instrument⟩,[]⟩} =
      [(some .am,"madram".toList),(some .TA,"madrena".toList)] := by decide

theorem controls :
    run {pot with reading := .abundance} = [] ∧
    run {pot with reference := .substance} = [] ∧
    run {pot with rightUnit := 9} = [] ∧
    run {pot with outer := ⟨⟨4,3,.locus⟩,[⟨⟨4,3,.locus⟩,some .krt⟩]⟩} = [] ∧
    run {pot with outer := ⟨⟨4,3,.locus⟩,[⟨⟨4,2,.locus⟩,some .krt⟩]⟩} = run pot := by decide

end Panini.Whole.EndingLoss
