import Panini.Whole.SatChoice

/-!
# The object of a participle

The direct branch checks the entire proposed attachment, including
preverbs, with 3.2.131. The replacement branch selects the actual sat
sign with 3.2.124–127. Compare their effects on a separate object.
No spelling for the governing participle is stipulated or generated.
-/

namespace Panini.Whole.Participle
open Batch Certified KrtQualifications
open CaseAssignment (Expression Slot Unexpressed)
open B063 (Count)
open Dependent (Genitive Fallback)

inductive Origin where
  | direct (q : Habitual.Query) (act who : Nat)
  | replacement (u : PresentUse) (root : String) (enemy : Bool)

def Origin.act : Origin → Nat
  | .direct _ e _ => e
  | .replacement u _ _ => u.act

def Origin.who : Origin → Nat
  | .direct _ _ x => x
  | .replacement u _ _ => u.participant

def Origin.sign : Origin → Tense.Sign
  | .direct .. => .shatr
  | .replacement u _ _ => u.afterStep

def Origin.check : Origin → Bool
  | .direct q _ _ => Habitual.enmity q && q.role == .agent && Tense.sat .shatr
  | .replacement u _ _ => replace u && u.afterStep == satSign u

def Origin.Legal : Origin → Prop
  | .direct q _ _ => Habitual.Enmity q ∧ q.role = .agent
  | .replacement u _ _ => Replaces u ∧ Sat u

theorem origin (o : Origin) : o.check = true ↔ o.Legal := by
  cases o with
  | direct q e x =>
    simp [Origin.check,Origin.Legal,Habitual.exactEnmity.iff_spec,Tense.sat]
  | replacement u _ _ =>
    simp only [Origin.check,Origin.Legal,Bool.and_eq_true,beq_iff_eq,replace_iff,satSign,sat_iff]

theorem named (o : Origin) (h : o.Legal) : Tense.SatLaw o.sign := by
  cases o with
  | direct _ _ _ => exact (Tense.exactSat.iff_spec _).mp rfl
  | replacement u _ _ =>
    change Tense.SatLaw u.afterStep
    rw [(sat_iff u).mpr h.2]
    exact name u

def Origin.independent : Origin → Bool
  | .direct .. => true
  | .replacement .. => false

def head : Origin → CaseOptions.Head
  | .direct q _ _ =>
    {affix := .satr,reversed := ['t','a'],root := match q.stem with
      | .root r => r | .derived .. => "",enemy := q.readings.contains .enemy}
  | .replacement u r foe =>
    {affix := if u.pada = .parasmai then .satr else .other,
      reversed := if u.pada = .parasmai then ['t','a'] else ['a','n','ā'],
      root := r,enemy := foe,substitutesFor := some "laṭ"}

structure Object where
  source : Origin
  patient : Nat
  marks : List Expression := []
  others : List Slot := []

def target (x : Object) : Slot := ⟨x.source.act,x.patient,.object⟩

def facts (x : Object) : Dependent.Facts :=
  let actor : Expression := ⟨⟨x.source.act,x.source.who,.agent⟩,some .krt⟩
  {g := ⟨head x.source,⟨target x,actor :: x.marks⟩,x.others⟩}

def Ready (x : Object) :=
  x.source.Legal ∧ Unexpressed ⟨target x,x.marks⟩

def check (x : Object) :=
  x.source.check && CaseAssignment.pending (facts x).g.argument

theorem scope (x : Object) :
    Unexpressed (facts x).g.argument ↔ Unexpressed ⟨target x,x.marks⟩ := by
  simp [Unexpressed,facts,target]

theorem ready (x : Object) : check x = true ↔ Ready x := by
  rw [check,Bool.and_eq_true,origin,CaseAssignment.exactScope.iff_spec,scope,Ready]

theorem qualities (o : Origin) (h : o.Legal) :
    CaseOptions.Prohibited (head o) ∧
    (CaseOptions.Varies (head o) ↔ o.independent = true) ∧
    (head o).affix ≠ .kta ∧ (head o).affix ≠ .krtya := by
  cases o with
  | direct q e x =>
    have a : Habitual.Enmity q := h.1
    simp [CaseOptions.Prohibited,CaseOptions.Varies,head,Origin.independent,a.1,a.2.1]
  | replacement u r foe =>
    cases k : u.pada <;>
      simp [CaseOptions.Prohibited,CaseOptions.Varies,head,Origin.independent,k]

theorem licenses (x : Object) (h : Ready x) : Fallback (facts x) ∧
    (Genitive (facts x) ↔ x.source.independent = true) := by
  obtain ⟨b,v,k,_⟩ := qualities _ h.1
  have r : ¬Dependent.Restored (facts x) := by
    intro z
    have e := z.1
    simp only [Dependent.coarse,facts] at e
    cases a : (head x.source).affix <;> simp_all [facts]
  have u := (scope _).mpr h.2
  have f : Fallback (facts x) := .inr (.inr ⟨r,b⟩)
  refine ⟨f,?_⟩
  rw [← v]
  have z := Dependent.two_for_object (facts x)
  exact ⟨fun g => (z.mp ⟨g,f,rfl⟩).2.2,fun t => (z.mpr ⟨u,rfl,t⟩).1⟩

theorem rows (x : Object) (h : Ready x) (c : B063.Case) :
    Dependent.Row (facts x) c ↔ c = .acc ∨ (x.source.independent = true ∧ c = .gen) := by
  rw [Dependent.two_rows,Dependent.fallback_case ((scope _).mpr h.2),
    (licenses x h).2,and_iff_right (licenses x h).1,or_comm]
  rfl

def test : Cases.Test Object where
  accept q := check q.input && (Dependent.test.along facts).accept q
  allows q := Ready q.input ∧ (Dependent.test.along facts).allows q
  agrees q := by rw [Bool.and_eq_true,ready,Cases.Test.agrees]

def Allowed (x : Object) (c : B063.Case) :=
  Ready x ∧ (c = .acc ∨ (x.source.independent = true ∧ c = .gen))

theorem permits (x : Object) (n : Count) (c : B063.Case) :
    test.plan.permits x n c ↔ Allowed x c := by
  change Ready x ∧ Dependent.test.plan.permits (facts x) n c ↔ _
  exact and_congr_right fun h => (Dependent.row_iff _ _ _).trans (rows _ h _)

-- connects: Panini.Whole.SatChoice | Panini.Whole.Dependent | form | Use the source of sat and the earlier expression record in deriving the object noun.
theorem form (s : Bool) (i : Nouns.Context Object) (n : Count) (c : B063.Case) (w : String) :
    (∃ x h, (((c,n),x,h),w) ∈ (Nouns.grammar test.plan s).run i) ↔
    Nominal.Numbered i.count n ∧ (c,n) ∈ Nouns.analyze i.noun w ∧ Allowed i.facts c := by
  rw [Nouns.inverse,Nouns.read_iff,permits]

theorem total (s : Bool) (i : Nouns.Context Object) :
    (Nouns.grammar test.plan s).run i ≠ [] ↔
      i.noun.Available ∧ 0 < i.count ∧ Ready i.facts := by
  rw [Nouns.total,Nouns.Valid,Alternating.has_number]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨n,c,m,k⟩
    exact ⟨⟨n,m⟩,((permits _ _ _).mp k).1⟩
  · rintro ⟨⟨n,m⟩,k⟩
    exact ⟨n,.acc,m,(permits _ _ _).mpr ⟨k,.inl rfl⟩⟩

theorem certified (s : Bool) (i : Nouns.Context Object) (t : Nouns.Path) (w : String) :
    Nouns.replay test s i t w = true ↔
      Tense.SatLaw i.facts.source.sign ∧ Allowed i.facts t.1.1 ∧
      (t,w) ∈ (Nouns.grammar test.plan s).run i := by
  rw [Nouns.replay_iff]
  refine ⟨fun a => ?_,fun h => h.2.2⟩
  obtain ⟨⟨_,_,p,_⟩,_⟩ := (Nouns.full test.plan s i t.1 t.2.1 t.2.2 w).mp a
  have h := (permits _ _ _).mp p
  exact ⟨named _ h.1.1,h,a⟩

def Seen (s : Bool) (i : Object) (w : String) (c : B063.Case) :=
  ∃ e k n x h, (((c,n),x,h),w) ∈ (Nouns.grammar test.plan s).run ⟨i,e,k⟩

theorem seen (s : Bool) (i : Object) (w : String) (c : B063.Case) :
    Seen s i w c ↔ CaseSets.possible w c ∧ Allowed i c := by
  simp only [Seen,form,CaseSets.possible,Unknown.identify_iff]
  constructor
  · rintro ⟨e,_,n,_,m,r⟩
    exact ⟨⟨e,n,m⟩,r⟩
  · rintro ⟨⟨e,n,m⟩,r⟩
    exact ⟨e,Lexical.representative n,n,Lexical.represents n,m,r⟩

-- connects: Panini.Certified.Habitual | Panini.Whole.AccGen | ambiguous | Exact case ambiguity after checking the governing participle and the object history.
theorem ambiguous (s : Bool) (i : Object) (w : String) :
    Seen s i w .gen ∧ Seen s i w .acc ↔
      Ready i ∧ i.source.independent = true ∧ w ∈ Dependent.clashes.map Prod.fst := by
  rw [seen,seen,← Dependent.six_only]
  simp [Allowed,and_assoc,and_left_comm,and_comm]

end Panini.Whole.Participle
