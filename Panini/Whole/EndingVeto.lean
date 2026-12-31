import Panini.Whole.EndingSources

/-!
# Vetoes on actual proposals

No prohibition generates a new analysis by itself. The bare
alternative of an optional rule remains distinct in the history
from an insertion withdrawn by a prohibition.
-/

namespace Panini.Whole.Samasanta
open Certified CompoundsFinal CompoundSuffixes

def application (i : Input) (g : Ground) (r : Result) : Application :=
  ⟨{number := number g,step := .suffix (affix g)},i.f,r,i.attitude⟩

theorem inside (i : Input) (g : Ground) (r : Result) :
    InSection (application i g r).origin := by
  obtain ⟨h,k⟩ := interval g
  exact ⟨rfl,rfl,h,by change number g ≤ 160; omega⟩

theorem internal (i : Input) (g : Ground) (r : Result) :
    heading (application i g r) = true ↔ Ends ⟨i.f,r⟩ (affix g) := by
  rw [exactBoundary.iff_spec,headingSpec,and_iff_right (inside ..)]
  simp [application]

def PraiseBlock (i : Input) :=
  (i.f.left = "su" ∨ i.f.left = "ati") ∧ i.attitude = .praise

def KimBlock (i : Input) := i.f.left = "kim" ∧ i.attitude = .contempt

def Blocked (i : Input) := PraiseBlock i ∨ KimBlock i ∨ NegativeTat i.f

def stopped (i : Input) (g : Ground) :=
  let x := application i g (bare i.f)
  veto praised x || veto disparaged x || veto (fun y => negativeTat y.frame) x

theorem blocked (i : Input) (g : Ground) :
    stopped i g = true ↔ Blocked i := by
  have e : Withdrawn (application i g (bare i.f)) :=
    ⟨inside ..,⟨affix g,rfl⟩,(unchanged_iff ..).mp rfl⟩
  have h : (application i g (bare i.f)).origin.number < 113 := (interval g).2
  simp only [stopped,Bool.or_eq_true,exactPraise.iff_spec,exactContempt.iff_spec,
    exactNegative.iff_spec,praisedSpec,disparagedSpec,negativeSpec,e,h,true_and,or_assoc]
  rfl

def Exception (i : Input) (g : Ground) :=
  g = .five ∧ NegativeTat i.f ∧ i.f.right = "paTin"

def restored (i : Input) (g : Ground) :=
  g == .five && pathException ⟨i.f,attach i.f .a⟩

theorem recovery (i : Input) (g : Ground) :
    restored i g = true ↔ Exception i g := by
  rw [restored,Bool.and_eq_true,beq_iff_eq,exactPath.iff_spec,pathSpec]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_iff_left (.inr ((extension_iff ..).mp rfl))

theorem backed {i : Input} {g : Ground} (a : Exception i g) :
    Blocked i ∧ Applicable i g := by
  obtain ⟨rfl,b,c⟩ := a
  refine ⟨.inr (.inr b),attach i.f .a,?_⟩
  change fiveSpec ⟨i.f,attach i.f .a,i.usage⟩
  exact ⟨.inr (.inr (.inr (.inr c))),(extension_iff ..).mp rfl⟩

inductive Path where
  | append | skip | suppress | reinstate
  deriving DecidableEq, Repr

def decision (i : Input) (g : Ground) : List Path :=
  (if stopped i g then
    .suppress :: (if restored i g then [.reinstate] else [])
   else [.append]) ++ (if optional g then [.skip] else [])

def Licensed (i : Input) (g : Ground) : Path → Prop
  | .append => ¬ Blocked i
  | .skip => optional g = true
  | .suppress => Blocked i
  | .reinstate => Exception i g

theorem choices (i : Input) (g : Ground) (p : Path) :
    p ∈ decision i g ↔ Licensed i g p := by
  by_cases h : Blocked i
  · cases p <;> simp [decision,Licensed,(blocked i g).mpr h,h,← recovery]
      <;> split <;> simp_all [recovery]
  · have a : ¬ Exception i g := fun e => h (backed e).1
    cases p <;> simp [decision,Licensed,mt (blocked i g).mp h,h,a]
      <;> split <;> simp_all


def added : Path → Bool
  | .append | .reinstate => true
  | .skip | .suppress => false

def initial (i : Input) (g : Ground) (p : Path) :=
  if p == .skip then bare i.f else attach i.f (affix g)

def result (i : Input) (g : Ground) (p : Path) :=
  if added p then attach i.f (affix g) else bare i.f

theorem separate (f : Frame) (s : Suffix) : bare f ≠ attach f s := by
  intro h
  have := congrArg (fun x : Result => x.items.length) h
  simp [attach] at this

theorem genuine (i : Input) (g : Ground) (p : Path)
    (a : Applicable i g) (l : Licensed i g p) :
    Grants i (initial i g p) g := by
  apply (shape ..).mpr
  refine ⟨(exists_iff ..).mpr a,?_⟩
  unfold initial
  split
  · rename_i h
    have e := beq_iff_eq.mp h
    subst p
    exact .inr ⟨l,rfl⟩
  · exact .inl rfl

theorem decline (i : Input) (g : Ground) :
    Grants i (bare i.f) g ↔ Applicable i g ∧ optional g = true := by
  rw [shape,exists_iff]
  simp [separate]

def readout (i : Input) (g : Ground) (p : Path) (r : Result) :=
  if added p then heading (application i g r) else r == bare i.f

def Footprint (i : Input) (g : Ground) (p : Path) (r : Result) :=
  if added p then Ends ⟨i.f,r⟩ (affix g) else Bare ⟨i.f,r⟩

theorem reads (i : Input) (g : Ground) (p : Path) (r : Result) :
    readout i g p r = true ↔ Footprint i g p r := by
  simp only [readout,Footprint]
  split
  · exact internal ..
  · rw [beq_iff_eq,unchanged_iff]

theorem formation (i : Input) (g : Ground) (p : Path) (r : Result) :
    r = result i g p ↔ Footprint i g p r := by
  unfold result Footprint
  split
  · exact extension_iff ..
  · exact unchanged_iff ..

def expand (i : Input) (g : Ground) :=
  ((decision i g).map (fun p => (p,result i g p))).filter fun x =>
    readout i g x.1 x.2

theorem spelling (i : Input) (g : Ground) (p : Path) (r : Result) :
    (p,r) ∈ expand i g ↔ Licensed i g p ∧ Footprint i g p r := by
  rw [expand,List.mem_filter,List.mem_map,reads]
  constructor
  · rintro ⟨⟨u,h,e⟩,k⟩
    have hp : u = p := congrArg Prod.fst e
    exact ⟨(choices ..).mp (hp ▸ h),k⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨p,(choices ..).mpr h,Prod.ext rfl ((formation ..).mpr k).symm⟩,k⟩

end Panini.Whole.Samasanta
