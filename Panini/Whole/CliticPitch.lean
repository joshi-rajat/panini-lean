import Panini.Whole.Headings
import Panini.Whole.PersonalReader
import Panini.Certified.AccentRemainders

/-!
# Pitch input for the two full pronouns

Check the initial high of the singular genitive and dative against
the actual edited word. For other forms accept an upstream contour
if its length matches. No full form on this grid contains ai or au.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

def before (x : Cell) (h : Personal.History) := String.mk (Personal.joined x h)

def full (x : Cell) (h : Personal.History) :=
  String.mk (Personal.reduce x (Personal.joined x h))

def canonical (x : Cell) := String.mk (Personal.secondJoin .ordinary x)

def high : Contour := [.udatta,.anudatta]

def fixed (x : Cell) :=
  x.number == .sg && (x.row == .gen || x.row == .dat)

def Specified (x : Cell) :=
  x.number = .sg ∧ (x.row = .gen ∨ x.row = .dat)

theorem fixed_iff (x : Cell) : fixed x = true ↔ Specified x := by simp [fixed,Specified]

def height (x : Cell) (ts : Contour) := if fixed x then high else ts

def Compatible (x : Cell) (ts : Contour) :=
  Specified x ∨ ts.length = (B133.nuclei (canonical x).data).length

def gate (x : Cell) (w : String) (ts : Contour) :=
  let t := B133.accent 0 (B133.nuclei w.data)
  match x.row,x.number with
  | .gen,.sg => AccentBases.genitive ⟨Personal.key x.person,.ngas,w,t⟩
  | .dat,.sg => AccentRemainders.dative ⟨Personal.key x.person,.dativeSg,w,t⟩
  | _,_ => ts.length == (B133.nuclei w.data).length

theorem fixed_cases (x : Cell) (ts : Contour) :
    gate x (canonical x) ts = true ↔ Compatible x ts := by
  obtain ⟨p,c,n⟩ := x
  cases c <;> cases n <;>
    simp [gate,Compatible,Specified,AccentBases.exactGenitive.iff_spec,
      AccentRemainders.exactDative.iff_spec,AccentBases.Genitive,AccentRemainders.DativeSpec]
  all_goals cases p <;> decide +kernel

theorem carried (x : Cell) (h : Personal.History) (r : Personal.Replay .ordinary x h) :
    full x h = canonical x ∧
    B133.nuclei (before x h).data = B133.nuclei (canonical x).data ∧
    (Specified x → before x h = canonical x) := by
  obtain ⟨_,_,_,_,d,e⟩ := Personal.difference _ _ _ r
  refine ⟨congrArg String.mk e,?_,?_⟩
  · rw [before,canonical,← e,Personal.reduction _ _ _ r]
    rw [(Personal.replay ..).mp r]
    obtain ⟨p,c,n⟩ := x
    cases p <;> cases c <;> cases n <;> decide +kernel
  · intro a
    have k : Personal.joined x h = Personal.secondJoin .ordinary x := by
      apply Classical.byContradiction
      intro z
      have v := (d.mp z).1
      rw [a.1] at v
      contradiction
    exact congrArg String.mk k

theorem admissible (x : Cell) (h : Personal.History) (r : Personal.Replay .ordinary x h)
    (ts : Contour) : gate x (before x h) ts = true ↔ Compatible x ts := by
  obtain ⟨_,b,a⟩ := carried _ _ r
  by_cases f : Specified x
  · rw [a f,fixed_cases]
  · have g := f
    obtain ⟨p,c,n⟩ := x
    cases c <;> cases n <;> simp [gate,Compatible,Specified,b] at g ⊢


def magnitude (t : B133.Tier) : Contour :=
  t.map fun a => if a.2 then .udatta else .anudatta

theorem supplied (x : Cell) (ts : Contour) (g : Compatible x ts) :
    (height x ts).length = (B133.nuclei (canonical x).data).length ∧
    (Specified x → height x ts =
      magnitude (B133.accent 0 (B133.nuclei (canonical x).data))) ∧
    (¬ Specified x → height x ts = ts) := by
  by_cases a : Specified x
  · rw [height,if_pos ((fixed_iff ..).mpr a)]
    obtain ⟨p,c,n⟩ := x
    obtain ⟨h,b⟩ := a
    change n = .sg at h
    subst n
    rcases b with j|j <;> change c = _ at j <;> subst c <;>
      cases p <;> exact ⟨rfl,fun _ => rfl,by simp [Specified]⟩
  · simp only [height,if_neg (mt (fixed_iff ..).mp a)]
    exact ⟨g.resolve_left a,fun q => False.elim (a q),fun _ => trivial⟩

end Panini.Whole.Clitic
