import Panini.Whole.TinPriority

namespace Panini.Whole.Tin
open Batch Certified SentenceAccent
open B183 (Contour Tone Treatment nighata realize)
open Repetition.Finite

/-- The joint following the word and the agents of the commissions
are part of the supplied analysis. The first-verb condition in 59–65
is read off the ordering in the frame. -/
structure Analysis where
  joint : Junction := .nextWord
  firstAgent : Nat := 0
  otherAgent : Nat := 0

inductive Late where
  | continuation
  | following
  | coordinate
  | rebuke
  | allocation
  | onlyEva
  | absentParticle
  | vedicPair
  | contrast
  | relative
  deriving DecidableEq, Repr

def later : List Late :=
  [.continuation, .following, .coordinate, .rebuke, .allocation,
   .onlyEva, .absentParticle, .vedicPair, .contrast, .relative]

theorem all_late (g : Late) : g ∈ later := by cases g <;> decide
theorem unique_late : later.Nodup := by decide

def rule : Late → Nat
  | .continuation => 57
  | .following => 58
  | .coordinate => 59
  | .rebuke => 60
  | .allocation => 61
  | .onlyEva => 62
  | .absentParticle => 63
  | .vedicPair => 64
  | .contrast => 65
  | .relative => 66

def laterMode : Late → Treatment
  | .continuation => .retain
  | .following => .retain
  | .coordinate => .retain
  | .rebuke => .retain
  | .allocation => .retain
  | .onlyEva => .retain
  | .absentParticle => .either
  | .vedicPair => .either
  | .contrast => .either
  | .relative => .retain

def inspect (c : Analysis) (q : Query) : Late → Bool
  | .continuation => continuation ⟨q,c.joint⟩
  | .following => following q
  | .coordinate => coordinate q
  | .rebuke => rebuke q
  | .allocation => allocation q
  | .onlyEva => onlyEva ⟨q,c.firstAgent,c.otherAgent⟩
  | .absentParticle => absentParticle ⟨q,c.firstAgent,c.otherAgent⟩
  | .vedicPair => vedicPair q
  | .contrast => contrast q
  | .relative => relative q

def stated (c : Analysis) (q : Query) : Late → Prop
  | .continuation => ContinuationSpec ⟨q,c.joint⟩
  | .following => FollowingSpec q
  | .coordinate => CoordinateSpec q
  | .rebuke => RebukeSpec q
  | .allocation => AllocationSpec q
  | .onlyEva => OnlyEvaSpec ⟨q,c.firstAgent,c.otherAgent⟩
  | .absentParticle => AbsentParticleSpec ⟨q,c.firstAgent,c.otherAgent⟩
  | .vedicPair => VedicPairSpec q
  | .contrast => ContrastSpec q
  | .relative => RelativeSpec q

theorem inspect_ok (c : Analysis) (q : Query) (g : Late) :
    inspect c q g = true ↔ stated c q g := by
  cases g
  · exact exactContinuation.iff_spec _
  · exact exactFollowing.iff_spec _
  · exact exactCoordinate.iff_spec _
  · exact exactRebuke.iff_spec _
  · exact exactAllocation.iff_spec _
  · exact exactOnlyEva.iff_spec _
  · exact exactAbsentParticle.iff_spec _
  · exact exactVedicPair.iff_spec _
  · exact exactContrast.iff_spec _
  · exact exactRelative.iff_spec _

/-- All ten grounds admit retention. Test on the empty contour to
avoid a dependence on the length or pitch of the actual verb. -/
def receives (g : Late) (c : Analysis) (f : Frame) :=
  inspect c ⟨f,[],[]⟩ g

theorem later_factor (g : Late) (c : Analysis) (q : Query) :
    stated c q g ↔ receives g c q.f = true ∧ Effect q (laterMode g) := by
  rw [← inspect_ok,receives]
  cases g <;>
    simp only [inspect,laterMode,continuation,following,coordinate,rebuke,allocation,onlyEva,
      absentParticle,vedicPair,contrast,relative,firstIn,applyTone_iff,Effect,Choice,Keeps,
      or_true,true_or,and_true,and_assoc] <;> rfl

def LateLive (g : Late) (c : Analysis) (f : Frame) (p : Contour) :=
  ∃ u, stated c ⟨f,p,u⟩ g

theorem receives_iff (g : Late) (c : Analysis) (f : Frame) (p : Contour) :
    receives g c f = true ↔ LateLive g c f p := by
  simp only [LateLive,later_factor,← effects,← exists_and_left]
  cases laterMode g <;> simp [realize]

theorem eligible_late {g : Late} {c : Analysis} {f : Frame} {p : Contour}
    (h : LateLive g c f p) : Candidate f := by
  have k := (receives_iff ..).mpr h
  unfold receives at k
  cases g <;>
    simp only [inspect,continuation,following,coordinate,rebuke,allocation,onlyEva,
      absentParticle,vedicPair,contrast,relative,firstIn,applyTone_iff] at k <;>
    exact k.1


/-- The Vedic postposed rule has a different decision at each
right-hand word. Probe with a high tone so that the two options
are distinguishable, even on an intrinsically low actual input. -/
def followingAt (f : Frame) (i : Nat) (keep : Bool) :=
  postposed ⟨⟨f,[.udatta],[if keep then .udatta else .anudatta]⟩,i⟩

def Behind (f : Frame) (i : Nat) (keep : Bool) :=
  Candidate f ∧ f.vedic = true ∧
    ∃ w, f.right[i]? = some w ∧ w.link = .direct ∧ (if keep then Three w else ¬ Three w)

theorem behind (f : Frame) (i : Nat) (keep : Bool) :
    followingAt f i keep = true ↔ Behind f i keep := by
  rw [followingAt,exactPostposed.iff_spec]
  cases keep <;> simp [Behind,PostposedSpec,Keeps,Low]

theorem paired (q : Query) (i : Nat) :
    PostposedSpec ⟨q,i⟩ ↔
    (followingAt q.f i true = true ∧ Keeps q ∨ followingAt q.f i false = true ∧ Low q) := by
  simp only [behind,Behind,PostposedSpec,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨c,v,w,h,b,(⟨y,e⟩|⟨y,e⟩)⟩
    · exact .inl ⟨⟨c,v,w,h,b,y⟩,e⟩
    · exact .inr ⟨⟨c,v,w,h,b,y⟩,e⟩
  · rintro (⟨⟨c,v,w,h,b,y⟩,e⟩|⟨⟨c,v,w,h,b,y⟩,e⟩)
    · exact ⟨c,v,w,h,b,.inl ⟨y,e⟩⟩
    · exact ⟨c,v,w,h,b,.inr ⟨y,e⟩⟩

theorem exclusive {f : Frame} {i : Nat} (h : Behind f i true) : ¬ Behind f i false := by
  rcases h with ⟨_,_,w,b,_,c⟩
  rintro ⟨_,_,v,e,_,a⟩
  rw [b,Option.some.injEq] at e
  subst v
  exact a c

theorem within_right {f : Frame} {i : Nat} {b : Bool} (h : Behind f i b) :
    i < f.right.length := by
  obtain ⟨_,_,w,a,_⟩ := h
  obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp a
  exact t

end Panini.Whole.Tin
