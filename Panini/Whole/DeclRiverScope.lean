import Panini.Whole.DeclRiver

/-!
# Which use of 3.3.120 can the three observations distinguish?

Allow the exception in the sighting or in the final clause independently.
These two switches are interventions on our analysis, without attribution
to a grammatical school. The patient of the sighting must be mentioned
first under the same name and the lexical evidence pool stays fixed.
-/

namespace Panini.Whole.DeclRiverScope
open Grammar Certified
open Personal (Party)
open DeclRoster (Context)
open DeclLine (Item)
open DeclInfer (Input fill)
open DeclStory (Reading same licensed)

structure Policy where
  sight : Bool
  last : Bool
  deriving DecidableEq

def attach (q : Input) (x : Policy) (z : Reading) : List (Party × TripFord.Report) :=
  match z.2 with
  | [] => []
  | y :: _ =>
    let g := fill q y.focus
    if same g z.2 && licensed g x.last z.2 then
      (TripFord.read g x.sight).map (y.focus,·)
    else []

def read (x : Policy) (q : Input) (r : Context) (w : String) :=
  (DeclStory.ranked r w).flatMap fun z =>
    (attach q x z).map fun t => (t.1,t.2,z)

theorem original (b : Bool) (q : Input) (r : Context) (w : String) :
    read ⟨b,b⟩ q r w = DeclInfer.read q b r w := rfl

def History (x : Policy) (q : Input) (r : Context) (w : String)
    (p : Party) (i : Gomati.Item) (u n a : Nat) (xs : List Item) :=
  let g := fill q p
  ∃ t, TripFord.Joint g x.sight i u n t ∧ DeclStory.linked g x.sight t xs ∧
    DeclSupply.Covers x.last q.names (DeclLexicon.nouns true xs) ∧
    DeclStory.Replays r a xs w ∧ DeclStory.Settled r a xs

theorem attach_iff (q : Input) (x : Policy) (z : Reading) (p : Party) (t : TripFord.Report) :
    (p,t) ∈ attach q x z ↔ t ∈ TripFord.read (fill q p) x.sight ∧
      same (fill q p) z.2 = true ∧ licensed (fill q p) x.last z.2 = true := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · simp [attach,DeclStory.same]
  simp only [attach,List.mem_ite_nil_right,Bool.and_eq_true,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,l⟩,_,m,rfl,rfl⟩
    exact ⟨m,k,l⟩
  · rintro ⟨m,k,l⟩
    have e := k
    simp only [DeclStory.same,Bool.and_eq_true,beq_iff_eq] at e
    have d : y.focus = p := e.1.1
    subst p
    exact ⟨⟨k,l⟩,_,m,rfl,rfl⟩

theorem member (x : Policy) (q : Input) (r : Context) (w : String)
    (p : Party) (t : TripFord.Report) (a : Nat) (xs : List Item) :
    (p,t,a,xs) ∈ read x q r w ↔ t ∈ TripFord.read (fill q p) x.sight ∧
      (a,xs) ∈ DeclStory.ranked r w ∧ same (fill q p) xs = true ∧
      licensed (fill q p) x.last xs = true := by
  simp only [read,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,k,_,_,m,rfl,rfl,rfl,rfl⟩
    obtain ⟨v,l⟩ := (attach_iff ..).mp m
    exact ⟨v,k,l⟩
  · rintro ⟨v,k,l⟩
    exact ⟨_,_,k,_,_,(attach_iff ..).mpr ⟨v,l⟩,rfl,rfl,rfl,rfl⟩

-- connects: Panini.Whole.DeclStory | Panini.Whole.TripFord | exact | The two lexical choices are separate while the recovered evidence, patient and headword are shared.
theorem exact (x : Policy) (q : Input) (r : Context) (w : String)
    (p : Party) (i : Gomati.Item) (u n a : Nat) (xs : List Item) :
    (∃ rg, (p,⟨i,u,rg⟩,a,xs) ∈ read x q r w ∧ rg.contains n = true) ↔
      History x q r w p i u n a xs := by
  let g := fill q p
  have earlier : (∃ rg, (⟨i,u,rg⟩ : TripFord.Report) ∈ TripFord.read g x.sight ∧
      rg.contains n = true) ↔ ∃ t, TripFord.Joint g x.sight i u n t := by
    rw [← TripFord.complete,TripFord.supports,List.any_eq_true]
    simp only [Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨_,m,k⟩
      exact ⟨_,m,⟨rfl,rfl⟩,k⟩
    · rintro ⟨⟨v,d,rg⟩,m,⟨e,l⟩,k⟩
      change v = i at e
      change d = u at l
      subst v d
      exact ⟨_,m,k⟩
  have last := DeclStory.third r a xs w
  simp only [DeclStory.index,← List.mem_iff_getElem?] at last
  simp only [member,DeclStory.pool,last]
  constructor
  · rintro ⟨rg,⟨m,l,k,o⟩,c⟩
    obtain ⟨t,j⟩ := earlier.mp ⟨rg,m,c⟩
    exact ⟨t,j,(DeclStory.identity j xs).mp k,o,l⟩
  · rintro ⟨t,j,k,o,l⟩
    obtain ⟨rg,m,c⟩ := earlier.mpr ⟨t,j⟩
    exact ⟨rg,⟨m,l,(DeclStory.identity j xs).mpr k,o⟩,c⟩

theorem masked (q : Input) (r : Context) (w : String) :
    read ⟨true,false⟩ q r w = read ⟨false,false⟩ q r w := by
  unfold read
  apply congrArg (List.flatMap · (DeclStory.ranked r w))
  funext z
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · rfl
  simp only [attach]
  split
  · rename_i h
    obtain ⟨m,k⟩ := Bool.and_eq_true_iff.mp h
    rw [DeclRiver.retained q y ys k m]
  · rfl

/-- In the first question the disputed name is heard in both clauses.
In the second, only a later mention uses it. -/
def later : Input :=
  {DeclInfer.trial 4 with sight := "gomattyavastārampaśyati"}

def swapped : Context :=
  {DeclStory.twins with
    names := fun i => [.ordinary (if i == 9 then "avatāra" else "avastāra") .masc]}

def other := "avastārovatāramatrapaśyati"

def replies (x : Policy) :=
  (!(read x (DeclInfer.trial 4) DeclStory.twins DeclStory.line).isEmpty,
   !(read x later swapped other).isEmpty)

theorem table (x : Policy) : replies x = (x.sight && x.last,x.last) := by
  rcases x with ⟨_|_,_|_⟩ <;> decide +kernel

/-- Two observations classify the full ordered output, not only
whether a report exists, for arbitrary data in this experiment. -/
theorem complete (x y : Policy) :
    replies x = replies y ↔ ∀ q r w, read x q r w = read y q r w := by
  constructor
  · rw [table,table]
    intro h q r w
    rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
      simp_all only [Bool.and_false,Bool.and_true,Prod.mk.injEq,masked,
        and_self,not_false_eq_true,Bool.false_eq_true,Bool.true_eq_false,false_and,
        and_false,implies_true]
  · intro h
    exact congrArg (fun f => (!(f (DeclInfer.trial 4) DeclStory.twins DeclStory.line).isEmpty,
      !(f later swapped other).isEmpty)) (funext fun q => funext fun r => funext (h q r))

def conventional : Input := {later with names := FordScene.conventional :: later.names}

theorem controls :
    TripFord.supports (fill later ⟨7,1⟩) false .cow 4 2 = true ∧
    (read ⟨false,false⟩ later swapped other).length = 0 ∧
    (read ⟨false,true⟩ later swapped other).length = 2 ∧
    (read ⟨false,false⟩ conventional swapped other).length = 2 ∧
    read ⟨false,false⟩ conventional swapped other =
      read ⟨true,true⟩ conventional swapped other := by
  decide +kernel

end Panini.Whole.DeclRiverScope
