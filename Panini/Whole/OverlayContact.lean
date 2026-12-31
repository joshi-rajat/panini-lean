import Panini.Whole.OverlayHistory
import Panini.Whole.RetroContact

/-!
# Voicing inside a larger window

After the nominative residue is lost, 8.2.39 changes one sound. A
contact operation under 8.4.60 or 8.4.62 then needs a window containing
both this sound and the verb onset. Keep the surrounding sounds arbitrary.
Only the two-sound junction is interpreted. The retained h option records
a decision even though it does not change the sound sequence.
-/

namespace Panini.Whole.Overlay
open Snapshot Visibility RetroContact
open Certified.ConsonantChoice (PlaceInText)

def voice : PlaceInText := ⟨3726,by decide⟩
def later : Verb → PlaceInText
  | .cut => ⟨3974,by decide⟩
  | .laugh => ⟨3976,by decide⟩

theorem addresses :
    Catalog.atOrdinal voice.val = ⟨8,2,39⟩ ∧
    Catalog.atOrdinal (later .cut).val = ⟨8,4,60⟩ ∧
    Catalog.atOrdinal (later .laugh).val = ⟨8,4,62⟩ := by decide +kernel

def patch (p : Span) (a b : Span) (r : PlaceInText) : Change :=
  ⟨p.length,⟨r,a,b,[]⟩⟩

def one (x : Input) (p : Span) :=
  patch p [(trial x).x] [(trial x).out] voice

def two (x : Input) (p : Span) (b : Window) (k : Pair) :=
  patch p [b.stop,onset b.verb] [k.1,k.2] (later x.verb)

def start (x : Input) (p q : Span) := p ++ [.t,onset x.verb] ++ q
def voiced (x : Input) (p q : Span) := p ++ [.d,onset x.verb] ++ q
def changed (p q : Span) (k : Pair) := p ++ [k.1,k.2] ++ q

def steps (x : Input) (p : Span) (b : Window) (k : Pair) := [one x p,two x p b k]
def log (x : Input) (p q : Span) (b : Window) (k : Pair) :=
  [record (one x p) (start x p q) (voiced x p q),
   record (two x p b k) (voiced x p q) (changed p q k)]

-- connects: Panini.Whole.RetroContact | Panini.Whole.OverlayHistory | move | The actual voiced stop produced by the single-sound edit feeds the larger two-sound contact window at the same offset.
theorem move (x : Input) (p q : Span) (b : Window) (k : Pair)
    {t} (h : Prepared x t b) :
    expand (start x p q) (steps x p b k) = some (log x p q b k,changed p q k) := by
  obtain ⟨src,_,out,_⟩ := exposed h.1
  apply (expand_iff ..).mpr
  refine .step ⟨p,onset x.verb :: q,rfl,?_,?_⟩ (.step ⟨p,q,rfl,?_,rfl⟩ .nil)
  · simp [start,one,patch,src,List.append_assoc]
  · simp [voiced,one,patch,out,List.append_assoc]
  · rw [h.2.2.2]; rfl

def checkpoint (o : PlaceInText) : Client := {observer := o}

theorem flags (x : Input) (p q : Span) (b : Window) (k : Pair) (o : PlaceInText) :
    (log x p q b k).map (concealed (checkpoint o)) =
      [decide (o < voice),decide (o < later x.verb)] := by
  have a : Plain (record (one x p) (start x p q) (voiced x p q)) := by
    simp [Plain,record,one,patch,voice,Certified.ConsonantChoice.mu,Certified.ConsonantChoice.nLopa]
  have d : Plain (record (two x p b k) (voiced x p q) (changed p q k)) := by
    cases v : x.verb <;> simp [Plain,record,two,patch,v,later,
      Certified.ConsonantChoice.mu,Certified.ConsonantChoice.nLopa]
  have e : Certified.ConsonantChoice.tripadi ≤ later x.verb := by cases x.verb <;> decide
  simp only [log,List.map_cons,List.map_nil,List.cons.injEq,true_and,and_true]
  constructor
  · rw [Bool.eq_iff_iff,local_iff,plain _ a]
    simp [checkpoint,record,one,patch,show Certified.ConsonantChoice.tripadi ≤ voice by decide]
  · rw [Bool.eq_iff_iff,local_iff,plain _ d]
    simp [checkpoint,record,two,patch,e]

def expected (x : Input) (p q : Span) (k : Pair) (o : PlaceInText) : View :=
  if o < voice then (0,start x p q)
  else if o < later x.verb then (1,voiced x p q) else (2,changed p q k)

-- connects: Panini.Whole.OverlayHistory | Panini.Whole.SnapshotOrder | all_views | Recover the observer's entire word, including unchanged surroundings, from a one-sound then two-sound edit.
theorem all_views (x : Input) (p q : Span) (b : Window) (k : Pair) (o : PlaceInText)
    {t} (h : Prepared x t b) :
    view (checkpoint o) (start x p q) (steps x p b k) = some (expected x p q k o) := by
  have f := flags x p q b k o
  simp only [log,List.map_cons,List.map_nil,List.cons.injEq,and_true] at f
  have r : voice < later x.verb := by cases x.verb <;> decide
  rw [view,move _ _ _ _ _ h]
  change scan _ _ (log ..) = _
  by_cases g : o < voice
  · have d := Fin.lt_trans g r
    simp [log,scan,f.1,f.2,g,d,expected]
  · by_cases d : o < later x.verb <;> simp [log,scan,f.1,f.2,g,d,expected] <;> rfl

end Panini.Whole.Overlay
