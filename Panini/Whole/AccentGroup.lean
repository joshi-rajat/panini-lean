import Panini.Whole.GatiPitch

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# From the raw context of a verb to the pitch of each member

An attached prefix contributes an effective pada to the 28–66
analysis. For 68–69 the earlier context ends outside the entire
group. A metrical opening belongs to its first member.
-/

structure Input where
  head : Word
  prefixes : List (String × Contour)
  stem : Contour
  ending : Contour
  external : Tin.Context
  blame : Blame := {}

def head (i : Input) := {i.head with preverbs := i.prefixes.map Prod.fst}

def prefixPrior (key : String) : Calls.Prior :=
  ⟨⟨{prefixWord with key := key},0,[]⟩,.internal⟩

def inner (i : Input) : Tin.Input :=
  ⟨head i,i.stem ++ i.ending,
    {i.external with
      prior := ((i.prefixes.map Prod.fst).map prefixPrior).reverse ++ i.external.prior
      opening := if i.prefixes.isEmpty then i.external.opening else .internal}⟩

def outer (i : Input) : Frame :=
  Tin.actual ⟨head i,i.stem ++ i.ending,i.external⟩

def incoming (i : Input) (b : Bool) : Pitches :=
  ⟨i.prefixes.map Prod.snd,Tin.pitch i.stem b,Tin.pitch i.ending b⟩

theorem finite_pitch (i : Input) (b : Bool) :
    (incoming i b).verb = Tin.pitch (inner i).contour b :=
  (pitch_append _ _ _).symm

def finish (o : Opening) (s : Pitches) : Pitches :=
  {s with attached := cascade o s.stem s.ending s.attached}

def outputs (i : Input) (b : Bool) :=
  let s := incoming i b
  (renew i.blame (outer i) s.attached s.verb).map fun k =>
    ((b,k),finish i.external.opening (adjust s k))

def generate (i : Input) :=
  (Tin.generate (inner i)).flatMap fun path => outputs i path.1


def Realizes (o : Opening) (s r : Pitches) :=
  Accent o s.stem s.ending s.attached r.attached ∧ r.stem = s.stem ∧ r.ending = s.ending

theorem last (o : Opening) (s r : Pitches) :
    finish o s = r ↔ Realizes o s r := by
  cases r
  simp [Realizes,finish,← follows,eq_comm]

def Derives (i : Input) (bs : Bool × Bool) (r : Pitches) :=
  let s := incoming i bs.1
  let m := adjust s bs.2
  Tin.Derives (inner i) bs.1 s.verb ∧
  GroupReading i.blame (outer i) s bs.2 m.all ∧ Realizes i.external.opening m r

theorem path (i : Input) (b k : Bool) (r : Pitches) :
    ((b,k),r) ∈ generate i ↔ Derives i (b,k) r := by
  simp only [generate,List.mem_flatMap,Prod.exists,Tin.certified,outputs,List.mem_map,
    Prod.mk.injEq,Derives,← exact_group,← last,eq_self_iff_true,and_true]
  constructor
  · rintro ⟨_,v,h,_,q,⟨rfl,rfl⟩,e⟩
    refine ⟨?_,q,e⟩
    rw [finite_pitch,← h.2.1]
    exact h
  · rintro ⟨h,q,e⟩
    exact ⟨_,_,h,_,q,⟨rfl,rfl⟩,e⟩


theorem checked (i : Input) (bs : Bool × Bool) (r : Pitches) :
    (bs,r) ∈ generate i ↔ Derives i bs r := path i bs.1 bs.2 r

def Valid (i : Input) := i.head.kind = .tin ∧ i.head.vocative = false

theorem progress (i : Input) : Valid i ↔ ∃ bs r, Derives i bs r := by
  constructor
  · intro h
    obtain ⟨b,v,k⟩ := (Tin.progress (inner i)).mp h
    let s := incoming i b
    obtain ⟨c,a⟩ := List.exists_mem_of_ne_nil _ (live i.blame (outer i) s)
    refine ⟨(b,c),finish i.external.opening (adjust s c),?_⟩
    rw [← checked,generate,List.mem_flatMap]
    exact ⟨(b,v),(Tin.certified ..).mpr k,List.mem_map.mpr ⟨c,a,rfl⟩⟩
  · rintro ⟨bs,r,h⟩
    exact h.1.1

def grammar : Pass Input (Bool × Bool) Pitches where
  accepts := Valid
  allows := Derives
  run := generate
  checked := checked
  progress := progress

theorem complete (i : Input) (r : Pitches) :
    r ∈ grammar.outputs i ↔ ∃ bs, Derives i bs r :=
  grammar.realizes ..

theorem result {i : Input} {bs : Bool × Bool} {r : Pitches} (h : Derives i bs r) :
    r = finish i.external.opening (adjust (incoming i bs.1) bs.2) :=
  ((last ..).mpr h.2.2).symm

theorem shape {i : Input} {r : Pitches} (h : r ∈ grammar.outputs i) :
    r.attached.map List.length = i.prefixes.map (fun x => x.2.length) ∧
    r.stem.length = i.stem.length ∧ r.ending.length = i.ending.length := by
  obtain ⟨⟨b,k⟩,d⟩ := (complete ..).mp h
  rw [result d]
  cases b <;> cases k <;>
    simp [finish,length_cascade,adjust,incoming,Tin.pitch,List.map_map,Function.comp_def,nighata]

end Panini.Whole.VerbalGroup
