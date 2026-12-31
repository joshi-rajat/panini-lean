import Panini.Whole.CliticSentence

/-!
# Which grammatical distinctions survive the short form?

The full word has been checked upstream. For inverse spelling
questions the original contour may be unknown. Quantify over all
compatible contours, preserving the phonological length check.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

def linkFrame (c : Context) : Frame :=
  {head := {key := ""},left := Calls.bare c.prior,right := c.following,
    opening := c.opening,anaphoric := c.anaphoric}

def Open (c : Context) := InScope c (Calls.bare c.prior) ∧ ¬ Block (linkFrame c)

def Optional (c : Context) := AlsoFull (linkFrame c)

theorem can (c : Context) (x : Cell) :
    Can (useFrame c x) ↔ Open c ∧ Eligible x := by
  rw [Can,useFrame,conditions]
  change (InScope c _ ∧ Eligible x) ∧ ¬Block (linkFrame c) ↔ _
  exact ⟨fun ⟨⟨a,b⟩,k⟩ => ⟨⟨a,k⟩,b⟩,fun ⟨⟨a,k⟩,b⟩ => ⟨⟨a,b⟩,k⟩⟩

def Active (c : Context) (x : Cell) (b : Bool) :=
  if b then Open c ∧ Eligible x else ¬ (Open c ∧ Eligible x) ∨ Optional c

theorem active (c : Context) (x : Cell) (b : Bool) :
    Permitted (useFrame c x) b ↔ Active c x b := by
  cases b <;> simp only [Permitted,Active,can] <;> rfl

def name (x : Cell) (b : Bool) := if b then (substitute x).1 else canonical x

def Read (c : Context) (i : Personal.Input) (w : String) :=
  ∃ ts p, (w,p) ∈ grammar.outputs ⟨i,c,ts⟩

def defaultPitch (x : Cell) : Contour :=
  List.replicate (B133.nuclei (canonical x).data).length .anudatta

theorem possible (x : Cell) : Compatible x (defaultPitch x) :=
  .inr (by simp [defaultPitch])

theorem read_iff (c : Context) (i : Personal.Input) (w : String) :
    Read c i w ↔ ∃ x b, Personal.CellOf i x ∧ Active c x b ∧ w = name x b := by
  constructor
  · rintro ⟨ts,p,h⟩
    obtain ⟨x,b,⟨j,_⟩,a,e⟩ := (outputs ..).mp h
    exact ⟨x,b,j,(active ..).mp a,by cases b <;> exact congrArg Prod.fst e⟩
  · rintro ⟨x,b,j,a,rfl⟩
    refine ⟨defaultPitch x,(candidate x (defaultPitch x) b).2,(outputs ..).mpr
      ⟨x,b,⟨j,possible x⟩,(active ..).mpr a,?_⟩⟩
    cases b <;> rfl

def source (x : Cell) : Personal.Input :=
  ⟨x.person,x.row,match x.number with | .sg => 1 | .du => 2 | .pl => 3⟩

theorem cell (x : Cell) : Personal.CellOf (source x) x := by
  refine ⟨rfl,rfl,?_⟩
  simp only [source]
  cases x.number <;> simp [Nominal.Numbered]

theorem at_cell (c : Context) (x : Cell) (w : String) :
    Read c (source x) w ↔ ∃ b, Active c x b ∧ w = name x b := by
  rw [read_iff]
  constructor
  · rintro ⟨y,b,g,j⟩
    obtain rfl := Option.some.inj (((Personal.picked ..).mpr (cell x)).symm.trans
      ((Personal.picked ..).mpr g))
    exact ⟨b,j⟩
  · rintro ⟨b,j⟩
    exact ⟨x,b,cell x,j⟩

def label (x : Cell) := (x.person,x.number,decide (x.number = B063.Count.sg ∧ x.row = B063.Case.acc))

def decode : String → Option (B169.Person × B063.Count × Bool)
  | "vām" => some (.hearer,.du,false) | "nau" => some (.speaker,.du,false)
  | "vas" => some (.hearer,.pl,false) | "nas" => some (.speaker,.pl,false)
  | "te" => some (.hearer,.sg,false) | "me" => some (.speaker,.sg,false)
  | "tvā" => some (.hearer,.sg,true) | "mā" => some (.speaker,.sg,true)
  | _ => none

theorem decoded (x : Cell) : decode (substitute x).1 = some (label x) := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> decide +kernel

theorem short_equal (x y : Cell) :
    (substitute x).1 = (substitute y).1 ↔ label x = label y := by
  constructor
  · intro e
    have j := decoded x
    rw [e,decoded] at j
    exact (Option.some.inj j).symm
  · simp only [label,Prod.mk.injEq,substitute,decide_eq_decide]
    rintro ⟨a,b,g⟩
    rw [a,b] at *
    cases h : y.number <;> simp [h] at g ⊢
    simp [g]


theorem full_equal (x y : Cell) :
    canonical x = canonical y ↔ Personal.standard .ordinary x = Personal.standard .ordinary y := by
  have j (z : Cell) : canonical z =
      String.mk (Personal.secondJoin .ordinary (Personal.standard .ordinary z)) := by
    obtain ⟨p,c,n⟩ := z
    cases p <;> cases c <;> cases n <;> decide +kernel
  constructor
  · intro e
    apply (Personal.equivalent ..).mp
    exact congrArg (fun w : String => B169.atPause w.data) e
  · intro e
    rw [j x,j y,e]

def keep (c : Context) (x : Cell) := ¬ (Open c ∧ Eligible x) ∨ Optional c

def Collide (c : Context) (x y : Cell) :=
  (keep c x ∧ keep c y ∧ Personal.standard .ordinary x = Personal.standard .ordinary y) ∨
  (Open c ∧ Eligible x ∧ Eligible y ∧ label x = label y)

-- connects: Panini.Whole.CliticSentence | Panini.Whole.PersonalReader | shared | Classify all common spellings of two personal pronoun cells in a fixed sentence context.
theorem shared (c : Context) (x y : Cell) :
    (∃ w, Read c (source x) w ∧ Read c (source y) w) ↔ Collide c x y := by
  simp only [at_cell]
  constructor
  · rintro ⟨_,⟨b,a,rfl⟩,z,j,e⟩
    cases b <;> cases z
    · exact .inl ⟨a,j,(full_equal ..).mp e⟩
    · exact False.elim (separate y x e.symm)
    · exact False.elim (separate x y e)
    · change Open c ∧ Eligible x at a
      change Open c ∧ Eligible y at j
      exact .inr ⟨a.1,a.2,j.2,(short_equal ..).mp e⟩
  · rintro (⟨u,v,d⟩ | ⟨e,u,v,d⟩)
    · exact ⟨_,⟨false,u,rfl⟩,false,v,(full_equal ..).mpr d⟩
    · exact ⟨_,⟨true,show Open c ∧ Eligible x from ⟨e,u⟩,rfl⟩,
        true,show Open c ∧ Eligible y from ⟨e,v⟩,(short_equal ..).mpr d⟩

end Panini.Whole.Clitic
