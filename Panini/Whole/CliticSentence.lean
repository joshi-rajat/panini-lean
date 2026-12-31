import Panini.Whole.CliticContext
import Panini.Whole.CliticPitch

/-!
# The personal-pronoun choice in its sentence

Check applicability on the full form before cluster reduction.
A short substitute pre-empts the later cluster operation on the
original ending. Keep final s for subsequent external sandhi.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

structure Input where
  pronoun : Personal.Input
  context : Context
  contour : Contour

abbrev History := Personal.Record × Bool

def candidate (x : Cell) (ts : Contour) (b : Bool) : Form :=
  if b then substitute x else (canonical x,height x ts)

def finish (i : Input) (r : Personal.Record) : List (History × Form) :=
  let x := r.1
  let w := before x r.2
  let p := height x i.contour
  if gate x w i.contour then
    (branch (useFrame i.context x) x (w,p)).map fun b =>
      ((r,b),if b then substitute x else (full x r.2,p))
  else []

def generate (i : Input) :=
  (Personal.decideCell i.pronoun).toList.flatMap fun x =>
    finish i (x,Personal.history .ordinary x)

def Reading (c : Context) (x : Cell) (b : Bool) :=
  ∃ vs, Calls.Valid (target x) [] c.prior vs ∧
    Permitted (frame c x (Calls.effective c.prior vs)) b

theorem reading (c : Context) (x : Cell) (b : Bool) :
    Reading c x b ↔ Permitted (useFrame c x) b := by
  constructor
  · rintro ⟨vs,h,k⟩
    rw [(effective c x _).mp ⟨vs,h,rfl⟩] at k
    exact k
  · intro k
    obtain ⟨vs,h,e⟩ := (effective c x _).mpr rfl
    exact ⟨vs,h,by rw [e]; exact k⟩

def Valid (i : Input) (x : Cell) :=
  Personal.CellOf i.pronoun x ∧ Compatible x i.contour

def Allows (i : Input) (h : History) (o : Form) :=
  Valid i h.1.1 ∧ Personal.Replay .ordinary h.1.1 h.1.2 ∧
  Reading i.context h.1.1 h.2 ∧ o = candidate h.1.1 i.contour h.2

theorem finish_iff (i : Input) (r : Personal.Record) (h : History) (o : Form)
    (p : Personal.Replay .ordinary r.1 r.2) :
    (h,o) ∈ finish i r ↔ h.1 = r ∧ Compatible r.1 i.contour ∧
      Reading i.context r.1 h.2 ∧ o = candidate r.1 i.contour h.2 := by
  obtain ⟨s,u⟩ := h
  simp only [finish,(carried _ _ p).1,reading]
  split
  · rename_i g
    have a := (admissible _ _ p _).mp g
    simp only [List.mem_map,Prod.mk.injEq,useFrame,branch_iff,and_iff_right a]
    constructor
    · rintro ⟨b,k,⟨rfl,rfl⟩,rfl⟩
      exact ⟨rfl,k,rfl⟩
    · rintro ⟨rfl,k,rfl⟩
      exact ⟨u,k,⟨rfl,rfl⟩,rfl⟩
  · rename_i g
    simp [mt (admissible _ _ p _).mpr g]

-- connects: Panini.Whole.CliticContext | Panini.Whole.CliticPitch | certified | Combine personal pronoun edits with word pitch, effective position, shortening and both prohibitions.
theorem certified (i : Input) (h : History) (o : Form) :
    (h,o) ∈ generate i ↔ Allows i h o := by
  obtain ⟨⟨x,k⟩,b⟩ := h
  simp only [generate,List.mem_flatMap,Option.mem_toList,Option.mem_def,
    Personal.picked,Allows,Valid]
  constructor
  · rintro ⟨y,z,g⟩
    have p := (Personal.replay .ordinary y _).mpr rfl
    have e := (finish_iff i (y,_) _ _ p).mp g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e.1
    exact ⟨⟨z,e.2.1⟩,p,e.2.2⟩
  · rintro ⟨⟨z,u⟩,p,t⟩
    rw [(Personal.replay ..).mp p] at *
    exact ⟨x,z,(finish_iff i (x,_) _ _ p).mpr ⟨rfl,u,t⟩⟩


theorem extend (i : Input) (x : Cell) (j : Valid i x) :
    ∃ b o, ((⟨x,Personal.history .ordinary x⟩,b),o) ∈ generate i := by
  have g : ∃ b, Permitted (useFrame i.context x) b := by
    by_cases a : Can (useFrame i.context x)
    · exact ⟨true,a⟩
    · exact ⟨false,Or.inl a⟩
  obtain ⟨b,k⟩ := g
  exact ⟨b,_,(certified ..).mpr ⟨j,(Personal.replay ..).mpr rfl,(reading ..).mpr k,rfl⟩⟩

def grammar : Pass Input History Form where
  accepts i := ∃ x, Valid i x
  allows := Allows
  run := generate
  checked := certified
  progress i := by
    constructor
    · rintro ⟨x,j⟩
      obtain ⟨b,o,h⟩ := extend i x j
      exact ⟨_,o,(certified ..).mp h⟩
    · rintro ⟨h,_,u,_⟩
      exact ⟨h.1.1,u⟩

theorem outputs (i : Input) (o : Form) :
    o ∈ grammar.outputs i ↔
      ∃ x b, Valid i x ∧ Permitted (useFrame i.context x) b ∧
        o = candidate x i.contour b := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨h,v,_,g,e⟩
    exact ⟨_,_,v,(reading ..).mp g,e⟩
  · rintro ⟨x,b,v,g,e⟩
    exact ⟨((x,Personal.history .ordinary x),b),v,(Personal.replay ..).mpr rfl,
      (reading ..).mpr g,e⟩

theorem short_spellings (x : Cell) :
    (substitute x).1 ∈ ["vām","nau","vas","nas","te","me","tvā","mā"] := by
  obtain ⟨p,c,n⟩ := x
  cases p <;> cases c <;> cases n <;> decide

theorem separate (x y : Cell) : (substitute x).1 ≠ canonical y := by
  have j : canonical y ∉ ["vām","nau","vas","nas","te","me","tvā","mā"] := by
    obtain ⟨p,c,n⟩ := y
    cases p <;> cases c <;> cases n <;> decide +kernel
  exact fun e => j (e ▸ short_spellings x)

theorem exact_choice (i : Input) (x : Cell) (v : Valid i x) (b : Bool) :
    candidate x i.contour b ∈ grammar.outputs i ↔ Permitted (useFrame i.context x) b := by
  rw [outputs]
  constructor
  · rintro ⟨y,z,k,j,e⟩
    have h := (Personal.picked ..).mpr k.1
    obtain rfl := Option.some.inj (((Personal.picked ..).mpr v.1).symm.trans h)
    have f : b = z := by
      have a := congrArg Prod.fst e
      cases b <;> cases z
      · rfl
      · exact False.elim (separate _ _ a.symm)
      · exact False.elim (separate _ _ a)
      · rfl
    subst z
    exact j
  · intro g
    exact ⟨x,b,v,g,rfl⟩

theorem two (i : Input) (x : Cell) (v : Valid i x) :
    (candidate x i.contour true ∈ grammar.outputs i ∧
     candidate x i.contour false ∈ grammar.outputs i) ↔
    Can (useFrame i.context x) ∧ AlsoFull (useFrame i.context x) := by
  rw [exact_choice _ _ v,exact_choice _ _ v]
  simp only [Permitted,if_true,Bool.false_eq_true,if_false]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b.resolve_left (fun f => f a)⟩,fun ⟨a,b⟩ => ⟨a,.inr b⟩⟩

end Panini.Whole.Clitic
