import Panini.Whole.BhujTrial

/-!
# Unbounded chains of modifiers

The right context is the initial of the next block, or of the
finite verb. Within one block all suffixes preserve that initial.
The generator predicts it from the input. The relation below
will instead inspect the actual continuation.
-/

namespace Panini.Whole.Bhuj

def next : List Block → Next
  | [] => .verb
  | b :: _ => onset b.head.act

def choices (x : Main) (b : Block) (e : Next) :=
  all.filter fun c => (propose x b e c).isSome

theorem choices_iff (x : Main) (b : Block) (e : Next) (c : Choice) :
    c ∈ choices x b e ↔ Eligible x b ∧ c ∈ menus (frequent b) := by
  have m : c ∈ all := by
    cases c with
    | gerund => decide
    | nasal u v => cases u <;> cases v <;> decide
  rw [choices,List.mem_filter,and_iff_right m,proposal,menu,← selection]
  cases select x b (suffix c) <;> simp

def cross (l : List Choice) (t : List (List Choice)) :=
  l.flatMap fun c => t.map (c :: ·)

def paths (x : Main) : List Block → List (List Choice)
  | [] => if (principal x).isEmpty then [] else [[]]
  | b :: l => cross (choices x b (next l)) (paths x l)

def render : List Block → List Choice → String
  | [],_ => "vrajati"
  | _ :: _,[] => ""
  | b :: l,c :: cs => String.join (sounded b (next l) c) ++ render l cs

def Authorized (x : Main) : List Block → List Choice → Prop
  | [],[] => Going x
  | b :: bs,c :: cs =>
    Eligible x b ∧ c ∈ menus (frequent b) ∧ Authorized x bs cs
  | _,_ => False

theorem paired (x : Main) (bs : List Block) (cs : List Choice) :
    cs ∈ paths x bs ↔ Authorized x bs cs := by
  induction bs generalizing cs with
  | nil =>
    cases cs <;> cases h : admit x <;>
      simp [Authorized,paths,principal,h,finite.1,← moving_iff]
  | cons b bs ih =>
    cases cs <;>
      simp [paths,cross,Authorized,List.mem_flatMap,choices_iff,ih,and_assoc]

theorem starts (a : Act) (e : Next) (d : Bool) (c : Choice) (w : String) :
    readHead (String.join (say d e (text a (suffix c)) c) ++ w) = some (onset a) := by
  cases c with
  | gerund => cases a <;> cases d <;> rfl
  | nasal u v => cases a <;> cases u <;> rfl

theorem preview {x : Main} {bs : List Block} {cs : List Choice}
    (h : Authorized x bs cs) : readHead (render bs cs) = some (next bs) := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    cases cs with
    | nil => contradiction
    | cons c cs => exact starts b.head.act (next bs) (frequent b) c (render bs cs)

def Accepts (x : Main) (bs : List Block) :=
  Going x ∧ ∀ b ∈ bs, Eligible x b

theorem safe {x : Main} {bs : List Block} {cs : List Choice}
    (h : Authorized x bs cs) : Accepts x bs := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all [Authorized,Accepts]
  | cons b bs ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [Authorized] at h
      have k := ih h.2.2
      exact ⟨k.1,List.forall_mem_cons.mpr ⟨h.1,k.2⟩⟩

theorem continues (x : Main) (bs : List Block) (h : Accepts x bs) :
    Authorized x bs (List.replicate bs.length .gerund) := by
  induction bs with
  | nil => exact h.1
  | cons b bs ih =>
    rw [List.length_cons,List.replicate_succ,Authorized]
    exact ⟨h.2 _ (.head _),(menu ..).mpr (.inl rfl),ih ⟨h.1,fun z m => h.2 z (.tail _ m)⟩⟩

end Panini.Whole.Bhuj
