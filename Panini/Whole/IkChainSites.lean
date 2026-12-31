import Panini.Whole.TimedIkReplay

/-!
# Adjacent sites for repeated vowel edits

Use the 46 ordinary phones of B126, including consonants. A site
can start at any index. Only the seven ik phones followed by a
vowel yield an edit. Model one block of close speech. Every new
contact is retimed locally after a substitution. This is a scheduling
experiment, with no external priorities between different sites.
-/

namespace Panini.Whole.IkChain
open Batch B126 TimedIk
open Initial (Vowel)

def left? : Phone → Option Left
  | .p .i => some .i | .ii => some .ii
  | .p .u => some .u | .uu => some .uu
  | .p .«ṛ» => some .vocalicR | .rr => some .longR
  | .p .«ḷ» => some .vocalicL | _ => none

def vowel? : Phone → Option Vowel
  | .p .a => some .a | .aa => some .«ā»
  | .p .i => some .i | .ii => some .«ī»
  | .p .u => some .u | .uu => some .«ū»
  | .p .«ṛ» => some .«ṛ» | .rr => some .«ṝ»
  | .p .«ḷ» => some .«ḷ» | .p .e => some .e | .p .o => some .o
  | .p .ai => some .ai | .p .au => some .au
  | _ => none

theorem left_iff (a : Phone) (x : Left) :
    left? a = some x ↔ a = actual x.vowel := by
  cases a with
  | p src => cases src <;> cases x <;> decide
  | _ => cases x <;> decide

theorem vowel_iff (b : Phone) (z : Vowel) :
    vowel? b = some z ↔ b = actual z := by
  cases b with
  | p src => cases src <;> cases z <;> decide
  | _ => cases z <;> decide

def clockFor (x : Left) : Timing :=
  ⟨0,0,ticks ⟨0,0,0⟩ x.vowel + 1⟩

theorem retime (t : Timing) (x : Left) (z : Vowel) (h : History) (ok : Valid t x z h) :
    Valid (clockFor x) x z h := by
  refine ⟨ok.1,⟨?_,ok.2.1.2⟩,ok.2.2⟩
  simp [Touch,clockFor,ticks]

def Proposal (a b : Phone) (h : History) :=
  ∃ x z t, a = actual (Left.vowel x) ∧ b = actual z ∧ Valid t x z h

def offer? (a b : Phone) := do
  let x ← left? a
  let z ← vowel? b
  replay (clockFor x) x z

-- connects: Panini.Whole.TimedIkReplay | Panini.Whole.TimedIkContact | offer_iff | A pair permits this history for some timing exactly when replay at a canonical half-mātrā gap produces it.
theorem offer_iff (a b : Phone) (h : History) :
    offer? a b = some h ↔ Proposal a b h := by
  constructor
  · unfold offer?
    cases u : left? a with
    | none => simp
    | some x =>
      cases v : vowel? b with
      | none => simp
      | some z =>
        exact fun e => ⟨x,z,_,(left_iff ..).mp u,(vowel_iff ..).mp v,(replay_iff ..).mp e⟩
  · rintro ⟨x,z,t,u,v,k⟩
    rw [offer?,(left_iff ..).mpr u,(vowel_iff ..).mpr v]
    exact (replay_iff ..).mpr (retime _ _ _ _ k)

abbrev Site := Form × Phone × Phone × Form

def sites : Form → List Site
  | [] | [_] => []
  | a :: b :: tail =>
    ([],a,b,tail) :: (sites (b :: tail)).map (fun r => (a :: r.1,r.2))

theorem sites_iff (w p : Form) (a b : Phone) (q : Form) :
    (p,a,b,q) ∈ sites w ↔ w = p ++ a :: b :: q := by
  induction w generalizing p with
  | nil => cases p <;> simp [sites]
  | cons v vs ih =>
    cases vs with
    | nil => cases p <;> simp [sites]
    | cons u us =>
      cases p with
      | nil => simp [sites,eq_comm (a := a),eq_comm (a := b),eq_comm (a := q)]
      | cons x xs =>
        simp only [sites,List.mem_cons,Prod.mk.injEq,List.cons_ne_nil,false_and,
          false_or,List.mem_map,List.cons_append,List.cons.injEq]
        constructor
        · rintro ⟨⟨p,r⟩,h,e,f⟩
          simp only [List.cons.injEq] at e
          obtain ⟨rfl,rfl⟩ := e
          cases f
          exact ⟨rfl,(ih _).mp h⟩
        · rintro ⟨rfl,e⟩
          exact ⟨(xs,a,b,q),(ih _).mpr e,⟨rfl,rfl⟩,rfl⟩

end Panini.Whole.IkChain
