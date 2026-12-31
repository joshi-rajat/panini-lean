import Panini.Whole.VisargaStemContext
import Panini.Whole.Explain

/-!
# Replay the actual submitted path using only local decisions

The extended gate on the supplied base is the only change to the
ordinary path. Check the proposed ending index, choice of rule,
contact, output at pause and result of the nasal scan separately.
-/

namespace Panini.Whole.VisargaStem
open Batch Grammar
open B063 (Case Count)
open Nouns (History Request Entry)
open Unknown (Reading)
open Lexical (representative represents Explanation)

def replay (s : Bool) (x : Request) (h : History) (w : String) :=
  match x.entry,h with
  | .ordinary b g,.inl t =>
    let a := t.2.1
    let tail := t.2.2.2.1
    let f := t.2.2.2.2
    (choose ⟨b,g,x.cas,x.count⟩ == some (t.1,a)) &&
      (a.suffix == B063.sup a.cas a.num) && Evidence.approve s a t.2.2.1 &&
      (tail == (⟨a.base,Nominal.underlying a.gender a.cas a.num⟩ : Nominal.Tail)) &&
      Evidence.edge tail.text f.1 && (f.2 == Nominal.scan tail.base) &&
      (w == tail.base ++ Nominal.writes f.2 f.1)
  | .ordinary _ _,.inr _ => false
  | .alternating _,_ => Nouns.verify s x h w

theorem replay_iff (s : Bool) (x : Request) (h : History) (w : String) :
    replay s x h w = true ↔ Legal x h w := by
  have j (a : Nominal.Request) (i : Fin 21) (f : Nominal.Affixed) :
      choose a = some (i,f) ↔ Attachment a i f := by
    have d := attach.checked a i f
    change (i,f) ∈ (choose a).toList ↔ _ at d
    rw [Option.mem_toList,Option.mem_def] at d
    exact d
  rcases x with ⟨e,c,k⟩
  cases e with
  | alternating r => exact Nouns.verify_iff s ⟨.alternating r,c,k⟩ h w
  | ordinary b g =>
    cases h <;>
      simp only [replay,Legal,Nominal.Resolved,Nominal.Finished,Bool.and_eq_true,
        beq_iff_eq,Evidence.approve_iff,Evidence.selection_iff s,Evidence.edge_iff,j,
        ← Nominal.scan_iff,← Bool.eq_iff_iff,and_assoc,Bool.false_eq_true]

theorem renumber {j k : Nat} {n : Count} (a : Nominal.Numbered j n) (b : Nominal.Numbered k n)
    (e : Entry) (c : Case) (h : History) (w : String) :
    Legal ⟨e,c,j⟩ h w ↔ Legal ⟨e,c,k⟩ h w := by
  have eq (v : Count) : Nominal.Numbered j v ↔ Nominal.Numbered k v := by
    rw [← Nominal.column,← Nominal.column,(Nominal.column _ _).mpr a,(Nominal.column _ _).mpr b]
  cases e with
  | alternating r => exact Lexical.renumber a b (.alternating r) c h w
  | ordinary b g => cases h <;> simp only [Legal,Attachment,Nominal.attachAt,eq]

def valid (w : String) (r : Reading) (h : History) :=
  replay false ⟨r.1,r.2.1,representative r.2.2⟩ h w

theorem every_count (w : String) (e : Entry) (c : Case) (n : Count)
    (k : Nat) (h : History) (s : Bool) :
    (valid w (e,c,n) h = true ∧ Nominal.Numbered k n) ↔
      (h,w) ∈ run s ⟨e,c,k⟩ ∧ Nominal.Numbered k n := by
  rw [valid,replay_iff,exact]
  exact and_congr_left fun a => renumber (represents n) a _ _ _ _

end Panini.Whole.VisargaStem
