import Panini.Whole.CitedWord

/-!
# Recover the case slot and number from the transmitted reading

Use a fixed short-a entry and the argument of the specified event.
No count is supplied. Count 3 represents every plural only in the
examples. The theorem handles every raw count separately.
-/

namespace Panini.Whole.Citation
open Batch
open B063 (Count)

def cells := [Count.sg,.du,.pl].flatMap fun n => slots.map (n,·)

def read (i : Context) (l : Lexeme) (w : String) :=
  cells.filter fun (n,t) => (parse l).any fun b =>
    permit i l b n t && (proposal l b n t).read == some w

theorem cell (n : Count) (t : Slot) : (n,t) ∈ cells := by
  cases n <;> cases t <;> decide

theorem hit (i : Context) (l : Lexeme) (w : String) (n : Count) (t : Slot) :
    (n,t) ∈ read i l w ↔
      ∃ b, Valid l b ∧ Allowed i l b n t ∧ form l b n t = w := by
  simp only [read,List.mem_filter,cell,true_and,Bool.and_eq_true,beq_iff_eq,
    permission,← parse_iff]
  cases h : parse l with
  | none => simp
  | some b => simp [permission,as_word ((parse_iff ..).mp h)]

theorem distinct (i : Context) (l : Lexeme) (w : String) :
    (read i l w).Nodup := (show cells.Nodup by decide).filter _

theorem unique (i : Context) (l : Lexeme) (w : String) (n : Count) (t : Slot)
    (m : (n,t) ∈ read i l w) : read i l w = [(n,t)] := by
  apply UniqueRow.singleton (distinct ..)
  rintro ⟨q,u⟩
  constructor
  · intro h
    obtain ⟨a,e,r,k⟩ := (hit ..).mp h
    obtain ⟨b,f,g,j⟩ := (hit ..).mp m
    have eq := Option.some.inj (((parse_iff ..).mpr e).symm.trans ((parse_iff ..).mpr f))
    subst b
    obtain ⟨rfl,rfl⟩ := exclusive r.1 g.1 (k.trans j.symm)
    rfl
  · exact fun eq => eq.symm ▸ m

-- connects: Panini.Whole.CitedRun | Panini.Whole.CitedWord | readback | Each recognized word of the specified lexeme and event uniquely recovers its supported case and number over every compatible raw count.
theorem readback (i : Context) (l : Lexeme) (w : String) (n : Count) (t : Slot)
    (k : Nat) (s : Bool) :
    (read i l w = [(n,t)] ∧ Nominal.Numbered k n) ↔
      ∃ b x h, (((b,n,t),x,h),w) ∈ (grammar s).run ⟨i,l,k⟩ := by
  have h : read i l w = [(n,t)] ↔ (n,t) ∈ read i l w :=
    ⟨fun e => by simp [e],unique i l w n t⟩
  simp only [h,hit,observe,Suits]
  exact ⟨fun ⟨⟨b,a,p,e⟩,m⟩ => ⟨b,⟨a,m,p⟩,e⟩,fun ⟨b,⟨a,m,p⟩,e⟩ => ⟨⟨b,a,p,e⟩,m⟩⟩

end Panini.Whole.Citation
