import Panini.Whole.GatiForce

/-!
# Combining the designations at one token

Five possible final name sets. A karmapravacanīya analysis suppresses
verbal placement. In its absence, linked prādi receives the full three
names, retaining gati even when a different optional rule is declined.
A gati outside prādi never supplies an upasarga by itself.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

inductive Result where
  | kp | preverb | gati | particle | plain
  deriving DecidableEq, Repr

def Result.verbal : Result → Bool
  | .preverb | .gati => true
  | _ => false

def Named (x : Site) := Stack.KP x.action x.before (token x)
def Both (x : Site) := Stack.Choice x.action x.before (token x)
def Linked (x : Site) := Stack.Basis x.action (token x)
def Particle (x : Site) := Stack.Member (token x) ∨ Listed x
def Prior (x : Site) := ¬ Named x ∨ Both x

def Legal (x : Site) : Result → Prop
  | .kp => Named x
  | .preverb => Prior x ∧ Linked x
  | .gati => ¬Named x ∧ ¬Linked x ∧ On x
  | .particle => ¬Named x ∧ ¬Linked x ∧ Off x ∧ Particle x
  | .plain => ¬Named x ∧ ¬Linked x ∧ Off x ∧ ¬Particle x

def Eligible (x : Site) : Bool → Prop
  | true => Prior x ∧ (Linked x ∨ On x)
  | false => Named x ∨ (¬Linked x ∧ Off x)

def kp (x : Site) := Stack.designates x.action x.before (token x)
def prefixUse (x : Site) := Stack.marked x.action (token x)
def nipata (x : Site) := Stack.registered x.action (token x) || cadiCheck x

def permit (x : Site) : Bool → Bool
  | true => (!kp x || Stack.optionalKP x.action x.before (token x)) &&
      (prefixUse x || applies x)
  | false => kp x || (!prefixUse x && free x)

def decode (x : Site) : Bool → Result
  | true => if prefixUse x then .preverb else .gati
  | false => if kp x then .kp else if nipata x then .particle else .plain

theorem known (x : Site) : kp x = true ↔ Named x := Stack.is_kp ..
theorem linked (x : Site) : prefixUse x = true ↔ Linked x := Stack.marked_iff ..
theorem particle (x : Site) : nipata x = true ↔ Particle x := by
  simp [nipata,Particle,Stack.registered_iff,cadi_iff]

theorem permit_iff (x : Site) (v : Bool) : permit x v = true ↔ Eligible x v := by
  cases v <;> simp [permit,Eligible,← Bool.not_eq_true,known,linked,on_iff,off_iff,
    Stack.option,Prior,Both]

theorem possible (x : Site) : Eligible x false ∨ Eligible x true := by
  by_cases p : Named x
  · exact .inl (.inl p)
  by_cases l : Linked x
  · exact .inr ⟨.inl p,.inl l⟩
  by_cases k : On x
  · exact .inr ⟨.inl p,.inr k⟩
  exact .inl (.inr ⟨l,absent k⟩)

theorem resolves (x : Site) (v : Bool) (p : Eligible x v) :
    Legal x (decode x v) ∧ (decode x v).verbal = v := by
  cases v
  · simp only [decode]
    split <;> rename_i n <;> rw [known] at n
    · exact ⟨n,rfl⟩
    · obtain ⟨k,j⟩ := Or.resolve_left p n
      split <;> rename_i t <;> rw [particle] at t <;> exact ⟨⟨n,k,j,t⟩,rfl⟩
  · obtain ⟨z,k⟩ := p
    simp only [decode]
    split <;> rename_i n <;> rw [linked] at n
    · exact ⟨⟨z,n⟩,rfl⟩
    · have h : ¬Named x := z.resolve_right (fun q => n (Stack.offered q).1)
      exact ⟨⟨h,n,k.resolve_left n⟩,rfl⟩

theorem recovers (x : Site) (r : Result) (h : Legal x r) :
    Eligible x r.verbal ∧ decode x r.verbal = r := by
  cases r with
  | kp =>
    exact ⟨.inl h,by simp [Result.verbal,decode,known,show Named x from h]⟩
  | preverb =>
    exact ⟨⟨h.1,.inl h.2⟩,by simp [Result.verbal,decode,linked,h.2]⟩
  | gati =>
    exact ⟨⟨.inl h.1,.inr h.2.2⟩,by simp [Result.verbal,decode,linked,h.2.1]⟩
  | particle =>
    exact ⟨.inr ⟨h.2.1,h.2.2.1⟩,by simp [Result.verbal,decode,known,h.1,particle,h.2.2.2]⟩
  | plain =>
    exact ⟨.inr ⟨h.2.1,h.2.2.1⟩,by simp [Result.verbal,decode,known,h.1,particle,h.2.2.2]⟩


def Ambiguous (x : Site) :=
  Both x ∨ (¬Named x ∧ ¬Linked x ∧ On x ∧ Off x)

theorem ambiguity (x : Site) :
    (Eligible x true ∧ Eligible x false) ↔ Ambiguous x := by
  constructor
  · rintro ⟨⟨h,p⟩,q⟩
    rcases h with k|k
    · obtain ⟨l,u⟩ := q.resolve_left k
      exact .inr ⟨k,l,p.resolve_left l,u⟩
    · exact .inl k
  · rintro (k|⟨p,h,v,u⟩)
    · obtain ⟨g,f⟩ := Stack.offered k
      exact ⟨⟨.inr k,.inl g⟩,.inl f⟩
    · exact ⟨⟨.inl p,.inr v⟩,.inr ⟨h,u⟩⟩

theorem only_krn {x : Site} (h : Ambiguous x) : x.action.root = .krn := by
  rcases h with k|⟨_,_,p,q⟩
  · exact k.2.2.2.2.1
  · exact only_kr p q

theorem distinctive {x : Site} {r t : Result} (h : Legal x r) (k : Legal x t)
    (v : r.verbal = t.verbal) : r = t := by
  rw [← (recovers x r h).2,v,(recovers x t k).2]

theorem two {x : Site} :
    (∃ r t, Legal x r ∧ Legal x t ∧ r ≠ t) ↔ Ambiguous x := by
  rw [← ambiguity]
  constructor
  · rintro ⟨r,t,p,q,h⟩
    have d : r.verbal ≠ t.verbal := fun e => h (distinctive p q e)
    have a := (recovers _ _ p).1
    have b := (recovers _ _ q).1
    cases i : r.verbal <;> cases j : t.verbal <;> simp [i,j] at a b d
    · exact ⟨b,a⟩
    · exact ⟨a,b⟩
  · rintro ⟨p,q⟩
    obtain ⟨j,a⟩ := resolves _ _ p
    obtain ⟨k,b⟩ := resolves _ _ q
    exact ⟨_,_,j,k,fun e => Bool.noConfusion (a.symm.trans ((congrArg Result.verbal e).trans b))⟩

end Panini.Whole.Gati
