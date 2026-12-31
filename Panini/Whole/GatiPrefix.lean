import Panini.Whole.GatiSpan
import Panini.Whole.StackForced

/-!
# Which verbal particles count as preverbs?

Given a legal labeling for a non-kṛñ predicate, the prādi filter
selects exactly the positions labeled upasarga. In particular a
gati-only position can affect placement without entering this list.
-/

namespace Panini.Whole.Gati
open Batch Certified.Particles

theorem nonkr {x : Site} (h : x.action.root ≠ .krn) : ¬Both x :=
  fun b => h b.2.2.2.2.1

theorem preverb_iff {x : Site} {r : Result} (h : x.action.root ≠ .krn) (p : Legal x r) :
    r = .preverb ↔ Stack.bit x.action x.before (token x) = true := by
  rw [Stack.bit_iff _ _ _ h]
  change _ ↔ Linked x ∧ ¬Named x
  cases r with
  | kp => exact iff_of_false (by decide) fun e => e.2 p
  | preverb => exact iff_of_true rfl ⟨p.2,p.1.resolve_right (nonkr h)⟩
  | gati => exact iff_of_false (by decide) fun e => p.2.1 e.1
  | particle => exact iff_of_false (by decide) fun e => p.2.1 e.1
  | plain => exact iff_of_false (by decide) fun e => p.2.1 e.1

def toToken (w : Word) : Stack.Token :=
  ⟨key w.item,w.sense,w.reference,w.related⟩

theorem prepared (a : Action) (b : Bool) (tail : List String) (xs : List Word) :
    (prepare a b tail xs).1.map token = xs.map toToken ∧
    ∀ x ∈ (prepare a b tail xs).1, x.action = a := by
  induction xs with
  | nil => simp [prepare]
  | cons x xs ih =>
    simp only [prepare,List.map_cons,List.forall_mem_cons,ih.1]
    exact ⟨rfl,trivial,ih.2⟩

def collect (xs : List Site) (rs : List Result) :=
  (xs.zip rs).filterMap fun (x,r) =>
    if r = .preverb then some (token x).word else none

theorem collected (a : Action) (h : a.root ≠ .krn) {xs : List Site} {rs : List Result}
    (p : Assign xs rs) (k : ∀ x ∈ xs, x.action = a) :
    collect xs rs =
      ((xs.map token).filter (Stack.bit a true)).map Stack.Token.word := by
  induction xs generalizing rs with
  | nil => simp [collect]
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨e,g⟩ := List.forall_mem_cons.mp k
      have u := ih p.2 g
      have pred : r = .preverb ↔ Stack.bit a true (token x) = true := by
        have j : x.action.root ≠ .krn := e.symm ▸ h
        rw [preverb_iff j p.1,e]
        cases x.before
        · rw [Stack.no_change _ _ h]
        · rfl
      unfold collect at u ⊢
      by_cases z : r = .preverb <;> simp [z,u,List.filter_cons,← pred]

theorem preverb_in {xs : List Site} {rs : List Result} (p : Assign xs rs) :
    collect xs rs ≠ [] ↔ Result.preverb ∈ rs := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp [collect,Assign] at p ⊢
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have u := ih p.2
      unfold collect at u ⊢
      cases r <;> simp [u]


def prefixes (x : Span) (l r : List Result) :=
  (collect (left x) l).reverse ++ collect (right x) r

theorem list_iff {reg : B017.Register} {x : Span} {l r : List Result}
    (u : x.action.root ≠ .krn) (p : (l,r) ∈ (analyze reg).outputs x) :
    prefixes x l r =
      (((x.before ++ x.after).map toToken).filter (Stack.bit x.action true)).map Stack.Token.word := by
  obtain ⟨⟨i,_⟩,j,_⟩ := (full ..).mp p
  have m := prepared x.action true (x.verb :: text x.after) x.before
  have n := prepared x.action false [] x.after
  have v : ∀ y ∈ left x, y.action = x.action := by simpa only [left,List.mem_reverse] using m.2
  rw [prefixes,collected _ u i v,collected _ u j n.2]
  simp [left,right,List.map_reverse,m.1,n.1,List.filter_reverse]

theorem observable {reg : B017.Register} {x : Span} {l r : List Result}
    (p : (l,r) ∈ (analyze reg).outputs x) :
    prefixes x l r ≠ [] ↔ Result.preverb ∈ l ∨ Result.preverb ∈ r := by
  obtain ⟨⟨i,_⟩,j,_⟩ := (full ..).mp p
  rw [← preverb_in i,← preverb_in j]
  by_cases e : collect (left x) l = [] <;> simp [prefixes,e]

theorem progress (reg : B017.Register) (x : Span) :
    (∃ l r, (l,r) ∈ (analyze reg).outputs x) ↔ Open reg true (left x) ∧ Open reg false (right x) := by
  have a := (analyze reg).progress x
  simp only [Pass.realizes]
  exact ⟨fun ⟨l,r,t,h⟩ => a.mpr ⟨t,_,h⟩,fun p => by
    obtain ⟨t,⟨l,r⟩,h⟩ := a.mp p
    exact ⟨l,r,t,h⟩⟩

end Panini.Whole.Gati
