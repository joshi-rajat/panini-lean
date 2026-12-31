import Panini.Whole.VerseSearch

/-!
# A search that counts the syllables just once

The fast search returns positions. It agrees in order and
multiplicity with the positions on all the full derivations.
-/

namespace Panini.Whole.Verse
open Batch Certified Repetition

def eligible (m : Metre) (k n : Nat) : Token → Bool
  | .fixed _ => false
  | .particle s => m == .rc && decide (s.pitch.length = B132.nuclei (key s.particle)) &&
      n + gain s == k

def findAll (m : Metre) (k n : Nat) (i : Nat) : List Token → List Nat
  | [] => []
  | x :: xs =>
    let tail := findAll m k n (i+1) xs
    if eligible m k n x then i :: tail else tail

def indices (q : Verse) :=
  findAll q.metre q.target (syllables (words q.tokens)) 0 q.tokens

def positions (ys : List Record) := ys.map (fun t => t.1.1)

theorem offer_iff (m : Metre) (k : Nat) (l : List String) (s : Site) (r : List Token) :
    eligible m k (syllables (l ++ words (.particle s :: r))) (.particle s) =
      applyAt (lineAt m k l s r) := by
  have e : syllables (l ++ words (.particle s :: r)) = before l (words r) s := by
    simp [words,text,before,original]
  rw [Bool.eq_iff_iff,e,permitted]
  simp [eligible,Admitted,lineAt,Fits,WellFormed,difference,and_comm,and_left_comm,and_assoc]

theorem start (m : Metre) (k : Nat) (l : List String) (x : Token) (r : List Token) :
    positions (atHead m k l r x) =
    if eligible m k (syllables (l ++ words (x :: r))) x then [l.length] else [] := by
  cases x with
  | fixed => rfl
  | particle s =>
    rw [offer_iff]
    rw [atHead,run]
    split <;> rfl

theorem fast (m : Metre) (k : Nat) (l : List String) (xs : List Token) :
    positions (scan m k l xs) =
    findAll m k (syllables (l ++ words xs)) l.length xs := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    have step (u v : List Record) : positions (u ++ v) = positions u ++ positions v :=
      List.map_append
    rw [scan,step,start,ih,findAll]
    have e : (l ++ [text x]) ++ words xs = l ++ words (x :: xs) := by simp [words]
    rw [e,List.length_append]
    split <;> rfl

theorem identical (q : Verse) : positions (search.run q) = indices q := by
  simpa [search,indices] using fast q.metre q.target [] q.tokens

theorem lower (m : Metre) (k n i : Nat) (xs : List Token) (j : Nat)
    (h : j ∈ findAll m k n i xs) : i ≤ j ∧ j < i + xs.length := by
  induction xs generalizing i with
  | nil => contradiction
  | cons x xs ih =>
    simp only [findAll] at h
    rw [List.length_cons]
    split at h
    · rcases List.mem_cons.mp h with rfl|e
      · omega
      · have := ih _ e; omega
    · have := ih _ h; omega

theorem distinct (m : Metre) (k n i : Nat) (xs : List Token) :
    (findAll m k n i xs).Nodup := by
  induction xs generalizing i with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [findAll]
    split
    · have h : i ∉ findAll m k n (i+1) xs := by
        intro v
        have := lower _ _ _ _ _ _ v
        omega
      exact List.nodup_cons.mpr ⟨h,ih _⟩
    · exact ih _

theorem once (q : Verse) :
    (positions (search.run q)).Nodup ∧
    ∀ i ∈ positions (search.run q), i < q.tokens.length := by
  rw [identical,indices]
  exact ⟨distinct ..,fun i h => by simpa using (lower _ _ _ 0 _ i h).2⟩

theorem finished {q : Verse} {o : List String} (v : o ∈ search.outputs q) :
    syllables o = q.target ∧
    (∀ r : Verse, words r.tokens = o → r.target = q.target → search.outputs r = []) := by
  obtain ⟨_,a,s,b,_,_,k⟩ := (search.realizes ..).mp v
  have e := ((scansion _ _).mp ((singleSite.realizes _ _).mpr ⟨_,k⟩)).2.2.2
  change syllables o = q.target at e
  refine ⟨e,?_⟩
  intro r x y
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u m
  obtain ⟨_,l,t,z,f,_,g⟩ := (search.realizes ..).mp m
  have h : after (words l) (words z) t = r.target := ((reading ..).mp g).1.2.2
  have j : before (words l) (words z) t = syllables o := by
    rw [← x,f]
    simp [words,before,original,text]
  have p : 0 < gain t := by unfold gain added; split <;> decide
  rw [difference,j,e,y] at h
  omega

end Panini.Whole.Verse
