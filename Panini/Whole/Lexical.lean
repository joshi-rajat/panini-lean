import Panini.Whole.Replay
import Panini.Whole.Bound

/-!
# Conditioning the analysis on the candidate entry

A case rule may ask which noun it is about to inflect. Give it precisely
that entry. Given the final spelling, recover the full noun histories
under the same constraint, including their attachment and boundary choices.
-/

namespace Panini.Whole.Lexical
open Grammar Batch Integration Nouns
open B063 (Case Count)
open Unknown (Reading identify)

variable {I : Type} (p : Cases.Test (I × Entry))

def input (i : Context I) : Context (I × Entry) :=
  ⟨(i.facts,i.noun),i.noun,i.count⟩

def generate (s : Bool) : Pass (Context I) Path String where
  accepts i := Valid p.plan (input i)
  allows i t w := Eligible p.plan (input i) t.1 t.2.1 ∧ Legal t.2.1 t.2.2 w
  run i := (grammar p.plan s).run (input i)
  checked i t w := full p.plan s (input i) t.1 t.2.1 t.2.2 w
  progress i := (grammar p.plan s).progress (input i)

def analyze (i : I) (w : String) :=
  (identify w).filter fun (e,c,n) => p.accept (Cases.canonical (i,e) n c)

theorem criteria (i : I) (w : String) (e : Entry) (c : Case) (n : Count) :
    (e,c,n) ∈ analyze p i w ↔ (c,n) ∈ Nouns.analyze e w ∧
      p.allows (Cases.canonical (i,e) n c) := by
  simp [analyze,Unknown.identify_iff,p.agrees]

theorem all (s : Bool) (i : I) (w : String) (e : Entry) (c : Case) (n : Count) (k : Nat) :
    ((e,c,n) ∈ analyze p i w ∧ Nominal.Numbered k n) ↔
      ∃ x h, (((c,n),x,h),w) ∈ (generate p s).run ⟨i,e,k⟩ := by
  change _ ↔ ∃ x h, (((c,n),x,h),w) ∈ (grammar p.plan s).run ⟨(i,e),e,k⟩
  rw [inverse,read_iff,criteria]
  exact and_comm

theorem limited (i : I) (w : String) :
    (analyze p i w).Nodup ∧ (analyze p i w).length ≤ 6 := by
  exact ⟨(Unknown.nodup _).filter _,Nat.le_trans (List.length_filter_le _ _) (Capacity.maximum _).1⟩

def representative : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

theorem represents (n : Count) : Nominal.Numbered (representative n) n := by
  cases n <;> simp [representative,Nominal.Numbered]

theorem renumber {j k : Nat} {n : Count} (a : Nominal.Numbered j n) (b : Nominal.Numbered k n)
    (e : Entry) (c : Case) (h : History) (w : String) :
    Legal ⟨e,c,j⟩ h w ↔ Legal ⟨e,c,k⟩ h w := by
  have eq (v : Count) : Nominal.Numbered j v ↔ Nominal.Numbered k v := by
    rw [← Nominal.column,← Nominal.column,(Nominal.column _ _).mpr a,(Nominal.column _ _).mpr b]
  cases e <;> cases h <;>
    simp only [Legal,Nominal.Licenses,Nominal.Attached,Nominal.attachAt,eq]

abbrev Explanation := Reading × History

theorem distinct (s : Bool) (e : Entry) (c : Case) (n : Count) :
    ((run s ⟨e,c,representative n⟩).map Prod.snd).Nodup := by
  cases e with
  | ordinary b g =>
    simpa only [run,List.map_map,Function.comp_def,Pass.outputs] using
      Nominal.distinct s ⟨b,g,c,representative n⟩
  | alternating r =>
    have v := Alternating.outputs s ⟨r,c,representative n⟩ n (represents n)
    simp only [run,List.map_map,Function.comp_def]
    change ((Alternating.grammar s).outputs ⟨r,c,representative n⟩).Nodup
    rw [v]
    by_cases h : r = .anStem .king ∧ c = .loc ∧ n = .sg
    · rcases h with ⟨rfl,rfl,rfl⟩
      decide +kernel
    · have one := Derivation.StemAlternation.form_count r c n
      rw [if_neg h] at one
      obtain ⟨_,eq⟩ := List.length_eq_one_iff.mp one
      rw [eq]
      simp

def matching (s : Bool) (w : String) (r : Reading) : List Explanation :=
  ((run s ⟨r.1,r.2.1,representative r.2.2⟩).filter (·.2 == w)).map fun t => (r,t.1)

def explain (s : Bool) (i : I) (w : String) : List Explanation :=
  (analyze p i w).flatMap (matching s w)

theorem shown (s : Bool) (i : I) (w : String) (e : Entry) (c : Case) (n : Count)
    (h : History) :
    ((e,c,n),h) ∈ explain p s i w ↔ (e,c,n) ∈ analyze p i w ∧
      Legal ⟨e,c,representative n⟩ h w := by
  simp only [explain,List.mem_flatMap,matching,List.mem_map,List.mem_filter,
    Prod.exists,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,m,_,_,⟨v,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨m,(Nouns.exact _ _ _ _).mp v⟩
  · rintro ⟨m,v⟩
    exact ⟨_,_,_,m,h,w,⟨(Nouns.exact _ _ _ _).mpr v,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

-- connects: Panini.Whole.Unknown | Panini.Whole.Replay | replay_iff | For every cardinality the recovered record passes the direct checker exactly for its analyzed number and complete history.
theorem replay_iff (s : Bool) (i : I) (w : String) (e : Entry) (c : Case) (n : Count)
    (k : Nat) (h : History) :
    (((e,c,n),h) ∈ explain p s i w ∧ Nominal.Numbered k n) ↔
      replay p s ⟨(i,e),e,k⟩ ((c,n),⟨e,c,k⟩,h) w = true := by
  rw [Nouns.replay_iff,full,shown]
  constructor
  · rintro ⟨⟨a,l⟩,b⟩
    obtain ⟨_,_,run'⟩ := (all p s i w e c n k).mp ⟨a,b⟩
    obtain ⟨⟨u,_,v,_⟩,_⟩ := ((generate p s).checked _ _ _).mp run'
    exact ⟨⟨u,b,v,rfl⟩,(renumber (represents n) b _ _ _ _).mp l⟩
  · rintro ⟨⟨u,b,v,_⟩,l⟩
    have a := (all p s i w e c n k).mpr
      ⟨⟨e,c,k⟩,h,((generate p s).checked _ _ _).mpr ⟨⟨u,b,v,rfl⟩,l⟩⟩
    exact ⟨⟨a.1,(renumber b (represents n) _ _ _ _).mp l⟩,b⟩


private theorem filter_one (l : List (History × String)) (w : String)
    (hd : (l.map Prod.snd).Nodup) (hw : w ∈ l.map Prod.snd) :
    ∃ x, l.filter (·.2 == w) = [x] := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rw [List.map_cons,List.mem_cons] at hw
    by_cases h : x.2 = w
    · subst w
      have empty : xs.filter (·.2 == x.2) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy he
        exact hd.1 (List.mem_map.mpr ⟨y,hy,beq_iff_eq.mp he⟩)
      exact ⟨x,by simp [empty]⟩
    · simpa [h] using ih hd.2 (hw.resolve_left (Ne.symm h))

theorem project (s : Bool) (i : I) (w : String) :
    (explain p s i w).map Prod.fst = analyze p i w := by
  have proj (r : Reading) (a : r ∈ analyze p i w) : (matching s w r).map Prod.fst = [r] := by
    rcases r with ⟨e,c,n⟩
    have hw : w ∈ (inflect s).outputs ⟨e,c,representative n⟩ :=
      (Nouns.reverse _ _ _).mpr ⟨n,represents n,((criteria _ _ _ _ _ _).mp a).1⟩
    obtain ⟨x,eq⟩ := filter_one _ _ (distinct s e c n) hw
    simp only [matching,eq,List.map_singleton]
  rw [explain,List.map_flatMap]
  revert proj
  induction analyze p i w with
  | nil => intro; rfl
  | cons a l ih =>
    intro proj
    simp only [List.flatMap_cons,proj a (by simp),List.singleton_append]
    rw [ih (fun r hr => proj r (by simp [hr]))]

theorem bound (s : Bool) (i : I) (w : String) :
    (explain p s i w).length = (analyze p i w).length ∧ (explain p s i w).length ≤ 6 := by
  have e := congrArg List.length (project p s i w)
  rw [List.length_map] at e
  exact ⟨e,by rw [e]; exact (limited p i w).2⟩

end Panini.Whole.Lexical
