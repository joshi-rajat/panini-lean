import Panini.Whole.Stack

/-!
# Every licensed bracketing, with no reordering or loss of tokens

The reference condition is a property of the finished forest alone.
It neither mentions the parser stack nor quantifies over machine runs.
The reverse proof constructs a run by induction over the proposed trees.
-/

namespace Panini.Whole.Nested
open Integration

def flatten (fs : Forest) := fs.flatMap Tree.tokens

def Valid (u : Context) (fs : Forest) := ∀ t ∈ fs, Licensed u t

def Spans (u : Context) (xs : List Token) (fs : Forest) :=
  flatten fs = xs ∧ Valid u fs

def tape : State → List Token
  | .active st xs => flatten st.reverse ++ xs
  | .done fs => flatten fs

def Sound (u : Context) : State → Prop
  | .active st _ => Valid u st
  | .done fs => Valid u fs

theorem preserve {u : Context} {s r t} (h : Step u s r t) :
    tape t = tape s ∧ (Sound u s → Sound u t) := by
  cases h with
  | shift st xs v =>
    simp [tape,flatten,Tree.tokens,Sound,Valid,Licensed.leaf]
  | close st => simp [tape,Sound,Valid]
  | reduce st xs a b m =>
    simp [tape,flatten,Tree.tokens,Sound,Valid]
    exact fun p q h => ⟨.node q p m,h⟩

theorem invariant {u : Context} {s t tr} (p : (rules u).Prefix s tr t) :
    tape t = tape s ∧ (Sound u s → Sound u t) := by
  induction p with
  | nil => exact ⟨rfl,id⟩
  | cons h _ ih =>
    obtain ⟨e,g⟩ := preserve h
    exact ⟨ih.1.trans e,ih.2 ∘ g⟩

theorem sound {u : Context} {xs tr fs}
    (h : (rules u).Complete (.active [] xs) tr (.done fs)) : Spans u xs fs := by
  have p := invariant h.ends.1
  exact ⟨p.1,p.2 (by simp [Sound,Valid])⟩

theorem trans {u : Context} {s t v : State} {a b : Trace}
    (h : (rules u).Prefix s a t) (k : (rules u).Prefix t b v) :
    (rules u).Prefix s (a ++ b) v := by
  induction h with
  | nil => exact k
  | cons m _ ih => exact .cons m (ih k)

theorem singleton {u : Context} {s r t} (h : Step u s r t) :
    (rules u).Prefix s [(r,t)] t := .cons h .nil

theorem assemble {u : Context} {t : Tree} (p : Licensed u t) (st : Forest) (xs : List Token) :
    ∃ tr, (rules u).Prefix (.active st (t.tokens ++ xs)) tr (.active (t :: st) xs) := by
  induction p generalizing st xs with
  | leaf v => exact ⟨_,singleton (.shift st xs v)⟩
  | @node a b _ _ m l r =>
    obtain ⟨_,i⟩ := l st (b.tokens ++ xs)
    obtain ⟨_,j⟩ := r (a :: st) xs
    rw [Tree.tokens,List.append_assoc]
    exact ⟨_,trans i (trans j (singleton (.reduce st xs a b m)))⟩

theorem assemble_all {u : Context} (fs st : Forest) (v : Valid u fs) :
    ∃ tr, (rules u).Prefix (.active st (flatten fs)) tr (.active (fs.reverse ++ st) []) := by
  induction fs generalizing st with
  | nil => exact ⟨[],.nil⟩
  | cons a fs ih =>
    have h := v a List.mem_cons_self
    obtain ⟨_,p⟩ := assemble h st (flatten fs)
    obtain ⟨_,q⟩ := ih (a :: st) (fun b m => v b (List.mem_cons_of_mem _ m))
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨_,trans p q⟩

theorem complete {u : Context} {xs fs} (h : Spans u xs fs) :
    ∃ tr, (rules u).Complete (.active [] xs) tr (.done fs) := by
  obtain ⟨_,p⟩ := assemble_all fs [] h.2
  rw [h.1,List.append_nil] at p
  have c := singleton (u := u) (.close fs.reverse)
  rw [List.reverse_reverse] at c
  exact ⟨_,(trans p c).append (.done trivial)⟩

def parses (u : Context) (xs : List Token) :=
  (Engine.runs (parser u) (.active [] xs)).filterMap fun p =>
    match p.2 with
    | .active .. => none
    | .done fs => some (p.1,fs)

theorem runs_iff (u : Context) (xs : List Token) (tr : Trace) (fs : Forest) :
    (tr,fs) ∈ parses u xs ↔ (rules u).Complete (.active [] xs) tr (.done fs) := by
  rw [parses,List.mem_filterMap,← (implements u).exact_runs]
  constructor
  · rintro ⟨⟨a,s⟩,p,e⟩
    cases s with
    | active st rest => contradiction
    | done zs =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact p
  · exact fun p => ⟨_,p,rfl⟩

-- connects: Panini.Whole.Stack | Panini.Whole.Nested | all_forests | A list of trees is reached precisely if its original tokens in order give the input and every internal node has the required case and meaning.
theorem all_forests (u : Context) (xs : List Token) (fs : Forest) :
    (∃ tr, (tr,fs) ∈ parses u xs) ↔ Spans u xs fs := by
  simp only [runs_iff]
  exact ⟨fun ⟨_,p⟩ => sound p,complete⟩

end Panini.Whole.Nested
