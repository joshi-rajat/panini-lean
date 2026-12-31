import Panini.Whole.Context

/-!
# Complete analysis without a supplied stem or gender

The open class of ordinary short-a nouns has infinitely many possible
prefixes. Every ending in these two paradigms contains one to six
characters in the project's precomposed alphabet. Thus six cuts suffice
even for arbitrarily long input. Add the six alternating entries and
retain every compatible reading. No dictionary claim about the proposed
ordinary stems is made.
-/

namespace Panini.Whole.Unknown
open Nouns Batch Integration Grammar
open B063 (Case Count)
open Paradigm (Cell Gender)
open Derivation.StemAlternation (Lexeme)

def widths : List Nat := [1,2,3,4,5,6]

theorem width (g : Gender) (live : Bool) (c : Case) (n : Count) :
    ∀ t ∈ Paradigm.tails g live c n, t.data.length ∈ widths := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

def restore (w : String) (k : Nat) :=
  String.mk (w.data.take (w.data.length - k) ++ ['a'])

theorem restores {s b : String} (h : Retroflex.base? s = some b) (t : String) :
    restore (b ++ t) t.data.length = s := by
  simp [restore,String.data_append,List.take_left,← (Retroflex.accepted_iff.mp h).1]

def six : List Lexeme := [.anStem .king,.anStem .dog,.anStem .youth,.anStem .self,
  .inStem .road,.inStem .churn]

def candidates (w : String) :=
  (widths.flatMap (fun k => [Entry.ordinary (restore w k) .masc,
    .ordinary (restore w k) .neuter])) ++ six.map Entry.alternating

theorem budget (w : String) : (candidates w).length = 18 := by rfl

-- connects: Panini.Grammar.Paradigm | Panini.Derivation.StemAlternation | recall | Eighteen probes suffice to cover every compatible entry without a stem, gender or bound on the word length.
theorem recall (e : Entry) (w : String) (c : Case) (n : Count)
    (h : (c,n) ∈ analyze e w) : e ∈ candidates w := by
  cases e with
  | alternating r =>
    apply List.mem_append_right
    apply List.mem_map_of_mem
    cases r <;> rename_i a <;> cases a <;> decide
  | ordinary s g =>
    cases hb : Retroflex.base? s with
    | none => simp [analyze,Paradigm.analyze,hb] at h
    | some b =>
      simp only [analyze,Paradigm.analyze,hb,Paradigm.mem_search_iff,Paradigm.forms,
        List.mem_map] at h
      obtain ⟨t,ht,rfl⟩ := h
      apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨_,width _ _ _ _ _ ht,?_⟩
      rw [restores hb]
      cases g <;> simp

abbrev Reading := Entry × Cell

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::as => if a ∈ as then unique as else a :: unique as

@[simp] theorem mem_unique {α : Type} [DecidableEq α] (a : α) (l : List α) :
    a ∈ unique l ↔ a ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons b rest ih =>
    rw [unique]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun k => k.elim (fun e => e.symm ▸ h) id⟩
    · simp [ih]

theorem nodup {α : Type} [DecidableEq α] (l : List α) : (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons a rest ih =>
    rw [unique]
    split <;> simp_all

def fromList (entries : List Entry) (w : String) : List Reading :=
  unique (entries.flatMap fun e => (analyze e w).map (e,·))

def identify (w : String) := fromList (candidates w) w

theorem fromList_iff (entries : List Entry) (e : Entry) (cn : Cell) (w : String) :
    (e,cn) ∈ fromList entries w ↔ e ∈ entries ∧ cn ∈ analyze e w := by
  simp [fromList,List.mem_flatMap,List.mem_map]

theorem identify_iff (e : Entry) (c : Case) (n : Count) (w : String) :
    (e,c,n) ∈ identify w ↔ (c,n) ∈ analyze e w := by
  rw [identify,fromList_iff]
  exact ⟨And.right,fun h => ⟨recall e w c n h,h⟩⟩

def resolve {I : Type} (p : Construction I) (facts : I) (w : String) :=
  (identify w).filter fun r => (p.rows facts (Roles.nominalCount r.2.2)).contains r.2.1

theorem distinct {I : Type} (p : Construction I) (facts : I) (w : String) :
    (resolve p facts w).Nodup := (nodup _).filter _

-- connects: Panini.Whole.Context | Panini.Grammar.Paradigm | all_analyses | The inverse with unknown lexical entry recovers precisely the completed histories allowed by this construction, with no bound on the count.
theorem all_analyses {I : Type} (p : Construction I) (facts : I) (s : Bool)
    (w : String) (e : Entry) (c : Case) (n : Count) (k : Nat) :
    ((e,c,n) ∈ resolve p facts w ∧ Nominal.Numbered k n) ↔
      ∃ x h, (((c,n),x,h),w) ∈ (grammar p s).run ⟨facts,e,k⟩ := by
  rw [inverse,read_iff]
  simp [resolve,identify_iff,p.exactRows,and_comm]

end Panini.Whole.Unknown
