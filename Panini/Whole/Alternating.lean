import Panini.Whole.An
import Panini.Derivation.StemAlternation

/-!
# Six alternating n-stems with an independent check on hidden n

Carry an actual StemAlternation trace. Check the boundary pieces, not
just the word at the end. For the ordinary -an windows the verifier
also requires the separate visibility derivation. The context is that of
StemAlternation (six masculine entries, no address).
-/

namespace Panini.Whole.Alternating
open Batch Integration Derivation.StemAlternation
open B063 (Case Count)

def stem : Lexeme → String
  | .anStem .king => "rājan"
  | .anStem .dog => "śvan"
  | .anStem .youth => "yuvan"
  | .anStem .self => "ātman"
  | .inStem .road => "pathin"
  | .inStem .churn => "mathin"

def original (r : Lexeme) (c : Case) (n : Count) (t : Trace) :=
  let w := merge t.graded.data
  let pre := boundary c n w
  t.source = r ∧ t.grammaticalCase = c ∧ t.number = n ∧ t.citation = B063.sup c n ∧
    t.chosen ∈ bases c n r ∧ t.graded ∈ grade c n t.chosen ∧
    t.left = palatal pre ∧
    t.right = (if t.citation = "sup" then locativeEnding pre else residue t.citation w) ∧
    Nominal.AtPause (iast (t.left ++ t.right)) t.surface

theorem history_iff (r : Lexeme) (c : Case) (n : Count) (t : Trace) :
    t ∈ derive r c n ↔ original r c n t := by
  simp only [derive,List.mem_flatMap,finish,List.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,w,hw,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,hx,hy,rfl,rfl,(Nominal.edges_iff _ _).mp
      (by rw [Nominal.edges_agree]; exact hw)⟩
  · rcases t with ⟨_,_,_,_,x,y,_,_,w⟩
    simp only [original]
    rintro ⟨rfl,rfl,rfl,rfl,hx,hy,rfl,rfl,hw⟩
    rw [← Nominal.edges_iff,Nominal.edges_agree] at hw
    exact ⟨x,hx,y,hy,w,hw,rfl⟩

structure Input where
  entry : Lexeme
  cas : Case
  count : Nat
  deriving DecidableEq, Repr

def request (i : Input) : Panini.Whole.An.Request := ⟨stem i.entry,i.cas,i.count,false⟩

def relevant (r : Lexeme) (c : Case) (n : Count) :=
  match r with
  | .anStem _ => (Nominal.site c n).isSome
  | _ => false

-- connects: Panini.Derivation.StemAlternation | Panini.Whole.An | visibility | In 28 cells the independent derivation with visibility agrees with the six-stem analysis for every count in the selected column.
theorem visibility (s : Bool) (i : Input) (n : Count)
    (hn : Nominal.Numbered i.count n) (h : relevant i.entry i.cas n = true) :
    (Panini.Whole.An.grammar s).outputs (request i) = forms i.entry i.cas n := by
  rcases i with ⟨r,c,k⟩
  cases r with
  | inStem => contradiction
  | anStem a =>
    have num := (Nominal.column _ _).mpr hn
    change NumberCase.number? k = some n at num
    simp only [Pass.outputs,Panini.Whole.An.grammar,Panini.Whole.An.derive,request,
      Panini.Whole.An.choose_eq,num,(Panini.Whole.An.paused _ _).1]
    cases c <;> cases n <;> first | contradiction | (cases a <;> rfl)

def check (s : Bool) (i : Input) (t : Trace) : Bool :=
  if relevant i.entry i.cas t.number then
    ((Panini.Whole.An.grammar s).outputs (request i)).contains t.surface
  else true

theorem accepts (s : Bool) (i : Input) (n : Count) (hn : Nominal.Numbered i.count n)
    (t : Trace) (ht : t ∈ derive i.entry i.cas n) : check s i t = true := by
  rw [check,(history _ _ _ _ ht).2.2.1]
  split
  · rename_i h
    rw [visibility s i n hn h,List.contains_iff]
    exact List.mem_map_of_mem ht
  · rfl

def compute (s : Bool) (i : Input) :=
  (NumberCase.number? i.count).toList.flatMap fun n =>
    ((derive i.entry i.cas n).filter (check s i)).map fun t => (t,t.surface)

theorem computed (s : Bool) (i : Input) (n : Count) (hn : Nominal.Numbered i.count n) :
    compute s i = (derive i.entry i.cas n).map fun t => (t,t.surface) := by
  simp [compute,(Nominal.column _ _).mpr hn,List.filter_eq_self.mpr (accepts s i n hn)]

theorem exact (s : Bool) (i : Input) (t : Trace) (w : String) :
    (t,w) ∈ compute s i ↔ ∃ n, Nominal.Numbered i.count n ∧
      original i.entry i.cas n t ∧ w = t.surface := by
  cases h : NumberCase.number? i.count with
  | none => simp [compute,← Nominal.column,h]
  | some n =>
    rw [computed s i n ((Nominal.column _ _).mp h)]
    simp [← Nominal.column,h,← history_iff,eq_comm (a := w)]
    constructor
    · rintro ⟨_,h,rfl,k⟩
      exact ⟨h,k⟩
    · rintro ⟨h,k⟩
      exact ⟨t,h,rfl,k⟩


theorem has_number (k : Nat) : 0 < k ↔ ∃ n, Nominal.Numbered k n := by
  have h := (NumberCase.count_iff k).1
  simp only [← Nominal.column]
  cases e : NumberCase.number? k <;> simp_all <;> omega

theorem exists_form (r : Lexeme) (c : Case) (n : Count) :
    ∃ t, original r c n t := by
  have pos : 0 < (forms r c n).length := by rw [form_count]; split <;> decide
  rw [forms,List.length_map,List.length_pos_iff] at pos
  simp only [← history_iff]
  exact List.exists_mem_of_ne_nil _ pos

def grammar (s : Bool) : Pass Input Trace String where
  accepts i := 0 < i.count
  allows i t w := ∃ n, Nominal.Numbered i.count n ∧ original i.entry i.cas n t ∧ w = t.surface
  run := compute s
  checked := exact s
  progress i := by
    rw [has_number]
    constructor
    · rintro ⟨n,h⟩
      obtain ⟨t,k⟩ := exists_form i.entry i.cas n
      exact ⟨t,_,n,h,k,rfl⟩
    · rintro ⟨_,_,n,h,_⟩
      exact ⟨n,h⟩

theorem outputs (s : Bool) (i : Input) (n : Count) (hn : Nominal.Numbered i.count n) :
    (grammar s).outputs i = forms i.entry i.cas n := by
  change (compute s i).map Prod.snd = _
  rw [computed s i n hn]
  simp [forms,Function.comp_def]

theorem inverse (s : Bool) (i : Input) (w : String) :
    w ∈ (grammar s).outputs i ↔ ∃ n, Nominal.Numbered i.count n ∧
      (i.cas,n) ∈ analyse i.entry w := by
  rw [Pass.realizes]
  simp only [grammar,← history_iff,analyse_iff]
  constructor
  · rintro ⟨t,n,h,k,rfl⟩
    exact ⟨n,h,t,k,rfl⟩
  · rintro ⟨n,h,t,k,rfl⟩
    exact ⟨t,n,h,k,rfl⟩

theorem controls :
    (grammar true).outputs ⟨.anStem .king,.loc,1⟩ = ["rājñi","rājani"] ∧
    (grammar true).outputs ⟨.anStem .self,.instr,10⟩ = ["ātmabhiḥ"] ∧
    (grammar false).outputs ⟨.inStem .road,.loc,10⟩ = ["pathiṣu"] ∧
    (grammar false).outputs ⟨.anStem .dog,.nom,0⟩ = [] := by decide +kernel

end Panini.Whole.Alternating
