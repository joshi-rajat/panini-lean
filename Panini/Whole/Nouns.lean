import Panini.Whole.Alternating
import Panini.Whole.Alternatives

/-!
# A common noun interface for all seven case rows

Lexical type is supplied with the noun. It is kept even if a second
analysis would produce the same word. No lexical identity or ordinary
versus exceptional status is inferred by the spelling guard.
-/

namespace Panini.Whole.Nouns
open Grammar Batch Derivation
open B063 (Case Count)

inductive Entry where
  | ordinary (stem : String) (gender : Paradigm.Gender)
  | alternating (root : StemAlternation.Lexeme)
  deriving Repr, DecidableEq

def Entry.stem : Entry → String
  | .ordinary s _ => s
  | .alternating r => Alternating.stem r

def Entry.Available : Entry → Prop
  | .ordinary s _ => ∃ b, Nominal.BaseOf s b
  | .alternating _ => True

def Entry.check : Entry → Bool
  | .ordinary s _ => (Integration.Retroflex.base? s).isSome
  | .alternating _ => true

theorem available_iff (e : Entry) : e.check = true ↔ e.Available := by
  cases e <;> simp [Entry.check,Entry.Available,← Nominal.parse_iff,Option.isSome_iff_exists]

def analyze (e : Entry) (w : String) : List Paradigm.Cell :=
  match e with
  | .ordinary stem g => Paradigm.analyze stem g w
  | .alternating r => StemAlternation.analyse r w

structure Request where
  entry : Entry
  cas : Case
  count : Nat
  deriving Repr, DecidableEq

abbrev History := Nominal.History ⊕ StemAlternation.Trace

def run (s : Bool) (x : Request) : List (History × String) :=
  match x.entry with
  | .ordinary stem g =>
    ((Nominal.grammar s).run ⟨stem,g,x.cas,x.count⟩).map fun e => (.inl e.1,e.2)
  | .alternating root =>
    ((Alternating.grammar s).run ⟨root,x.cas,x.count⟩).map fun e => (.inr e.1,e.2)

def Legal (x : Request) (h : History) (w : String) :=
  match x.entry,h with
  | .ordinary stem g,.inl t => Nominal.Licenses ⟨stem,g,x.cas,x.count⟩ t w
  | .alternating r,.inr t =>
    ∃ n, Nominal.Numbered x.count n ∧ Alternating.original r x.cas n t ∧ w = t.surface
  | _,_ => False

theorem exact (s : Bool) (x : Request) (h : History) (w : String) :
    (h,w) ∈ run s x ↔ Legal x h w := by
  rcases x with ⟨e,c,k⟩
  cases e <;> cases h <;>
    simp [run,Legal,List.mem_map,Prod.exists,Pass.checked] <;> rfl

def inflect (s : Bool) : Pass Request History String where
  accepts x := x.entry.Available ∧ 0 < x.count
  allows := Legal
  run := run s
  checked := exact s
  progress x := by
    rcases x with ⟨e,c,k⟩
    cases e with
    | ordinary stem g =>
      have h := (Nominal.grammar s).progress ⟨stem,g,c,k⟩
      constructor
      · intro a
        obtain ⟨t,w,h⟩ := h.mp a
        exact ⟨.inl t,w,h⟩
      · rintro ⟨t,w,h'⟩
        cases t with
        | inl t => exact h.mpr ⟨t,w,h'⟩
        | inr => contradiction
    | alternating r =>
      have h := (Alternating.grammar s).progress ⟨r,c,k⟩
      constructor
      · rintro ⟨_,a⟩
        obtain ⟨t,w,h⟩ := h.mp a
        exact ⟨.inr t,w,h⟩
      · rintro ⟨t,w,h'⟩
        cases t with
        | inl => contradiction
        | inr t => exact ⟨trivial,h.mpr ⟨t,w,h'⟩⟩

-- connects: Panini.Whole.Alternating | Panini.Whole.Nominal | reverse | Recover the case and number of every generated word in either family, for all lexical entries and arbitrary natural counts.
theorem reverse (s : Bool) (x : Request) (w : String) :
    w ∈ (inflect s).outputs x ↔ ∃ n, Nominal.Numbered x.count n ∧
      (x.cas,n) ∈ analyze x.entry w := by
  rcases x with ⟨e,c,k⟩
  cases e with
  | ordinary stem g =>
    have h := (Nominal.words s ⟨stem,g,c,k⟩ w).trans (Nominal.inverse _ _)
    simpa only [Pass.outputs,inflect,run,List.map_map,Function.comp_def,analyze] using h
  | alternating r =>
    have h := Alternating.inverse s ⟨r,c,k⟩ w
    simpa only [Pass.outputs,inflect,run,List.map_map,Function.comp_def,analyze] using h

end Panini.Whole.Nouns
