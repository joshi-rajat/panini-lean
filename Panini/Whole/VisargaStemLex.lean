import Panini.Whole.Nominal

/-!
# Ordinary short-a nouns with lexical visarga

A writing convention for a supplied stem. We allow ḥ after a vowel
letter before k or p (including the spellings kh and ph). No claim
about how the lexical ḥ arose, or about the lexical status of a
candidate. Check each site, even when the stem contains several.
-/

namespace Panini.Whole.VisargaStem
open Integration

def vowels := "aāiīuūṛṝḷeo".toList
def stops := ['k','p']

def fits (prev : Option Char) (r : List Char) :=
  prev.any vowels.contains && r.head?.any stops.contains

def check (prev : Option Char) : List Char → Bool
  | [] => true
  | c :: cs =>
    (if c == 'ḥ' then fits prev cs else Retroflex.iast c) && check (some c) cs

def Letters (xs : List Char) :=
  ∀ c ∈ xs, c = 'ḥ' ∨ c ∈ Retroflex.alphabet

def Sites (prev : Option Char) (xs : List Char) :=
  ∀ l r, xs = l ++ 'ḥ' :: r → fits (l.getLast?.or prev) r = true

theorem sites_cons (x : Char) (xs : List Char) (p : Option Char) :
    Sites p (x::xs) ↔ (x = 'ḥ' → fits p xs = true) ∧ Sites (some x) xs := by
  constructor
  · intro k
    constructor
    · rintro rfl
      exact k [] xs rfl
    · intro l r e
      have w := k (x::l) r (by rw [e]; rfl)
      cases l <;> simp [List.getLast?_cons] at w ⊢
      all_goals exact w
  · rintro ⟨h,t⟩ (_|⟨y,l⟩) r e
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact h rfl
    · obtain ⟨rfl,f⟩ := List.cons.inj e
      have w := t l r f
      cases l <;> simp [List.getLast?_cons] at w ⊢
      all_goals exact w

theorem all_sites (p : Option Char) (xs : List Char) :
    check p xs = true ↔ Letters xs ∧ Sites p xs := by
  induction xs generalizing p with
  | nil => simp [check,Letters,Sites]
  | cons x xs ih =>
    rw [check,Bool.and_eq_true,ih,sites_cons]
    by_cases e : x = 'ḥ'
    · simp [e,Letters,and_assoc,and_left_comm]
    · simp [e,Letters,Retroflex.iast,and_assoc]

def Base (s b : String) :=
  s.data = b.data ++ ['a'] ∧ b.data ≠ [] ∧ Letters b.data ∧ Sites none b.data

def read (s : String) : Option String :=
  match s.data.reverse with
  | 'a' :: cs => if cs.isEmpty || !check none cs.reverse then none else some ⟨cs.reverse⟩
  | _ => none

theorem reads (s b : String) : read s = some b ↔ Base s b := by
  constructor
  · intro h
    unfold read at h
    split at h
    · rename_i cs e
      split at h
      · contradiction
      · rename_i j
        cases h
        simp at j
        refine ⟨?_,by simp [j.1],(all_sites ..).mp j.2⟩
        simpa using congrArg List.reverse e
    · contradiction
  · rintro ⟨e,f,t⟩
    simp [read,e,f,(all_sites ..).mpr t]


theorem no_site (xs : List Char) (h : 'ḥ' ∉ xs) (p : Option Char) : Sites p xs := by
  intro l r k
  exact False.elim (h (by simp [k]))

theorem ordinary (s b : String) :
    Nominal.BaseOf s b ↔ Base s b ∧ 'ḥ' ∉ s.data := by
  constructor
  · rintro ⟨e,j,g⟩
    have f : 'ḥ' ∉ b.data := fun v => (by decide : 'ḥ' ∉ Retroflex.alphabet) (g _ v)
    exact ⟨⟨e,j,fun c k => .inr (g c k),no_site _ f _⟩,by simp [e,f]⟩
  · rintro ⟨⟨e,j,g,_⟩,f⟩
    refine ⟨e,j,fun c k => ?_⟩
    rcases g c k with rfl|a
    · exact False.elim (f (by simp [e,k]))
    · exact a

theorem unchanged (s : String) (u : 'ḥ' ∉ s.data) : read s = Retroflex.base? s := by
  apply Option.ext
  intro b
  simp [Option.mem_def,reads,Nominal.parse_iff,ordinary,u]

/-- The scan uses the full lexical base. Visarga is opaque under this
projection. A trigger to its right may still reach the added nasal. -/
theorem reset (a b : String) :
    Nominal.scan (a ++ "ḥ" ++ b) = Nominal.scan b := by
  have j := Retroflex.reset a.data b.data 'ḥ' (by decide) (by decide)
  have h : (a ++ "ḥ" ++ b).data = a.data ++ 'ḥ' :: b.data := by
    simp [String.data_append, show "ḥ".data = ['ḥ'] from rfl]
  unfold Nominal.scan
  rw [← h] at j
  rw [j]

theorem controls :
    read "duḥkha" = some "duḥkh" ∧ read "aḥpaḥka" = some "aḥpaḥk" ∧
    read "ḥkha" = none ∧ read "daḥra" = none ∧ read "adḥka" = none ∧
    read "aḥa" = none ∧ read "aḥpḥka" = none ∧ read "a!ḥka" = none ∧
    Nominal.scan "rāḥkh" = false ∧ Nominal.scan "rāḥkhr" = true := by
  decide +kernel

end Panini.Whole.VisargaStem
