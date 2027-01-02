import Panini.Whole.VowelEdge

/-!
# How many ordinary vowel pairs can a single resolved span conceal?

Take an unprotected ordinary word ending (no exceptional lexical,
grammatical or Vedic tags), a different word starting with a vowel,
and the default shortening options. The input supplies no further
initial or trailing material. We compare the full replaced span as
a list of phones with quantity. A diphthong is one phone. The span
boundaries are given. There is no claim that every vowel pair is an
attested two-word expression, or that the model includes later sounds.
-/
namespace Panini.Whole.VowelReader
open Initial (Vowel)
open WordContact (Phrase oral)
open Batch.B126 (Phone Form)

abbrev Pair := Vowel × Vowel
def vowels : List Vowel := [.a,.«ā»,.i,.«ī»,.u,.«ū»,.«ṛ»,.«ṝ»,.«ḷ»,.e,.o,.ai,.au]
def pairs := vowels.flatMap fun x => vowels.map fun z => (x,z)

def lexical : Vowel → Pragrhya.Phone
  | .«ā» => .longA | .«ī» => .longI | .«ū» => .longU | .«ṝ» => .longR
  | x => .listed x.base

def request (p : Pair) : VowelEdge.Input :=
  ⟨.word [] (lexical p.1) {},.other p.2 [] false,{}⟩

theorem exhausts (p : Pair) : p ∈ pairs := by
  have a (x : Vowel) : x ∈ vowels := by cases x <;> decide
  exact List.mem_flatMap.mpr ⟨p.1,a _,List.mem_map.mpr ⟨p.2,a _,rfl⟩⟩

/-- A second description as a small table with one regular span and
possibly one further spelling. Here the homogeneity of ṛ, ṝ and ḷ
is explicit. -/
def family : Vowel → Nat
  | .a | .«ā» => 0
  | .i | .«ī» => 1
  | .u | .«ū» => 2
  | .«ṛ» | .«ṝ» | .«ḷ» => 3
  | _ => 4

def strong : Vowel → Form
  | .a | .«ā» => [.aa]
  | .i | .«ī» => [.p .e]
  | .u | .«ū» => [.p .o]
  | .«ṛ» | .«ṝ» => [.p .a,.p .r]
  | .«ḷ» => [.p .a,.p .l]
  | .e | .ai => [.p .ai]
  | .o | .au => [.p .au]

def regular (x z : Vowel) : Form :=
  let y := TimedIk.actual z
  match x with
  | .a | .«ā» => strong z
  | .i | .«ī» => if family z = 1 then [.ii] else [.p .y,y]
  | .u | .«ū» => if family z = 2 then [.uu] else [.p .v,y]
  | .«ṛ» | .«ṝ» => if family z = 3 then [.rr] else [.p .r,y]
  | .«ḷ» => if family z = 3 then [.rr] else [.p .l,y]
  | .e => if z = .a then [.p .e] else [.p .a,.p .y,y]
  | .o => if z = .a then [.p .o] else [.p .a,.p .v,y]
  | .ai => [.aa,.p .y,y]
  | .au => [.aa,.p .v,y]

def table (p : Pair) : List Form :=
  let x := p.1
  let z := p.2
  let optional := family x < 4 ∧ ((0 < family x ∧ family x ≠ family z) ∨ z = .«ṛ» ∨ z = .«ḷ»)
  regular x z :: (if optional then [[.p x.base,TimedIk.actual z]] else [])

def compares (x z : Vowel) :=
  VowelEdge.outputs (request (x,z)) == (table (x,z)).map (List.map oral)

set_option maxHeartbeats 4000000 in
private theorem row (x : Vowel) : vowels.all (compares x) = true := by
  cases x <;> decide +kernel

theorem agrees (p : Pair) :
    VowelEdge.outputs (request p) = (table p).map (List.map oral) := by
  rcases p with ⟨x,z⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp (row x) z (by cases z <;> decide))

def interpret (ys : Phrase) := pairs.filter fun p => ((table p).map (List.map oral)).contains ys

-- connects: Panini.Whole.VowelEdge | Panini.Whole.VowelShort | inverse | Recover the possible original vowels while accounting for all licensed shortening options.
theorem inverse (ys : Phrase) (p : Pair) :
    p ∈ interpret ys ↔ ∃ t, VowelEdge.Allows (request p) t ys := by
  rw [interpret,List.mem_filter,and_iff_right (exhausts p),List.contains_iff_mem,
    ← agrees,VowelEdge.outputs_iff]

theorem distinct (ys : Phrase) : (interpret ys).Nodup :=
  (show pairs.Nodup by decide +kernel).filter _

def spans := Unknown.unique (pairs.flatMap table)

theorem support (ys : Phrase) :
    interpret ys ≠ [] ↔ ∃ v ∈ spans, v.map oral = ys := by
  constructor
  · intro h
    obtain ⟨p,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨t,a⟩ := List.mem_filter.mp m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp a)
    exact ⟨v,(Unknown.mem_unique ..).mpr (List.mem_flatMap.mpr ⟨p,t,k⟩),rfl⟩
  · rintro ⟨v,m,rfl⟩
    obtain ⟨p,t,k⟩ := List.mem_flatMap.mp ((Unknown.mem_unique ..).mp m)
    exact List.ne_nil_of_mem (List.mem_filter.mpr
      ⟨t,List.contains_iff_mem.mpr (List.mem_map.mpr ⟨v,k,rfl⟩)⟩)

def isSharp (v : Form) :=
  let k := (interpret (v.map oral)).length
  decide (k ≤ 9) && (decide (k = 9) == decide (v = [.rr]))

set_option maxHeartbeats 3000000 in
theorem sizes : pairs.length = 169 ∧ (pairs.flatMap table).length = 253 ∧
    spans.length = 150 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem sharp : spans.all isSharp = true := by decide +kernel

theorem nine (ys : Phrase) :
    (interpret ys).length ≤ 9 ∧ ((interpret ys).length = 9 ↔ ys = [oral .rr]) := by
  by_cases h : interpret ys = []
  · have no : ys ≠ [oral .rr] := by
      rintro rfl
      exact (by decide +kernel : interpret [oral .rr] ≠ []) h
    simp [h,no]
  obtain ⟨v,m,rfl⟩ := (support ys).mp h
  have k := List.all_eq_true.mp sharp v m
  simp only [isSharp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at k
  refine ⟨k.1,k.2.trans ?_⟩
  cases v with
  | nil => simp
  | cons p u => simp [oral]

theorem liquids :
    let r : List Vowel := [.«ṛ»,.«ṝ»,.«ḷ»]
    interpret [oral .rr] = r.flatMap fun x => r.map fun z => (x,z) := by
  decide +kernel

end Panini.Whole.VowelReader
