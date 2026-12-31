import Panini.Whole.Variants

/-!
# Number and the facts seen by the genitive construction

Lexical fact records, relation facts and residual demands in this
fragment contain no field for a dependent's number. The checked
dependency grammar therefore cannot tell the variants apart.
We still have to check the bank for each proposed lexical entry.
-/

namespace Panini.Whole.CompoundText
open Nested Batch
open B063 (Case Count)

theorem removed (t : Tree) : (forget t).tokens = t.tokens.map strip := by
  induction t with
  | leaf v => rfl
  | node a b l r => simp [forget,Tree.tokens,l,r]

theorem root_key (t : Tree) : (forget t).head = strip t.head := by
  induction t with
  | leaf v => rfl
  | node a b _ r => exact r

theorem ids (t : Tree) : (forget t).tokens.map Token.id = t.tokens.map Token.id := by
  rw [removed,List.map_map]
  rfl

theorem key_fields (t : Tree) :
    (forget t).head.id = t.head.id ∧ (forget t).head.unit = t.head.unit ∧
    (forget t).head.referent = t.head.referent := by
  rw [root_key]
  exact ⟨rfl,rfl,rfl⟩

theorem facts (t : Tree) : (forget t).facts = t.facts := by
  induction t with
  | leaf _ => rfl
  | node a b l r =>
    simp only [forget,Tree.facts,l,r,connection,root_key]
    rfl

theorem grammatically_same (u : Context) (t : Tree) :
    Licensed u (forget t) ↔ Licensed u t := by
  induction t with
  | leaf v => exact iff_of_true (.leaf _) (.leaf _)
  | node a b l r =>
    have h : Meaning u (.node (forget a) (forget b)) ↔ Meaning u (.node a b) := by
      change Meaning u (forget (.node a b)) ↔ _
      rw [Meaning,ids,facts]
      rfl
    rw [forget,children,children u a b,l,r]
    simp only [Permitted,h,root_key]
    rfl

theorem domain_unchanged (t : Tree) : Domain (forget t).tokens ↔ Domain t.tokens := by
  rw [Domain,Domain,ids,removed]
  simp [strip,setNumber]

theorem same_structure (u : Context) {a b : Tree} (e : forget a = forget b) :
    (Domain a.tokens ∧ Licensed u a ∧ Compound a) ↔
    (Domain b.tokens ∧ Licensed u b ∧ Compound b) := by
  have c (t : Tree) : Compound (forget t) ↔ Compound t := by
    cases t <;> simp [Compound,forget]
  rw [← domain_unchanged a,← grammatically_same u a,← c a,e,
    domain_unchanged,grammatically_same,c]

theorem same_frame (u : Context) (v : Use) {a b : Tree} (e : forget a = forget b) :
    frame u a v = frame u b v := by
  have q (t : Tree) : frame u (forget t) v = frame u t v := by
    cases v <;> simp only [frame,ids,root_key] <;> rfl
  rw [← q a,e,q]

theorem same_spelling {a b : Tree} (e : forget a = forget b) (l : Lexicon) :
    (flat l a).stem = (flat l b).stem := by
  have q (t : Tree) : (flat l (forget t)).stem = (flat l t).stem := by
    simp only [flat,collect,removed,List.flatMap_map]
    rfl
  rw [← q a,e,q]

theorem same_root {a b : Tree} (e : a ∈ variants true b) : a.head = b.head := by
  obtain ⟨p,q⟩ := (variants_iff ..).mp e
  exact (keeps ..).mp ⟨by rw [← root_key,p,root_key],q rfl⟩

def Available (b : Bank) (t : Tree) :=
  Known b t.tokens ∧ Vocabulary b.lexicon t.tokens

-- connects: Panini.Whole.Variants | Panini.Whole.Unpack | same_reading | For each parse, every change of nonfinal numbers preserving the lexical checks gives the same word with the same external use and case.
theorem same_reading {r : Resource} {w : String} {a b : Tree} {v : Use} {c : Case} {n : Count}
    (p : (b,v,c,n) ∈ parse r w) (m : a ∈ variants true b) :
    (a,v,c,n) ∈ parse r w ↔ Available r.bank a := by
  have e := ((variants_iff ..).mp m).1
  rw [parse_iff] at p ⊢
  obtain ⟨⟨_,_,k⟩,q,y,d,g,z⟩ := p
  refine ⟨fun h => ⟨h.1.1,h.1.2.1⟩,?_⟩
  rintro ⟨j,h⟩
  have eq : (flat r.bank.lexicon a).gender = (flat r.bank.lexicon b).gender :=
    congrArg r.bank.lexicon.gender (same_root m)
  unfold Allows
  simp only [same_frame r.context v e,same_spelling e,eq,same_root m]
  exact ⟨⟨j,h,(same_structure r.context e).mpr k⟩,q,y,d,g,z⟩

end Panini.Whole.CompoundText
