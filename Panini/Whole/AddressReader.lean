import Panini.Whole.AddressAccent
import Panini.Whole.Unknown

/-!
# Recovering the addressee's stem spelling and number

For an ordinary masculine short-a address at pause the last character
identifies the grammatical number. The underlying SLP1 reading need
not be unique. Enumerate every reading of the reconstructed base.
-/

namespace Panini.Whole.Address
open Batch Certified Cases
open B063 (Count Case)
open CaseAssignment (Graph Query Reads)
open Genitives (Act Addressee)
open Grammar.Phonemes

def column (w : String) : Option Count :=
  match w.data.getLast? with
  | some 'a' => some .sg
  | some 'u' => some .du
  | some 'ḥ' => some .pl
  | _ => none

def root (w : String) (n : Count) :=
  String.mk (w.data.take (w.data.length - (ending n).data.length))

theorem recover (b : String) (n : Count) :
    column (b ++ ending n) = some n ∧ root (b ++ ending n) n = b := by
  constructor
  · cases n <;> simp [column,ending,String.data_append,List.getLast?_append] <;> rfl
  · simp [root,String.data_append,List.take_left]

theorem spelling_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ b n, Ready x b n ∧ w = b ++ ending n := by
  rw [Pass.realizes]
  exact ⟨fun ⟨_,b,n,h,_,v⟩ => ⟨b,n,h,v⟩,fun ⟨b,n,h,v⟩ => ⟨_,b,n,h,rfl,v⟩⟩

theorem determined {x : Input} {w : String} (p : w ∈ grammar.outputs x) :
    ∃ n, column w = some n ∧ Nominal.Numbered x.count n ∧
      Unknown.restore w (ending n).data.length = x.stem := by
  obtain ⟨b,n,⟨⟨_,h⟩,k,_⟩,rfl⟩ := (spelling_iff x w).mp p
  exact ⟨n,(recover b n).1,k,Unknown.restores ((Nominal.parse_iff ..).mpr h) _⟩

theorem same_stem {x y : Input} {w : String}
    (p : w ∈ grammar.outputs x) (q : w ∈ grammar.outputs y) :
    x.stem = y.stem ∧
      ∃ n, Nominal.Numbered x.count n ∧ Nominal.Numbered y.count n := by
  obtain ⟨n,j,k,h⟩ := determined p
  obtain ⟨m,u,v,g⟩ := determined q
  obtain rfl := Option.some.inj (j.symm.trans u)
  exact ⟨h.symm.trans g,_,k,v⟩

def decode (w : String) : List (String × String × Count) :=
  (column w).toList.flatMap fun n =>
    let b := root w n
    let s := b ++ "a"
    if w = b ++ ending n ∧ Integration.Retroflex.base? s = some b then
      (iastToSLP b).map fun c => (c,s,n)
    else []

theorem analyze (w c s : String) (n : Count) :
    (c,s,n) ∈ decode w ↔ ∃ b, Citation.Valid ⟨c,s,.masc⟩ b ∧ w = b ++ ending n := by
  simp only [decode,List.mem_flatMap,Option.mem_toList,Option.mem_def]
  constructor
  · rintro ⟨m,_,j⟩
    split at j
    · rename_i h
      obtain ⟨_,k,rfl,rfl,rfl⟩ := List.mem_map.mp j
      exact ⟨_,⟨(conversions_agree ..).mp k,(Nominal.parse_iff ..).mp h.2⟩,h.1⟩
    · contradiction
  · rintro ⟨b,⟨k,t⟩,rfl⟩
    have d : s = b ++ "a" := String.ext t.1
    refine ⟨n,(recover b n).1,?_⟩
    rw [(recover b n).2,← d,if_pos ⟨rfl,(Nominal.parse_iff ..).mpr t⟩]
    exact List.mem_map.mpr ⟨c,(conversions_agree ..).mpr k,rfl⟩

-- connects: Panini.Whole.AddressWord | Panini.Grammar.Phonemes | inverse | Invert the address spelling and recover all SLP1 readings with their common stem spelling and grammatical number.
theorem inverse (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Addressee x.acts ∧
      ∃ n, Nominal.Numbered x.count n ∧ (x.code,x.stem,n) ∈ decode w := by
  simp only [spelling_iff,analyze,Ready,lexeme]
  exact ⟨fun ⟨b,n,⟨m,k,h⟩,d⟩ => ⟨h,n,k,b,m,d⟩,
    fun ⟨h,n,k,b,m,d⟩ => ⟨b,n,⟨m,k,h⟩,d⟩⟩

end Panini.Whole.Address
