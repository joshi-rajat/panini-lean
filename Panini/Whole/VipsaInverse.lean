import Panini.Whole.VipsaCut

/-!
# Determine all clause readings from text and referent evidence

The input gives neither the stem, predicate choice, pitch track
nor word boundaries. Try exactly one cut per key at the first
target. A successful test must still check both copies.
-/

namespace Panini.Whole.Vipsa
open Batch Certified Integration Nominal
open B183 (Contour)
open Near (Soft first)

def check (x : Scene) (w s : String) (k : Key) :=
  let f : Repetition.Form := {key := s,ending := ["su"]}
  accepts x k f [] (Echo.pair f) && k.relation == .quality &&
    !(Grammar.Phonemes.readIAST s).isEmpty &&
    (first s).isSome && (first k.predicate).isSome &&
    (Retroflex.base? s).any fun b =>
      (Retroflex.base? k.predicate).any fun d => w == display b d

theorem available (x : Scene) (s : String) :
    (Grammar.Phonemes.readIAST s) ≠ [] ↔ ∃ ts, Aligned ⟨x,s,ts⟩ := by
  constructor
  · intro h
    obtain ⟨z,a⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨List.replicate (B132.nuclei (Grammar.Phonemes.slp z)) .anudatta,
      z,(Grammar.Phonemes.mem_readIAST ..).mp a,List.length_replicate.symm⟩
  · rintro ⟨_,z,p,_⟩
    exact List.ne_nil_of_mem ((Grammar.Phonemes.mem_readIAST ..).mpr p)

theorem checked (x : Scene) (w s : String) (k : Key) :
    check x w s k = true ↔ ∃ ts, Expresses ⟨x,s,ts⟩ k w := by
  have j (r : Option String) (p : String → Bool) :
      r.any p = true ↔ ∃ b, r = some b ∧ p b = true := by
    cases r <;> simp
  simp only [check,Bool.and_eq_true,accepted,withDegree,List.nil_append,and_true,
    beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff,available x,j,parse_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,ts,c⟩,d⟩,f⟩,u,p,v,q,r⟩
    exact ⟨ts,⟨a,b,c,d,f⟩,u,v,p,q,r⟩
  · rintro ⟨ts,⟨a,b,c,d,f⟩,u,v,p,q,r⟩
    exact ⟨⟨⟨⟨⟨a,b⟩,ts,c⟩,d⟩,f⟩,u,p,v,q,r⟩

def keys (x : Scene) (w : String) :=
  (pivot x).filter fun k => check x w (restore w k.predicate) k

def parse (x : Scene) (w : String) :=
  (keys x w).map fun k => (k,restore w k.predicate)

theorem budget (x : Scene) (w : String) :
    (parse x w).Nodup ∧ (parse x w).length ≤ (pivot x).length := by
  constructor
  · have p : (keys x w).Nodup := (distinct x).filter _
    apply List.Pairwise.map _ _ p
    exact fun i j h e => h (Prod.mk.inj e).1
  · rw [parse,List.length_map]
    exact List.length_filter_le ..

theorem inverse (a : Bool) (x : Scene) (w s : String) (k : Key) :
    (k,s) ∈ parse x w ↔
      ∃ ts t, (t,w) ∈ run a ⟨x,s,ts⟩ ∧ t.key = k := by
  simp only [parse,keys,List.mem_map,List.mem_filter,Prod.mk.injEq,checked,language]
  constructor
  · rintro ⟨_,⟨_,j⟩,rfl,rfl⟩
    exact j
  · rintro ⟨ts,h⟩
    have f := fixed h
    change restore w k.predicate = s at f
    exact ⟨k,⟨necessary h.1.1,by rw [f]; exact ⟨ts,h⟩⟩,rfl,f⟩

end Panini.Whole.Vipsa
