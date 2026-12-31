import Panini.Whole.NearSource

/-!
# The obligatory repeat and its accent before segmental sandhi
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

open B183 (Tone Contour)

structure Input where
  source : Source
  intent : Nearness
  accents : Contour

def Head.vowels (h : Head) := if h = .upari then 3 else 2

def unit (i : Input) (h : Head) : Form := {key := h.key,tones := i.accents}

def valid (i : Input) (h : Head) (p : Echo.Pair) :=
  let f := unit i h
  (forms i.source).contains f.key &&
    i.accents.length == h.vowels &&
    Repetition.offer Repetition.closeBy Repetition.onceDoubled
      ⟨{form := f,near := i.intent},p.copies⟩ &&
    Echo.valid ⟨7,f,[]⟩ f p

def Close (i : Input) := i.intent = .temporal ∨ i.intent = .spatial

def Licensed (i : Input) (h : Head) :=
  Eligible i.source h ∧ i.accents.length = h.vowels ∧ Close i

theorem recognized (i : Input) (h : Head) (p : Echo.Pair) :
    valid i h p = true ↔ Licensed i h ∧ p = Echo.pair (unit i h) := by
  have keys : (unit i h).key = "upari" ∨ (unit i h).key = "adhi" ∨
      (unit i h).key = "adhas" := by cases h <;> simp [unit,Head.key]
  have known : (unit i h).key ∈ forms i.source ↔ Eligible i.source h := heads ..
  simp only [valid,Bool.and_eq_true,List.contains_iff_mem,known,beq_iff_eq,
    Repetition.exactProximity.iff_spec,Repetition.ProximitySpec,keys,true_and,
    Echo.accepted,Echo.presentation]
  simp [Echo.scope,Licensed,Close,and_assoc]
  intro _ _ _ b
  subst p
  exact (Repetition.repeat_iff ..).mp rfl

def inventory := [Head.upari,.adhi,.adhas]

def generate (i : Input) :=
  (inventory.map fun h => (h,Echo.pair (unit i h))).filter fun e => valid i e.1 e.2

theorem checked (i : Input) (h : Head) (p : Echo.Pair) :
    (h,p) ∈ generate i ↔ Licensed i h ∧ p = Echo.pair (unit i h) := by
  rw [generate,List.mem_filter,recognized]
  exact and_iff_right_of_imp fun k =>
    List.mem_map.mpr ⟨h,by cases h <;> decide,Prod.ext rfl k.2.symm⟩

def doubling : Pass Input Head Echo.Pair where
  accepts i := ∃ h, Licensed i h
  allows i h p := Licensed i h ∧ p = Echo.pair (unit i h)
  run := generate
  checked := checked
  progress _ := ⟨fun ⟨h,k⟩ => ⟨h,_,k,rfl⟩,fun ⟨h,_,k,_⟩ => ⟨h,k⟩⟩

theorem unique {i : Input} {h k : Head} (a : Licensed i h) (b : Licensed i k) : h = k := by
  have v := a.1
  have u := b.1
  cases e : i.source <;> simp only [e,Eligible] at v u
  · exact v.2.2.trans u.2.2.symm
  · exact v.2.2.trans u.2.2.symm
  · exact v.trans u.symm

theorem recover {i h p} (a : (h,p) ∈ generate i) :
    p.lower = List.replicate h.vowels .anudatta ∧
      p.copies.copies.map Repetition.Form.key = [h.key,h.key] := by
  obtain ⟨k,rfl⟩ := (checked ..).mp a
  simp [Echo.pair,unit,B183.nighata,k.2.1,Repetition.repeatForm]

end Panini.Whole.Near
