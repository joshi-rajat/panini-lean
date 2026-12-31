import Panini.Whole.VisargaStemContext
import Panini.Whole.NearExamples

/-!
# The proximity construction with the wider noun interface

Use the same repetition, assignment of the accusative and two
contact algorithms. Keep the full intermediate states so that
we can compare executions before and after enlarging the alphabet.
-/

namespace Panini.Whole.VisargaStem.Proximity
open Batch
open Near (Input Context Path Manner Mode Soft generate assemble unit modes)

def supplement : Construction (Bool × Echo.Pair) where
  rows i _ := (Near.row i.1 i.2).toList
  permits i _ c := i.1 = true ∧ i.2.occurrences[1]?.any (·.amredita) = true ∧ c = .acc
  exactRows i _ c := by
    simp only [Near.row,Option.mem_toList,Option.mem_def]
    rw [← and_assoc,← Bool.and_eq_true]
    split <;> rename_i h <;> simp [h,eq_comm (a := c)]

def dependent (x : Context) (p : Echo.Pair) : Nouns.Context (Bool × Echo.Pair) :=
  ⟨(x.supplement,p),x.noun,x.count⟩

def noun (s : Bool) (x : Context) (p : Echo.Pair) :=
  (derives supplement s (dependent x p)).map fun (t,w) => (t.2.2,w)

theorem asked (s : Bool) (x : Context) (p : Echo.Pair) :
    noun s x p = (Near.row x.supplement p).toList.flatMap fun c =>
      (inflect s).run (x.ask c) := by
  have zero (a : Integration.NumberCase.number? x.count = none) (c : B063.Case) :
      (inflect s).run (x.ask c) = [] := by
    have h : ¬ 0 < x.count := by
      intro j
      obtain ⟨n,b⟩ := (Alternating.has_number x.count).mp j
      have d := (Nominal.column ..).mpr b
      rw [a] at d
      contradiction
    apply Classical.byContradiction
    exact fun k => h ((((inflect s).productive (x.ask c)).mpr k).2)
  simp only [noun,derives,dependent,supplement,Nouns.Context.ask,Near.Context.ask]
  cases k : Integration.NumberCase.number? x.count with
  | none =>
    simp only [Option.toList_none,List.flatMap_nil,List.map_nil]
    cases Near.row x.supplement p with
    | none => rfl
    | some c =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      exact (zero k c).symm
  | some n =>
    simp [List.map_flatMap,List.map_map,Function.comp_def]

theorem selected {x : Context} {h p} (a : (h,p) ∈ generate x.particle)
    (s : Bool) (t : Nouns.History) (w : String) :
    (t,w) ∈ noun s x p ↔ x.supplement = true ∧ Legal (x.ask .acc) t w := by
  rw [asked]
  simp [List.mem_flatMap,Option.mem_toList,Option.mem_def,Near.row_iff a,Pass.checked,
    and_assoc,exists_and_left]
  intro _; rfl

def run (s : Bool) (x : Context) : List (Path × String) :=
  (generate x.particle).flatMap fun (h,p) =>
    (noun s x p).flatMap fun (t,w) =>
      (assemble x.manner h p w).map fun (v,z) => (⟨h,p,t,w,v⟩,z)

theorem preserved (s : Bool) (x : Context) (a : 'ḥ' ∉ x.noun.stem.data) :
    run s x = Near.run s x := by
  have e (p : Echo.Pair) : noun s x p = Near.nominal s x p := by
    rw [asked]
    have k (c : B063.Case) := agrees s (x.ask c) a
    simp only [Near.nominal,k]
  simp only [run,Near.run,e]

def Permits (x : Context) (q : Path) (z : String) :=
  Near.Licensed x.particle q.head ∧ q.copies = Echo.pair (unit x.particle q.head) ∧
  x.supplement = true ∧ Legal (x.ask .acc) q.inflection q.noun ∧
  Soft q.noun ∧ q.mode ∈ modes x.manner q.head ∧ z = q.mode.text ++ q.noun

theorem exact (s : Bool) (x : Context) (q : Path) (z : String) :
    (q,z) ∈ run s x ↔ Permits x q z := by
  obtain ⟨h,p,t,w,v⟩ := q
  simp only [run,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨k,a⟩,j,⟨l,b⟩,m,⟨f,o⟩,y,e⟩
    obtain ⟨r,rfl⟩ := Prod.mk.inj e
    cases r
    obtain ⟨d,u⟩ := (selected j ..).mp m
    obtain ⟨k1,k2⟩ := (Near.checked ..).mp j
    exact ⟨k1,k2,d,u,(Near.surface j ..).mp y⟩
  · rintro ⟨k,e,d,u,g⟩
    have j := (Near.checked x.particle h p).mpr ⟨k,e⟩
    exact ⟨(h,p),j,(t,w),(selected j ..).mpr ⟨d,u⟩,(v,z),
      (Near.surface j ..).mpr g,rfl⟩


def Valid (x : Context) :=
  (∃ h, Near.Licensed x.particle h) ∧ x.supplement = true ∧
    Available x.noun ∧ 0 < x.count ∧ Soft x.noun.stem

theorem first_eq {x : Context} {t w} (a : Legal (x.ask .acc) t w) :
    Near.first w = Near.first x.noun.stem := by
  have j := ((inflect false).realizes (x.ask .acc) w).mpr ⟨t,a⟩
  obtain ⟨n,_,r⟩ := (VisargaStem.reverse ..).mp j
  exact initial ((readings x.noun .acc n w).mpr r)

def grammar (s : Bool) : Pass Context Path String where
  accepts := Valid
  allows := Permits
  run := run s
  checked := exact s
  progress x := by
    have k := (inflect s).progress (x.ask .acc)
    constructor
    · rintro ⟨⟨h,l⟩,j,a,b,g⟩
      obtain ⟨t,w,u⟩ := k.mp ⟨a,b⟩
      obtain ⟨v,y⟩ := Near.has_mode h x.manner
      have f : Soft w := by rw [Near.Soft,first_eq (x := x) u]; exact g
      exact ⟨⟨h,Echo.pair (unit x.particle h),t,w,v⟩,v.text ++ w,l,rfl,j,u,f,y,rfl⟩
    · rintro ⟨q,_,l,_,j,u,g,_⟩
      obtain ⟨a,b⟩ := k.mpr ⟨q.inflection,q.noun,u⟩
      rw [Near.Soft,first_eq (x := x) u] at g
      exact ⟨⟨q.head,l⟩,j,a,b,g⟩

theorem productive (s : Bool) (x : Context) : run s x ≠ [] ↔ Valid x :=
  ((grammar s).productive x).symm

end Panini.Whole.VisargaStem.Proximity
