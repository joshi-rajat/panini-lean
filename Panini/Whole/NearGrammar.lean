import Panini.Whole.NearAcc

/-!
# Full proximity phrase, with a separately licensed nominal
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

open Nouns

structure Path where
  head : Head
  copies : Echo.Pair
  inflection : History
  noun : String
  mode : Mode

def run (s : Bool) (x : Context) : List (Path × String) :=
  (generate x.particle).flatMap fun (h,p) =>
    (nominal s x p).flatMap fun (t,w) =>
      (assemble x.manner h p w).map fun (v,z) => (⟨h,p,t,w,v⟩,z)

def Licenses (x : Context) (q : Path) (z : String) :=
  Licensed x.particle q.head ∧ q.copies = Echo.pair (unit x.particle q.head) ∧
  x.supplement = true ∧ Legal (x.ask .acc) q.inflection q.noun ∧
  Soft x.noun.stem ∧ q.mode ∈ modes x.manner q.head ∧ z = q.mode.text ++ q.noun

theorem exact (s : Bool) (x : Context) (q : Path) (z : String) :
    (q,z) ∈ run s x ↔ Licenses x q z := by
  obtain ⟨h,p,t,w,v⟩ := q
  simp only [run,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨k,a⟩,j,⟨l,b⟩,m,⟨f,o⟩,y,e⟩
    obtain ⟨r,rfl⟩ := Prod.mk.inj e
    cases r
    obtain ⟨d,u⟩ := (selected j ..).mp m
    obtain ⟨k1,k2⟩ := (checked ..).mp j
    obtain ⟨g,n,c⟩ := (surface j ..).mp y
    exact ⟨k1,k2,d,u,(preserves u).mp g,n,c⟩
  · rintro ⟨k,e,d,u,g,n,c⟩
    have j := (checked x.particle h p).mpr ⟨k,e⟩
    exact ⟨(h,p),j,(t,w),(selected j ..).mpr ⟨d,u⟩,(v,z),
      (surface j ..).mpr ⟨(preserves u).mpr g,n,c⟩,rfl⟩

def Valid (x : Context) :=
  (∃ h, Licensed x.particle h) ∧ x.supplement = true ∧
  x.noun.Available ∧ 0 < x.count ∧ Soft x.noun.stem

theorem has_mode (h : Head) (m : Manner) : ∃ v, v ∈ modes m h := by
  cases h <;> exact ⟨_,List.mem_cons_self⟩

theorem covers (s : Bool) (x : Context) (h : Head) (v : Mode)
    (t : History) (w : String) :
    (∃ p z, (⟨h,p,t,w,v⟩,z) ∈ run s x) ↔
      Licensed x.particle h ∧ x.supplement = true ∧
      (t,w) ∈ (inflect s).run (x.ask .acc) ∧ Soft x.noun.stem ∧ v ∈ modes x.manner h := by
  simp only [exact,Licenses,Pass.checked]
  exact ⟨fun ⟨_,_,l,_,j,b,g,y,_⟩ => ⟨l,j,b,g,y⟩,
    fun ⟨l,j,b,g,y⟩ => ⟨_,_,l,rfl,j,b,g,y,rfl⟩⟩

def grammar (s : Bool) : Pass Context Path String where
  accepts := Valid
  allows := Licenses
  run := run s
  checked := exact s
  progress x := by
    have k := (inflect s).progress (x.ask .acc)
    constructor
    · rintro ⟨⟨h,l⟩,j,a,b,g⟩
      obtain ⟨t,w,u⟩ := k.mp ⟨a,b⟩
      obtain ⟨v,y⟩ := has_mode h x.manner
      exact ⟨⟨h,Echo.pair (unit x.particle h),t,w,v⟩,v.text ++ w,l,rfl,j,u,g,y,rfl⟩
    · rintro ⟨q,_,l,_,j,u,g,_⟩
      obtain ⟨a,b⟩ := k.mpr ⟨q.inflection,q.noun,u⟩
      exact ⟨⟨q.head,l⟩,j,a,b,g⟩

theorem productive (s : Bool) (x : Context) : run s x ≠ [] ↔ Valid x :=
  ((grammar s).productive x).symm

theorem language (s : Bool) (x : Context) (z : String) :
    z ∈ (grammar s).outputs x ↔
      ∃ h v w, Licensed x.particle h ∧ x.supplement = true ∧
        w ∈ (inflect s).outputs (x.ask .acc) ∧ Soft w ∧ v ∈ modes x.manner h ∧
        z = v.text ++ w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨q,l,_,j,u,g,y,o⟩
    exact ⟨q.head,q.mode,q.noun,l,j,((inflect s).realizes ..).mpr ⟨q.inflection,u⟩,
      (preserves u).mpr g,y,o⟩
  · rintro ⟨h,v,w,l,j,k,g,y,o⟩
    obtain ⟨t,u⟩ := ((inflect s).realizes ..).mp k
    exact ⟨⟨h,Echo.pair (unit x.particle h),t,w,v⟩,l,rfl,j,u,(preserves u).mp g,y,o⟩

end Panini.Whole.Near
