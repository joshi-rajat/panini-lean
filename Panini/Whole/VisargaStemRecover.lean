import Panini.Whole.VisargaStemProximity

/-!
# Recovery without a supplied noun or word boundary
-/

namespace Panini.Whole.VisargaStem.Proximity
open Batch
open Near (Input Context Path Manner Mode Soft modes admit splitAt)
open B063 (Case Count)

def parse (i : Input) (m : Manner) (b : Bool) (z : String) : List Near.Reading :=
  (splitAt z).toList.flatMap fun (v,w) =>
    if admit i m b v && (Near.first w).isSome then
      ((identify w).filter (·.2.1 == .acc)).map fun y => (v,y.1,y.2.2)
    else []

theorem recover (i : Input) (m : Manner) (b : Bool) (z : String)
    (v : Mode) (e : Nouns.Entry) (n : Count) :
    (v,e,n) ∈ parse i m b z ↔
      ∃ w, z = v.text ++ w ∧ Near.Licensed i v.head ∧ v ∈ modes m v.head ∧
        b = true ∧ Soft w ∧ (.acc,n) ∈ analyze e w := by
  simp only [parse,List.mem_flatMap,Option.mem_toList,Option.mem_def]
  constructor
  · rintro ⟨⟨u,w⟩,k,a⟩
    split at a
    · rename_i j
      obtain ⟨⟨d,c,r⟩,l,h⟩ := List.mem_map.mp a
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨t,f⟩ := List.mem_filter.mp l
      change (c == Case.acc) = true at f
      obtain rfl := beq_iff_eq.mp f
      obtain ⟨s,y⟩ := Bool.and_eq_true _ _ |>.mp j
      obtain ⟨q,r,a⟩ := (Near.admission ..).mp s
      exact ⟨w,(Near.splits ..).mp k,q,r,a,y,(readings ..).mp t⟩
    · contradiction
  · rintro ⟨w,k,q,r,a,y,t⟩
    refine ⟨(v,w),(Near.splits ..).mpr k,?_⟩
    rw [if_pos ((Bool.and_eq_true _ _).mpr ⟨(Near.admission ..).mpr ⟨q,r,a⟩,y⟩)]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨(readings ..).mpr t,by simp⟩,rfl⟩

theorem conservative (i : Input) (m : Manner) (b : Bool) (z : String)
    (h : Near.parse i m b z ≠ []) : parse i m b z = Near.parse i m b z := by
  obtain ⟨⟨v,e,n⟩,t⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨w,j,_,_,_,_,p⟩ := (Near.read_iff ..).mp t
  have a : Unknown.identify w ≠ [] := List.ne_nil_of_mem p
  simp only [parse,Near.parse,(Near.splits ..).mpr j,Option.toList_some,
    List.flatMap_cons,List.flatMap_nil,VisargaStem.conservative w a]

-- connects: Panini.Whole.VisargaStemContext | Panini.Whole.NearInverse | inverse | Invert the widened proximity construction without lexical or boundary hints.
theorem inverse (s : Bool) (x : Context) (v : Mode) (n : Count) (z : String) :
    ((v,x.noun,n) ∈ parse x.particle x.manner x.supplement z ∧ Nominal.Numbered x.count n) ↔
    Nominal.Numbered x.count n ∧ ∃ q, (q,z) ∈ run s x ∧ q.mode = v := by
  rw [recover]
  constructor
  · rintro ⟨⟨w,j,d,g,y,f,u⟩,k⟩
    have p := (VisargaStem.reverse s (x.ask .acc) w).mpr ⟨n,k,u⟩
    obtain ⟨t,a⟩ := ((inflect s).realizes ..).mp p
    refine ⟨k,⟨v.head,Echo.pair (Near.unit x.particle v.head),t,w,v⟩,(exact ..).mpr ?_,rfl⟩
    exact ⟨d,rfl,y,a,f,g,j⟩
  · rintro ⟨k,q,j,rfl⟩
    obtain ⟨l,_,a,b,f,g,y⟩ := (exact ..).mp j
    have m := ((inflect s).realizes (x.ask .acc) q.noun).mpr ⟨q.inflection,b⟩
    obtain ⟨c,p,u⟩ := (VisargaStem.reverse ..).mp m
    obtain rfl := Construction.number_unique k p
    exact ⟨⟨q.noun,y,by rw [Near.source g]; exact l,by rw [Near.source g]; exact g,
      a,f,u⟩,k⟩

end Panini.Whole.VisargaStem.Proximity
