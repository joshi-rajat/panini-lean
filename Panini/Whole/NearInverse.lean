import Panini.Whole.NearSplit

/-!
# Invert a joined phrase without a stem, number, case or noun boundary

Only one mode needs to be inspected. Consult the actual repetition
history before requesting the nominal readings of its dependent.
-/

namespace Panini.Whole.Near
open Batch Certified
open Repetition (Form Nearness)

open Nouns
open B063 (Case Count)

def admit (i : Input) (m : Manner) (b : Bool) (v : Mode) :=
  let h := v.head
  let p := Echo.pair (unit i h)
  valid i h p && (modes m h).contains v && row b p == some .acc

theorem admission (i : Input) (m : Manner) (b : Bool) (v : Mode) :
    admit i m b v = true ↔ Licensed i v.head ∧ v ∈ modes m v.head ∧ b = true := by
  simp only [admit,Bool.and_eq_true,recognized,List.contains_iff_mem,beq_iff_eq,and_true]
  by_cases h : Licensed i v.head
  · have k := (checked i v.head (Echo.pair (unit i v.head))).mpr ⟨h,rfl⟩
    simp [row_iff k,h]
  · simp [h]

abbrev Reading := Mode × Entry × Count

def parse (i : Input) (m : Manner) (b : Bool) (z : String) : List Reading :=
  (splitAt z).toList.flatMap fun (v,w) =>
    if admit i m b v && (first w).isSome then
      ((Unknown.identify w).filter (·.2.1 == .acc)).map fun y => (v,y.1,y.2.2)
    else []

theorem read_iff (i : Input) (m : Manner) (b : Bool) (z : String)
    (v : Mode) (e : Entry) (n : Count) :
    (v,e,n) ∈ parse i m b z ↔
      ∃ w, z = v.text ++ w ∧ Licensed i v.head ∧ v ∈ modes m v.head ∧
        b = true ∧ Soft w ∧ (e,.acc,n) ∈ Unknown.identify w := by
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
      obtain ⟨q,r,a⟩ := (admission ..).mp s
      exact ⟨w,(splits ..).mp k,q,r,a,y,t⟩
    · contradiction
  · rintro ⟨w,k,q,r,a,y,t⟩
    refine ⟨(v,w),(splits ..).mpr k,?_⟩
    rw [if_pos ((Bool.and_eq_true _ _).mpr ⟨(admission ..).mpr ⟨q,r,a⟩,y⟩)]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨t,by simp⟩,rfl⟩

def Derives (s : Bool) (x : Context) (v : Mode) (n : Count) (z : String) :=
  Nominal.Numbered x.count n ∧ ∃ q, (q,z) ∈ run s x ∧ q.mode = v

-- connects: Panini.Whole.NearGrammar | Panini.Whole.Unknown | inverse | Invert the full proximity phrase without a word boundary, noun entry or number.
theorem inverse (s : Bool) (x : Context) (v : Mode) (n : Count) (z : String) :
    ((v,x.noun,n) ∈ parse x.particle x.manner x.supplement z ∧ Nominal.Numbered x.count n) ↔
      Derives s x v n z := by
  rw [read_iff]
  constructor
  · rintro ⟨⟨w,j,d,g,y,f,z⟩,k⟩
    have p := (Nouns.reverse s (x.ask .acc) w).mpr ⟨n,k,(Unknown.identify_iff ..).mp z⟩
    obtain ⟨t,u⟩ := ((inflect s).realizes ..).mp p
    refine ⟨k,⟨v.head,Echo.pair (unit x.particle v.head),t,w,v⟩,(exact ..).mpr ?_,rfl⟩
    exact ⟨d,rfl,y,u,(preserves u).mp f,g,j⟩
  · rintro ⟨k,q,j,rfl⟩
    obtain ⟨l,_,a,b,f,g,y⟩ := (exact ..).mp j
    have m := ((inflect s).realizes (x.ask .acc) q.noun).mpr ⟨q.inflection,b⟩
    obtain ⟨c,p,u⟩ := (Nouns.reverse ..).mp m
    obtain rfl := Construction.number_unique k p
    exact ⟨⟨q.noun,y,by rw [source g]; exact l,by rw [source g]; exact g,
      a,(preserves b).mpr f,(Unknown.identify_iff ..).mpr u⟩,k⟩

end Panini.Whole.Near
