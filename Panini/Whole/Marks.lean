import Panini.Whole.Promotion

/-!
# A displaced role cannot block its replacement

Start from the full event. In each of the two constructions compare
outputs with and without a record that the original role was expressed.
-/

namespace Panini.Whole.Promotion
open Batch Designation
open Certified.CaseAssignment (Role Unexpressed)
open B063 (Case Count)

def mark (x : Input Event) (r : Role) (m : B024.Exponent) : Input Event :=
  {x with marks := ⟨⟨x.facts.token,x.facts.focus,r⟩,some m⟩ :: x.marks}

namespace Change
variable (p : Change)

theorem promoted (s : Bool) (x : Input Event) (w : String) (t : p.trigger x.facts) :
    w ∈ (derive p.plan s).outputs x ↔
      p.eligible x.facts ∧ ∃ c n, CaseFor (arg p.plan x .object) c ∧
        Nominal.Numbered x.count n ∧ (x.entry,c,n) ∈ Unknown.identify w := by
  rw [produces]
  constructor
  · rintro ⟨r,c,n,v,k⟩
    obtain rfl := (p.role_iff x.facts r v).1.mpr t
    exact ⟨v.1,c,n,k⟩
  · rintro ⟨v,c,n,k⟩
    exact ⟨.object,c,n,⟨v,.inl ⟨t,rfl⟩⟩,k⟩

theorem old_free (x : Input Event) (m : B024.Exponent) :
    Unexpressed (arg p.plan (mark x p.original m) .object) ↔
    Unexpressed (arg p.plan x .object) := by
  simp [arg,mark,Unexpressed,plan,p.distinct]

theorem keep (s : Bool) (x : Input Event) (w : String) (t : p.trigger x.facts)
    (m : B024.Exponent) :
    w ∈ (derive p.plan s).outputs (mark x p.original m) ↔
      w ∈ (derive p.plan s).outputs x := by
  rw [p.promoted s (mark x p.original m) w t,p.promoted s x w t]
  simp only [CaseFor,old_free]
  rfl

theorem object_marked (s : Bool) (x : Input Event) (w : String) (t : p.trigger x.facts)
    (m : B024.Exponent) (ne : m ≠ .sup) :
    w ∈ (derive p.plan s).outputs (mark x .object m) ↔
      p.eligible x.facts ∧ ∃ n, Nominal.Numbered x.count n ∧
        (x.entry,.nom,n) ∈ Unknown.identify w := by
  have used : ¬Unexpressed (arg p.plan (mark x .object m) .object) := by
    intro h
    have k := h _ List.mem_cons_self rfl
    cases m <;> simp_all
  rw [p.promoted s (mark x .object m) w t]
  simp [CaseFor,used]
  <;> rfl

end Change

-- coverage: 1.4.37 | anger_target | Derive the recipient role from the event and resentment edge before checking case.
-- coverage: 1.4.38 | anger_target | Prior expression of the displaced recipient cannot prevent the prefixed object reading.
-- connects: Panini.Certified.Relations | Panini.Whole.Designation | anger_target | Keep the participant and event fixed while changing the name whose prior expression controls inflection.
theorem anger_target (s : Bool) (x : Input Event) (w : String) (t : Prefixed x.facts)
    (m : B024.Exponent) :
    w ∈ (derive anger.plan s).outputs (mark x .recipient m) ↔
      w ∈ (derive anger.plan s).outputs x :=
  anger.keep s x w t m

-- coverage: 1.4.45 | place | The supporting participant must be linked to a principal or object of this scene.
-- coverage: 1.4.46 | place | The nearest adhi promotes the supported location to object for the three posture roots.
-- coverage: 1.4.48 | place | The four permitted nearest preverbs before dwelling vas promote the location to object.
-- connects: Panini.Certified.Relations | Panini.Whole.Designation | place | Check the nearest preverb and the support graph, then test prior expression on the promoted object.
theorem place (s : Bool) (x : Input Event) (w : String) (t : Local x.facts) :
    w ∈ (derive support.plan s).outputs x ↔
      Ground x.facts ∧ ∃ c n, CaseFor (arg support.plan x .object) c ∧
        Nominal.Numbered x.count n ∧ (x.entry,c,n) ∈ Unknown.identify w :=
  support.promoted s x w t

def scene : B015.Scene :=
  {participants := [1,2],controls := [(1,2)],locations := [(1,2)]}

def resentment (ps : List String) : Input Event :=
  ⟨{scene,token := 5,focus := 2,root := .krudh,sense := .anger,
    preverbs := ps,facts := [⟨5,1,.resents,2⟩]},[],.ordinary "rāma" .masc,1⟩

def seated (ps : List String) : Input Event :=
  ⟨{scene,token := 5,focus := 2,root := .asSit,preverbs := ps},[],.ordinary "grāma" .masc,1⟩

theorem controls :
    let a := (derive anger.plan false).outputs
    let b := (derive support.plan true).outputs
    a (resentment []) = ["rāmāya"] ∧
    a (resentment ["abhi"]) = ["rāmam"] ∧
    a (mark (resentment ["abhi"]) .recipient .ting) = ["rāmam"] ∧
    a (mark (resentment ["abhi"]) .object .ting) = ["rāmaḥ"] ∧
    b (seated ["adhi","upa"]) = ["grāmam"] ∧
    b (seated ["upa","adhi"]) = ["grāme"] := by decide +kernel

end Panini.Whole.Promotion
