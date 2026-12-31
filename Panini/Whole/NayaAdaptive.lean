import Panini.Whole.NayaNeed

/-!
# Adaptive probing

A procedure may choose its next test after seeing all the earlier
word lists. A branch is allowed to stop immediately. Every tree
is well-founded. Knowing the preverb in advance does not improve
the worst-case bound of three tests.
-/

namespace Panini.Whole.Naya

inductive Plan where
  | finish (answer : Record)
  | ask (m : Test) (next : List String → Plan)

def Plan.exec (x : Input) : Plan → List Test × Record
  | .finish r => ([],r)
  | .ask m f =>
    let v := (f (observe x m)).exec x
    (m :: v.1,v.2)

def Plan.Correct (b : Pre) (p : Plan) :=
  ∀ x, Eligible x → x.pre = b → (p.exec x).2 = record x

def solve (b : Pre) : Plan :=
  .ask senseOnly fun a => .ask objectOnly fun c => .ask benefitOnly fun d =>
    let m := [output b .atmane]
    .finish ⟨a == m,c == m,d == m,d.length == 2⟩

theorem solved (b : Pre) : Plan.Correct b (solve b) ∧
    ∀ x, ((solve b).exec x).1 = tests := by
  refine ⟨?_,fun _ => rfl⟩
  rintro x h rfl
  obtain ⟨a,c,d,e⟩ := isolate x.pre (record x) (summary x).1
  have v (r : Record) : Record.mk r.sense r.object r.verb r.cue = r := rfl
  simp only [solve,Plan.exec,predict x h]
  conv => rhs; rw [← v (record x)]
  rw [Record.mk.injEq]
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  all_goals simp only [beq_iff_eq,a,c,d,e]

theorem follow (p : Plan) (x y : Input) (h : Same (p.exec x).1 x y) :
    p.exec x = p.exec y := by
  induction p with
  | finish => rfl
  | ask m f ih =>
    have g : observe x m = observe y m := h m (List.mem_cons_self ..)
    have j := ih (observe x m) (fun t k => h t (List.mem_cons_of_mem _ k))
    rw [Plan.exec,Plan.exec,← g,j]

def saturated : Record := ⟨true,true,true,false⟩

theorem needs (b : Pre) (p : Plan) (h : Plan.Correct b p) (t : Test)
    (s : Record) (a : consistent s = true) (d : saturated ≠ s)
    (k : ∀ m, m ≠ t → choices (keep saturated m) = choices (keep s m)) :
    t ∈ (p.exec (sample b saturated)).1 := by
  by_cases g : t ∈ (p.exec (sample b saturated)).1
  · exact g
  · have e : Same (p.exec (sample b saturated)).1 (sample b saturated) (sample b s) := by
      intro m j
      rw [predict _ (sample_ok ..),predict _ (sample_ok ..),sample_record _ _ rfl,
        sample_record _ _ a,predicted,predicted,k m (fun u => g (u ▸ j))]
      rfl
    have z := congrArg Prod.snd (follow _ _ _ e)
    rw [h _ (sample_ok ..) rfl,h _ (sample_ok ..) rfl,sample_record _ _ rfl,
      sample_record _ _ a] at z
    exact (d z).elim

theorem optimal (b : Pre) (p : Plan) (h : Plan.Correct b p) :
    3 ≤ (p.exec (sample b saturated)).1.length := by
  apply minimum.2.2
  apply (identifies _).mpr
  refine ⟨needs b p h senseOnly ⟨false,true,true,false⟩ rfl (by decide) ?_,
    needs b p h objectOnly ⟨true,false,true,false⟩ rfl (by decide) ?_,
    needs b p h benefitOnly ⟨true,true,false,false⟩ rfl (by decide) ?_⟩
  all_goals
    rintro ⟨i,j,k⟩ f
    cases i <;> cases j <;> cases k <;> first | rfl | exact (f rfl).elim

end Panini.Whole.Naya
