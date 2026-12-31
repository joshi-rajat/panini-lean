import Panini.Whole.CitedRead

/-!
# What changes when one more witness is supplied?

Freeze the key and the string on both sides of the nominal. Changing
only the table of transmitted strings can add a form precisely when
that form was absent and its exact text is now present. Even if the
new citation is physically duplicated, the spelling is returned once.
-/

namespace Panini.Whole.Citation
open Batch Integration Certified.UsageConditions
open B063 (Count)

theorem identifiable (s : Bool) (i : Input) (w : String) :
    w ∈ (grammar s).outputs i ↔
      ∃ b n t, Suits i b n t ∧ form i.word b n t = w := by
  simp only [← observe s]
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨b,n,t⟩,x,h⟩,_⟩,m,rfl⟩
    exact ⟨b,n,t,x,h,m⟩
  · rintro ⟨b,n,t,x,h,m⟩
    exact ⟨(((b,n,t),x,h),w),m,rfl⟩

theorem lookup (s : Bool) (i : Input) {b : String} {n : Count} {t : Slot}
    (a : Valid i.word b) (h : Nominal.Numbered i.count n) (p : Suitable i.context t) :
    form i.word b n t ∈ (grammar s).outputs i ↔
      Cited i.context.record (raw i.word b n t) := by
  rw [identifiable]
  constructor
  · rintro ⟨c,m,u,⟨k,d,e,j⟩,q⟩
    obtain rfl := Option.some.inj (((parse_iff ..).mpr a).symm.trans ((parse_iff ..).mpr k))
    obtain ⟨rfl,rfl⟩ := exclusive e p q
    exact j
  · exact fun r => ⟨b,n,t,⟨a,h,p,r⟩,rfl⟩

def texts (i : Input) (ts : List (String × Sounds)) : Input :=
  {i with context := {i.context with record := {i.context.record with texts := ts}}}

def add (i : Input) (z : String × Sounds) := texts i (z :: i.context.record.texts)

def citation (i : Input) (v : Sounds) :=
  (i.context.record.key,i.context.record.left ++ (v ++ i.context.record.right))

theorem cited (i : Input) (v : Sounds) :
    Cited i.context.record v ↔ citation i v ∈ i.context.record.texts := by
  simp [← seen_iff,seen,citation,List.append_assoc]

theorem growth (s : Bool) (i : Input) (z : String × Sounds) (w : String) :
    w ∈ (grammar s).outputs (add i z) ↔
      w ∈ (grammar s).outputs i ∨
      ∃ b n t, Valid i.word b ∧ Nominal.Numbered i.count n ∧ Suitable i.context t ∧
        z = citation i (raw i.word b n t) ∧ w = form i.word b n t := by
  rw [identifiable,identifiable]
  have update (v : Sounds) : Cited (add i z).context.record v ↔
      z = citation i v ∨ Cited i.context.record v := by
    rw [cited,cited]
    exact List.mem_cons.trans (or_congr eq_comm Iff.rfl)
  simp only [Suits,Allowed,update]
  constructor
  · rintro ⟨b,n,t,⟨a,h,g,r|r⟩,m⟩
    · exact .inr ⟨b,n,t,a,h,g,r,m.symm⟩
    · exact .inl ⟨b,n,t,⟨a,h,g,r⟩,m⟩
  · rintro (⟨b,n,t,⟨a,h,g,r⟩,m⟩|⟨b,n,t,a,h,g,r,m⟩)
    · exact ⟨b,n,t,⟨a,h,g,.inr r⟩,m⟩
    · exact ⟨b,n,t,⟨a,h,g,.inl r⟩,m.symm⟩

theorem locality (s : Bool) (i : Input) (z : String × Sounds) (w : String)
    (ne : z.1 ≠ i.context.record.key) :
    w ∈ (grammar s).outputs (add i z) ↔ w ∈ (grammar s).outputs i := by
  rw [growth]
  refine or_iff_left ?_
  rintro ⟨_,_,_,_,_,_,e,_⟩
  exact ne (congrArg Prod.fst e)

-- connects: Panini.Whole.CitedRun | Panini.Whole.CitedWord | gained | A new spelling appears precisely when the added witness gives its first exact keyed citation for an admitted slot.
theorem gained (s : Bool) (i : Input) (z : String × Sounds) (w : String) :
    (w ∈ (grammar s).outputs (add i z) ∧ w ∉ (grammar s).outputs i) ↔
      ∃ b n t, Valid i.word b ∧ Nominal.Numbered i.count n ∧ Suitable i.context t ∧
        z = citation i (raw i.word b n t) ∧ w = form i.word b n t ∧
        z ∉ i.context.record.texts := by
  rw [growth]
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨b,n,t,a,h,g,r,e⟩ := m.resolve_left k
    refine ⟨b,n,t,a,h,g,r,e,?_⟩
    rw [e,lookup s i a h g,cited] at k
    rw [r]
    exact k
  · rintro ⟨b,n,t,a,h,g,r,e,ne⟩
    refine ⟨.inr ⟨b,n,t,a,h,g,r,e⟩,?_⟩
    rw [e,lookup s i a h g,cited,← r]
    exact ne


def supported (i : Input) (b : String) (n : Count) :=
  slots.filter (permit i.context i.word b n)

theorem rendered_list (s : Bool) (i : Input) {b : String} {n : Count}
    (a : Valid i.word b) (q : Nominal.Numbered i.count n) :
    (grammar s).outputs i = (supported i b n).map (form i.word b n) := by
  have one (t : Slot) : (Nominal.grammar s).outputs (demand i.word i.count t) =
      [form i.word b n t] := by rw [← equivalent a q,rendered a,single]
  rw [grammar,Pass.outputs_chain]
  simp only [Pass.outputs,selection,select,(parse_iff ..).mpr a,(Nominal.column ..).mpr q,
    Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_map,Function.comp_def,List.map_map]
  change (supported i b n).flatMap (fun t =>
    (Nominal.grammar s).outputs (demand i.word i.count t)) = _
  generalize supported i b n = ts
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [List.flatMap_cons,one,ih]; rfl


theorem upto_two (i : Input) (b : String) (n : Count) : (supported i b n).length ≤ 2 := by
  let p := permit i.context i.word b n
  have dis : p .means = true → p .recipient ≠ true := by
    intro a h
    have t : Suitable i.context .means := ((permission ..).mp a).1
    have u : Suitable i.context .recipient := ((permission ..).mp h).1
    simp [Suitable] at t u
    simp_all
  unfold supported slots
  change ([Slot.means,.recipient,.genitive].filter p).length ≤ 2
  cases x : p .means <;> cases y : p .recipient <;> cases z : p .genitive <;>
    simp [x,y,z] <;> exact dis x y

theorem limit (s : Bool) (i : Input) :
    ((grammar s).outputs i).Nodup ∧ ((grammar s).outputs i).length ≤ 2 := by
  by_cases e : (grammar s).run i = []
  · simp [Pass.outputs,e]
  obtain ⟨b,n,t,m⟩ := (produces s i).mp e
  rw [rendered_list s i m.1 m.2.1,List.length_map]
  refine ⟨List.pairwise_map.mpr ?_,upto_two ..⟩
  have nodup : (supported i b n).Nodup := (show slots.Nodup by decide).filter _
  apply nodup.imp_of_mem
  intro a c h k ne eq
  have suited (x) (y : x ∈ supported i b n) : Suitable i.context x :=
    ((permission ..).mp (List.mem_filter.mp y).2).1
  exact ne (exclusive (suited a h) (suited c k) eq).2

theorem duplicate (s : Bool) (i : Input) (z : String × Sounds)
    (h : z ∈ i.context.record.texts) :
    (grammar s).run (add i z) = (grammar s).run i := by
  have unchanged (b : String) (n : Count) :
      permit (add i z).context i.word b n = permit i.context i.word b n := by
    funext t
    rw [Bool.eq_iff_iff,permission,permission,Allowed,Allowed]
    apply and_congr Iff.rfl
    rw [cited,cited]
    exact List.mem_cons.trans ⟨fun e => e.elim (fun m => m.symm ▸ h) id,Or.inr⟩
  have eq : select (add i z) = select i := by
    unfold select
    change (parse i.word).toList.flatMap (fun b =>
       (NumberCase.number? i.count).toList.flatMap fun n =>
        (slots.filter (permit (add i z).context i.word b n)).map fun t =>
          ((b,n,t),demand i.word i.count t)) = _
    simp only [unchanged]
  simp only [grammar,Pass.chain,selection,eq]

end Panini.Whole.Citation
