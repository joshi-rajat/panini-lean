import Panini.Whole.Phrases

/-!
# One replayable derivation of each joined word

Use the representative counts 1, 2 and 3 and choose a single
benefit record for each causative series. These are witnesses,
not conclusions about hidden features of the original event.
Only the fixed verb at a simple reading is reconstructed on replay.
-/

namespace Panini.Whole.Phrases
open Batch Grammar

def sample (r : Cooking.Reading) : Cooking.Input :=
  ⟨if r.p = .parasmai then Cooking.sample else Cooking.principal,
    Clause.size r.i,Clause.size r.j,Clause.size r.k⟩

def scene (r : Meal.Reading) : Meal.Input :=
  ⟨Meal.meal,Clause.size r.1,Clause.size r.2.1,Clause.size r.2.2⟩

theorem one (r : Cooking.Reading) : Cooking.readings (sample r) = [r] := by
  rcases r with ⟨i,j,k,p⟩
  have c (n : B063.Count) : Integration.NumberCase.number? (Clause.size n) = some n :=
    (Nominal.column _ _).mpr (Frame.numbered n)
  simp only [sample,Cooking.readings,c]
  cases p <;> cases i <;> rfl

inductive Trail where
  | simple (r : Clause.Reading) (a b : Frame.Limb)
  | caused (r : Cooking.Reading) (h : Cooking.History)
  | place (r : Meal.Reading) (h : Meal.Record)

def Trail.reading : Trail → Reading
  | .simple r .. => .simple r
  | .caused r _ => .caused r
  | .place r _ => .place r

def build (s : Bool) : Reading → List (Trail × String)
  | .simple r => (Frame.realize s r).map fun t => (.simple r t.1.agent t.1.patient,t.2)
  | .caused r => (Cooking.run s (sample r)).map fun t => (.caused r t.1,t.2)
  | .place r => (Meal.run s (scene r)).map fun t => (.place r t.1,t.2)

theorem projected (s : Bool) (r : Reading) :
    (build s r).map Prod.snd = spell r := by
  cases r with
  | simple t =>
    simp only [build,List.map_map,Function.comp_def,spell]
    exact (Frame.projected s t).trans (Clause.utter_exact t)
  | caused t =>
    have m : Cooking.Reads (sample t) t :=
      (Cooking.read_iff _ _).mp (by rw [one]; simp)
    simp only [build,List.map_map,Function.comp_def,Cooking.run,one,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact Cooking.projected s m
  | place t =>
    simp only [build,List.map_map,Function.comp_def]
    exact Meal.projected s (scene t) ((Meal.admissible _).mp Meal.controls.1) t.1 t.2.1 t.2.2
      ⟨Frame.numbered _,Frame.numbered _,Frame.numbered _⟩

def verify (s : Bool) (w : String) : Trail → Bool
  | .simple r a b =>
    Frame.checkedNoun s (Frame.boys r) a && Frame.checkedNoun s (Frame.fruit r) b &&
    (Frame.join (Frame.spells a) (Frame.spells b)
      (Derivation.VerbalStem.render (Frame.expected r))).contains w
  | .caused r h => Cooking.replay s (sample r) h w
  | .place r h => Meal.replay s (scene r) h w

theorem simple_check (s : Bool) (w : String) (r : Clause.Reading) (a b : Frame.Limb) :
    verify s w (.simple r a b) = true ↔
    (⟨a,b,Frame.expected r⟩,w) ∈ Frame.realize s r := by
  simp only [verify,Bool.and_eq_true,Frame.checked_iff,List.contains_iff,Frame.realize_iff,
    Frame.Licensed,true_and,and_assoc]
  refine and_congr_right fun p => and_congr_right fun q => ?_
  have i := List.mem_map_of_mem (f := Frame.spells) ((Frame.proper_iff s _ _).mpr p)
  have j := List.mem_map_of_mem (f := Frame.spells) ((Frame.proper_iff s _ _).mpr q)
  rw [Frame.initial,List.mem_singleton] at i
  rw [Frame.middle,List.mem_singleton] at j
  rw [i,j,Frame.one_text,Frame.joint]

theorem build_iff (s : Bool) (w : String) (r : Reading) (t : Trail) :
    (t,w) ∈ build s r ↔ r = t.reading ∧ verify s w t = true := by
  cases r <;> cases t <;> simp [build,Trail.reading,List.mem_map,Prod.exists]
  · rename_i r q a b
    constructor
    · rintro ⟨h,m,rfl,rfl,rfl⟩
      have e := ((Frame.realize_iff _ _ _ _).mp m).2.2.1
      exact ⟨rfl,(simple_check _ _ _ _ _).mpr (by rw [← e]; exact m)⟩
    · rintro ⟨rfl,v⟩
      exact ⟨_,(simple_check _ _ _ _ _).mp v,rfl,rfl,rfl⟩
  · simp [verify,Cooking.replay_iff,and_comm]
    rintro rfl
    rfl
  · simp [verify,Meal.replay_iff,and_comm]
    rintro rfl
    rfl

def atlas (s : Bool) := all.flatMap (build s)

theorem atlas_words (s : Bool) : (atlas s).map Prod.snd = all.flatMap spell := by
  simp only [atlas,List.map_flatMap,projected]

theorem cardinality (s : Bool) :
    (atlas s).length = 196 ∧ ((atlas s).map Prod.snd).Nodup := by
  rw [← List.length_map (f := Prod.snd),atlas_words]
  exact size.2

-- connects: Panini.Whole.CookClause | Panini.Whole.MealPhrase | validates | Check every component of a supplied history without looking it up in the combined list.
theorem validates (s : Bool) (w : String) (t : Trail) :
    verify s w t = true ↔ (t,w) ∈ atlas s := by
  simp only [atlas,List.mem_flatMap,build_iff]
  exact ⟨fun h => ⟨_,listed _,rfl,h⟩,by rintro ⟨_,_,_,v⟩; exact v⟩

theorem identifies (s : Bool) (w : String) (t : Trail) (v : verify s w t = true) :
    analyze w = [t.reading] := by
  rw [inverse,← projected s]
  exact List.mem_map_of_mem ((build_iff _ _ _ _).mpr ⟨rfl,v⟩)

-- connects: Panini.Whole.Phrases | Panini.Whole.EndToEnd | complete | A word belongs to the language of the supplied input exactly when a replayed history recovers a compatible reading.
theorem complete (s : Bool) (x : Input) (w : String) :
    w ∈ outputs s x ↔ ∃ t, Fits x t.reading ∧ verify s w t = true := by
  rw [unified]
  constructor
  · rintro ⟨r,p,h⟩
    rw [inverse,← projected s,List.mem_map] at h
    obtain ⟨⟨t,_⟩,m,rfl⟩ := h
    obtain ⟨e,v⟩ := (build_iff _ _ _ _).mp m
    exact ⟨t,e ▸ p,v⟩
  · rintro ⟨t,a,v⟩
    exact ⟨_,a,identifies s _ _ v⟩

def explain (s : Bool) (w : String) :=
  (analyze w).flatMap fun r =>
    ((build s r).filter (fun row => row.2 == w)).map Prod.fst

theorem explain_iff (s : Bool) (w : String) (t : Trail) :
    t ∈ explain s w ↔ verify s w t = true := by
  simp only [explain,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.exists,build_iff,beq_iff_eq]
  constructor
  · rintro ⟨_,_,_,_,⟨⟨_,v⟩,rfl⟩,rfl⟩
    exact v
  · intro h
    exact ⟨_,(member _ _).mpr (identifies s _ _ h),t,w,⟨⟨rfl,h⟩,rfl⟩,rfl⟩

private theorem unique {α : Type} (rows : List (α × String))
    (nd : (rows.map Prod.snd).Nodup) (a : α) (w : String)
    (h : (a,w) ∈ rows) : rows.filter (·.2 == w) = [(a,w)] := by
  induction rows with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨f,g⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|m
    · have e : cs.filter (·.2 == w) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun z h k => f (List.mem_map.mpr ⟨z,h,beq_iff_eq.mp k⟩)
      simp [e]
    · have ne : c.2 ≠ w := fun e => f (List.mem_map.mpr ⟨_,m,e.symm⟩)
      simp [ne,ih g m]

theorem one_witness (s : Bool) (w : String) (t : Trail) :
    explain s w = [t] ↔ verify s w t = true := by
  constructor
  · intro h
    apply (explain_iff s w t).mp
    simp [h]
  · intro h
    have nd : ((build s t.reading).map Prod.snd).Nodup := by
      rw [projected]
      exact (List.pairwise_flatMap.mp size.2.2).1 _ (listed _)
    have m := (build_iff s w t.reading t).mpr ⟨rfl,h⟩
    simp [explain,identifies s w t h,unique _ nd t w m]

theorem none (s : Bool) (w : String) :
    explain s w = [] ↔ ∀ x, w ∉ outputs s x := by
  constructor
  · intro h x m
    obtain ⟨t,_,k⟩ := (complete _ _ _).mp m
    have v := (explain_iff _ _ _).mpr k
    rw [h] at v
    contradiction
  · intro h
    apply Classical.byContradiction
    intro e
    obtain ⟨t,m⟩ := List.exists_mem_of_ne_nil _ e
    exact h (witness t.reading)
      ((complete _ _ _).mpr ⟨t,reachable _,(explain_iff _ _ _).mp m⟩)

end Panini.Whole.Phrases
