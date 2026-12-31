import Panini.Whole.PairReplay
import Panini.Whole.PhraseReplay

/-!
# A single reader for the phrase and two-member vocabularies

The precise transcript distinguishes the two breath sounds. Normalizing
ḫ to ḥ is counted separately. The dispatch proof here concerns only
the listed vocabulary, without any assumptions about arbitrary inputs.
-/

namespace Panini.Whole.Joined

def clauses := Phrases.all.flatMap Phrases.spell
def inventory := clauses ++ Pairs.inventory

def isPair (w : String) :=
  ["caura","caurā","devap","devas","devay","devān","odana","odanā"].contains (w.take 5)

set_option maxRecDepth 4096 in
theorem partitions :
    (∀ w ∈ clauses, isPair w = false) ∧ (∀ w ∈ Pairs.inventory, isPair w = true) := by
  decide +kernel

theorem size : inventory.length = 250 ∧ inventory.Nodup := by
  constructor
  · rw [inventory,List.length_append,clauses,Phrases.size.2.1,Pairs.size.2.1]
  · refine List.pairwise_append.mpr ⟨Phrases.size.2.2,Pairs.size.2.2,?_⟩
    rintro a h _ k rfl
    exact Bool.false_ne_true ((partitions.1 _ h).symm.trans (partitions.2 _ k))

def normalized (w : String) :=
  String.mk (w.toList.map fun c => if c = 'ḫ' then 'ḥ' else c)

def flat := (Pairs.inventory.map normalized).eraseDups

set_option maxRecDepth 4096 in
theorem transcription :
    flat.length = 45 ∧ flat.Nodup ∧
    (∀ w ∈ Pairs.inventory, normalized w ∈ flat) ∧
    ∀ w ∈ flat, w ∈ Pairs.inventory ∧ normalized w = w := by
  decide +kernel

abbrev Input := Phrases.Input ⊕ Pairs.Input
abbrev Trail := Phrases.Trail ⊕ Pairs.Trail

def outputs (s : Bool) : Input → List String
  | .inl x => Phrases.outputs s x
  | .inr x => (Pairs.pass s).outputs x

def Fits : Input → Trail → Prop
  | .inl x,.inl t => Phrases.Fits x t.reading
  | .inr x,.inr (a,_) => a.1 = x.story ∧ Pairs.Numbers x a.2
  | _,_ => False

def verify (s : Bool) (w : String) : Trail → Bool
  | .inl t => Phrases.verify s w t
  | .inr (a,h) => Pairs.verify s (Pairs.sample a) a.2 h w

def explain (s : Bool) (w : String) : List Trail :=
  if isPair w then (Pairs.explain s w).map Sum.inr
  else (Phrases.explain s w).map Sum.inl

theorem first (s : Bool) (w : String) (t : Phrases.Trail)
    (u : Phrases.verify s w t = true) : w ∈ clauses := by
  have k := (Phrases.inverse ..).mp (Phrases.identifies s w t u)
  exact List.mem_flatMap.mpr ⟨_,Phrases.listed _,k⟩

theorem second (s : Bool) (w : String) (a : Pairs.Analysis) (h : Pairs.History)
    (u : Pairs.verify s (Pairs.sample a) a.2 h w = true) : w ∈ Pairs.inventory :=
  (Pairs.inventory_iff s _).mpr ⟨_,_,h,(Pairs.replay_iff ..).mp u⟩

theorem recognized (s : Bool) (w : String) (t : Trail) :
    t ∈ explain s w ↔ verify s w t = true := by
  cases t with
  | inl t =>
    by_cases p : Phrases.verify s w t = true
    · simp [explain,partitions.1 _ (first s w t p),verify,Phrases.explain_iff,p]
    · unfold explain
      split <;> simp [verify,Phrases.explain_iff,p]
  | inr t =>
    rcases t with ⟨a,h⟩
    by_cases p : Pairs.verify s (Pairs.sample a) a.2 h w = true
    · simp [explain,partitions.2 _ (second s w a h p),verify,Pairs.explain_iff,p]
    · unfold explain
      split <;> simp [verify,Pairs.explain_iff,p]


-- connects: Panini.Whole.PairReplay | Panini.Whole.PhraseReplay | complete | A string is generated from a given input precisely when a checked history in the shared reader agrees with that input.
theorem complete (s : Bool) (x : Input) (w : String) :
    w ∈ outputs s x ↔ ∃ t ∈ explain s w, Fits x t := by
  simp only [recognized]
  cases x with
  | inl x =>
    rw [outputs,Phrases.complete]
    constructor
    · rintro ⟨t,a,b⟩
      exact ⟨.inl t,b,a⟩
    · rintro ⟨t,b,a⟩
      cases t with
      | inl t => exact ⟨t,a,b⟩
      | inr t => exact False.elim a
  | inr x =>
    rw [outputs,Pass.realizes]
    change (∃ t, Pairs.Legal x t w) ↔ _
    simp only [Prod.exists,← Pairs.run_iff s]
    constructor
    · rintro ⟨d,h,g⟩
      obtain ⟨n,a⟩ := (Pairs.recover s x d w).mp ⟨h,g⟩
      obtain ⟨u,k⟩ := (Pairs.all_readings s _ w).mp a
      exact ⟨.inr ((x.story,d),u),(Pairs.explain_iff ..).mp k,rfl,n⟩
    · rintro ⟨t,k,a⟩
      cases t with
      | inl t => exact False.elim a
      | inr t =>
        rcases t with ⟨⟨z,d⟩,h⟩
        change z = x.story ∧ Pairs.Numbers x d at a
        obtain ⟨rfl,n⟩ := a
        have q := (Pairs.all_readings s _ w).mpr ⟨h,(Pairs.explain_iff ..).mpr k⟩
        exact ⟨d,(Pairs.recover ..).mpr ⟨n,q⟩⟩

theorem inventory_iff (s : Bool) (w : String) :
    w ∈ inventory ↔ ∃ x, w ∈ outputs s x := by
  constructor
  · intro e
    rcases List.mem_append.mp e with a|b
    · obtain ⟨r,_,m⟩ := List.mem_flatMap.mp a
      exact ⟨.inl (Phrases.witness r),(Phrases.unified ..).mpr
        ⟨r,Phrases.reachable r,(Phrases.inverse ..).mpr m⟩⟩
    · obtain ⟨x,d,h,m⟩ := (Pairs.inventory_iff s w).mp b
      exact ⟨.inr x,(Pairs.pass s).realizes x w |>.mpr ⟨(d,h),(Pairs.run_iff ..).mp m⟩⟩
  · rintro ⟨x,m⟩
    obtain ⟨t,b,_⟩ := (complete ..).mp m
    have k := (recognized ..).mp b
    cases t with
    | inl t => exact List.mem_append_left _ (first _ _ t k)
    | inr t => exact List.mem_append_right _ (second _ _ t.1 t.2 k)

theorem rejected (s : Bool) (w : String) :
    explain s w = [] ↔ w ∉ inventory := by
  constructor
  · intro h a
    obtain ⟨x,u⟩ := (inventory_iff s w).mp a
    obtain ⟨t,m,_⟩ := (complete ..).mp u
    rw [h] at m
    exact List.not_mem_nil m
  · intro h
    apply Classical.byContradiction
    intro e
    obtain ⟨t,u⟩ := List.exists_mem_of_ne_nil _ e
    have k := (recognized ..).mp u
    cases t with
    | inl t => exact h (List.mem_append_left _ (first _ _ t k))
    | inr t => exact h (List.mem_append_right _ (second _ _ t.1 t.2 k))

theorem counts (s : Bool) :
    Phrases.all.length + Pairs.all.length = 180 ∧
    (Phrases.atlas s).length + (Pairs.atlas s).length = 307 := by
  rw [Phrases.size.1,Pairs.census.1,(Phrases.cardinality s).1,Pairs.atlas_count]
  exact ⟨rfl,rfl⟩

end Panini.Whole.Joined
