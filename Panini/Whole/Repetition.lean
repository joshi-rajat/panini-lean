import Panini.Whole.TimeWindow
import Panini.Certified.PrefixMeanings

/-!
# Adverbial repetitions

Keep occurrence multiplicity, the lexical numeral and its contextual
value distinct. A numeral with the same value as dvi does not thereby
receive the lexical substitution for dvi. Time proximity is tested
against the whole list.
-/

namespace Panini.Whole.Repetition
open Batch.B115 Certified.PrefixMeanings

structure Request where
  numeral : Numeral
  value : Nat
  events : List Event
  scope : CountScope
  window : Nat

/-- Encode just the distinction that the uniformity test observes.
The first action always gets 0, and every different action gets 1.
The empty list needs no distinguished action. -/
def encode (es : List Event) :=
  es.map fun e => (e.actor,if es.head?.map Event.action = some e.action then 0 else 1)

def Uniform (es : List Event) :=
  ∀ x ∈ es, ∀ y ∈ es, x.actor = y.actor ∧ x.action = y.action

theorem encoded (es : List Event) :
    (∃ a k, ∀ z ∈ encode es, z = (a,k)) ↔ Uniform es := by
  cases es with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨0,0,by simp [encode]⟩⟩
  | cons e es =>
    have first : Uniform (e :: es) ↔
        ∀ y ∈ e :: es, y.actor = e.actor ∧ y.action = e.action := by
      constructor
      · exact fun h y hy => h y hy e List.mem_cons_self
      · exact fun h x hx y hy =>
          ⟨(h x hx).1.trans (h y hy).1.symm,(h x hx).2.trans (h y hy).2.symm⟩
    rw [first]
    have ev : ∀ y ∈ e :: es,
        (y.actor,if e.action = y.action then 0 else 1) ∈ encode (e :: es) := by
      intro y hy
      exact List.mem_map.mpr ⟨y,hy,by simp⟩
    constructor
    · rintro ⟨a,k,h⟩
      have t := h _ (ev e List.mem_cons_self)
      simp at t
      obtain ⟨rfl,rfl⟩ := t
      intro y hy
      have u := h _ (ev y hy)
      by_cases p : e.action = y.action <;> simp [p,eq_comm] at u ⊢ <;> simp_all
    · intro h
      refine ⟨e.actor,0,?_⟩
      intro z hz
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hz
      simp [(h y m).1,(h y m).2]

def query (x : Request) (a : Edit) : Count :=
  ⟨x.numeral,x.value,encode x.events,x.scope == .frequency,close x.events x.window,a⟩

def amount (x : Request) :=
  match x.numeral with
  | .eka => 1
  | .dvi => 2
  | .tri => 3
  | .catur => 4
  | _ => x.value

def Many (x : Request) :=
  x.scope = .frequency ∧ x.numeral ≠ .nonNumeral ∧
    x.events.length = amount x ∧ 2 ≤ x.events.length ∧ Uniform x.events

def Once (x : Request) :=
  x.numeral = .eka ∧ x.scope = .frequency ∧ x.events.length = 1

def Small (x : Request) := x.numeral = .dvi ∨ x.numeral = .tri ∨ x.numeral = .catur
def Dense (x : Request) := x.numeral = .bahu ∧ Near x.events x.window

theorem many (x : Request) (a : Edit) :
    repeatedSpec (query x a) ↔ Many x := by
  have len : (encode x.events).length = x.events.length := List.length_map _
  simp only [repeatedSpec,query,agrees,Many,len,beq_iff_eq,encoded]
  cases h : x.numeral <;> simp [amount,h]

theorem general (x : Request) :
    generalCount (query x (.append .krtvasuc)) = true ↔ Many x := by
  rw [exactCount.iff_spec,generalSpec,many]
  exact and_iff_left rfl

theorem small (x : Request) :
    smallCount (query x (.append .suc)) = true ↔ Many x ∧ Small x := by
  rw [exactSmall.iff_spec,smallSpec,many,and_iff_left (show (query x (.append .suc)).output =
    .append .suc from rfl)]
  rfl

theorem once (x : Request) :
    onceCount (query x .sakrtSuc) = true ↔ Once x := by
  rw [exactOnce.iff_spec,onceSpec,← List.length_eq_one_iff]
  simp [Once,query,encode]

-- connects: Panini.Whole.TimeWindow | Panini.Certified.PrefixMeanings | near | Check the optional affix on occurrence tokens with arbitrary times, keeping one actor and action kind.
theorem near (x : Request) :
    nearCount (query x (.append .dha)) = true ↔ Many x ∧ Dense x := by
  rw [exactNear.iff_spec,nearSpec,many]
  simp [Dense,query,close,span_iff]


def edits (x : Request) : List Edit :=
  if onceCount (query x .sakrtSuc) then [.sakrtSuc]
  else if smallCount (query x (.append .suc)) then [.append .suc]
  else if generalCount (query x (.append .krtvasuc)) then
    if nearCount (query x (.append .dha)) then [.append .krtvasuc,.append .dha]
    else [.append .krtvasuc]
  else []

def Allows (x : Request) (a : Edit) :=
  (Once x ∧ a = .sakrtSuc) ∨
    (Many x ∧ ((Small x ∧ a = .append .suc) ∨
      (¬Small x ∧ a = .append .krtvasuc) ∨ (Dense x ∧ a = .append .dha)))

def Valid (x : Request) := Once x ∨ Many x

theorem disjoint {x : Request} (o : Once x) : ¬Many x := by
  intro m
  have a := o.2.2
  have b := m.2.2.2.1
  omega

theorem different {x : Request} (s : Small x) : ¬Dense x := by
  intro h
  simp [Small,h.1] at s

theorem edits_iff (x : Request) (a : Edit) : a ∈ edits x ↔ Allows x a := by
  by_cases o : Once x
  · simp [edits,once,o,Allows,disjoint o]
  by_cases m : Many x
  · by_cases s : Small x
    · simp [edits,once,o,small,s,m,Allows,different s]
    by_cases d : Dense x <;> simp [edits,once,o,small,s,m,general,near,d,Allows]
  · simp [edits,once,o,small,m,general,Allows]

theorem every (x : Request) : edits x ≠ [] ↔ Valid x := by
  constructor
  · intro h
    obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ((edits_iff ..).mp m).imp And.left And.left
  · rintro (o|m)
    · exact List.ne_nil_of_mem ((edits_iff x .sakrtSuc).mpr (.inl ⟨o,rfl⟩))
    · by_cases s : Small x
      · exact List.ne_nil_of_mem ((edits_iff x (.append .suc)).mpr (.inr ⟨m,.inl ⟨s,rfl⟩⟩))
      · exact List.ne_nil_of_mem ((edits_iff x (.append .krtvasuc)).mpr
          (.inr ⟨m,.inr (.inl ⟨s,rfl⟩)⟩))

theorem two (x : Request) :
    (edits x).length = 2 ↔ Many x ∧ Dense x := by
  by_cases o : Once x
  · simp [edits,once,o,disjoint o]
  by_cases m : Many x
  · by_cases s : Small x
    · simp [edits,once,o,small,s,m,different s]
    by_cases d : Dense x <;> simp [edits,once,o,small,s,m,general,near,d]
  · simp [edits,once,o,small,m,general]

theorem order (x : Request) : (edits x).Nodup ∧ (edits x).length ≤ 2 := by
  unfold edits
  repeat' split
  all_goals decide

end Panini.Whole.Repetition
