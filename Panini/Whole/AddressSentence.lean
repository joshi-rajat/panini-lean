import Panini.Whole.AddressPaths
import Panini.Whole.AddressReader

/-!
# Sentence accent for an address at pause

The left context belongs to the same sentence. We retain the local
interpretation of 8.1.55 with a call at intermediate distance. Far
calls with pluta have a separate length question and are excluded.
-/

namespace Panini.Whole.Calls
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour nighata)

structure Scene where
  noun : Address.Input
  attributes : List String := []
  left : List Prior := []
  opening : Opening := .internal
  away : Bool := false

def number : B063.Count → Number
  | .sg => .singular
  | .du => .dual
  | .pl => .plural

def focus (s : Scene) (h : Address.History) (w : String) : Description :=
  ⟨{key := w,kind := .sup,number := number h.affix.num,
    vocative := (Address.lexical s.noun h).address},s.noun.acts.target,s.attributes⟩

def target (s : Scene) (n : B063.Count) (w : String) : Description :=
  ⟨{key := w,kind := .sup,number := number n,vocative := true},
    s.noun.acts.target,s.attributes⟩

theorem identity {s : Scene} {h : Address.History} {w : String}
    (j : (h,w) ∈ Address.run s.noun) :
    focus s h w = target s h.affix.num w := by
  have a : (Address.lexical s.noun h).address = true := by
    obtain ⟨b,n,⟨_,_,k⟩,rfl,rfl⟩ := (Address.complete ..).mp j
    exact (Address.admits s.noun.acts n).mpr k
  simp [focus,target,a]

def frame (s : Scene) (t : Description) (ws : List Word) : Frame :=
  {head := t.word,left := ws,opening := s.opening,
   distance := if s.away then .intermediate else .near}

def lower (s : Scene) (t : Description) (ws : List Word) :=
  let f := frame s t ws
  let p := Address.high s.noun
  SentenceAccent.run address .lower ⟨f,p,nighata p⟩ &&
    !(SentenceAccent.run intermediate .retain ⟨f,p,p⟩)

def Answer (ws : List Word) :=
  ∃ p w rest, ws = p :: w :: rest ∧ w.key = "ām" ∧ w.kind = .nipata

def Falls (s : Scene) (ws : List Word) :=
  s.opening = .internal ∧ ws ≠ [] ∧ ¬(s.away = true ∧ Answer ws)

theorem inside (s : Scene) (t : Description) (ws : List Word) :
    Interior (frame s t ws) ↔ s.opening = .internal ∧ ws ≠ [] := by
  cases ws <;> simp [Interior,frame]

theorem lower_iff (s : Scene) (t : Description) (ws : List Word)
    (a : t.word.vocative = true) : lower s t ws = true ↔ Falls s ws := by
  have j : Low ⟨frame s t ws,Address.high s.noun,nighata (Address.high s.noun)⟩ := by
    simp [Low,nighata,List.mem_replicate]
  have k : (frame s t ws).distance = .intermediate ↔ s.away = true := by
    cases u : s.away <;> simp [frame,u]
  simp only [lower,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    exactCall.iff_spec,exactOneApart.iff_spec,Vocative,OneApart,j,k,inside,Keeps]
  have v : (frame s t ws).head.vocative = true := a
  simp only [v,true_and,and_true,Falls,Answer]
  change ((s.opening = .internal ∧ ws ≠ []) ∧
     ¬((s.opening = .internal ∧ ws ≠ []) ∧ s.away = true ∧ Answer ws)) ↔ _
  exact ⟨fun ⟨e,h⟩ => ⟨e.1,e.2,fun g => h ⟨e,g⟩⟩,
    fun ⟨u,v,h⟩ => ⟨⟨u,v⟩,fun g => h g.2⟩⟩


def pitch (s : Scene) (b : Bool) : Contour :=
  if b then nighata (Address.high s.noun) else Address.high s.noun

theorem audible (s : Scene) (a b : Bool) : pitch s a = pitch s b ↔ a = b := by
  cases a <;> cases b <;> simp [pitch,Address.distinct,(Address.distinct s.noun).symm]

def line (s : Scene) (t : Description) (vs : List Bool) : Contour :=
  pitch s (lower s t (effective s.left vs))

def Intonation (s : Scene) (vs : List Bool) (p : Contour) :=
  (Falls s (effective s.left vs) ∧ p = nighata (Address.high s.noun)) ∨
  (¬ Falls s (effective s.left vs) ∧ p = Address.high s.noun)

theorem line_iff (s : Scene) (t : Description) (vs : List Bool) (p : Contour)
    (a : t.word.vocative = true) : p = line s t vs ↔ Intonation s vs p := by
  simp only [line,Intonation,← lower_iff s t _ a]
  cases lower s t (effective s.left vs) <;> simp [pitch]

abbrev Record := Address.History × List Bool
abbrev Sound := String × Contour

def generate (s : Scene) : List (Record × Sound) :=
  (Address.run s.noun).flatMap fun (h,w) =>
    if AccentBases.vocative ⟨Address.lexical s.noun h,Address.initial s.noun⟩ then
      let t := focus s h w
      (paths t true s.left).map fun vs => ((h,vs),w,line s t vs)
    else []

def Allows (s : Scene) (r : Record) (o : Sound) :=
  Address.All s.noun r.1 o.1 ∧
  Valid (target s r.1.affix.num o.1) [] s.left r.2 ∧ Intonation s r.2 o.2

-- connects: Panini.Whole.AddressAccent | Panini.Whole.AddressPaths | certified | Check a call from the selected affix through initial pitch, visibility, lowering and its intermediate-distance exception.
theorem certified (s : Scene) (r : Record) (o : Sound) :
    (r,o) ∈ generate s ↔ Allows s r o := by
  obtain ⟨h,vs⟩ := r
  obtain ⟨w,p⟩ := o
  change _ ↔ Address.All s.noun h w ∧ Valid (target s h.affix.num w) [] s.left vs ∧
    Intonation s vs p
  simp only [generate,List.mem_flatMap,Prod.exists]
  constructor
  · rintro ⟨j,u,f,m⟩
    rw [if_pos ((Address.accent f _).mpr rfl),identity (s := s) f] at m
    obtain ⟨z,k,g⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq] at g
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := g
    exact ⟨(Address.complete ..).mp f,(exhaustive _ [] _ _).mp k,
      (line_iff _ _ _ _ rfl).mp rfl⟩
  · rintro ⟨j,k,m⟩
    have f := (Address.complete ..).mpr j
    refine ⟨h,w,f,?_⟩
    rw [if_pos ((Address.accent f _).mpr rfl),identity (s := s) f]
    exact List.mem_map.mpr ⟨vs,(exhaustive _ [] _ _).mpr k,
      by rw [← (line_iff s (target s h.affix.num w) _ _ rfl).mpr m]⟩

def grammar : Pass Scene Record Sound where
  accepts s := Address.Domain s.noun
  allows := Allows
  run := generate
  checked := certified
  progress s := by
    change Address.grammar.accepts s.noun ↔ _
    rw [Address.grammar.progress]
    constructor
    · rintro ⟨h,w,j⟩
      obtain ⟨vs,k⟩ := progress (target s h.affix.num w) s.left
      exact ⟨(h,vs),(w,line s (target s h.affix.num w) vs),j,k,
        (line_iff _ _ _ _ rfl).mp rfl⟩
    · rintro ⟨r,o,f,_⟩
      exact ⟨r.1,o.1,f⟩

end Panini.Whole.Calls
