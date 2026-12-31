import Panini.Whole.PlutaHail

/-!
# From a speech act to the lengthened vowel

This derivation is for a distant call requiring extra effort, in
ordinary speech, at the end of the sentence. The spelling remains
unaccented IAST. Parallel lists carry the two nuclear projections.
An empty first list means no independently supplied address particle.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

abbrev Trace := Calls.Record × B183.Contour
abbrev Output := String × Pair

def continueWith (q : Request) (r : Calls.Record) (w : String) (ts : B183.Contour) :=
  (parse q.noun r.1 ts).toList.flatMap fun xs => form q r.1 w xs

def Following (q : Request) (r : Calls.Record) (w : String) (ts : B183.Contour) (o : Pair) :=
  ∃ xs, Scan q.noun r.1 ts xs ∧ Realizes q r.1 w xs o

theorem following_iff (q : Request) (r : Calls.Record) (w : String) (ts : B183.Contour)
    (o : Pair) :
    o ∈ continueWith q r w ts ↔ Following q r w ts o := by
  simp [continueWith,Following,forms,Option.mem_def,parse_iff]

theorem feeds (q : Request) (a : Prepared q) (r : Calls.Record) (w : String)
    (ts : B183.Contour) (u : Calls.Allows (scene q) r (w,ts)) :
    ∃ o, Following q r w ts o := by
  obtain ⟨xs,k,z⟩ := parsed u
  have j := (parse_iff ..).mp k
  cases e : q.particle with
  | none =>
    have g := (site_iff q r.1 w a u.1).mpr e
    obtain ⟨o,m⟩ := (exists_target q.reading ..).mpr ⟨g,z⟩
    exact ⟨([],o),xs,j,.inl ⟨rfl,m⟩⟩
  | some p =>
    exact ⟨(expected p,line xs),xs,j,.inr ⟨p,e,(particle_iff ..).mpr ⟨a.1,rfl⟩,rfl⟩⟩

def generate (q : Request) : List (Trace × Output) :=
  if ready q then
    (Calls.generate (scene q)).flatMap fun (r,w,ts) =>
      (continueWith q r w ts).map fun o => ((r,ts),w,o)
  else []

def Allows (q : Request) (h : Trace) (o : Output) :=
  Prepared q ∧ Calls.Allows (scene q) h.1 (o.1,h.2) ∧ Following q h.1 o.1 h.2 o.2

-- connects: Panini.Whole.AddressSentence | Panini.Whole.PlutaHail | certified | Connect the word, pitch history, vowel-to-phone scan and the choice of where to prolong a distant call.
theorem certified (q : Request) (h : Trace) (o : Output) :
    (h,o) ∈ generate q ↔ Allows q h o := by
  obtain ⟨r,ts⟩ := h
  obtain ⟨w,y⟩ := o
  change _ ↔ Prepared q ∧ Calls.Allows (scene q) r (w,ts) ∧ Following q r w ts y
  rw [generate]
  split
  · rename_i a
    rw [and_iff_right ((ready_iff q).mp a)]
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨u,v,b⟩,j,k⟩
      obtain ⟨z,m,e⟩ := List.mem_map.mp k
      simp only [Prod.mk.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := e
      exact ⟨(Calls.certified ..).mp j,(following_iff ..).mp m⟩
    · rintro ⟨j,m⟩
      exact ⟨(r,w,ts),(Calls.certified ..).mpr j,
        List.mem_map.mpr ⟨y,(following_iff ..).mpr m,rfl⟩⟩
  · rename_i a
    simp [mt (ready_iff q).mpr a]

def Domain (q : Request) := Prepared q ∧ Address.Domain q.noun

def grammar : Pass Request Trace Output where
  accepts := Domain
  allows := Allows
  run := generate
  checked := certified
  progress q := by
    change (Prepared q ∧ Calls.grammar.accepts (scene q)) ↔ _
    rw [Calls.grammar.progress]
    constructor
    · rintro ⟨a,r,⟨w,ts⟩,u⟩
      obtain ⟨o,k⟩ := feeds q a r w ts u
      exact ⟨(r,ts),(w,o),a,u,k⟩
    · rintro ⟨⟨r,ts⟩,⟨w,o⟩,a,u,_⟩
      exact ⟨a,r,(w,ts),u⟩

theorem preserved (q : Request) (a : Prepared q) (r : Calls.Record)
    (w : String) (ts : B183.Contour) :
    (r,w,ts) ∈ Calls.generate (scene q) ↔ ∃ o, ((r,ts),w,o) ∈ generate q := by
  rw [Calls.certified]
  constructor
  · intro u
    obtain ⟨o,g⟩ := feeds q a r w ts u
    exact ⟨o,(certified ..).mpr ⟨a,u,g⟩⟩
  · rintro ⟨o,k⟩
    exact ((certified ..).mp k).2.1

end Panini.Whole.Pluta
