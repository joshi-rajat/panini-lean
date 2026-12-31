import Panini.Whole.PlutaFinal

/-!
# Which word carries the length in a distant call?

A single identified he or hai can intervene anywhere before the
sentence-final name. Only particles of address have those normalized
keys. The feature is supplied on the raw word, before 8.1.72.
All lists in the scene are nearest first. We reverse them for the
ordered sentence keys of 8.2.84 and 8.2.85.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)

inductive Hail where
  | he | hai
  deriving DecidableEq

def Hail.key : Hail → String
  | .he => "he" | .hai => "hai"

def Hail.sound : Hail → Vocalic
  | .he => .e | .hai => .ai

def Hail.token (p : Hail) : Calls.Prior :=
  ⟨⟨{key := p.key,kind := .nipata},0,[]⟩,.internal⟩

structure Particle where
  kind : Hail
  pitch : WordEndings.Tone
  earlier : List Calls.Prior := []

structure Request where
  noun : Address.Input
  attributes : List String := []
  opening : SentenceAccent.Opening := .internal
  nearer : List Calls.Prior := []
  particle : Option Particle := none
  effort : Bool := true
  reading : Reading := .finalOnly

def beyond : Option Particle → List Calls.Prior
  | none => []
  | some p => p.kind.token :: p.earlier

def scene (q : Request) : Calls.Scene :=
  ⟨q.noun,q.attributes,q.nearer ++ beyond q.particle,q.opening,false⟩

def keys (xs : List Calls.Prior) :=
  xs.reverse.map (·.description.word.key)

def prior (q : Request) := keys (scene q).left

def Clear (xs : List Calls.Prior) := "hai" ∉ keys xs ∧ "he" ∉ keys xs

def Prepared (q : Request) :=
  q.effort = true ∧ Clear q.nearer ∧ ∀ p, q.particle = some p → Clear p.earlier

def clear (xs : List Calls.Prior) := !(keys xs).any WordEndings.calls

def ready (q : Request) :=
  q.effort && clear q.nearer && q.particle.all (fun p => clear p.earlier)

theorem clear_iff (xs : List Calls.Prior) : clear xs = true ↔ Clear xs := by
  simp [clear,Clear,WordEndings.calls,List.any_eq_true]
  exact ⟨fun h => ⟨fun k => (h _ k).1 rfl,fun k => (h _ k).2 rfl⟩,
    fun ⟨a,b⟩ _ k => ⟨fun e => a (e ▸ k),fun e => b (e ▸ k)⟩⟩

theorem ready_iff (q : Request) : ready q = true ↔ Prepared q := by
  cases e : q.particle <;> simp [ready,Prepared,clear_iff,e,and_assoc]

theorem earlier (q : Request) (p : Particle) (e : q.particle = some p) :
    prior q = keys p.earlier ++ p.kind.key :: keys q.nearer := by
  simp [prior,scene,e,beyond,keys,Hail.token]

theorem blocks (q : Request) (p : Particle) (e : q.particle = some p)
    (t : Repetition.Finite.Description) :
    ¬ ConsonantChoice.AddressSite (fromCall (prior q) t) := by
  rw [earlier q p e]
  cases h : p.kind <;> simp [ConsonantChoice.AddressSite,fromCall,Hail.key]

theorem apart (x : Address.Input) (h : Address.History) (w : String)
    (u : Address.All x h w) : w ≠ "hai" ∧ w ≠ "he" := by
  obtain ⟨b,n,_,_,rfl⟩ := u
  have g := (Address.recover b n).1
  have a : Address.column "hai" = none := by decide
  have d : Address.column "he" = none := by decide
  constructor <;> intro e <;> rw [e] at g
  · rw [a] at g; contradiction
  · rw [d] at g; contradiction

def focus (q : Request) (h : Address.History) (w : String) :=
  Calls.focus (scene q) h w

theorem site_iff (q : Request) (h : Address.History) (w : String)
    (a : Prepared q) (u : Address.All q.noun h w) :
    ConsonantChoice.AddressSite (fromCall (prior q) (focus q h w)) ↔
    q.particle = none := by
  cases e : q.particle with
  | some p => simp [blocks q p e]
  | none =>
    have f := Calls.identity (s := scene q) ((Address.complete ..).mpr u)
    have j : prior q = keys q.nearer := by simp [prior,scene,e,beyond]
    rw [focus,f,j]
    obtain ⟨d,g⟩ := apart _ _ _ u
    simp [fromCall,ConsonantChoice.AddressSite,Calls.target,a.2.1.1,a.2.1.2,d,g]


/-- The same computation as the near call is legitimate before the
protraction because the intermediate exception is inactive at both
distances. This equality is independent of the effective word list. -/
theorem far (q : Request) (t : Repetition.Finite.Description)
    (ws : List SentenceAccent.Word) :
    let f := {Calls.frame (scene q) t ws with distance := SentenceAccent.Distance.far}
    let p := Address.high q.noun
    Calls.lower (scene q) t ws =
      (SentenceAccent.run SentenceAccent.address .lower ⟨f,p,B183.nighata p⟩ &&
        !SentenceAccent.run SentenceAccent.intermediate .retain ⟨f,p,p⟩) := by
  simp [Calls.lower,SentenceAccent.run,SentenceAccent.intermediate,SentenceAccent.address,
    SentenceAccent.interior,Calls.frame,scene]

def outside (q : Request) (p : Particle) (w : String) (out : Line) : WordEndings.Call :=
  {addressed := true,extraEffortNeeded := q.effort,earlier := keys p.earlier,
   word := p.kind.key,vocative := false,later := keys q.nearer ++ [w],
   span := ⟨[⟨p.kind.sound,p.pitch,false⟩],out⟩}

def expected (p : Particle) : Line := [⟨p.kind.sound,.high,true⟩]

theorem particle_iff (q : Request) (p : Particle) (w : String) (out : Line) :
    WordEndings.particleCall (outside q p w out) = true ↔
      q.effort = true ∧ out = expected p := by
  rw [WordEndings.exactParticleCall.iff_spec,WordEndings.ParticleCallSpec,
    ← WordEndings.changeLast_iff]
  cases h : p.kind <;>
    simp [outside,h,Hail.key,expected,WordEndings.changeLast,WordEndings.changeFirst,
      prolong] <;> exact fun _ => eq_comm

abbrev Pair := Line × Line

def form (q : Request) (h : Address.History) (w : String) (xs : List Beat) : List Pair :=
  match q.particle with
  | none => (target q.reading (prior q) (focus q h w) xs).map ([],·)
  | some p =>
    if WordEndings.particleCall (outside q p w (expected p)) then [(expected p,line xs)]
    else []

def Realizes (q : Request) (h : Address.History) (w : String) (xs : List Beat) (o : Pair) :=
  (o.1 = [] ∧ Selected q.reading (prior q) (focus q h w) xs o.2) ∨
  (∃ p, q.particle = some p ∧ WordEndings.particleCall (outside q p w o.1) = true ∧
    o.2 = line xs)

theorem excluded (q : Request) (p : Particle) (e : q.particle = some p)
    (h : Address.History) (w : String) (xs : List Beat) (o : Line) :
    ¬ Selected q.reading (prior q) (focus q h w) xs o :=
  fun m => blocks q p e _ ((exists_target ..).mp ⟨o,m⟩).1

theorem forms (q : Request) (h : Address.History) (w : String)
    (xs : List Beat) (o : Pair) :
    o ∈ form q h w xs ↔ Realizes q h w xs o := by
  obtain ⟨u,v⟩ := o
  cases e : q.particle with
  | none =>
    simp [form,Realizes,e,resolve]
    exact and_comm
  | some p =>
    simp only [Realizes,form,e,excluded q p e,particle_iff]
    cases q.effort <;> simp

end Panini.Whole.Pluta
