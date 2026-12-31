import Panini.Whole.AccentSpan
import Panini.Whole.CommandVerb

namespace Panini.Whole.VerbalGroup
open Batch Certified SentenceAccent Repetition.Finite
open B183 (Contour Tone nighata)

/-!
# From a singular command to a pitched verbal group

The word field records the spelling after the prefix junction.
The contours refer to the preceding stage. In particular the a and
i in pra + iṣya are still separate when we submit the pitches.
-/

namespace Commands
open Directive (Speech Verb)

structure Plan where
  speech : Speech
  verb : Verb
  initial : Contour
  stem : Contour
  ending : Contour
  context : Tin.Context
  blame : Blame := {}

def stem : Verb → String
  | .say | .repeatAfter => "brū"
  | .send => "iṣya"

def ending : Verb → String
  | .say | .repeatAfter => "hi"
  | .send => ""

def key (v : Verb) := stem v ++ ending v

def root : Verb → Particles.Root
  | .say | .repeatAfter => .other "brū"
  | .send => .other "iṣ"

def size (s : String) := (B133.nuclei s.data).length

def sizes : Verb → Nat × Nat × Nat
  | .say => (0,1,1)
  | .repeatAfter => (2,1,1)
  | .send => (1,2,0)

def Compatible (i : Plan) :=
  i.context.vedic = false ∧
  i.initial.length = size (String.join (Directive.preverbs i.verb)) ∧
  i.stem.length = size (stem i.verb) ∧ i.ending.length = size (ending i.verb)

def fits (i : Plan) :=
  !i.context.vedic && (i.initial.length,i.stem.length,i.ending.length) == sizes i.verb

theorem sizes_ok (v : Verb) : sizes v =
    (size (String.join (Directive.preverbs v)),size (stem v),size (ending v)) := by
  cases v <;> rfl

theorem fits_iff (i : Plan) : fits i = true ↔ Compatible i := by
  simp [fits,sizes_ok,Compatible]

def request (i : Plan) : Request where
  verb := {key := key i.verb,kind := .tin,lakara := .lot,person := .addressee,
           expressed := [.agent i.speech.actor.id]}
  action := ⟨i.speech.event,root i.verb,false⟩
  before := (Directive.preverbs i.verb).map fun w =>
    ({item := .lexeme w,related := [i.speech.event]},i.initial)
  stem := i.stem
  ending := i.ending
  external := i.context
  blame := i.blame

theorem same_prefixes (i : Plan) :
    (head (input (request i))).preverbs = Directive.preverbs i.verb := by
  simp [head,input,request,Function.comp_def,Gati.key]

theorem licenses (i : Plan) : Licensed (request i) := by
  refine ⟨?_,aligned _ _⟩
  cases e : i.verb <;>
    simp [request,e,Directive.preverbs,span,Gati.left,Gati.prepare,attached,
      Gati.Assign,Gati.Legal,Gati.Prior,Gati.Named,Stack.KP,Stack.context,
      B017.candidates,Gati.Linked,Stack.Basis,Stack.Member,Gati.token,Gati.key,B015.pradi]

def Ready (i : Plan) := Compatible i ∧ Directive.Eligible i.speech

abbrev Record := Directive.Trace × Bool × Bool
abbrev Form := String × Pitches

def runPlan (order : Bool) (i : Plan) : List (Record × Form) :=
  if fits i then
    (Directive.verbs order i.speech i.verb).flatMap fun x =>
      (run (request i)).map fun y => ((x.1,y.1),(x.2,y.2))
  else []

def Outcome (i : Plan) (r : Record) (w : Form) :=
  Ready i ∧ r.1 = (Directive.hi false,Directive.finalSlot i.verb) ∧
  w.1 = Directive.target i.verb ∧ Derives (input (request i)) r.2 w.2

theorem plan (order : Bool) (i : Plan) (r : Record) (w : Form) :
    (r,w) ∈ runPlan order i ↔ Outcome i r w := by
  cases h : fits i with
  | false =>
    have a : ¬ Compatible i := by simp [← fits_iff,h]
    simp [Outcome,Ready,a,runPlan,h]
  | true =>
    obtain ⟨x,y⟩ := r
    obtain ⟨v,p⟩ := w
    rw [runPlan,if_pos h,List.mem_flatMap]
    constructor
    · rintro ⟨⟨u,s⟩,k,g⟩
      obtain ⟨⟨b,q⟩,l,d⟩ := List.mem_map.mp g
      simp only [Prod.mk.injEq] at d
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := d
      obtain ⟨j,t,f⟩ := (Directive.spells_iff ..).mp k
      exact ⟨⟨(fits_iff _).mp h,j⟩,t,f,((parses ..).mp l).2⟩
    · rintro ⟨⟨_,k⟩,d,e,l⟩
      exact ⟨(x,v),(Directive.spells_iff ..).mpr ⟨k,d,e⟩,
        List.mem_map.mpr ⟨(y,p),(parses ..).mpr ⟨licenses _,l⟩,rfl⟩⟩


theorem progress_plan (i : Plan) : Ready i ↔ ∃ r w, Outcome i r w := by
  constructor
  · intro h
    obtain ⟨bs,r,k⟩ := (progress (input (request i))).mp ⟨rfl,rfl⟩
    exact ⟨((Directive.hi false,Directive.finalSlot i.verb),bs),
      (Directive.target i.verb,r),h,rfl,rfl,k⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def say (order : Bool) : Pass Plan Record Form where
  accepts := Ready
  allows := Outcome
  run := runPlan order
  checked := plan order
  progress := progress_plan

theorem pronounced (order : Bool) (i : Plan) (w : String) (p : Pitches) :
    (w,p) ∈ (say order).outputs i ↔
    Ready i ∧ w = Directive.target i.verb ∧ p ∈ grammar.outputs (input (request i)) := by
  rw [Pass.realizes,complete]
  constructor
  · rintro ⟨r,a,_,t,l⟩
    exact ⟨a,t,r.2,l⟩
  · rintro ⟨a,t,bs,l⟩
    exact ⟨((Directive.hi false,Directive.finalSlot i.verb),bs),a,rfl,t,l⟩

theorem two_orders (i : Plan) (w : Form) :
    w ∈ (say true).outputs i ↔ w ∈ (say false).outputs i := by
  cases w
  rw [pronounced,pronounced]

theorem alignment (i : Plan) (order : Bool) (r : Record) (w : Form)
    (h : (r,w) ∈ runPlan order i) :
    Agreement.CertifiedChoice i.speech.actor i.speech.associate .parasmai Directive.sip ∧
    (Directive.following r.1.1).marks = ['N'] ∧
    (head (input (request i))).preverbs = Directive.preverbs i.verb ∧
    w.2.stem.length = size (stem i.verb) ∧ w.2.ending.length = size (ending i.verb) := by
  obtain ⟨⟨a,k⟩,e,_,u⟩ := (plan ..).mp h
  have n := Directive.marked i.speech (Directive.hi false)
    ((Directive.choices ..).mpr ⟨k.2,.inl rfl⟩)
  have p := shape ((complete (input (request i)) w.2).mpr ⟨r.2,u⟩)
  rw [e]
  exact ⟨n.1,n.2.2.2.2,same_prefixes i,p.2.1.trans a.2.2.1,p.2.2.trans a.2.2.2⟩

end Commands

end Panini.Whole.VerbalGroup
