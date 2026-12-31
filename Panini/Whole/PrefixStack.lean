import Panini.Whole.Particles
import Panini.Certified.Particles

/-!
# Recover the verbal placement obligation of a prādi occurrence

A span has one governing predicate. The input word is a normalized
lexical key before sandhi. Any extra verb associations have to name
the same node to affect this check. Other sources of gati are outside
this experiment. An ordinary non-prādi word is an interruption.
-/

namespace Panini.Whole.Stack
open Batch Certified.Particles
open B017 (Frame Particle)
open Certified.Person (Label)

structure Token where
  word : String
  sense : Frame := .other
  reference : Reference := .nonSubstantial
  related : List Nat := []

def key : Particle → String
  | .anu => "anu"
  | .upa => "upa"
  | .apa => "apa"
  | .pari => "pari"
  | .ang => "ā"
  | .prati => "prati"
  | .abhi => "abhi"
  | .adhi => "adhi"
  | .su => "su"
  | .ati => "ati"
  | .api => "api"

def heads : List Particle :=
  [.anu,.upa,.apa,.pari,.ang,.prati,.abhi,.adhi,.su,.ati,.api]

def read (w : String) := heads.find? fun p => key p == w

theorem lexical (w : String) (p : Particle) :
    read w = some p ↔ w = key p := by
  constructor
  · intro h
    have t : (key p == w) = true := List.find?_some (p := fun j => key j == w) h
    exact (beq_iff_eq.mp t).symm
  · rintro rfl
    cases p <;> decide

theorem listed (p : Particle) : key p ∈ B015.pradi := by cases p <;> decide

def ask (a : Action) (x : Token) (tags : List B015.Tag) : Query :=
  {item := .lexeme x.word,action := a,related := x.related,reference := x.reference,result := tags}

def Member (x : Token) := x.word ∈ B015.pradi ∧ x.reference = .nonSubstantial

def registered (a : Action) (x : Token) :=
  classifyPradi (ask a x [.nipata])

def marked (a : Action) (x : Token) :=
  upasarga (ask a x [.nipata,.upasarga]) &&
    combined (ask a x [.nipata,.upasarga,.gati])

theorem pradi_iff (a : Action) (x : Token) (tags : List B015.Tag) :
    pradi (ask a x tags) ↔ Member x := by simp [pradi,ask,Member]

theorem attached_iff (a : Action) (x : Token) (tags : List B015.Tag) :
    attached (ask a x tags) ↔ a.node ∈ x.related := by
  simp [attached,ask,List.mem_iff_append]

theorem registered_iff (a : Action) (x : Token) :
    registered a x = true ↔ Member x := by
  simp only [registered,exactPradi.iff_spec,pradiSpec,pradi_iff]
  simp [ask]

theorem marked_iff (a : Action) (x : Token) :
    marked a x = true ↔ Member x ∧ a.node ∈ x.related := by
  simp only [marked,Bool.and_eq_true,exactUpasarga.iff_spec,exactCombined.iff_spec,
    combinedSpec,upasargaSpec,attached_iff,pradi_iff]
  simp [ask]

/-- Resolve the optional context from attachment and root identity.
The experiment takes "before kṛñ" literally at the span being checked. -/
def context (a : Action) (before : Bool) (x : Token) : Frame :=
  match x.sense with
  | .authority _ =>
      if before && a.root == .krn && x.related.contains a.node then
        .authority .beforeKr else .authority .independent
  | f => f

def matchKP (a : Action) (before : Bool) (x : Token) : Option Particles.Occurrence :=
  if registered a x then (fun p => ⟨p,context a before x⟩) <$> read x.word
  else none

theorem matches_iff (a : Action) (before : Bool) (x : Token) (o : Particles.Occurrence) :
    matchKP a before x = some o ↔
      x.reference = .nonSubstantial ∧ x.word = key o.word ∧ o.meaning = context a before x := by
  rcases o with ⟨p,f⟩
  unfold matchKP
  split
  · rename_i h
    have m := ((registered_iff ..).mp h).2
    rw [Option.map_eq_some]
    simp [lexical,m]
    exact ⟨fun ⟨_,k,rfl,j⟩ => ⟨k,j.symm⟩,fun ⟨k,j⟩ => ⟨p,k,rfl,j.symm⟩⟩
  · rename_i h
    simp only [registered_iff,Member] at h
    simp only [reduceCtorEq,false_iff]
    rintro ⟨e,j,_⟩
    exact h ⟨j ▸ listed p,e⟩


def designates (a : Action) (b : Bool) (x : Token) :=
  (matchKP a b x).any Particles.accepts

def optionalKP (a : Action) (b : Bool) (x : Token) :=
  (matchKP a b x).any fun o => !(Particles.audit o []).isEmpty

def KP (a : Action) (b : Bool) (x : Token) :=
  x.reference = .nonSubstantial ∧
    ∃ p, x.word = key p ∧ p ∈ B017.candidates (context a b x)

def Choice (a : Action) (b : Bool) (x : Token) :=
  x.reference = .nonSubstantial ∧ x.word = "adhi" ∧
    (∃ d, x.sense = .authority d) ∧ b = true ∧ a.root = .krn ∧ a.node ∈ x.related

theorem any_iff {α : Type} (o : Option α) (p : α → Bool) :
    o.any p = true ↔ ∃ x, o = some x ∧ p x = true := by cases o <;> simp

theorem is_kp (a : Action) (b : Bool) (x : Token) :
    designates a b x = true ↔ KP a b x := by
  simp only [designates,any_iff,matches_iff,Particles.grants,Particles.names,KP]
  constructor
  · rintro ⟨⟨p,f⟩,⟨h,w,rfl⟩,c⟩
    exact ⟨h,p,w,c⟩
  · rintro ⟨h,p,w,c⟩
    exact ⟨⟨p,_⟩,⟨h,w,rfl⟩,c⟩

theorem krn (a : Action) (b : Bool) (x : Token) :
    context a b x = .authority .beforeKr ↔
    (∃ d, x.sense = .authority d) ∧ b = true ∧ a.root = .krn ∧ a.node ∈ x.related := by
  cases f : x.sense <;> simp [context,f,and_assoc]

theorem option (a : Action) (b : Bool) (x : Token) :
    optionalKP a b x = true ↔ Choice a b x := by
  simp only [optionalKP,any_iff,matches_iff,Bool.not_eq_true',Particles.withheld,
    Choice,← krn]
  constructor
  · rintro ⟨⟨_,_⟩,⟨h,w,j⟩,rfl,rfl⟩
    exact ⟨h,w,j.symm⟩
  · rintro ⟨h,w,j⟩
    exact ⟨⟨.adhi,.authority .beforeKr⟩,⟨h,w,j.symm⟩,rfl,rfl⟩

def Basis (a : Action) (x : Token) := Member x ∧ a.node ∈ x.related

theorem offered {a : Action} {b : Bool} {x : Token} (h : Choice a b x) :
    Basis a x ∧ KP a b x := by
  obtain ⟨r,w,j⟩ := h
  exact ⟨⟨⟨w ▸ listed .adhi,r⟩,j.2.2.2⟩,r,.adhi,w,by rw [(krn ..).mpr j]; decide⟩

/-- Only the presence of a verbal designation matters to the order rules. -/
def allow (a : Action) (b : Bool) (x : Token) (v : Bool) :=
  if v then marked a x && (!designates a b x || optionalKP a b x)
  else !marked a x || designates a b x

def Legal (a : Action) (b : Bool) (x : Token) (v : Bool) :=
  if v then Basis a x ∧ (¬ KP a b x ∨ Choice a b x)
  else ¬ Basis a x ∨ KP a b x

theorem allow_iff (a : Action) (b : Bool) (x : Token) (v : Bool) :
    allow a b x v = true ↔ Legal a b x v := by
  cases v <;> simp [allow,Legal,← Bool.not_eq_true,marked_iff,is_kp,option,Basis]

theorem ambivalent (a : Action) (b : Bool) (x : Token) :
    (allow a b x true = true ∧ allow a b x false = true) ↔ Choice a b x := by
  simp only [allow_iff,Legal,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨⟨p,k⟩,h⟩
    exact k.resolve_left (fun z => z (h.resolve_left (fun m => m p)))
  · intro v
    obtain ⟨p,h⟩ := offered v
    exact ⟨⟨p,.inr v⟩,.inr h⟩

end Panini.Whole.Stack
