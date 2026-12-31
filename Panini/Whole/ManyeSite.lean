import Panini.Whole.ManyeWords
import Panini.Whole.HiSpan

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)
open Repetition.Finite (Joke TeaseSpec tease exactTease)

structure Input where
  analysis : Reading
  gap : List Calls.Prior
  context : Tin.Context
  pitch : Contour

def invitation (s : Reading) : Word :=
  {key := "ehi",kind := .tin,link := .direct,lakara := .lot,person := .addressee,
   expressed := [.agent s.hearer],motion := true}

def person : B018.Person → SentenceAccent.Person
  | .uttama => .speaker
  | .madhyama => .addressee
  | .prathama => .third

def belief (s : Reading) (b : Agreement.Ending) (p : PairWords) : Word :=
  {key := p.think,kind := .tin,link := .direct,person := person b.person,
   expressed := [.agent s.hearer]}

def target (s : Reading) (a : Agreement.Ending) (p : PairWords) : Word :=
  {key := p.future,kind := .tin,lakara := .lrt,person := person a.person,
   expressed := [.agent s.speaker]}

def prior (w : Word) : Calls.Prior := ⟨⟨w,0,[]⟩,.internal⟩

def expression (i : Input) (a b : Agreement.Ending) (p : PairWords) : Tin.Input :=
  let s := i.analysis
  let left := i.gap ++ prior (belief s b p) :: prior (invitation s) :: i.context.prior
  ⟨target s a p,i.pitch,
    {i.context with prior := left,earlierVerbs := 0 :: 1 :: i.context.earlierVerbs}⟩

def location (i : Input) := (Calls.bare i.context.prior).length

def query (i : Input) (a b : Agreement.Ending) (p : PairWords) (out : Contour) : Joke :=
  ⟨⟨Tin.actual (expression i a b p),i.pitch,out⟩,invitation i.analysis,
   belief i.analysis b p,location i,i.analysis.joking⟩


def Gap (i : Input) :=
  ∃ w ws, Calls.bare i.gap = w :: ws ∧ w.kind ≠ .tin

def InScope (i : Input) := i.context.opening = .internal ∧ Gap i

theorem follows (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    (Tin.actual (expression i a b p)).left =
      Calls.bare i.gap ++ belief i.analysis b p :: invitation i.analysis ::
        Calls.bare i.context.prior := by
  simp only [Tin.actual,Tin.frame,expression,CausalHi.bare_append]
  rfl

theorem candidate_iff (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    Candidate (Tin.actual (expression i a b p)) ↔ InScope i := by
  rw [Candidate,follows]
  change (i.context.opening = .internal ∧ Kind.tin = .tin ∧ _) ↔ _
  unfold InScope Gap
  cases Calls.bare i.gap <;> simp [belief]

theorem sequence (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    Repetition.Finite.sentence (Tin.actual (expression i a b p)) =
    (Calls.bare i.context.prior).reverse ++ invitation i.analysis ::
      belief i.analysis b p :: ((Calls.bare i.gap).reverse ++
      target i.analysis a p :: i.context.right) := by
  rw [Repetition.Finite.sentence,follows]
  simp [Tin.actual,Tin.frame,expression]

theorem at_pair (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    let words := Repetition.Finite.sentence (Tin.actual (expression i a b p))
    words[location i]? = some (invitation i.analysis) ∧
    words[location i + 1]? = some (belief i.analysis b p) := by
  rw [sequence]
  simp [location,List.getElem?_append_right,Nat.add_sub_cancel_left]


def Names (p : PairWords) := p.think = "manye" ∨ p.think = "manyase"

theorem names (j : Bool) : Names (table j) := by
  cases j
  · exact .inr rfl
  · exact .inl rfl

theorem tone (i : Input) (a b : Agreement.Ending) (p : PairWords) (u : Contour) :
    TeaseSpec (query i a b p u) ↔
    InScope i ∧ Names p ∧ u = Tin.pitch i.pitch i.analysis.joking := by
  have low : Low (query i a b p u).q ↔ u = nighata i.pitch := by
    simp [Low,query,nighata,List.eq_replicate_iff]
  rw [TeaseSpec,low]
  obtain ⟨l,r⟩ := at_pair i a b p
  simp only [query,candidate_iff,l,r,eq_self_iff_true,true_and,Keeps]
  change (InScope i ∧ Lakara.lrt = .lrt ∧ Kind.tin = .tin ∧ ("ehi" : String) = "ehi" ∧
    Kind.tin = .tin ∧ Names p ∧ Link.direct = .direct ∧ Link.direct = .direct ∧ _) ↔ _
  cases i.analysis.joking <;> simp [Tin.pitch]

def checkPitch (i : Input) (a b : Agreement.Ending) (p : PairWords) :=
  tease (query i a b p (Tin.pitch i.pitch i.analysis.joking))

theorem test (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    checkPitch i a b p = true ↔ InScope i ∧ Names p := by
  rw [checkPitch,exactTease.iff_spec,tone]
  simp

end Panini.Whole.Manye
