import Panini.Whole.GotraPair

namespace Panini.Whole.AfterVerb
open Batch Certified SentenceAccent
open B183 (Contour Tone nighata)
open Repetition.Finite (Unprefixed ContinuationSpec Immediate Critic)

def protects (i : Input) :=
  Tin.receives .continuation (inner i).context.analysis (Tin.actual (inner i))

def visible (i : Input) :=
  Candidate (Tin.actual (inner i)) ∧ Unprefixed (Tin.actual (inner i))

theorem reciprocal (i : Input) :
    protects i = true ↔ visible i ∧ Gotra (word i.noun) := by
  rw [protects,Tin.receives,Tin.inspect_ok]
  change ContinuationSpec ⟨⟨Tin.actual (inner i),[],[]⟩,.nextWord⟩ ↔ _
  have e : (Tin.actual (inner i)).right = word i.noun :: i.verb.external.right := rfl
  simp [ContinuationSpec,Repetition.Finite.Touches,e,Immediate,word,Keeps,visible,and_assoc]

theorem complement (n : Noun) :
    Critic (word n) ↔ n.link = .direct ∧ n.sense = .censure ∧ ¬ Gotra (word n) := by
  simp [Critic,word]

def censure (i : Input) :=
  VerbalGroup.Blamed i.verb.blame (outside i)

theorem only_other (i : Input) :
    censure i ↔ (finiteWord i).kind = .tin ∧ i.verb.external.opening = .internal ∧
      i.verb.blame.focus = .act ∧ i.noun.link = .direct ∧ i.noun.sense = .censure ∧
      ¬ Gotra (word i.noun) := by
  have e : (outside i).right = word i.noun :: i.verb.external.right := rfl
  rw [censure,VerbalGroup.Blamed,e]
  simp [complement]
  rfl

theorem incompatible (i : Input) (a : censure i) :
    applies (finiteWord i) i.noun = false ∧ protects i = false := by
  have b := ((only_other i).mp a).2.2.2.2.2
  simp [← Bool.not_eq_true,due,Due,reciprocal,b]

theorem joint (i : Input) (h : Valid i) (k : visible i) (a : i.noun.opening = .internal) :
    applies (finiteWord i) i.noun = protects i := by
  have b : (finiteWord i).kind = .tin := h.2.1
  exact Bool.eq_iff_iff.mpr (by simp [due,Due,b,a,reciprocal,k])

theorem excludes_prefix {i : Input} (h : visible i) : i.verb.before = [] := by
  have e : (Tin.actual (inner i)).left =
      Calls.bare (((((context i).prefixes.map Prod.fst).map
        VerbalGroup.prefixPrior).reverse) ++ i.verb.external.prior) := rfl
  obtain ⟨w,ws,k,d⟩ := h.2
  rw [e,← List.map_reverse] at k
  cases t : ((context i).prefixes.map Prod.fst).reverse with
  | nil =>
    simpa [context,place,VerbalGroup.input] using t
  | cons x xs =>
    rw [t,List.map_cons,List.cons_append,Calls.bare,if_neg (by simp [Calls.internal,VerbalGroup.prefixPrior,VerbalGroup.prefixWord])] at k
    obtain ⟨rfl,_⟩ := List.cons.inj k
    exact (d rfl).elim


theorem mandatory {i : Input} (h : protects i = true) :
    Tin.Required (inner i).context.analysis (Tin.actual (inner i)) (inner i).contour := by
  exact ⟨.finalRule .continuation,(Tin.receives_iff ..).mp h,rfl⟩

theorem blocks {i : Input} (h : protects i = true) : ¬ censure i :=
  fun a => Bool.noConfusion (h.symm.trans (incompatible i a).2)

theorem retained {i : Input} {b : Bool} {q : Contour} (h : protects i = true)
    (t : Tin.Derives (inner i) b q) : b = true := by
  have a := (Tin.visibility t.1 b).mp t.2.2
  cases b
  · exact (a.2 (mandatory h)).elim
  · rfl

def praises (i : Input) := VerbalGroup.Admired (outside i)

theorem fixed {i : Input} {bs : Bool × Bool} {p : VerbalGroup.Pitches}
    (h : protects i = true) (k : ¬ praises i)
    (t : VerbalGroup.Derives (context i) bs p) : bs = (true,true) := by
  obtain ⟨b,c⟩ := bs
  have a : b = true := retained h t.1
  subst b
  cases c
  · have u := t.2.1.1
    exact ((blocks h) (u.resolve_left k)).elim
  · rfl

end Panini.Whole.AfterVerb
