import Panini.Whole.DeclStablePath
import Panini.Whole.TinSentence

/-!
# Sentence accent for the finite word of a recovered event

Keep the three incoming vowel pitches separate from the unaccented
IAST text. The final verb, its number, the identity of the controller,
and the local preceding words come from the analysis. The supplied
outer context ends before the first nominal mention. Local words are
nonvocative and the finite form is internal. No inference of the
lexical accent or phonetic sandhi of tones is intended.
-/

namespace Panini.Whole.DeclPitch
open Batch Grammar Certified SentenceAccent
open B183 (Tone Contour)
open DeclLine (Item)
open DeclStory (Reading Replays)
open DeclChain (Scene)
open DeclRosterExact (ask ids)
open B063 (Count)
open Integration.NumberCase (number?)

structure Score where
  first : Tone
  second : Tone
  third : Tone
  outer : Tin.Context := {}

def num : Count → Number
  | .sg => .singular
  | .du => .dual
  | .pl => .plural

def row : B063.Case → SentenceAccent.Case
  | .nom => .nominative
  | .acc => .accusative
  | .instr => .instrumental
  | .dat => .dative
  | .abl => .ablative
  | .gen => .genitive
  | .loc => .locative

def nominal (first : Bool) (z : Item) : Calls.Prior :=
  ⟨⟨{key := DeclLine.base first z ++ "a",kind := .sup,
      vibhakti := row (DeclParty.row z.role),
      number := num ((number? z.focus.count).getD .sg)},z.focus.id,[]⟩,.internal⟩

def prior : Bool → List Item → List Calls.Prior
  | _,[] => []
  | first,z :: zs => nominal first z :: prior false zs

def cue (q : DrinkGrade.Cue) : Calls.Prior :=
  ⟨⟨{key := "a" ++ DrinkGrade.tail q},0,[]⟩,.internal⟩

def input (score : Score) (vedic : Bool) (z : Reading) (q : DrinkGrade.Cue)
    (e : Sight.Event) (n : Count) : Tin.Input :=
  let head : Word :=
    {key := Sight.finite e n,kind := .tin,number := num n,
     person := .third,expressed := [.agent z.1],motion := e == .cross}
  let left := cue q :: (prior true z.2).reverse ++ score.outer.prior
  ⟨head,[score.first,score.second,score.third],
    {score.outer with
      prior := left, opening := .internal, vedic := vedic,
      analysis := {score.outer.analysis with firstAgent := z.1}}⟩

/-- The executable reader uses the word recovered at the right edge. -/
def pitches (score : Score) (vedic : Bool) (s : Scene) (z : Reading) :=
  match DeclListen.header s.text with
  | none => []
  | some (_,q,e,n) => Tin.generate (input score vedic z q e n)

/-- The specification uses the event and the actor's population.
The pitch contour must belong to that very word at the right edge. -/
def Derives (score : Score) (vedic : Bool) (s : Scene) (z : Reading)
    (b : Bool) (u : Contour) :=
  ∃ n, number? (s.roster.pop z.1) = some n ∧
    (∃ pre, s.text = pre ++ DrinkGrade.tail s.roster.adverb.cue ++
      Sight.finite s.roster.facts.action n) ∧
    Tin.Derives (input score vedic z s.roster.adverb.cue s.roster.facts.action n) b u

variable {s : Scene} {z : Reading}

theorem recover (h : Replays s.roster z.1 z.2 s.text) :
    ∃ pre n, DeclListen.header s.text =
      some (pre,s.roster.adverb.cue,s.roster.facts.action,n) ∧
      number? (s.roster.pop z.1) = some n := by
  let r := ask s.roster z.1 (ids z.2)
  obtain ⟨j,k⟩ := DeclIntent.covered (h _ (List.Perm.refl _))
  have ok : DeclIntent.ready r s.text = true := by
    by_cases b : DeclIntent.ready r s.text = true
    · exact b
    change DeclIntent.result r s.text j = some z.2 at k
    simp [DeclIntent.result,DeclIntent.get,b] at k
  rw [DeclIntent.ready] at ok
  cases e : DeclListen.header s.text with
  | none => simp [e] at ok
  | some p =>
    obtain ⟨pre,q,v,n⟩ := p
    simp only [e,Option.any_some,DeclIntent.guard,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨_,eq⟩,ev⟩,b⟩ := ok
    subst q v
    exact ⟨pre,n,rfl,b⟩

-- connects: Panini.Whole.DeclIntent | Panini.Whole.TinSentence | exact | Recovering a finite verb supplies both its agreement and the local left context for sentence accent.
theorem exact (h : Replays s.roster z.1 z.2 s.text)
    (score : Score) (vedic b : Bool) (u : Contour) :
    (b,u) ∈ pitches score vedic s z ↔ Derives score vedic s z b u := by
  obtain ⟨pre,n,e,p⟩ := recover (s := s) (z := z) h
  have w := (VerbTail.read_iff ..).mp ((DeclListen.header_iff ..).mp e)
  simp only [pitches,e,Tin.certified,Derives,p,Option.some.injEq,exists_eq_left,exists_eq_left']
  exact ⟨fun t => ⟨⟨pre,w⟩,t⟩,And.right⟩

private theorem numbers {f : DeclLine.Frame} {q : DrinkGrade.Cue} {first : Bool}
    {xs : List Item} {w : String} (p : DeclLine.Pieces f q first xs w) :
    ∀ x ∈ xs, 0 < x.focus.count := by
  induction xs generalizing first w with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,v,h,k,_⟩ := p
    intro y m
    rcases List.mem_cons.mp m with rfl|r
    · exact ((DeclLine.ready ..).mp ⟨u,h⟩).1.2.1
    · exact ih k y r

/-- The default for an unattested zero population is never reached
for the mentions in a successful analysis. -/
theorem population (h : Replays s.roster z.1 z.2 s.text) (x : Item) (m : x ∈ z.2) :
    number? x.focus.count ≠ none := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · contradiction
  obtain ⟨_,v⟩ := (DeclStory.replay ..).mp h
  change DeclProgram.Derives _ _ _ _ at v
  obtain ⟨_,_,_,_,_,_,_,p,_⟩ := v
  exact fun e => Nat.ne_of_gt (numbers p x m) ((Integration.NumberCase.count_iff _).1.mp e)

theorem range (h : Replays s.roster z.1 z.2 s.text) (score : Score) (vedic : Bool) :
    (pitches score vedic s z).Nodup ∧
    ((pitches score vedic s z).length = 1 ∨ (pitches score vedic s z).length = 2) := by
  obtain ⟨pre,n,e,_⟩ := recover (s := s) (z := z) h
  simp only [pitches,e,Tin.generate,input,beq_self_eq_true,Bool.not_false,
    Bool.and_self,if_true,Tin.resolve,Tin.choices]
  split
  · simp
  · split <;> simp

end Panini.Whole.DeclPitch
