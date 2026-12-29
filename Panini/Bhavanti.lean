import Panini.Catalog
import Panini.Conflict
import Panini.Derivation.Markers
import Panini.Integration.Engine
import Panini.Batch.B013
import Panini.Batch.B154
import Panini.Batch.B175
import Panini.Batch.B127
import Panini.Grammar.Phonemes

/-!
# When can jhi expand in a derivation of bhavanti?

A narrowly specified comparison of the problem in Peter Scharf's review
and the first example in Rishi Rajpopat's reply.

* https://sanskritlibrary.org/pub/scharf-ReviewOfRajpopat-InPaniniWeTrust.pdf#page=3
* https://list.indology.info/pipermail/indology/attachments/20230410/9738f590/attachment.pdf#page=1
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm

Take bhū, the ordinary agentive present, third plural, and begin after
inserting śap with its audible a. Retain its p marking for grade. The
two settings differ in whether the material before jhi must already
have fused to license 7.1.3. We explicitly compare the review's earlier
expanded state with a start *before* that expansion. Neither the
availability of every interleaving below nor the eligibility convention
is inferred from the text. The early contraction assumes the next
visible affix now controls grade, with no restoration of a deleted a.
The grade prohibition cited as 1.2.5 in the review is 1.1.5 in our edition.

The small state graph below is our experiment. Its paths are not a
claim about every derivation permitted by either scholar's full theory.
Use SLP1 inside the calculation and IAST in the reader.
-/

namespace Panini.Bhavanti
open Batch Grammar Integration
open Derivation.Markers (expand? thematicPlural thirdPlural)

inductive Gate where
  | span | fused
  deriving DecidableEq, Repr

inductive Stage where
  | start | raised | fused | early | both | ready | short | adjacent
  | target | rival
  deriving DecidableEq, Repr

inductive Rule where
  | grade | expand | av | contract | uv
  deriving DecidableEq, Repr

open Rule

def pieces : Stage → List String
  | .start => ["BU","a","Ji"]
  | .raised => ["Bo","a","Ji"]
  | .fused => ["Bava","Ji"]
  | .early => ["BU","a","anti"]
  | .both => ["Bo","a","anti"]
  | .ready => ["Bava","anti"]
  | .short => ["BU","anti"]
  | .adjacent => ["Bo","anti"]
  | .target => ["Bavanti"]
  | .rival => ["Buvanti"]

def anti : B175.Affix := {kind := .sarvaTin,first := 'a',rest := ['n','t','i']}

-- coverage: 1.2.4 | obstacle | The thematic śap and visible ending anti differ in p marking. Only the latter gets ordinary ṅit treatment.
-- coverage: 1.1.5 | obstacle | The choice of immediate affix changes grade eligibility for the same bhū.
-- coverage: 7.3.84 | obstacle | With śap, ordinary grade sends bhū to bho. With the visible anti controlling, the root stays bhū.
-- connects: Panini.Batch.B175 | Panini.Batch.B154 | obstacle | A ṅit trigger keeps the long ū that meets a at the root glide step.
theorem obstacle :
    B175.sap.ngit = false ∧ anti.ngit = true ∧
    B175.regular "BU".toList .simple B175.sap = "Bo".toList ∧
    B175.regular "BU".toList .simple anti = "BU".toList ∧
    B154.glide .root ['B'] 'U' anti.first anti.rest = "Buvanti".toList := by decide

-- coverage: 7.1.3 | slot | For the selected action entry and third plural, marker processing supplies jhi and the assumed simple base permits its expansion to anti.
-- connects: Panini.Derivation.Markers | Panini.Batch.B175 | slot | The actual expanded ending is the same material that controls grade in the early-contraction calculation.
theorem slot (f : B011.Frame) :
    Derivation.Markers.texts .action B008.bhu f thirdPlural = ["jhi"] ∧
    thematicPlural .action B008.bhu f = [anti.text] ∧
    expand? "BUa".toList "jhi" = some anti.text := by
  exact ⟨(Derivation.Markers.plural_path f).1,(Derivation.Markers.plural_path f).2.2.1,rfl⟩

/-- A reference span suffices for the first setting. The second demands
one piece before jhi. Inputs are kept as separate visible segments. -/
def allows (g : Gate) (left : List String) : Bool :=
  !left.isEmpty && (g == .span || left.length == 1)

-- coverage: 1.4.13 | span_test | On a nonempty sequence of visible pieces, selecting the span from the recorded host need not imply that it is already a single piece. The two tests disagree precisely at length at least two.
theorem span_test (left : List String) (aff : B013.Affix) :
    (allows .span left = true ↔
      (B013.anga (left.map B013.Piece.base) (.suffix aff) (some 0)).isSome = true) ∧
    (allows .span left ≠ allows .fused left ↔ 2 ≤ left.length) := by
  cases left with
  | nil => simp [allows,B013.anga]
  | cons h t => cases t <;> simp [allows,B013.anga]

def moves (g : Gate) : Stage → List (Rule × Stage)
  | .start => [(grade,.raised)] ++
    if allows g ["BU","a"] then [(expand,.early)] else []
  | .raised => [(av,.fused)] ++
    if allows g ["Bo","a"] then [(expand,.both)] else []
  | .fused => if allows g ["Bava"] then [(expand,.ready)] else []
  | .early => [(grade,.both),(contract,.short)]
  | .both => [(av,.ready),(contract,.adjacent)]
  | .ready => [(contract,.target)]
  | .short => [(uv,.rival)]
  | .adjacent => [(av,.target)]
  | _ => []

def level : Stage → Nat
  | .start => 4
  | .raised | .early => 3
  | .both | .fused => 2
  | .ready | .adjacent | .short => 1
  | .target | .rival => 0

private def bo (last : String) : List String :=
  (B126.junction true ⟨.internal,.root none,none⟩ [.p .bh] (.p .o) (.p .a) []).map
    fun fs => Phonemes.slp (fs.map Phonemes.from126) ++ last

/-- Independent local rewrites on visible pieces, with only this fragment's
combinations admitted. The original p marker is kept while a is separate. -/
def rewrite (r : Rule) (xs : List String) : List (List String) :=
  match r,xs with
  | .grade, ["BU","a",last] =>
    [[String.mk (B175.regular "BU".toList .simple B175.sap),"a",last]]
  | .expand, [base,"a","Ji"] =>
    (expand? (base ++ "a").toList "jhi").toList.map fun chars => [base,"a",String.mk chars]
  | .expand, [base,"Ji"] =>
    (expand? base.toList "jhi").toList.map fun chars => [base,String.mk chars]
  | .av, ["Bo","a",last] => (bo "").map fun word => [word,last]
  | .av, ["Bo","anti"] => (bo "nti").map fun word => [word]
  | .contract, [base,"a","anti"] =>
    (B127.realize "" (.internal .short) (.plain .a) "nti").map fun word => [base,word]
  | .contract, ["Bava","anti"] =>
    (B127.realize "Bav" (.internal .short) (.plain .a) "nti").map fun word => [word]
  | .uv, ["BU","anti"] =>
    match (B175.regular "BU".toList .simple anti).reverse with
    | c::rest => [[String.mk (B154.glide .root rest.reverse c anti.first anti.rest)]]
    | _ => []
  | _,_ => []

-- coverage: 6.1.78 | sound | The o before a gives av at each of three modeled contacts, including after contraction with anti.
-- coverage: 6.1.97 | sound | Short nonfinal a followed by the a of anti contracts to a before or after the left boundary has been resolved.
-- coverage: 6.4.77 | sound | In the branch exposing ungraded bhū to the vowel of anti, the root glide operation gives the rival prediction.
-- connects: Panini.Batch.B126 | Panini.Batch.B127 | sound | Check the order-sensitive junctions against two independently implemented vowel operations.
-- connects: Panini.Batch.B154 | Panini.Derivation.Markers | sound | Every move replays on strings, from the expansion of jhi to the selected glide.
theorem sound (g : Gate) (s : Stage) :
    ∀ e ∈ moves g s, rewrite e.1 (pieces s) = [pieces e.2] ∧ level e.2 < level s := by
  cases g <;> cases s <;> decide +kernel

abbrev Priority := Stage → Rule → Nat

def chosen (g : Gate) (p : Priority) (s : Stage) : List (Rule × Stage) :=
  (moves g s).filter fun a => (moves g s).all fun b => p s b.1 ≤ p s a.1

def system (g : Gate) (p : Priority) : Engine.System Stage Rule where
  next := chosen g p
  rank := level
  decreases s r t h := (sound g s (r,t) (List.mem_filter.mp h).1).2

def reaches (g : Gate) (p : Priority) (s t : Stage) :=
  t ∈ Engine.outcomes (system g p) s

private theorem step_iff (g : Gate) (p : Priority) (s t : Stage) (ne : t ≠ s) :
    reaches g p s t ↔ ∃ e ∈ moves g s,
      (∀ b ∈ moves g s, p s b.1 ≤ p s e.1) ∧ reaches g p e.2 t := by
  unfold reaches
  rw [Engine.outcomes_eq]
  have branch : ∀ z : List (Rule × Stage),
      (t ∈ if z.isEmpty then [s] else z.flatMap (fun e => Engine.outcomes (system g p) e.2)) ↔
      ∃ e ∈ z, t ∈ Engine.outcomes (system g p) e.2 := by
    intro z
    cases z with
    | nil => simp [ne]
    | cons a rest => simpa only [List.isEmpty_cons, Bool.false_eq_true, if_false] using
        (List.mem_flatMap (b := t) (l := a :: rest)
          (f := fun e => Engine.outcomes (system g p) e.2))
  rw [branch]
  change (∃ e ∈ chosen g p s, _) ↔ _
  simp only [chosen,List.mem_filter,List.all_eq_true,decide_eq_true_eq,and_assoc]

private theorem noMore (g : Gate) (p : Priority) (t : Stage) :
    (reaches g p .target t ↔ t = .target) ∧ (reaches g p .rival t ↔ t = .rival) := by
  constructor <;> unfold reaches <;> rw [Engine.outcomes_eq] <;> simp [system,chosen,moves]

/-- Neither a later expansion nor an earlier merge can undo the grade
once it has occurred. This holds even if all remaining choices tie. -/
theorem after_grade (p : Priority) (g : Gate) (t : Stage)
    (last : t = .target ∨ t = .rival) :
    (reaches g p .raised t ↔ t = .target) ∧
    (reaches g p .both t ↔ t = .target) ∧
    (reaches g p .short t ↔ t = .rival) := by
  have a : reaches g p .ready t ↔ t = .target := by
    rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    simp [moves,(noMore g p t).1]
  have b : reaches g p .adjacent t ↔ t = .target := by
    rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    simp [moves,(noMore g p t).1]
  have c : reaches g p .fused t ↔ t = .target := by
    rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    cases g <;> simp [moves,allows,a]
  have d : reaches g p .both t ↔ t = .target := by
    rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    simp [moves,a,b]
    by_cases h : t = .target <;> simp [h] <;> omega
  refine ⟨?_,d,?_⟩
  · rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    cases g <;> simp [moves,allows,c,d] <;> by_cases h : t = .target <;> simp [h] <;> omega
  · rw [step_iff g p _ _ (by rcases last with rfl | rfl <;> decide)]
    simp [moves,(noMore g p t).2]

theorem from_early (p : Priority) (g : Gate) :
    (reaches g p .early .target ↔ p .early contract ≤ p .early grade) ∧
    (reaches g p .early .rival ↔ p .early grade ≤ p .early contract) := by
  constructor <;> rw [step_iff g p _ _ (by decide)] <;>
    simp [moves,(after_grade p g _ (.inl rfl)).2.1,(after_grade p g _ (.inl rfl)).2.2,
      (after_grade p g _ (.inr rfl)).2.1,(after_grade p g _ (.inr rfl)).2.2]


/-- Necessary and sufficient conditions on arbitrary state-dependent
priorities. A tie can leave both final spellings possible. -/
theorem predictions (g : Gate) (p : Priority) :
    (reaches g p .start .target ↔ g = .fused ∨
      p .start expand ≤ p .start grade ∨ p .early contract ≤ p .early grade) ∧
    (reaches g p .start .rival ↔ g = .span ∧
      p .start grade ≤ p .start expand ∧ p .early grade ≤ p .early contract) := by
  constructor
  · rw [step_iff g p _ _ (by decide)]
    cases g <;> simp [moves,allows,(after_grade p .span .target (.inl rfl)).1,
      (after_grade p .fused .target (.inl rfl)).1,(from_early p .span).1] <;> omega
  · rw [step_iff g p _ _ (by decide)]
    cases g <;> simp [moves,allows,(after_grade p .span .rival (.inr rfl)).1,
      (after_grade p .fused .rival (.inr rfl)).1,(from_early p .span).2]

private theorem exists_best (p : Priority) (s : Stage) (ms : List (Rule × Stage))
    (h : ms ≠ []) : ∃ x ∈ ms, ∀ y ∈ ms, p s y.1 ≤ p s x.1 := by
  induction ms with
  | nil => contradiction
  | cons a tail ih =>
    by_cases ht : tail = []
    · simp [ht]
    obtain ⟨x,hx,b⟩ := ih ht
    rcases Nat.le_total (p s x.1) (p s a.1) with h' | h'
    · exact ⟨a,by simp,fun y hy => (List.mem_cons.mp hy).elim
        (fun he => by rw [he];exact Nat.le_refl _) (fun hn => Nat.le_trans (b y hn) h')⟩
    · exact ⟨x,by simp [hx],fun y hy => (List.mem_cons.mp hy).elim
        (fun he => by rw [he];exact h') (b y)⟩

theorem complete {g : Gate} {p : Priority} {s t : Stage} (h : reaches g p s t) :
    t = .target ∨ t = .rival := by
  obtain ⟨tr,htr⟩ := Engine.mem_outcomes.mp h
  have last : chosen g p t = [] := htr.terminal
  by_cases he : moves g t = []
  · cases t <;> cases g <;> simp [moves,allows] at he ⊢
  obtain ⟨x,hx,b⟩ := exists_best p t _ he
  have : x ∈ chosen g p t := List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr
    fun y hy => decide_eq_true (b y hy)⟩
  simp [last] at this


def citation : Rule → Catalog.Ref
  | grade => ⟨7,3,84⟩
  | expand => ⟨7,1,3⟩
  | av => ⟨6,1,78⟩
  | contract => ⟨6,1,97⟩
  | uv => ⟨6,4,77⟩

def serial (_ : Stage) (r : Rule) : Nat := Catalog.ordinal (citation r)

def stages : List Stage :=
  [.start,.raised,.fused,.early,.both,.ready,.short,.adjacent,.target,.rival]

def rules := [grade, expand, av, contract, uv]

def eligible (g : Gate) (s : Stage) (r : Rule) : Bool :=
  (moves g s).any (·.1 == r)

def narrower (g : Gate) (r q : Rule) : Bool :=
  (stages.all fun s => !(eligible g s r) || eligible g s q) &&
  (stages.any fun s => eligible g s q && !(eligible g s r))

/-- As in Conflict.scopeFirst, promote a proper exception in the specified
sample, breaking ordinary ties by later rule number. Here the sample is
the entire graph, even when we begin in the middle of it. -/
def scope (g : Gate) (s : Stage) (r : Rule) : Nat :=
  if rules.any (narrower g r) then 3984 else serial s r

/-- Compare the rightmost input pieces *changed* by each operation.
Expansion rewrites jhi. With visible anti, contraction acts to the
right of grade or the change of o. There is no tie among competitors. -/
def right (_ : Stage) : Rule → Nat
  | expand => 2
  | contract => 1
  | _ => 0

def tied : Priority := fun _ _ => 0

theorem no_inclusions (g : Gate) (r : Rule) :
    rules.any (narrower g r) = false := by cases g <;> cases r <;> decide

theorem scope_eq_serial (g : Gate) : scope g = serial := by
  funext s r
  simp [scope,no_inclusions]

theorem all_schedules :
    Engine.outcomes (system .span tied) .start =
      [.target,.target,.target,.target,.target,.rival] ∧
    Engine.outcomes (system .fused tied) .start = [.target] := by decide +kernel

theorem contrast :
    Engine.outcomes (system .span right) .start = [.rival] ∧
    Engine.outcomes (system .span (scope .span)) .start = [.target] ∧
    Engine.outcomes (system .fused right) .start = [.target] ∧
    Engine.outcomes (system .fused (scope .fused)) .start = [.target] := by
  rw [scope_eq_serial,scope_eq_serial]
  decide +kernel

theorem expanded (g : Gate) :
    Engine.outcomes (system g right) .early = [.rival] ∧
    Engine.outcomes (system g (scope g)) .early = [.target] := by
  rw [scope_eq_serial]
  cases g <;> decide +kernel


/-- Give the output in the same alphabet as the reader. -/
def surface (t : Stage) : Option String :=
  Phonemes.slpToIAST? (String.join (pieces t))

def forms (g : Gate) (p : Priority) (s : Stage) : List (Option String) :=
  (Engine.outcomes (system g p) s).map surface

theorem spellings : surface .target = some "bhavanti" ∧
    surface .rival = some "bhuvanti" := by decide +kernel

/-- At the ordinary starting point the output is independent of *every*
possible score assignment exactly when jhi must await a single base. -/
theorem robust_iff (g : Gate) :
    (∀ (p : Priority) (t : Stage), reaches g p .start t →
      surface t = some "bhavanti") ↔ g = .fused := by
  constructor
  · intro h
    cases g with
    | fused => rfl
    | span =>
      have hr : reaches .span right .start .rival := (predictions _ _).2.mpr (by decide)
      have := h right .rival hr
      simp [spellings.2] at this
  · intro h p t ht
    rcases complete ht with h' | h'
    · rw [h',spellings.1]
    · rw [h'] at ht
      have := ((predictions g p).2.mp ht).1
      simp [h] at this

/-- Compare all supplied states. In particular, restricting *future*
expansion cannot undo expansion already given at the input. -/
theorem discriminates (g : Gate) (s : Stage) :
    forms g right s ≠ forms g (scope g) s ↔
      s = .early ∨ (s = .start ∧ g = .span) := by
  rw [scope_eq_serial]
  cases g <;> cases s <;> decide +kernel

-- coverage: 1.4.2 | separation | The two local scoring conventions agree throughout the old declension fragment. In the bhū experiment, starting before expansion, the predictions disagree exactly with the span license.
-- connects: Panini.Conflict | Panini.Integration.Engine | separation | Compare the full declension state space with complete traces from a new verbal input under both admissibility settings.
theorem separation (s : Conflict.State) (g : Gate) :
    Conflict.outcomes Conflict.rightFirst s = Conflict.outcomes Conflict.scopeFirst s ∧
    (forms g right .start ≠ forms g (scope g) .start ↔ g = .span) := by
  exact ⟨Conflict.policies_indistinguishable s,by simp [discriminates]⟩

end Panini.Bhavanti
