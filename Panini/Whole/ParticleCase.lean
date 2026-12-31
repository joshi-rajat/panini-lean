import Panini.Whole.Particles
import Panini.Whole.Stake

/-!
# Choosing the case of one dependent

A hypothesis gives one occurrence and one orientation of its dependency.
No case or chapter-one label is supplied. Compare the implementation by
oriented edges to the independent case predictions for the base in B017.
-/

namespace Panini.Whole.Particles
open Batch Certified.CaseAssignment Certified.CaseOptions Cases
open B017 (Frame)
open B063 (Case Count)

def lexical : B017.Particle → Particle
  | .apa => .apa
  | .ang => .ang
  | .pari => .pari
  | .prati => .prati
  | .adhi => .adhi
  | .upa => .upa
  | _ => .other

def relation : Frame → Relation
  | .measure .. => .excess
  | .authority _ => .dominion
  | .exclusion => .exclusion
  | .exchange .substitute => .representation
  | .exchange .returnGift => .requital
  | _ => .other

/-- Which of the usages in this experiment have an external nominal? -/
def external : Frame → Bool
  | .causalSign | .association | .rank .. | .measure .. | .exclusion | .limit _
  | .reference _ | .exchange _ | .authority .independent => true
  | _ => false

structure Edge where
  use : Occurrence
  side : Side
  deriving DecidableEq

def link (x : Edge) : Link :=
  ⟨lexical x.use.word, if accepts x.use && external x.use.meaning then .karmapravacaniya else .other,
   relation x.use.meaning,x.side⟩

def graph (x : Edge) : Graph Link := ⟨0,[(link x,0)]⟩

def primary := localRule exactParticle
def locative := localRule exactStandard
def ablative := (localRule exactLimit).either (localRule exactOriginal)
def special := locative.either ablative
def choose := (special.overrides primary).along graph

def Active (x : Edge) := Named x.use ∧ external x.use.meaning = true

theorem related (x : Edge) (p : Link → Prop) :
    Related (graph x) (fun l => l.usage = .karmapravacaniya ∧ p l) ↔ Active x ∧ p (link x) := by
  simp only [Related,graph,List.mem_singleton,Prod.mk.injEq,and_true,exists_eq_left]
  simp [link,Active,grants]

def Override (x : Edge) (c : Case) :=
  (standard (link x) ∧ c = .loc) ∨ ((limitSense (link x) ∨ original (link x)) ∧ c = .abl)

theorem higher (x : Edge) (n : Count) (c : Case) :
    special.allows (canonical (graph x) n c) ↔ Active x ∧ Override x c := by
  simp only [special,Test.either,locative,ablative,localRule,Marked,reads_iff]
  change (Related (graph x) _ ∧ c = .loc) ∨ (Related (graph x) _ ∧ c = .abl) ∨
    (Related (graph x) _ ∧ c = .abl) ↔ _
  simp only [related,Override]
  simp only [and_assoc,← and_or_left,← or_and_right]

theorem basic (x : Edge) (n : Count) (c : Case) :
    primary.allows (canonical (graph x) n c) ↔ Active x ∧ c = .acc := by
  simp only [primary,localRule,particleSpec,reads_iff]
  have a := related x (fun _ => True)
  simp only [and_true] at a
  exact and_congr_left' a

def Row (x : Edge) (c : Case) :=
  Override x c ∨ ((∀ j, ¬Override x j) ∧ c = .acc)

theorem selected (x : Edge) (n : Count) (c : Case) :
    choose.plan.permits x n c ↔ Active x ∧ Row x c := by
  change (special.overrides primary).allows (canonical (graph x) n c) ↔ _
  simp only [Test.priority,higher,basic,Row]
  by_cases h : Active x <;> simp [h]


def prediction (f : Frame) (s : Side) : Case :=
  match f with
  | .measure .. => if s = .base then .loc else .acc
  | .exchange _ => if s = .base then .abl else .acc
  | .authority _ => .loc
  | .exclusion | .limit _ => .abl
  | _ => .acc

theorem orientation (x : Edge) (h : Active x) (c : Case) :
    Override x c ↔ c = prediction x.use.meaning x.side ∧ c ≠ .acc := by
  rcases x with ⟨⟨p,f⟩,s⟩
  simp only [Active,names] at h
  have mem {α : Type} (a : α) (p : Prop) [Decidable p] (s : List α) :
      a ∈ (if p then s else []) ↔ p ∧ a ∈ s := by split <;> simp_all
  cases f <;> simp [B017.candidates,B017.referenceParticles,external,mem,or_assoc] at h
  case' rank => rcases h with ⟨_,rfl|rfl⟩
  case' measure => obtain ⟨_,rfl⟩ := h
  case' exclusion => rcases h with rfl|rfl
  case' reference => rcases h with rfl|rfl|rfl|⟨_,rfl⟩
  case' exchange u => cases u
  case' authority => obtain ⟨rfl,_⟩ := h
  all_goals try subst p
  all_goals
    cases s <;> simp [Override,standard,original,limitSense,link,lexical,relation,prediction]
  all_goals intro e; subst c; decide

theorem governs (x : Edge) (n : Count) (c : Case) :
    choose.plan.permits x n c ↔ Active x ∧ c = prediction x.use.meaning x.side := by
  rw [selected,Row]
  apply and_congr_right
  intro h
  simp only [orientation x h]
  by_cases u : prediction x.use.meaning x.side = .acc
  · simp [u]
  · simp [u]
    exact fun p => p ▸ u


def convert : B017.Case → Case
  | .accusative => .acc
  | .locative => .loc
  | .ablative => .abl
  | .instrumental => .instr

theorem predicts (f : Frame) (c : Case) :
    external f = true ∧ c = prediction f .base ↔
      ∃ k, B017.dependent f = some k ∧ c = convert k := by
  cases f <;> simp [external,prediction,B017.dependent,convert]
  rename_i d
  cases d <;> simp [convert]

-- connects: Panini.Whole.Particles | Panini.Certified.CaseOptions | base | For a linked base the individual designation rules and directed overrides agree with the earlier shared case prediction.
theorem base (x : Occurrence) (n : Count) (c : Case) (v : Option B017.Verbal) :
    choose.plan.permits ⟨x,.base⟩ n c ↔
      ∃ k, B017.Analysis.kp (some k) ∈ B017.analyses x.word x.meaning v ∧ c = convert k := by
  rw [governs,Active,names,and_assoc,predicts]
  simp only [B017.scope_iff,eq_comm (a := some _),and_assoc,← exists_and_left]

end Panini.Whole.Particles
