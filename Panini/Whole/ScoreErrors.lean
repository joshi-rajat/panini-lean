import Panini.Whole.TooFew

/-!
# Soundness and completeness separately

Seeing every expected word does not exclude extra words. Checking
only prohibitions cannot detect a missing optional alternative.
Classify all scores for each direction at the surface level.
-/

namespace Panini.Whole.Stake
open Batch Cases Nouns Certified.Genitives
open B063 (Case Count)

def Subset (p q : Test Frame) :=
  ∀ s e k f u, Emits p s e k f u → Emits q s e k f u

def Sound (w : Scores) := Subset (contest.ranked w) reference
def Exhaustive (w : Scores) := Subset reference (contest.ranked w)

theorem contains_iff (p q : Scores) :
    Subset (contest.ranked p) (contest.ranked q) ↔
      ∀ f c, Result p f c → Result q f c := by
  constructor
  · intro h f c k
    rcases permitted k with rfl|rfl
    · have test (w) := detects (.inl rfl) examples.1 f w
      exact (test q).mp (h _ _ _ _ _ ((test p).mpr k))
    · have test (w) := detects (.inr rfl) examples.2 f w
      exact (test q).mp (h _ _ _ _ _ ((test p).mpr k))
  · intro h s e k f u m
    obtain ⟨⟨⟨⟨c,n⟩,x,t⟩,v'⟩,a,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨av,v,b,rfl⟩,d⟩ := (full ..).mp a
    have eq := (result q f n c).mpr (h f c ((result p f n c).mp b))
    exact List.mem_map.mpr ⟨(((c,n),_,t),v'),(full ..).mpr ⟨⟨av,v,eq,rfl⟩,d⟩,rfl⟩

def Safe (w : Scores) :=
  w .object < w .genitive ∧ w .genitive < w .register

def Covers (w : Scores) :=
  w .object ≤ w .genitive ∧ (w .object = w .genitive ∨
    (w .genitive ≤ w .preverb ∧ w .genitive ≤ w .register))

theorem outside (w : Scores) {f : Frame} (e : ¬DivObject f) (c : Case) :
    Result w f c ↔ Intends f c := by
  simp [Result,Won,Competing,Offers,Top,Intends,Choice,e]

def gen (w : Scores) : Scene → Prop
  | .plain => w .object ≤ w .genitive
  | .prefixed => w .object ≤ w .genitive ∨ w .object ≤ w .preverb
  | .text => w .object ≤ w .genitive ∧ w .register ≤ w .genitive

def acc (w : Scores) : Scene → Prop
  | .plain => w .genitive ≤ w .object
  | .prefixed => w .genitive ≤ w .object ∨ w .genitive ≤ w .preverb
  | .text => w .genitive ≤ w .object ∨ w .genitive ≤ w .register

theorem outcomes (w : Scores) {f : Frame} (d : DivObject f) (c : Case) :
    Result w f c ↔
      (c = .gen ∧ gen w (scene f)) ∨ (c = .acc ∧ acc w (scene f)) := by
  have o : Object f := ⟨d.1,d.2.1⟩
  by_cases h : f.preverbs = [] <;> by_cases k : f.text = .brahmana <;>
    by_cases x : c = .gen <;> by_cases y : c = .acc <;>
    simp [Result,Won,Competing,Offers,Top,d,o,scene,gen,acc,h,k,x,y] <;> omega

theorem contains_every (p q : Scores) :
    Subset (contest.ranked p) (contest.ranked q) ↔
      ∀ j, (gen p j → gen q j) ∧ (acc p j → acc q j) := by
  rw [contains_iff]
  constructor
  · intro h j
    have run (f : Frame) (d : DivObject f) :
        (gen p (scene f) → gen q (scene f)) ∧ (acc p (scene f) → acc q (scene f)) := by
      constructor
      · simpa [outcomes p d,outcomes q d] using h f .gen
      · simpa [outcomes p d,outcomes q d] using h f .acc
    cases j
    · exact run first (appropriate ..).1
    · exact run second (appropriate ..).1
    · exact run third (appropriate ..).1
  · intro h f c
    by_cases d : DivObject f
    · simp only [outcomes p d,outcomes q d]
      exact fun k => k.imp (fun a => ⟨a.1,(h _).1 a.2⟩) (fun a => ⟨a.1,(h _).2 a.2⟩)
    · rw [outside p d,outside q d]
      exact id


theorem classify (p q : Scores) :
    Subset (contest.ranked p) (contest.ranked q) ↔
      ((gen p .plain → gen q .plain) ∧ (acc p .plain → acc q .plain)) ∧
      ((gen p .prefixed → gen q .prefixed) ∧ (acc p .prefixed → acc q .prefixed)) ∧
      ((gen p .text → gen q .text) ∧ (acc p .text → acc q .text)) := by
  rw [contains_every]
  exact ⟨fun h => ⟨h _,h _,h _⟩,fun ⟨x,y,z⟩ j => by cases j <;> assumption⟩

-- connects: Panini.Whole.ScoreForms | Panini.Whole.CaseContest | safe | Extra spellings are excluded exactly by the two strict inequalities between the object, transactional genitive and register rules.
theorem safe (w : Scores) : Sound w ↔ Safe w := by
  have m := classify w (scores 0 1 1 2)
  unfold Subset Emits at m
  rw [equal_plans standard] at m
  unfold Sound Subset Emits
  rw [m]
  simp only [gen,acc,scores,Safe]
  omega

-- connects: Panini.Whole.ScoreForms | Panini.Whole.CaseContest | covers | All expected words survive precisely when the two general rules tie or the genitive wins without beating either qualification.
theorem covers (w : Scores) : Exhaustive w ↔ Covers w := by
  have m := classify (scores 0 1 1 2) w
  unfold Subset Emits at m
  rw [equal_plans standard] at m
  unfold Exhaustive Subset Emits
  rw [m]
  simp only [gen,acc,scores,Covers]
  omega

theorem independent :
    (Exhaustive (scores 0 0 0 0) ∧ ¬Sound (scores 0 0 0 0)) ∧
    (Sound (scores 0 1 0 2) ∧ ¬Exhaustive (scores 0 1 0 2)) := by
  simp only [covers,safe,Safe,Covers]
  decide

end Panini.Whole.Stake
