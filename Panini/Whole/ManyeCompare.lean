import Panini.Whole.ManyeMotion

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# Two ablation tests for the special accent operation

Both alternatives keep the ordinary and exchanged endings. They
use the normal finite-word procedure with their respective lists
of expressed participants. Neither evaluates 8.1.46.
-/

def frameOK (i : Input) :=
  i.context.opening == .internal && (Calls.bare i.gap).head?.any fun w => w.kind != .tin

def admits (i : Input) :=
  check i.analysis && !i.context.vedic && frameOK i &&
  i.pitch.length == vowelCount i.analysis.joking

theorem admitted (i : Input) : admits i = true ↔ Ready i := by
  have e : frameOK i = true ↔ InScope i := by
    unfold frameOK InScope Gap
    cases Calls.bare i.gap <;> simp
  simp only [admits,Ready,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,e,ready,and_assoc]

def emit (a b : Agreement.Ending) (p : PairWords) (q : Contour) (v : Bool) : History × Form :=
  (⟨a,b,v⟩,p,Tin.pitch q v)

def without (d : Attribution) (i : Input) :=
  let k := Agreement.pair (pair i.analysis)
  if admits i then
    (spelling k.1 k.2).toList.flatMap fun p =>
      (ordinary d i k.1 k.2 p).map (emit k.1 k.2 p i.pitch)
  else []

theorem regular (d : Attribution) (i : Input) (h : Ready i) :
    let k := forms i.analysis.joking
    let p := table i.analysis.joking
    without d i =
      (ordinary d i k.1 k.2 p).map (emit k.1 k.2 p i.pitch) := by
  simp [without,(admitted i).mpr h,endings h.1,computed]

theorem complete (i : Input) (h : Ready i) :
    let k := forms i.analysis.joking
    let p := table i.analysis.joking
    generate i = (choose i k.1 k.2 p).map (emit k.1 k.2 p i.pitch) := by
  have v := h.1
  have t := h.2.1
  have u := h.2.2.1
  have r := h.2.2.2
  simp [generate,ready,v,t,endings v,computed,offer,test,names,u,r,counts,emit]

theorem rejected (i : Input) (h : ¬ Ready i) : generate i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,b⟩ k
  exact h (origin ((exact ..).mp k)).1

theorem identical (i : Input) : without .ending i = generate i := by
  by_cases h : Ready i
  · let k := forms i.analysis.joking
    have u := (licensed h.1 k.1 k.2).mpr rfl
    rw [regular _ i h,complete i h,coincidence h u]
  · simp [rejected i h,without,admitted,h]

def StandardInput (i : Input) :=
  let k := forms i.analysis.joking
  expression i k.1 k.2 (table i.analysis.joking)

def Required (i : Input) :=
  Tin.Required i.context.analysis (Tin.actual (StandardInput i)) i.pitch

theorem proposal (i : Input) (h : Ready i) :
    Tin.proposes (Tin.actual (StandardInput i)) i.pitch = true :=
  (Tin.proposal ..).mpr ((candidate_iff ..).mpr h.2.2.1)

theorem signal_absent (i : Input) (h : Ready i) :
    let k := forms i.analysis.joking
    ordinary .discourse i k.1 k.2 (table i.analysis.joking) =
      Tin.choices true (Tin.evidence i.context.analysis (Tin.actual (StandardInput i))) := by
  let t := StandardInput i
  have a : (t.word.kind == .tin && !t.word.vocative) = true := rfl
  simp only [ordinary,discourse]
  change (Tin.generate t).map Prod.fst = _
  rw [Tin.generate,if_pos a,List.map_map]
  have r : Tin.proposes (Tin.actual t) t.contour = true := proposal i h
  rw [Tin.resolve,r]
  simp [t,StandardInput,expression,Function.comp_def]


theorem serious (i : Input) (h : Ready i) (e : i.analysis.joking = false) :
    without .discourse i = generate i := by
  rw [regular _ i h,complete i h]
  simp [ordinary,discourse,choose,e]

def Different (i : Input) :=
  ∃ w, w ∈ (without .discourse i).map Prod.snd ∧ w ∉ grammar.outputs i

def Hears (i : Input) :=
  Ready i ∧ i.analysis.joking = true ∧ ¬ Required i ∧
    ∃ t ∈ i.pitch, t ≠ .anudatta

theorem jokes (i : Input) (h : Ready i) (e : i.analysis.joking = true) :
    grammar.outputs i = [(table true,i.pitch)] := by
  change (generate i).map Prod.snd = _
  rw [complete i h]
  simp [choose,e,emit,Tin.pitch]

theorem less (i : Input) (h : Ready i) (w : Form) :
    w ∈ (without .discourse i).map Prod.snd ↔
    ∃ v ∈ Tin.choices true (Tin.evidence i.context.analysis (Tin.actual (StandardInput i))),
      w = (table i.analysis.joking,Tin.pitch i.pitch v) := by
  rw [regular _ i h,signal_absent i h,List.map_map,List.mem_map]
  simp only [Function.comp_apply,emit,eq_comm]

theorem distinguishes (i : Input) : Different i ↔ Hears i := by
  constructor
  · rintro ⟨w,k,m⟩
    have h : Ready i := by
      apply Classical.byContradiction
      intro u
      simp [without,admitted,u] at k
    have e : i.analysis.joking = true := by
      cases z : i.analysis.joking
      · rw [serious i h z] at k
        exact (m k).elim
      · rfl
    obtain ⟨v,a,rfl⟩ := (less i h w).mp k
    rw [jokes i h e,e] at m
    cases v
    · have l : ¬ Required i := by
        rw [Required,← Tin.requires]
        rw [Tin.choice] at a
        exact a.2
      refine ⟨h,e,l,?_⟩
      have n : i.pitch ≠ nighata i.pitch := fun u => m (by simp [Tin.pitch,← u])
      simpa [Tin.flat] using n
    · simp [Tin.pitch] at m
  · rintro ⟨h,e,l,t,a,k⟩
    refine ⟨(table true,nighata i.pitch),(less i h _).mpr ⟨false,?_,by rw [e]; rfl⟩,?_⟩
    · rw [Tin.choice,if_neg (by decide)]
      exact ⟨rfl,fun r => l ((Tin.requires ..).mp r)⟩
    · rw [jokes i h e,List.mem_singleton]
      intro d
      exact k ((Tin.flat _).mp (Prod.mk.inj d).2.symm t a)


def Same (i : Input) :=
  ∀ w, w ∈ (without .discourse i).map Prod.snd ↔ w ∈ grammar.outputs i

theorem separates (i : Input) : ¬ Same i ↔ Hears i := by
  rw [← distinguishes]
  constructor
  · intro n
    apply Classical.byContradiction
    intro k
    have inclusion (w : Form) (a : w ∈ (without .discourse i).map Prod.snd) :
        w ∈ grammar.outputs i := Classical.byContradiction fun d => k ⟨w,a,d⟩
    apply n
    intro w
    refine ⟨inclusion w,?_⟩
    intro a
    obtain ⟨p,b⟩ := (grammar.realizes i w).mp a
    have h := (origin (i := i) (h := p) (o := w) b).1
    cases e : i.analysis.joking with
    | false => rw [serious i h e]; exact a
    | true =>
      let vs := Tin.choices true (Tin.evidence i.context.analysis (Tin.actual (StandardInput i)))
      have r : vs ≠ [] := by unfold vs Tin.choices; split; simp; split <;> simp
      obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ r
      have x := (less i h _).mpr ⟨v,m,rfl⟩
      have z := inclusion _ x
      rw [jokes i h e,List.mem_singleton] at a z
      rw [a,← z]
      exact x
  · rintro ⟨w,a,b⟩ h
    exact b ((h w).mp a)

end Panini.Whole.Manye
