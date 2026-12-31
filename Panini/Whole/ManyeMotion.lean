import Panini.Whole.TinVeto
import Panini.Whole.ManyeRun

namespace Panini.Whole.Manye
open Batch Grammar Certified SentenceAccent
open B183 (Contour Tone nighata)

/-!
# Which participant does the future express?

The default reading retains the original discourse referent when
the person ending changes. Compare a diagnostic that reads that
referent mechanically from the ending. Only the marked ehi link
is tested here. Other protection grounds are independent.
-/

inductive Attribution where
  | discourse | ending
  deriving DecidableEq, Repr

def participant (d : Attribution) (s : Reading) (a : Agreement.Ending) :=
  if d = .ending ∧ a.person = .madhyama then s.hearer else s.speaker

def frame (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :=
  let f := Tin.actual (expression i a b p)
  {f with head := {f.head with expressed := [.agent (participant d i.analysis a)]}}

def atInvitation (i : Input) := (Calls.bare i.gap).length + 1

theorem situated (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    (surrounding (frame d i a b p))[atInvitation i]? = some (invitation i.analysis) := by
  change ((Tin.actual (expression i a b p)).left ++ i.context.right)[atInvitation i]? = _
  rw [follows,List.append_assoc,atInvitation,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]
  rfl

def byMotion (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :=
  Tin.enabled .consequence (Tin.focus (frame d i a b p) (atInvitation i))

theorem motion (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    byMotion d i a b p = true ↔
    InScope i ∧ participant d i.analysis a = i.analysis.hearer := by
  let f := frame d i a b p
  let z := atInvitation i
  rw [byMotion,Tin.active _ _ i.pitch]
  change (∃ r, Consequence ⟨Tin.focus f z,i.pitch,r⟩) ↔ _
  have c : Candidate f ↔ InScope i := candidate_iff i a b p
  simp only [Consequence,Pair,Keeps,Tin.candidate_focus,c,Tin.one_link]
  change (∃ r, InScope i ∧
    (Lakara.lrt = .lrt ∧ ∃ w, (surrounding f)[z]? = some w ∧ w.link = .direct ∧
    Motivation f.head w) ∧ r = i.pitch) ↔ _
  have e : (surrounding f)[z]? = some (invitation i.analysis) := situated ..
  rw [e]
  simp [Motivation,invitation,f,frame,expression,Tin.actual,Tin.frame,target]

theorem signal {i : Input} (h : Ready i) {a b : Agreement.Ending}
    (u : Agreement.Permitted (pair i.analysis) a b) (p : PairWords) :
    byMotion .discourse i a b p = false ∧
    byMotion .ending i a b p = i.analysis.joking := by
  have k := (licensed h.1 a b).mp u
  have c := h.2.2.1
  have e := h.1.1
  cases z : i.analysis.joking
  · rw [z] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    simp [← Bool.not_eq_true,motion,participant,first,Agreement.make,e]
  · rw [z] at k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    simp [← Bool.not_eq_true,motion,participant,second,Agreement.make,e,c]


def readAs (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    Tin.Input :=
  let e := expression i a b p
  {e with word := {e.word with expressed := [.agent (participant d i.analysis a)]}}

theorem discourse (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    readAs .discourse i a b p = expression i a b p := by
  simp [readAs,participant,expression,target]

theorem consistent (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :
    Tin.actual (readAs d i a b p) = frame d i a b p := rfl

theorem required {i : Input} (h : Ready i) {a b : Agreement.Ending}
    (p : PairWords) {d : Attribution} (m : byMotion d i a b p = true) :
    Tin.Required i.context.analysis (frame d i a b p) i.pitch := by
  let f := frame d i a b p
  have same : Tin.earlier f = f := by
    have e : f.vedic = false := h.2.1
    unfold Tin.earlier
    rw [if_neg (by simp [e])]
    <;> rfl
  have v : Tin.Live .consequence f i.pitch := by
    obtain ⟨u,r⟩ := (Tin.active _ _ i.pitch).mp
      (show Tin.enabled .consequence (Tin.focus f (atInvitation i)) = true from m)
    change Consequence _ at r
    obtain ⟨c,⟨k,t⟩,j⟩ := r
    refine ⟨u,(Tin.candidate_focus f (atInvitation i)).mp c,⟨k,?_⟩,j⟩
    apply (Tin.witness f (Motivation f.head)).mpr
    have t' : Linked (Tin.focus f (atInvitation i)) (Motivation f.head) := t
    obtain ⟨w,s,_⟩ := (Tin.one_link ..).mp t'
    obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp s
    exact ⟨_,l,t'⟩
  refine ⟨.prior .consequence,?_,rfl⟩
  change Tin.Available .consequence f _
  rw [Tin.undisturbed _ _ _ (by intro s e; cases e)]
  simpa only [Tin.appeals,reduceCtorEq,if_false,same] using v

theorem forces {i : Input} (h : Ready i) {a b : Agreement.Ending} (p : PairWords)
    {d : Attribution} (m : byMotion d i a b p = true) :
    (Tin.generate (readAs d i a b p)).map Prod.fst = [true] := by
  have k := (Tin.requires ..).mpr (required h p m)
  let e := readAs d i a b p
  have t : Tin.resolve e.context.analysis (Tin.actual e) e.contour = [true] :=
    Tin.retains _ _ k
  have u : (e.word.kind == .tin && !e.word.vocative) = true := rfl
  change (Tin.generate e).map Prod.fst = _
  rw [Tin.generate,if_pos u,t]
  rfl

def ordinary (d : Attribution) (i : Input) (a b : Agreement.Ending) (p : PairWords) :=
  (Tin.generate (readAs d i a b p)).map Prod.fst

/-- Keep the paired person rule but omit the special accent rule.
Assign the future's agent according to the ending alone. -/
theorem coincidence {i : Input} (h : Ready i) {a b : Agreement.Ending}
    (u : Agreement.Permitted (pair i.analysis) a b) (p : PairWords) :
    ordinary .ending i a b p = choose i a b p := by
  rw [ordinary,choose]
  cases j : i.analysis.joking
  · have e := (licensed h.1 a b).mp u
    rw [j] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  · exact forces h p ((signal h u p).2.trans j)

end Panini.Whole.Manye
