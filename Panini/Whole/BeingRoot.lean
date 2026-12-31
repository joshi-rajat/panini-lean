import Panini.Whole.PerfectAux
import Panini.Certified.Absolutives
import Panini.Certified.StemElisions
import Panini.Grammar.Perfect

/-!
# Which perfect of being can take vuk?

Continue PerfectAux from its *actual* active as and bhū placements on
its eight ām hosts. Contrast unprefixed main as of being in the same
three third-person liṭ cells. Keep host and original bearer in the
trace. Output only the finite member in SLP1 before word-final changes
(A = ā, B = bh, U = ū). No kṛ, host sandhi, pitch or Vedic options.
Assume direct contact with the ending and ordinary active main as.
Use Grammar.Perfect's copy and kit-blocked grade for current bhū and
B180's initial-a junction for retained as, with its single final s.

Kāśikā 2.4.52 gives īhāmāsa, īhāmāsatuḥ, īhāmāsuḥ. The Nyāsa explains
the protection after luk. Kāśikā 3.1.40 contrasts pācayām with babhūva
and āsa. Those hosts illustrate the analysis outside this input set.
The day and bhṛ combinations below are predictions. The main singular
babhūva is also given by Laghu-siddhānta-kaumudī at 2.4.52.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
Kāśikā on active substitutions, the exclusive tiṅ override and vuk.
Bālamanoramā 7.4.70 treats auxiliary as after blocking bhū.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.88.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.70.htm
-/

namespace Panini.Whole.BeingRoot

open Batch Certified Grammar
open B062 (Number)
open RootFormation (PerfectRoute plainRoot)
open PerfectAux (Trace Bearer Am Fits)

inductive Input where
  | independent (n : Number)
  | following (host : PerfectAux.Input)

def Input.number : Input → Number
  | .independent n => n
  | .following i => i.number

def Domain : Input → Prop
  | .independent _ => True
  | .following i => PerfectAux.Domain i

def main : Trace := (.ordinary (plainRoot "as"), .main, .para)

def Chosen (x : Input) (t : Trace) : Prop :=
  match x with
  | .independent _ => t = main
  | .following i => t = (Am i.word,.asti,.para) ∨ t = (Am i.word,.bhu,.para)

def starts : Input → List (Trace × String)
  | .independent n => [(main,PerfectAux.ending n .para)]
  | .following i => (PerfectAux.run i).filter fun z =>
      z.1.2.1 == .asti || z.1.2.1 == .bhu

theorem starts_iff (x : Input) (t : Trace) (s : String) :
    (t,s) ∈ starts x ↔ Domain x ∧ Chosen x t ∧ Fits x.number .para s := by
  cases x with
  | independent n =>
    simp [starts,main,Domain,Chosen,Input.number,← PerfectAux.ending_iff]
  | following i =>
    rcases t with ⟨r,b,p⟩
    simp only [starts,List.mem_filter,PerfectAux.exact,Bool.or_eq_true,beq_iff_eq]
    cases b <;> cases r <;>
      simp [Domain,Chosen,Input.number,PerfectAux.Reading,PerfectAux.Route,
        PerfectAux.Seat,PerfectAux.Voice,PerfectAux.Inherits,Am,and_assoc] <;>
      exact fun _ _ _ _ e => by rw [e]

def count : Number → B063.Count
  | .sg => .sg | .du => .du | .pl => .pl

def designation (n : Number) : Absolutives.Designation :=
  let e := Perfect.ending (count n)
  {basis := .dhatoh, personal := some (.lit,⟨.parasmai,.third,count n⟩),
   markers := (e.leftIt ++ e.rightIt).toList, out := [.ardhadhatuka]}

def request (n : Number) (r : PerfectRoute) (b : Bearer) : RootChanges.Query :=
  {root := if b = .main ∨ b = .asti then .asBeing else .other,
   first := .lit, edit := .bhu,
   ardha := Absolutives.overrideAt .lit (designation n),
   auxiliary := RootChanges.afterAm (PerfectAux.seam r)}

-- connects: Panini.Certified.Absolutives | Panini.Certified.RootChanges | replace_iff | Even a protected as has an ārdhadhātuka ending. Luk on its host explains the difference.
theorem replace_iff (n : Number) (r : PerfectRoute) (b : Bearer) :
    RootChanges.asti (request n r b) = true ↔
      (b = .main ∨ b = .asti) ∧ ∃ w, r = .ordinary w := by
  have cls : Absolutives.overrideAt .lit (designation n) = true :=
    (Absolutives.exactPerfect.iff_spec _).mpr ⟨rfl,⟨_,rfl⟩,rfl⟩
  rw [RootChanges.exactAsti.iff_spec]
  cases r <;> cases b <;> simp [RootChanges.astiSpec,request,cls,← Bool.not_eq_true,
    RootChanges.exactAm.iff_spec,RootChanges.amSpec,PerfectAux.seam]

def currentBhu (n : Number) (t : Trace) : Bool :=
  RootChanges.asti (request n t.1 t.2.1) || t.2.1 == .bhu

-- connects: Panini.Whole.PerfectAux | Panini.Certified.RootChanges | current_iff | The host route protects only the as placement. Independent as and independently chosen auxiliary bhū converge.
theorem current_iff {x : Input} {t : Trace} {s : String} (h : (t,s) ∈ starts x) :
    currentBhu x.number t = true ↔ t.2.1 ≠ .asti := by
  have k := ((starts_iff ..).mp h).2.1
  cases x with
  | independent => obtain rfl := k; simp [currentBhu,replace_iff,main]
  | following => rcases k with rfl | rfl <;> simp [currentBhu,replace_iff,Am]

def stem (n : Number) (bhu : Bool) : List Char :=
  if bhu then (Perfect.graded .bhu (count n)).headD []
  else
    let j := B180.perfectStage (.simple ⟨"",.a,["s"]⟩) (.lit (n != .sg))
    (j.text.toList.map fun c => if c = 'ā' then 'A' else c) ++ ['s']

theorem stem_eq (n : Number) (bhu : Bool) :
    stem n bhu = if bhu then "baBU".toList else "As".toList := by
  cases bhu
  · cases n <;> rfl
  · simp [stem,(Perfect.bhu_block (count n)).1]

/-- Marker-free ending of the selected cell. An incompatible citation
cannot supply a vowel to the boundary operation. -/
def heard (n : Number) (s : String) : List Char :=
  let e := Perfect.ending (count n)
  if s = e.citation then e.text.toList else []

def boundary (n : Number) (bhu : Bool) (s : String) : StemElisions.Glide :=
  let w := stem n bhu
  {left := w.dropLast, last := w.getLast?.getD ' ', source := if bhu then .bhu else .other,
   following := {sounds := heard n s, tense := .lit}, out := w ++ ['v']}

-- connects: Panini.Grammar.Perfect | Panini.Certified.StemElisions | vuk_iff | The kit-blocked stem supplies ū. Its actual marker-free ending controls the final v.
theorem vuk_iff (n : Number) (bhu : Bool) (s : String) :
    StemElisions.vuk (boundary n bhu s) = true ↔ bhu = true ∧ Fits n .para s := by
  rw [StemElisions.exactVuk.iff_spec,← PerfectAux.ending_iff]
  have eq : PerfectAux.ending n .para = (Perfect.ending (count n)).citation := by
    cases n <;> rfl
  rw [eq]
  by_cases h : s = (Perfect.ending (count n)).citation
  · subst s
    have vowel : StemElisions.Vowel (boundary n bhu (Perfect.ending (count n)).citation).following := by
      cases n
      · exact ⟨'a',[],rfl,by decide⟩
      · exact ⟨'a',"tus".toList,rfl,by decide⟩
      · exact ⟨'u',['s'],rfl,by decide⟩
    rw [StemElisions.Vuk,and_iff_right vowel]
    cases bhu <;> simp [boundary,stem_eq] <;> rfl
  · simp [StemElisions.Vuk,StemElisions.Vowel,boundary,heard,h]

def realize (n : Number) (bhu : Bool) (s : String) : String :=
  let g := boundary n bhu s
  String.mk ((if StemElisions.vuk g then g.out else stem n bhu) ++ heard n s)

def run (x : Input) := (starts x).map fun z =>
  (z,realize x.number (currentBhu x.number z.1) z.2)

def Reading (x : Input) (z : Trace × String) (w : String) : Prop :=
  Domain x ∧ Chosen x z.1 ∧ Fits x.number .para z.2 ∧
  w = (if z.1.2.1 = .asti then "As" else "baBUv") ++ (Perfect.ending (count x.number)).text

-- connects: Panini.Whole.PerfectAux | Panini.Certified.StemElisions | run_iff | The two active auxiliaries have the same citation but different stem edges in every number.
theorem run_iff (x : Input) (z : Trace × String) (w : String) :
    (z,w) ∈ run x ↔ Reading x z w := by
  rcases z with ⟨t,s⟩
  have mem : ((t,s),w) ∈ run x ↔ (t,s) ∈ starts x ∧
      w = realize x.number (currentBhu x.number t) s := by
    simp only [run,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl',e⟩
      rw [rfl'] at h e
      exact ⟨h,e.symm⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(t,s),h,rfl,rfl⟩
  rw [mem,Reading]
  by_cases h : (t,s) ∈ starts x
  · obtain ⟨d,c,f⟩ := (starts_iff ..).mp h
    have eq : s = (Perfect.ending (count x.number)).citation := by
      rw [(PerfectAux.ending_iff ..).mpr f]
      cases x.number <;> rfl
    have tail : heard x.number s = (Perfect.ending (count x.number)).text.toList := by
      simp [heard,eq]
    simp only [h,d,c,f,true_and,realize,vuk_iff,current_iff h,and_true,tail]
    simp only [boundary,stem_eq,current_iff h]
    by_cases a : t.2.1 = .asti <;> simp only [Ne,a,not_true_eq_false,not_false_eq_true,
      if_true,if_false] <;> cases x.number <;> rfl
  · constructor
    · exact fun k => (h k.1).elim
    · exact fun k => (h ((starts_iff ..).mpr ⟨k.1,k.2.1,k.2.2.1⟩)).elim

theorem progress (x : Input) : Domain x ↔ ∃ z w, Reading x z w := by
  constructor
  · intro d
    obtain ⟨t,c⟩ : ∃ t, Chosen x t := by
      cases x with
      | independent => exact ⟨main,rfl⟩
      | following i => exact ⟨(Am i.word,.asti,.para),.inl rfl⟩
    exact ⟨(t,PerfectAux.ending x.number .para),_,d,c,(PerfectAux.ending_iff ..).mp rfl,rfl⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def grammar : Pass Input (Trace × String) String := ⟨Domain,Reading,run,run_iff,progress⟩

/-- One filter and one map over at most four finite histories. -/
theorem bounded (x : Input) : (run x).length ≤ 4 := by
  rw [run,List.length_map]
  cases x with
  | independent => exact (show 1 ≤ 4 by decide)
  | following i => exact Nat.le_trans (List.length_filter_le ..) (PerfectAux.bounded i)

theorem examples :
    grammar.outputs (.independent .sg) = ["baBUva"] ∧
    grammar.outputs (.following {word := .day,number := .du}) = ["baBUvatus","Asatus"] ∧
    grammar.outputs (.following {word := .bear,number := .pl,fruits := [(0,1)]}) =
      ["baBUvus","Asus"] := by decide

theorem controls :
    (((Am .day,.asti,.para),"atus"),"baBUvatus") ∉
      run (.following {word := .day,number := .du}) ∧
    "Asa" ∉ grammar.outputs (.independent .sg) ∧
    StemElisions.vuk (boundary .sg true "atus") = false ∧
    grammar.outputs (.following {word := .day,number := .du,mode := .lot}) = [] := by decide

end Panini.Whole.BeingRoot
