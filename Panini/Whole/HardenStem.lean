import Panini.Whole.Pass
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice
import Panini.Batch.B175

/-!
# The h of dah, duh and druh at a pada boundary

The input isolates the visible root between a frozen left context and a
pause or a following word in contact. Its spelling is also its lexical key
in this fragment. We assume a licensed stem, no further change elsewhere,
and no intervening operation at this seam. Only velar and labial oral stop
onsets are admitted for contact. This avoids e.g. dental assimilation next
to a retroflex. No optional copying, vowel quantity, accent, reconstruction
of endings, or licensing of compounds is attempted. We project just the
effects through 8.4.56, using Sound and its SLP1 representatives.

Kāśikā on the root-initial reading and go-duh. Nyāsa gives the sequence
of changes in kāṣṭha-dah. The treatment of druh explicitly suspends
obligatory gh, and Laghu-Siddhānta-Kaumudī lists the four pause outcomes.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.33.htm
For the transfer of aspiration before jaś, and the later contact and
pause choices, see the Kāśikā and Nyāsa at the following loci.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.56.htm
-/

namespace Panini.Whole.HardenStem
open Certified
open Batch.B175 (code)
open FinalConsonants (hActions hSpec test)
open ConsonantChoice (aspire finalVoiced voice car beforeVoiced hardContact pause)

abbrev Word := List Sound

structure Input where
  left : Word
  first : Sound
  middle : Word
  last : Sound
  boundary : Bool
  right : Word

def key (q : Input) := String.mk ((q.first :: (q.middle ++ [q.last])).map code)

def site (q : Input) : FinalConsonants.Site :=
  ⟨⟨(q.left ++ (q.first :: q.middle)).map code, code q.last, q.right.map code⟩,
    some (key q), q.boundary⟩

def proposed (q : Input) (z : Sound) :
    FinalConsonants.Proposal FinalConsonants.Site (List Char) :=
  ⟨site q, FinalConsonants.rewriteAt (site q).x (code z)⟩

def grantH (q : Input) (z : Sound) :=
  test (hActions .fromD) (proposed q z) || test (hActions .choice) (proposed q z)

def context : List (Option Sound) :=
  [none,some .k,some .kh,some .p,some .ph,some .g,some .gh,some .b,some .bh]

def Frame (q : Input) :=
  q.first = .d ∧ (q.middle = [.a] ∨ q.middle = [.u] ∨ q.middle = [.r,.u]) ∧
    q.right.head? ∈ context

def Domain (q : Input) := Frame q ∧ q.last = .h ∧ q.boundary = true

def frame (q : Input) :=
  q.first == .d && ([[.a],[.u],[.r,.u]] : List Word).contains q.middle &&
    context.contains q.right.head?

theorem frame_iff (q : Input) : frame q = true ↔ Frame q := by
  simp [frame,Frame,and_assoc]

private theorem lexical (q : Input) (h : Domain q) :
    FinalConsonants.startsD (site q).root ∧
    (FinalConsonants.optionalRoot (site q).root ↔ q.middle = [.r,.u]) := by
  obtain ⟨⟨d,m,_⟩,last,_⟩ := h
  constructor
  · exact ⟨key q, (q.middle ++ [q.last]).map code, rfl, by simp [key,d,code]⟩
  · change FinalConsonants.optionalRoot (some (key q)) ↔ _
    rcases m with m | m | m <;> rw [key,d,m,last] <;>
      simp only [FinalConsonants.optionalRoot,Option.some.injEq] <;> decide

private theorem terminalH (q : Input) (z : Sound) (h : grantH q z = true) :
    q.last = .h := by
  rw [grantH,Bool.or_eq_true,FinalConsonants.exactFromD.iff_spec,
    FinalConsonants.exactChoice.iff_spec] at h
  have eq : code q.last = 'h' := h.elim (fun a => a.1) (fun a => a.1)
  revert eq
  cases q.last <;> decide

/-- In particular 8.2.32 cannot issue even the velar branch for druh.
It comes from the optional rule, which also licenses the other place. -/
theorem blocked (q : Input) (d : Domain q) (m : q.middle = [.r,.u]) (z : Sound) :
    test (hActions .fromD) (proposed q z) = false := by
  rw [← Bool.not_eq_true,FinalConsonants.exactFromD.iff_spec]
  intro a
  exact a.2.2.1.1 ((lexical q d).2.mpr m)

def PlaceAllowed (q : Input) (z : Sound) :=
  z = .gh ∨ (q.middle = [.r,.u] ∧ z = .«ḍh»)

private theorem grants (q : Input) (d : Domain q) (z : Sound)
    (cand : z = .gh ∨ z = .«ḍh») :
    grantH q z = true ↔ PlaceAllowed q z := by
  obtain ⟨starts,optional⟩ := lexical q d
  have last : (site q).x.last = 'h' := by simp [site,d.2.1,code]
  have atEnd : (site q).padanta = true := d.2.2
  have same (c : Char) : FinalConsonants.rewriteAt (site q).x (code z) =
      (site q).x.lead ++ c :: (site q).x.right ↔ code z = c := by
    simp [FinalConsonants.rewriteAt,Batch.B187.Joint.sounds]
  rw [grantH,Bool.or_eq_true,FinalConsonants.exactFromD.iff_spec,
    FinalConsonants.exactChoice.iff_spec]
  simp only [hSpec,proposed,FinalConsonants.sourceH,last,atEnd,starts,optional,same]
  rcases cand with rfl | rfl <;> by_cases m : q.middle = [.r,.u] <;>
    simp [PlaceAllowed,m,code]

/-! The shifted d is tested against the root *after* the h substitution.
Its final aspirate then supplies the actual input to final voicing. -/

def shift (q : Input) (z : Sound) : ConsonantChoice.Shift :=
  { x := q.first, rest := q.middle ++ [z], right := q.right, padaEnd := q.boundary,
    underlyingRoot := key q, out := .dh }

def voiced (z : Sound) := (voice z).getD z

def endSite (q : Input) (z : Sound) : ConsonantChoice.Contact :=
  { x := z, right := q.right, padaEnd := q.boundary, out := voiced z }

def passes (q : Input) (z : Sound) :=
  frame q && grantH q z && aspire (shift q z) && finalVoiced (endSite q z)

def choices (q : Input) := [Sound.gh,.«ḍh»].filter (passes q)

private theorem shifted (q : Input) (d : Domain q) (z : Sound)
    (cand : z = .gh ∨ z = .«ḍh») :
    aspire (shift q z) = true ∧ finalVoiced (endSite q z) = true := by
  rw [ConsonantChoice.exactAspire.iff_spec,ConsonantChoice.exactFinalVoiced.iff_spec]
  refine ⟨⟨?_,.inl d.2.2,?_,?_⟩,d.2.2,?_⟩
  · refine ⟨z,q.middle.reverse,by simp [shift],?_⟩
    rcases cand with rfl | rfl <;> decide
  · left
    rcases d.1.2.1 with m | m | m <;> rcases cand with rfl | rfl <;>
      simp only [shift,m] <;> exact ⟨_,rfl⟩
  · exact .inr (.inr (.inr ⟨d.1.1,rfl⟩))
  · change ConsonantChoice.Voice z (voiced z)
    rw [← ConsonantChoice.voice_iff]
    rcases cand with rfl | rfl <;> rfl

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | choices_iff | The lexical exception selects which aspirates can transfer breath to d and undergo final jaś.
theorem choices_iff (q : Input) (z : Sound) :
    z ∈ choices q ↔ Domain q ∧ PlaceAllowed q z := by
  simp only [choices,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,
    passes,Bool.and_eq_true,frame_iff]
  constructor
  · rintro ⟨cand,⟨⟨fr,h⟩,_⟩,v⟩
    have d : Domain q := ⟨fr,terminalH q z h,
      ((ConsonantChoice.exactFinalVoiced.iff_spec _).mp v).1⟩
    exact ⟨d,(grants q d z cand).mp h⟩
  · rintro ⟨d,h⟩
    have cand : z = .gh ∨ z = .«ḍh» := h.imp_right And.right
    obtain ⟨a,v⟩ := shifted q d z cand
    exact ⟨cand,⟨⟨d.1,(grants q d z cand).mpr h⟩,a⟩,v⟩

structure Edge where
  base : Word
  stop : Sound
  right : Word

def edge (q : Input) (z : Sound) : Edge :=
  ⟨q.left ++ ((shift q z).out :: q.middle), (endSite q z).out, q.right⟩

def Initial (q : Input) (z : Sound) (e : Edge) :=
  Domain q ∧ PlaceAllowed q z ∧ e = edge q z

def initial : Pass Input Sound Edge where
  accepts := Domain
  allows := Initial
  run q := (choices q).map fun z => (z,edge q z)
  checked := by
    intro q z e
    simp only [List.mem_map,Prod.mk.injEq,choices_iff]
    constructor
    · rintro ⟨_,⟨d,p⟩,rfl,rfl⟩
      exact ⟨d,p,rfl⟩
    · rintro ⟨d,p,rfl⟩
      exact ⟨z,⟨d,p⟩,rfl,rfl⟩
  progress := by
    intro q
    exact ⟨fun d => ⟨.gh,_,d,.inl rfl,rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

/-! The next pass has only the actually voiced edge and its right
context. A pause keeps both options. A stop in contact fixes the voice. -/

def Soft (xs : Word) := ∃ x t, xs = x :: t ∧
    x ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d]

def Hard (xs : Word) := ∃ x t, xs = x :: t ∧
    x ∈ [Sound.kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p,.«ś»,.«ṣ»,.s]

def Ready (e : Edge) := (e.stop = .g ∨ e.stop = .«ḍ») ∧
  (e.right = [] ∨ Soft e.right ∨ Hard e.right)

private theorem clear (r : Word) (h : r.head? ∈ context) : r = [] ∨ Soft r ∨ Hard r := by
  cases r with
  | nil => exact .inl rfl
  | cons next t =>
    simp [context] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Hard,Soft]

theorem safe (q : Input) (z : Sound) (e : Edge) (h : Initial q z e) : Ready e := by
  obtain ⟨d,p,rfl⟩ := h
  refine ⟨?_,clear q.right d.1.2.2⟩
  rcases p with rfl | ⟨_,rfl⟩
  · exact .inl rfl
  · exact .inr rfl

def unvoice (x : Sound) := (car x).getD x

def contact (e : Edge) (z : Sound) : ConsonantChoice.Contact :=
  {x := e.stop,right := e.right,out := z}

def audible (e : Edge) (z : Sound) :=
  let c := contact e z
  beforeVoiced c || hardContact c || pause c

def Grade (e : Edge) (z : Sound) :=
  ((e.right = [] ∨ Soft e.right) ∧ z = e.stop) ∨
  ((e.right = [] ∨ Hard e.right) ∧ z = unvoice e.stop)

private theorem audible_iff (e : Edge) (z : Sound) (p : e.stop = .g ∨ e.stop = .«ḍ») :
    audible e z = true ↔ Grade e z := by
  have v : ConsonantChoice.Voice e.stop z ↔ z = e.stop := by
    rcases p with h | h <;> simp [h,ConsonantChoice.Voice]
  have c (x : Sound) : ConsonantChoice.Car e.stop x ↔ x = unvoice e.stop := by
    rw [← ConsonantChoice.car_iff]
    rcases p with h | h <;> rw [h] <;>
      exact (Option.some.injEq _ _).to_iff.trans eq_comm
  simp only [audible,Bool.or_eq_true,ConsonantChoice.exactBeforeVoiced.iff_spec,
    ConsonantChoice.exactHard.iff_spec,ConsonantChoice.exactPause.iff_spec,
    ConsonantChoice.BeforeVoicedSpec,ConsonantChoice.HardContactSpec,
    ConsonantChoice.PauseSpec,contact,v,c,true_and,exists_eq_left]
  change ((Soft e.right ∧ z = e.stop) ∨ (Hard e.right ∧ z = unvoice e.stop)) ∨
    (e.right = [] ∧ (z = e.stop ∨ z = unvoice e.stop)) ↔ _
  constructor
  · rintro ((⟨h,a⟩|⟨h,a⟩)|⟨h,a|a⟩)
    · exact .inl ⟨.inr h,a⟩
    · exact .inr ⟨.inr h,a⟩
    · exact .inl ⟨.inl h,a⟩
    · exact .inr ⟨.inl h,a⟩
  · rintro (⟨h|h,a⟩|⟨h|h,a⟩)
    · exact .inr ⟨h,.inl a⟩
    · exact .inl (.inl ⟨h,a⟩)
    · exact .inr ⟨h,.inr a⟩
    · exact .inl (.inr ⟨h,a⟩)

def grades (e : Edge) :=
  if e.stop = .g ∨ e.stop = .«ḍ» then
    [e.stop,unvoice e.stop].filter (audible e)
  else []

theorem grades_iff (e : Edge) (z : Sound) :
    z ∈ grades e ↔ (e.stop = .g ∨ e.stop = .«ḍ») ∧ Grade e z := by
  unfold grades
  split
  · rename_i h
    rw [List.mem_filter,audible_iff e z h,and_iff_right h]
    refine ⟨And.right,fun g => ⟨?_,g⟩⟩
    rcases g with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  · rename_i h
    simp [h]

def attach (e : Edge) (z : Sound) := e.base ++ (z :: e.right)

def terminal : Pass Edge Sound Word where
  accepts := Ready
  allows e z w := ((e.stop = .g ∨ e.stop = .«ḍ») ∧ Grade e z) ∧ w = attach e z
  run e := (grades e).map fun z => (z,attach e z)
  checked := by
    intro e z w
    simp only [List.mem_map,Prod.mk.injEq,grades_iff]
    constructor
    · rintro ⟨_,g,rfl,rfl⟩
      exact ⟨g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨z,g,rfl,rfl⟩
  progress := by
    intro e
    constructor
    · rintro ⟨p,h|h|h⟩
      · exact ⟨_,_,⟨p,.inl ⟨.inl h,rfl⟩⟩,rfl⟩
      · exact ⟨_,_,⟨p,.inl ⟨.inr h,rfl⟩⟩,rfl⟩
      · exact ⟨_,_,⟨p,.inr ⟨.inr h,rfl⟩⟩,rfl⟩
    · rintro ⟨_,_,⟨p,⟨h,_⟩|⟨h,_⟩⟩,_⟩
      · exact ⟨p,h.imp_right Or.inl⟩
      · exact ⟨p,h.imp_right Or.inr⟩

def grammar := initial.chain terminal safe
def run (q : Input) := grammar.outputs q

/-- Full words directly from the supplied segments. No intermediate
root edit, voiced edge, route, or rule predicate occurs here. -/
def spelling (q : Input) (final : Sound) : Word :=
  (q.left ++ (.dh :: q.middle)) ++ (final :: q.right)

def Surface (q : Input) (w : Word) :=
  Domain q ∧
    (((q.right = [] ∨ Soft q.right) ∧
       (w = spelling q .g ∨ (q.middle = [.r,.u] ∧ w = spelling q .«ḍ»))) ∨
     ((q.right = [] ∨ Hard q.right) ∧
       (w = spelling q .k ∨ (q.middle = [.r,.u] ∧ w = spelling q .«ṭ»))))

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | complete | Final h in three real roots reaches the full word with shifted dh and the exact place and voice alternatives in its actual environment.
theorem complete (q : Input) (w : Word) : w ∈ run q ↔ Surface q w := by
  rw [run,Pass.realizes]
  constructor
  · rintro ⟨⟨x,e,z⟩,i,t⟩
    change Initial q x e at i
    change ((e.stop = .g ∨ e.stop = .«ḍ») ∧ Grade e z) ∧ w = attach e z at t
    obtain ⟨d,p,rfl⟩ := i
    obtain ⟨⟨_,g⟩,rfl⟩ := t
    refine ⟨d,?_⟩
    rcases p with rfl | ⟨m,rfl⟩ <;> rcases g with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact .inl ⟨h,.inl rfl⟩
    · exact .inr ⟨h,.inl rfl⟩
    · exact .inl ⟨h,.inr ⟨m,rfl⟩⟩
    · exact .inr ⟨h,.inr ⟨m,rfl⟩⟩
  · rintro ⟨d,⟨h,rfl|⟨m,rfl⟩⟩|⟨h,rfl|⟨m,rfl⟩⟩⟩
    · exact ⟨(.gh,edge q .gh,.g),⟨d,.inl rfl,rfl⟩,⟨.inl rfl,.inl ⟨h,rfl⟩⟩,rfl⟩
    · exact ⟨(.«ḍh»,edge q .«ḍh»,.«ḍ»),⟨d,.inr ⟨m,rfl⟩,rfl⟩,⟨.inr rfl,.inl ⟨h,rfl⟩⟩,rfl⟩
    · exact ⟨(.gh,edge q .gh,.k),⟨d,.inl rfl,rfl⟩,⟨.inl rfl,.inr ⟨h,rfl⟩⟩,rfl⟩
    · exact ⟨(.«ḍh»,edge q .«ḍh»,.«ṭ»),⟨d,.inr ⟨m,rfl⟩,rfl⟩,⟨.inr rfl,.inr ⟨h,rfl⟩⟩,rfl⟩

theorem progress (q : Input) : Domain q ↔ ∃ w, w ∈ run q := by
  rw [show Domain q = grammar.accepts q from rfl, grammar.progress]
  simp only [run,Pass.realizes]
  exact exists_comm

/-- Termination is structural. There are two acyclic passes, each
filtering two candidates and using only finite list operations. -/
theorem bound (q : Input) : (run q).length ≤ 4 := by
  have first : (initial.outputs q).length ≤ 2 := by
    simp only [Pass.outputs,initial,List.length_map,choices]
    exact List.length_filter_le ..
  have each (e : Edge) : (terminal.outputs e).length ≤ 2 := by
    simp only [Pass.outputs,terminal,List.length_map,grades]
    split
    · exact List.length_filter_le ..
    · decide
  have all (l : List Edge) : (l.flatMap terminal.outputs).length ≤ 2 * l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := each x
      omega
  rw [run,grammar,Pass.outputs_chain]
  exact Nat.le_trans (all _) (Nat.mul_le_mul_left 2 first)

def druh : Input := ⟨[],.d,[.r,.u],.h,true,[]⟩
def goduh : Input := ⟨[.g,.o],.d,[.u],.h,true,[]⟩

theorem four : run druh =
    [[.dh,.r,.u,.g],[.dh,.r,.u,.k],[.dh,.r,.u,.«ḍ»],[.dh,.r,.u,.«ṭ»]] := by decide

example : run goduh = [[.g,.o,.dh,.u,.g],[.g,.o,.dh,.u,.k]] ∧
    [.g,.o,.dh,.u,.«ṭ»] ∉ run goduh ∧ [.g,.o,.d,.u,.k] ∉ run goduh := by decide

example : run {druh with right := [.bh,.y,.a,.m]} =
    [[.dh,.r,.u,.g,.bh,.y,.a,.m],[.dh,.r,.u,.«ḍ»,.bh,.y,.a,.m]] ∧
    run {druh with right := [.p,.i]} =
    [[.dh,.r,.u,.k,.p,.i],[.dh,.r,.u,.«ṭ»,.p,.i]] := by decide

example : run {druh with boundary := false, right := [.p,.i]} = [] ∧
    run {druh with last := .gh} = [] ∧ run {druh with right := [.a]} = [] := by decide

end Panini.Whole.HardenStem
