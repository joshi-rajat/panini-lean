import Panini.Certified.RootFormation
import Panini.Whole.CopyStem

/-!
# Censure of an action to the marked intensive base

For sad, car, jap, jabh and dah we use the restricted readings of
[3.1.24](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.24.htm)
in Kāśikā and Nyāsa. The targets of reproach are supplied independently
of the selected action. Only reproach of that very event grants yaṅ.
[3.1.32](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm)
designates the entire resulting complex. That designation supplies
the dhātu, including the internal ya, for the ordinary copied branch of
[6.1.9](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm).

Nyāsa on [7.4.86](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.86.htm)
and [7.4.87](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.87.htm)
explicitly identifies this yaṅ. We use the k of nuk for the restriction in
[7.4.83](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.83.htm)
and keep the copy separate from the following radical targeted by
[7.4.88](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.88.htm).

The five roots are lexical entries in the senses of 3.1.24, with their
ordinary effective consonants and short a supplied. We assume marker
removal, one unprefixed layer and surviving yaṅ. CopyChanges treats
k-initial roots, VetoRetro treats prefixed sic and perfect sad, and the
separate sign-loss construction treats luṅ. We exclude luk, Vedic
noncopy, the three other roots of 3.1.24 and unrelated extensions in
3.1.28–31. Output is segmented, retaining anusvāra and its edge status
before optional assimilation, and short u in car before 8.2.77. No
inflection, accent or other later adjustment is claimed.
-/

namespace Panini.Whole.IntenseBase

open Certified
open Certified.RepeatedBase
open Batch.B123 (Host C)
open Batch.B126 (Form Phone)

inductive Lexeme where
  | sad | car | jap | jabh | dah
  deriving DecidableEq

def Lexeme.key : Lexeme → String
  | .sad => "sad" | .car => "car" | .jap => "jap" | .jabh => "jabh" | .dah => "dah"

def Lexeme.initial : Lexeme → C
  | .sad => .s | .car => .c | .jap | .jabh => .j | .dah => .d

def Lexeme.last : Lexeme → C
  | .sad => .d | .car => .r | .jap => .p | .jabh => .bh | .dah => .h

def Lexeme.host (r : Lexeme) : Host := .two [r.initial] .a [r.last,.y] .a []

structure Input where
  lex : Lexeme
  event : Nat
  targets : List RootFormation.Target

def Domain (i : Input) : Prop := RootFormation.Target.event i.event ∈ i.targets

def scene (i : Input) : RootFormation.Reproach := ⟨i.lex.key,i.event,i.targets⟩

def attach : RootFormation.Step → RootFormation.Complex
  | .add key affix => ⟨key,[.localAffix affix]⟩
  | .analytic => ⟨"",[]⟩

def context : CopyStem.Context := { inside := .yang }

/-- Only the correct whole yaṅ host can enter the copy pass. -/
def source (r : Lexeme) (s : RootFormation.Status) : CopyStem.Input :=
  let correct := s == .dhatu ⟨r.key,[.localAffix .yan]⟩
  (context,if correct then .root 0 r.host else .nonverbal r.host.text)

abbrev History := CopyStem.Trace × Form
abbrev Trace := RootFormation.Step × RootFormation.Status × History

def histories (i : Input) : List Trace :=
  (RootFormation.censured (scene i)).flatMap fun t =>
    (RootFormation.giveStatus (attach t)).flatMap fun s =>
      (CopyStem.pipeline.run (source i.lex s)).map fun h => (t,s,h)

def Recorded (i : Input) (t : Trace) : Prop :=
  RootFormation.censureSpec ⟨scene i,t.1⟩ ∧
  RootFormation.stateSpec ⟨attach t.1,t.2.1⟩ ∧
  CopyStem.Derivation (source i.lex t.2.1) t.2.2.1 t.2.2.2

private theorem grant_iff (i : Input) (t : RootFormation.Step) :
    t ∈ RootFormation.censured (scene i) ↔ RootFormation.censureSpec ⟨scene i,t⟩ :=
  (RootFormation.run_iff _ ⟨scene i,t⟩).symm.trans (RootFormation.exactCensure.iff_spec _)

private theorem status_iff (t : RootFormation.Step) (s : RootFormation.Status) :
    s ∈ RootFormation.giveStatus (attach t) ↔ RootFormation.stateSpec ⟨attach t,s⟩ :=
  (RootFormation.run_iff _ ⟨attach t,s⟩).symm.trans (RootFormation.exactRoot.iff_spec _)

-- connects: Panini.Certified.RootFormation | Panini.Whole.CopyStem | histories_iff | The censure grant supplies the actual sanādi attachment, whose whole-complex dhātu status is checked before the first ekāc is copied and reduced.
theorem histories_iff (i : Input) (t : Trace) : t ∈ histories i ↔ Recorded i t := by
  rcases t with ⟨step,status,h⟩
  simp only [histories,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hg,_,hs,_,hc,rfl,rfl,rfl⟩
    exact ⟨(grant_iff _ _).mp hg,(status_iff _ _).mp hs,(CopyStem.sound_complete _ _ _).mp hc⟩
  · rintro ⟨hg,hs,hc⟩
    exact ⟨step,(grant_iff _ _).mpr hg,status,(status_iff _ _).mpr hs,
      h,(CopyStem.sound_complete _ _ _).mpr hc,rfl,rfl,rfl⟩

def standard (r : Lexeme) : Trace :=
  (.add r.key .yan,.dhatu ⟨r.key,[.localAffix .yan]⟩,CopyStem.witness context r.host)

private theorem grants (i : Input) :
    RootFormation.Step.add i.lex.key .yan ∈ RootFormation.censured (scene i) ↔ Domain i := by
  rw [grant_iff]
  rcases i with ⟨r,n,xs⟩
  cases r <;> simp [RootFormation.censureSpec,scene,Lexeme.key,Domain]

theorem history_count (i : Input) :
    histories i = if RootFormation.Target.event i.event ∈ i.targets then [standard i.lex] else [] := by
  have first : RootFormation.censured (scene i) =
      if RootFormation.Target.event i.event ∈ i.targets then [.add i.lex.key .yan] else [] := by
    have gate := grants i
    unfold RootFormation.censured RootFormation.whenTrue at gate ⊢
    unfold Domain at gate
    split
    · next yes =>
      rw [if_pos yes] at gate
      rw [if_pos (gate.mp (List.mem_singleton.mpr rfl))]
      rfl
    · next no =>
      rw [if_neg no] at gate
      rw [if_neg (mt gate.mpr List.not_mem_nil)]
  have input : source i.lex (.dhatu ⟨i.lex.key,[.localAffix .yan]⟩) =
      (context,.root 0 i.lex.host) := by simp [source]
  have status : RootFormation.giveStatus (attach (.add i.lex.key .yan)) =
      [.dhatu ⟨i.lex.key,[.localAffix .yan]⟩] := rfl
  have copy := CopyStem.progress context 0 i.lex.host (Or.inl ⟨rfl,Or.inr rfl⟩)
  rw [histories,first]
  split <;> simp [status,input,copy,standard]

/-! Read both sites from the actual first run. The radical is the
three-phone section after the reduced copy and before ya. -/

def why (h : History) : Trigger := h.1.2.1.why
def brief (h : History) : Form := h.1.2.2.2
def radical (h : History) := (h.2.drop (brief h).length).take 3
def suffix (h : History) := h.2.drop ((brief h).length + 3)

def Split (r : Lexeme) (h : History) : Prop :=
  why h = .yan ∧ brief h = [.p (CopyStem.consSound r.initial),.p .a] ∧
  radical h = [.p (CopyStem.consSound r.initial),.p .a,.p (CopyStem.consSound r.last)] ∧
  suffix h = [.p .y,.p .a] ∧ h.2 = brief h ++ radical h ++ suffix h

theorem sites (i : Input) (t : Trace) (ok : Recorded i t) : Split i.lex t.2.2 := by
  have mem := (histories_iff i t).mpr ok
  rw [history_count] at mem
  split at mem
  · rw [List.mem_singleton] at mem
    rw [mem]
    cases i.lex <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

def insertion (r : Lexeme) (h : History) (a : Augmented) : Insertion :=
  ⟨why h,r.key,brief h,radical h,.p .a,a⟩

def Nuk (r : Lexeme) (h : History) (a : Augmented) : Prop :=
  JapaSpec (insertion r h a) ∨ MoveSpec (insertion r h a)

def nasal (h : History) : Augmented := ⟨brief h,.anusvara true,.k,radical h⟩

def augmentation (r : Lexeme) (h : History) : Option Augmented :=
  let q := insertion r h (nasal h)
  if japa q || move q then some (nasal h) else none

def Licensed (r : Lexeme) (h : History) : Option Augmented → Prop
  | some a => Nuk r h a
  | none => ¬ ∃ a, Nuk r h a

private theorem nuk_unique (r : Lexeme) (h : History) (a : Augmented)
    (ok : Nuk r h a) : a = nasal h := by
  have noBite : r.key ≠ "daṃś" := by cases r <;> decide
  have ha : Attached (insertion r h a) (radical h) (.anusvara true) := by
    rcases ok with ⟨_,_,⟨eq,_⟩ | ⟨_,hit⟩⟩ | ⟨_,_,hit⟩
    · exact (noBite eq).elim
    · exact hit
    · exact hit
  rcases a with ⟨c,x,tag,b⟩
  change c = brief h ∧ tag = .k ∧ x = .anusvara true ∧ b = radical h at ha
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
  rfl

theorem augmentation_iff (r : Lexeme) (h : History) (a : Option Augmented) :
    Licensed r h a ↔ a = augmentation r h := by
  have trigger : (japa (insertion r h (nasal h)) || move (insertion r h (nasal h))) = true ↔
      Nuk r h (nasal h) := by
    rw [Bool.or_eq_true,exactJapa.iff_spec,exactMove.iff_spec]
    rfl
  unfold augmentation
  dsimp only
  by_cases yes : Nuk r h (nasal h)
  · rw [if_pos (trigger.mpr yes)]
    cases a with
    | none => exact iff_of_false (fun no => no ⟨_,yes⟩) (by simp)
    | some z =>
      rw [Option.some.injEq]
      exact ⟨nuk_unique r h z,fun eq => eq.symm ▸ yes⟩
  · rw [if_neg (mt trigger.mp yes)]
    have no : ¬ ∃ z, Nuk r h z := by
      rintro ⟨z,hz⟩
      exact yes ((nuk_unique r h z hz) ▸ hz)
    cases a with
    | none => exact iff_of_true no rfl
    | some z => exact iff_of_false (fun hz => no ⟨z,hz⟩) (by simp)

def lengthSite (r : Lexeme) (h : History) (a : Option Augmented) (out : Form) : LengthSite :=
  ⟨{trigger := why h, root := r.key, prior := (brief h).take 1, focus := .p .a,
    rest := (brief h).drop 2, out := out}, a.toList.map (fun z => [z.marker])⟩

def uSite (r : Lexeme) (h : History) (out : Form) : RootSite :=
  {root := r.key, trigger := why h, place := .rootAfterCopy,
   beforeVowel := (radical h).take 1, atVowel := .p .a, afterVowel := (radical h).drop 2,
   out := out}

def longCopy (h : History) := (brief h).take 1 ++ .aa :: (brief h).drop 2
def uBase (h : History) := (radical h).take 1 ++ .p .u :: (radical h).drop 2

/-- Identity is permissible only if every change is excluded. -/
def Effective (P : Form → Prop) (old out : Form) :=
  P out ∨ ((¬ ∃ z, P z) ∧ out = old)

private theorem effective_iff (P : Form → Prop) (old new out : Form) (b : Bool)
    (test : b = true ↔ P new) (unique : ∀ y, P y → y = new) :
    Effective P old out ↔ out = if b then new else old := by
  cases b with
  | true =>
    have yes := test.mp rfl
    exact ⟨fun h => h.elim (unique out) (fun k => (k.1 ⟨_,yes⟩).elim),
      fun eq => Or.inl ((show out = new from eq).symm ▸ yes)⟩
  | false =>
    have no : ¬ ∃ z, P z := by
      rintro ⟨z,hz⟩
      exact Bool.false_ne_true (test.mpr ((unique z hz) ▸ hz))
    simp [Effective,no,show ¬ P out from fun h => no ⟨_,h⟩]

structure Base where
  copy : Form
  edge : Option Extra
  stem : Form
  ending : Form
  deriving DecidableEq

def finish (r : Lexeme) (h : History) : Base :=
  let a := augmentation r h
  let c := if intensiveLong (lengthSite r h a (longCopy h)) then longCopy h else brief h
  let b := if intensiveU (uSite r h (uBase h)) then uBase h else radical h
  ⟨c,a.map (·.followingCopy),b,suffix h⟩

def Edited (r : Lexeme) (h : History) (y : Base) : Prop :=
  ∃ a, Licensed r h a ∧
    Effective (fun c => LengthSpec (lengthSite r h a c)) (brief h) y.copy ∧
    y.edge = a.map (·.followingCopy) ∧
    Effective (fun b => IntensiveUSpec (uSite r h b)) (radical h) y.stem ∧
    y.ending = suffix h

theorem edit_iff (r : Lexeme) (h : History) (y : Base) :
    Edited r h y ↔ y = finish r h := by
  have hc (a : Option Augmented) (c : Form) :=
    effective_iff (fun z => LengthSpec (lengthSite r h a z)) (brief h) (longCopy h) c _
      (exactLength.iff_spec _) (by
        rintro z ⟨_,_,v,matchV,result⟩
        simp [lengthSite,LengthPair] at matchV
        subst v
        exact result)
  have hb (b : Form) :=
    effective_iff (fun z => IntensiveUSpec (uSite r h z)) (radical h) (uBase h) b _
      (exactIntensiveU.iff_spec _) (by
        rintro z ⟨_,_,_,_,result⟩
        exact result)
  rcases y with ⟨c,a,b,s⟩
  simp [Edited,augmentation_iff,hc,hb,finish]

def Derivation (i : Input) (t : Trace) (y : Base) : Prop :=
  Recorded i t ∧ Split i.lex t.2.2 ∧ Edited i.lex t.2.2 y

def run (i : Input) := (histories i).map fun t => (t,finish i.lex t.2.2)

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | sound_complete | Reuse the selected reduct and its following radical separately. The k of the licensed nasal augment blocks lengthening and the post-copy vowel alone can undergo the car change.
theorem sound_complete (i : Input) (t : Trace) (y : Base) :
    (t,y) ∈ run i ↔ Derivation i t y := by
  simp only [run,List.mem_map,Prod.mk.injEq,histories_iff,Derivation,edit_iff]
  constructor
  · rintro ⟨_,ok,rfl,rfl⟩
    exact ⟨ok,sites i _ ok,rfl⟩
  · rintro ⟨ok,_,rfl⟩
    exact ⟨_,ok,rfl,rfl⟩

def witness (r : Lexeme) := (standard r,finish r (standard r).2.2)

theorem progress (i : Input) (ok : Domain i) : run i = [witness i.lex] := by
  unfold Domain at ok
  rw [run,history_count,if_pos ok]
  rfl

theorem rejects (i : Input) : run i = [] ↔ ¬ Domain i := by
  rw [run,history_count]
  split <;> simp_all [Domain]

/-- The only unbounded input scan is over the supplied finite list of
targets. The two root stages, copy pass and three edits are acyclic. -/
theorem bound (i : Input) : (run i).length ≤ 1 := by
  rw [run,history_count]
  split <;> simp

def pipeline : Pass Input Trace Base where
  accepts := Domain
  allows := Derivation
  run := run
  checked := sound_complete
  progress := by
    intro i
    constructor
    · intro ok
      exact ⟨_,_,(sound_complete i (witness i.lex).1 (witness i.lex).2).mp
        (by rw [progress i ok]; exact List.mem_singleton.mpr rfl)⟩
    · rintro ⟨t,y,hy⟩
      exact hy.1.1.2.1

theorem outputs_iff (i : Input) (y : Base) :
    y ∈ pipeline.outputs i ↔ ∃ t, Derivation i t y := pipeline.realizes _ _

/-- Observable consequences for every successful derivation. -/
theorem contrast (i : Input) (y : Base) (ok : y ∈ pipeline.outputs i) :
    (y.edge = some (.anusvara true) ↔ i.lex ≠ .sad) ∧
    (y.copy.getLast? = some .aa ↔ y.edge = none) ∧
    (y.stem[1]? = some (.p .u) ↔ i.lex = .car) ∧
    y.ending = [.p .y,.p .a] := by
  change y ∈ (run i).map Prod.snd at ok
  rw [run,history_count] at ok
  split at ok
  · simp only [List.map_singleton,List.mem_singleton] at ok
    subst y
    cases i.lex <;> decide
  · contradiction

private def ask (r : Lexeme) : Input := ⟨r,7,[.participant 7,.event 7]⟩

theorem examples :
    pipeline.outputs (ask .sad) =
      [⟨[.p .s,.aa],none,[.p .s,.p .a,.p .d],[.p .y,.p .a]⟩] ∧
    pipeline.outputs (ask .jap) =
      [⟨[.p .j,.p .a],some (.anusvara true),[.p .j,.p .a,.p .p],[.p .y,.p .a]⟩] ∧
    pipeline.outputs (ask .car) =
      [⟨[.p .c,.p .a],some (.anusvara true),[.p .c,.p .u,.p .r],[.p .y,.p .a]⟩] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run ⟨.jap,7,[.participant 7,.event 8]⟩ = [] ∧
    run ⟨.sad,7,[]⟩ = [] ∧
    (⟨[.p .c,.p .u],some (.anusvara true),[.p .c,.p .a,.p .r],[.p .y,.p .a]⟩ : Base)
      ∉ pipeline.outputs (ask .car) ∧
    (⟨[.p .d,.aa],some (.anusvara true),[.p .d,.p .a,.p .h],[.p .y,.p .a]⟩ : Base)
      ∉ pipeline.outputs (ask .dah) := by
  exact ⟨rfl,rfl,by decide,by decide⟩

end Panini.Whole.IntenseBase
