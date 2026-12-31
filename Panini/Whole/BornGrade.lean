import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Whole.MakerBase
import Panini.Whole.MotionBase
import Panini.Whole.FearBase
import Panini.Certified.RootFormation
import Panini.Certified.LexicalChanges
import Panini.Certified.VrddhiBases
import Panini.Derivation.SecondaryRoots

/-!
# Two sources of vā in the active causative

A report names a lexical entry and supplies possible interpretations indexed
by occurrence and inner actor. A reading is usable only if that very actor
is independent and prompted by the expressed initiator. We allow several
readings of a report, each considered separately. A missing interpretation
does not license the non-shaking branch. At most one immediate upa or ā,
in ordinary position, can precede the verb. Its attachment is checked.

We adopt the Tattvabodhinī reading of 7.3.38, also used by
Certified.VrddhiBases. The entry is ovai, with lexical ai. The vā of motion
and scent, vaj, and a separate interpretation discussed in the Nyāsa are
outside this model. The ordinary ovai reading is positively analysed as
outside vidhūnana. We do not decide its precise gloss. We take veñ in the
thread sense. The original root is retained after 6.1.45, when both hosts
have identical sounds. The later ś of śap is not an initial marker of ṇic.

Ordinary single inducement, kartari laṭ, third singular parasmaipada,
assuming no competing pada grounds or benefit to the causer. The input
already identifies the two roots after root-marker analysis. No further
prefixes, special root changes, accent, external sandhi or sentence analysis.
The glosses and participant links are supplied, not inferred from spelling.
Other prefix and interpretation combinations are morphological predictions
conditional on those analyses. The examples claim no attested causal scene.

* Kāśikā on prompting an independent agent, and on lexical ec before a
  suffix without initial ś-it
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* Kāśikā on the general addition to the left, Nyāsa on veñ and the
  displaced puk, and Bālamanoramā on vāyayati
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.36.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.37.htm
* Kāśikā on upavājayati versus āvāpayati and Tattvabodhinī on ovai
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.38.htm
* Guṇa of the retained i and e before the a of śap
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm

MotionBase already parses ṇic. FearBase already proves the final contact.
Here the new step is competition at the very same derived ā, prior to
that contact. The yuk of an agent kṛt in AgentKrt is a different grant.
-/

namespace Panini.Whole.BornGrade

open Batch Certified Derivation
open B123 (V)

inductive Entry where
  | ve | ovai
  deriving DecidableEq

def Entry.citation : Entry → String
  | .ve => "veñ" | .ovai => "ovai"

def Entry.vowel : Entry → V
  | .ve => .e | .ovai => .ai

def Entry.key : Entry → String
  | .ve => "ve" | .ovai => "vE.dry"

inductive Sense where
  | weaving | shaking | ordinary
  deriving DecidableEq

structure Report where
  root : Entry
  token : Nat
  mover : Nat
  scene : MakerBase.Prompt
  readings : List (Nat × Nat × Sense)
  left : Option Stack.Token := none

def FrontOK (x : Report) :=
  ∀ t, x.left = some t →
    (t.word = "upa" ∨ t.word = "ā") ∧
    t.reference = .nonSubstantial ∧ x.token ∈ t.related

def front (x : Report) := (x.left.map Stack.Token.word).getD ""

def attached (x : Report) :=
  x.left.all fun t =>
    (t.word == "upa" || t.word == "ā") &&
    Stack.marked ⟨x.token,.other x.root.citation,true⟩ t

theorem attached_iff (x : Report) : attached x = true ↔ FrontOK x := by
  cases h : x.left with
  | none => simp [attached,FrontOK,h]
  | some t =>
    simp only [attached,h,Option.all_some,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,Stack.marked_iff,Stack.Member]
    have pr : t.word = "upa" ∨ t.word = "ā" → t.word ∈ B015.pradi := by
      rintro (e|e) <;> rw [e] <;> decide
    simp only [FrontOK,h,Option.some.injEq,forall_eq']
    exact ⟨fun ⟨p,⟨_,r⟩,m⟩ => ⟨p,r,m⟩,fun ⟨p,r,m⟩ => ⟨p,⟨pr p,r⟩,m⟩⟩

def Fits (r : Entry) (s : Sense) :=
  (r = .ve ∧ s = .weaving) ∨ (r = .ovai ∧ (s = .shaking ∨ s = .ordinary))

def Induced (x : Report) (s : Sense) :=
  ∃ p, (x.mover,p) ∈ x.scene.urges ∧ p ∈ x.scene.actors ∧ p ≠ x.mover ∧
    (x.token,p,s) ∈ x.readings ∧ ∀ y, (p,y) ∉ x.scene.depends

def Evidence (x : Report) (s : Sense) := Fits x.root s ∧ FrontOK x ∧ Induced x s

def context (x : Report) (s : Sense) : RootFormation.Causing :=
  let actors := x.scene.actors.filter fun p =>
    p != x.mover && x.readings.contains (x.token,p,s)
  ⟨x.root.citation,.root,actors,x.scene.depends,x.scene.urges,some x.mover⟩

def grants (x : Report) (s : Sense) (a : RootFormation.Affix) :=
  RootFormation.run RootFormation.cause ⟨context x s,.add x.root.citation a⟩

/-- Both ends of the inducing edge must survive the interpretation filter.
The affix in this equivalence is universally quantified. -/
theorem granted_iff (x : Report) (s : Sense) (a : RootFormation.Affix) :
    grants x s a = true ↔ Induced x s ∧ a = .nic := by
  simp only [grants,RootFormation.exactCause.iff_spec,RootFormation.causeSpec,
    context,RootFormation.Step.add.injEq,true_and,List.mem_filter,Bool.and_eq_true,
    bne_iff_ne,List.contains_iff_mem,Option.some.injEq,Induced]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,p,m,rfl,⟨l,d,k⟩,i⟩
    exact ⟨p,m,l,d,k,i⟩
  · rintro ⟨p,m,l,d,k,i⟩
    exact ⟨_,p,m,rfl,⟨l,d,k⟩,i⟩

def pool : Entry → List Sense
  | .ve => [.weaving]
  | .ovai => [.shaking,.ordinary]

def permitted (x : Report) :=
  (pool x.root).filter fun s => attached x && grants x s .nic

-- connects: Panini.Whole.PrefixStack | Panini.Certified.RootFormation | selected | The event of the preverb must also support the intended reading on an independently prompted inner actor.
theorem selected (x : Report) (s : Sense) : s ∈ permitted x ↔ Evidence x s := by
  have k : s ∈ pool x.root ↔ Fits x.root s := by
    cases x.root <;> simp [pool,Fits]
  simp only [permitted,List.mem_filter,k,Bool.and_eq_true,attached_iff,
    granted_iff,and_true,Evidence]

structure Head where
  entry : Entry
  reading : Sense
  before : String
  affix : RootFormation.Affix
  deriving DecidableEq

def transfer (x : Report) (s : Sense) : Head := ⟨x.root,s,front x,.nic⟩

def formation : Pass Report Sense Head where
  accepts x := ∃ s, Evidence x s
  allows x s h := Evidence x s ∧ h = transfer x s
  run x := (permitted x).map fun s => (s,transfer x s)
  checked := by
    intro x s h
    simp only [List.mem_map,selected,Prod.mk.injEq]
    exact ⟨by rintro ⟨_,d,rfl,e⟩; exact ⟨d,e.symm⟩,
      fun ⟨d,e⟩ => ⟨s,d,rfl,e.symm⟩⟩
  progress := by intro x; simp

/-! Inspect the actual marker log and preserve the citation key. -/

def markSite (h : Head) : LexicalChanges.FinalSite :=
  let suffix : LexicalChanges.Suffix :=
    ⟨.ni,if (MotionBase.tags .nic).head? = some 'ṇ' then some .nn else none,[.c]⟩
  ⟨.upadesaRoot,[.con .v],.vow h.entry.vowel,
   if h.affix = .nic then some suffix else none,[.con .v,.vow .aa]⟩

def effective (h : Head) :=
  if LexicalChanges.lexA (markSite h) then V.aa else h.entry.vowel

theorem log_eq :
    MotionBase.tags .nic = ['ṇ','c'] ∧ MotionBase.residue .nic = ['i'] := by
  have m : (MotionBase.tags .nic, MotionBase.residue .nic) = (['ṇ','c'],['i']) :=
    (MotionBase.markers .nic).2.2.2.2
  exact Prod.mk.inj m

-- connects: Panini.Whole.MotionBase | Panini.Certified.LexicalChanges | merger | Both lexical finals change under the parsed ṇic before śap can be introduced.
theorem merger (h : Head) (a : h.affix = .nic) :
    (markSite h).suffix = some LexicalChanges.ni ∧ effective h = .aa := by
  have k : (markSite h).suffix = some LexicalChanges.ni := by
    simp [markSite,a,log_eq.1,LexicalChanges.ni]
  have p : LexicalChanges.FinalA (markSite h) := by
    refine ⟨rfl,⟨h.entry.vowel,rfl,?_⟩,?_,rfl⟩
    · cases h.entry <;> simp [LexicalChanges.Ec,Entry.vowel]
    · intro s hs
      have e := Option.some.inj (hs.symm.trans k)
      rw [e]
      decide
  exact ⟨k,if_pos ((LexicalChanges.exactFinalA.iff_spec _).mpr p)⟩

def trial (h : Head) (c : Char) : VrddhiBases.Verb :=
  let v := FearBase.code (effective h)
  {key := h.entry.key,stem := ['v'],final := v,
   affix := if h.affix = .nic then ⟨.nic,['R','c'],"Ric"⟩ else ⟨.other,[],""⟩,
   sense := if h.reading = .shaking then .shaking else .other,
   out := ['v',v,c]}

open VrddhiBases in
-- connects: Panini.Certified.LexicalChanges | Panini.Certified.VrddhiBases | competition | Puk is genuinely available on the derived vowel in both special cases. The original root and the meaning separate the two overrides.
theorem competition (h : Head) :
    (pukRun (trial h 'p') = true ↔ h.affix = .nic) ∧
    (yukRun (trial h 'y') = true ↔ h.affix = .nic ∧ h.entry = .ve) ∧
    (jukRun (trial h 'j') = true ↔
      h.affix = .nic ∧ h.entry = .ovai ∧ h.reading = .shaking) := by
  rw [exactPuk.iff_spec,exactYuk.iff_spec,exactJuk.iff_spec]
  by_cases a : h.affix = .nic
  · have e := (merger h a).2
    cases r : h.entry <;> cases s : h.reading <;>
      simp +decide [Puk,Yuk,Juk,trial,Effect,a,e,r,s,Entry.key,FearBase.code]
  · simp [Puk,Yuk,Juk,trial,a]

def additions (h : Head) : List Char :=
  if VrddhiBases.jukRun (trial h 'j') then ['j']
  else if VrddhiBases.yukRun (trial h 'y') then ['y']
  else if VrddhiBases.pukRun (trial h 'p') then ['p']
  else []

def winner (h : Head) : Char :=
  if h.entry = .ve then 'y' else if h.reading = .shaking then 'j' else 'p'

theorem priority (h : Head) :
    additions h = if h.affix = .nic then [winner h] else [] := by
  simp only [additions,(competition h).1,(competition h).2.1,(competition h).2.2]
  unfold winner
  by_cases a : h.affix = .nic <;> cases h.entry <;> cases h.reading <;> simp [a]

def word (l : String) (c : Char) := l ++ ("vā" ++ String.singleton c ++ "ayati")

def realize (h : Head) (c : Char) :=
  let base := ['v',FearBase.code (effective h),c] ++ MotionBase.residue .nic
  (SecondaryRoots.lat base .parasmai).map fun w => (c,h.before ++ w)

def complete (h : Head) := (additions h).flatMap (realize h)

-- connects: Panini.Certified.VrddhiBases | Panini.Whole.FearBase | surviving | The winning consonant belongs to the host, so the surviving i of ṇic still grades and expands before the audible a of śap.
theorem surviving (h : Head) :
    complete h = if h.affix = .nic then [(winner h,word h.before (winner h))] else [] := by
  rw [complete,priority]
  split
  · next a =>
    have k : SecondaryRoots.signs (['v','A',winner h] ++ ['i']) = [.shap] := by
      unfold winner
      cases h.entry <;> cases h.reading <;> rfl
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,realize,
      log_eq.2,(merger h a).2,FearBase.code]
    rw [FearBase.final_contact _ _ k]
    unfold winner
    cases h.entry <;> cases h.reading <;> rfl
  · rfl

def finish : Pass Head Char String where
  accepts h := h.affix = .nic
  allows h c w := h.affix = .nic ∧ c = winner h ∧ w = word h.before c
  run := complete
  checked := by
    intro h c w
    rw [surviving]
    by_cases a : h.affix = .nic <;> simp [a]
    intro e
    rw [e]
  progress := by intro h; simp

theorem feeds : formation.Feeds finish := fun _ _ _ h => h.2.symm ▸ rfl

def grammar := formation.chain finish feeds

/-- A surface criterion using only the interpretation and the three
event-dependent pieces of evidence, with no candidate rule tests. -/
def segment : Sense → Char
  | .weaving => 'y'
  | .shaking => 'j'
  | .ordinary => 'p'

theorem consonant (x : Report) (s : Sense) (d : Evidence x s) :
    winner (transfer x s) = segment s := by
  rcases d.1 with ⟨e,rfl⟩|⟨e,rfl|rfl⟩ <;> simp [winner,transfer,e,segment]

-- connects: Panini.Certified.RootFormation | Panini.Certified.VrddhiBases | trace_iff | Keep exactly the licensed interpretation, the ṇic addition on its original root and the winning segment through the finite surface.
theorem trace_iff (x : Report) (s : Sense) (h : Head) (c : Char) (w : String) :
    ((s,h,c),w) ∈ grammar.run x ↔ Evidence x s ∧ h = transfer x s ∧
      c = segment s ∧ w = word (front x) (segment s) := by
  rw [grammar.checked]
  change ((Evidence x s ∧ h = transfer x s) ∧
    h.affix = .nic ∧ c = winner h ∧ w = word h.before c) ↔ _
  constructor
  · rintro ⟨⟨d,rfl⟩,_,rfl,rfl⟩
    rw [consonant x s d]
    exact ⟨d,rfl,rfl,rfl⟩
  · rintro ⟨d,rfl,rfl,rfl⟩
    exact ⟨⟨d,rfl⟩,rfl,(consonant x s d).symm,rfl⟩

theorem progress (x : Report) (s : Sense) (d : Evidence x s) :
    ((s,transfer x s,segment s),word (front x) (segment s)) ∈ grammar.run x :=
  (trace_iff ..).mpr ⟨d,rfl,rfl,rfl⟩

-- connects: Panini.Whole.PrefixStack | Panini.Derivation.SecondaryRoots | sound_complete | At the checked preverb and the very same event every licensed reading reaches its own finite spelling, and only such readings do.
theorem sound_complete (x : Report) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ s, Evidence x s ∧ w = word (front x) (segment s) := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨s,h,c⟩,v⟩,m,rfl⟩
    obtain ⟨d,_,_,k⟩ := (trace_iff ..).mp m
    exact ⟨s,d,k⟩
  · rintro ⟨s,d,rfl⟩
    exact ⟨_,progress x s d,rfl⟩

/-- With the attached prefix held fixed one can read the sense back
even when the very same report permits more than one interpretation. -/
theorem recover (x : Report) (s : Sense) :
    word (front x) (segment s) ∈ grammar.outputs x ↔ Evidence x s := by
  rw [sound_complete]
  constructor
  · rintro ⟨u,d,e⟩
    have pre := congrArg String.data e
    simp only [word,String.data_append,List.append_cancel_left_eq] at pre
    have su : s = u := by
      cases s <;> cases u <;> first | rfl | exfalso; revert pre; decide
    exact su.symm ▸ d
  · exact fun d => ⟨s,d,rfl⟩

/-- A finite pool is filtered once. Repeated participant records cannot
multiply a result. Each admitted reading takes just one continuation. -/
theorem bound (x : Report) : (grammar.run x).length ≤ 2 := by
  change (((permitted x).map fun s => (s,transfer x s)).flatMap fun (s,h) =>
    (complete h).map fun (c,w) => ((s,h,c),w)).length ≤ 2
  rw [List.flatMap_map]
  have size (ss : List Sense) :
      (ss.flatMap fun s =>
        (complete (transfer x s)).map fun (c,w) => ((s,transfer x s,c),w)).length =
        ss.length := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,surviving,
        if_pos (show (transfer x s).affix = .nic from rfl),ih]
      simp [Nat.add_comm]
  exact Nat.le_trans (Nat.le_of_eq (size (permitted x)))
    (Nat.le_trans (List.length_filter_le _ (pool x.root)) (by cases x.root <;> decide))

def scene (r : Entry) (s : Sense) (l : Option Stack.Token := none) : Report :=
  ⟨r,42,8,⟨[2,3],[(3,9)],[(8,2),(8,3)]⟩,[(42,2,s)],l⟩

def upa : Stack.Token := {word := "upa",related := [42]}
def aa : Stack.Token := {word := "ā",related := [42]}

theorem attested :
    grammar.outputs (scene .ve .weaving) = ["vāyayati"] ∧
    grammar.outputs (scene .ovai .shaking (some upa)) = ["upavājayati"] ∧
    grammar.outputs (scene .ovai .ordinary (some aa)) = ["āvāpayati"] := by
  exact ⟨rfl,rfl,rfl⟩

/-- Same prefix, same root, same participants. A stale shaking analysis
or one concerning only the dependent actor cannot displace ordinary p.
The corresponding shared-prefix forms are predictions. -/
def report (rs : List (Nat × Nat × Sense)) : Report :=
  {scene .ovai .ordinary (some upa) with readings := rs}

theorem contrast :
    grammar.outputs (report [(42,2,.ordinary),(41,2,.shaking),(42,3,.shaking)]) =
      ["upavāpayati"] ∧
    grammar.outputs (report [(42,2,.ordinary),(42,2,.shaking),(42,2,.ordinary)]) =
      ["upavājayati","upavāpayati"] := by
  exact ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs (report [(42,3,.shaking)]) = [] ∧
    grammar.outputs (report []) = [] ∧
    grammar.outputs (scene .ve .shaking) = [] ∧
    grammar.outputs (scene .ovai .ordinary (some {aa with related := [7]})) = [] ∧
    "upavāpayati" ∉ grammar.outputs (scene .ovai .shaking (some upa)) ∧
    "āvājayati" ∉ grammar.outputs (scene .ovai .ordinary (some aa)) ∧
    "vāpayati" ∉ grammar.outputs (scene .ve .weaving) ∧
    additions {transfer (scene .ve .weaving) .weaving with affix := .san} = [] := by
  rw [attested.1,attested.2.1,attested.2.2]
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,by decide,rfl⟩

end Panini.Whole.BornGrade
