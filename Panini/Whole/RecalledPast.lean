import Panini.Whole.RootLoss
import Panini.Whole.MakerBase
import Panini.Whole.FutureTime
import Panini.Grammar.Perfect
import Panini.Certified.StemChanges
import Panini.Certified.VowelStrength
import Panini.Batch.B045

/-!
# Recalling pasturing cows in a forest

The second predicate in the Bālamanoramā and Tattvabodhinī ad 3.2.114
is causative car. Both give acārayāma in an explanation of the past
meaning. Here that string is recovered on the laṅ branch. Its dual and
both lṛṭ forms are predictions. The Kāśikā's example instead recalls a
meal through a stay, as in Derivation.PastSpeech. NearPast concerns
unseen gam and FutureTime an actual prospective arrival.

This projection takes a directly apprehended, wholly pre-today action
in ordinary speech. The described instigator is a group including the
speaker. The prompted cattle, identified as a single group, execute
the grazing independently. The unprefixed kartari parasmaipada reading
is supplied. Exclude competing voice grounds, exceptional iṭ rules,
māṅ, sma, indirect report and other special speech constructions.

The three memory expressions are B045's sample. A syntactic analysis
gives the scope of the expression and the targets of pronounced yat.
An understood complement does not count as pronounced. A stay is
identified by event, forest and group. The speaker's intended cues
run from a known event to the event it identifies. We consider only
the same group's remembered stay in that forest as a possible cue for
this second predicate. Sharing a forest is a restriction on the chosen
example, never a general definition of expectancy. An unrelated memory
expression leaves the ordinary imperfect in this fragment.

We generate only the target at pause. The trace retains the index of
aṭ's new udātta before sentence accent. No inflection of the cattle or
the residence clause, no synchrony claim about a pair, no final accent.

Kāśikā on the exception, its prohibition and the two-sided option,
Nyāsa on the speaker's relation, Bālamanoramā on unspoken yat, and
Tattvabodhinī on the known residence and the cattle example.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.114.htm

Kāśikā on causation, vikaraṇa, secondary loss, augmentation, grading,
the e junction and final thematic length.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.101.htm
-/

namespace Panini.Whole.RecalledPast
open Batch Certified Grammar Derivation

structure Input where
  event : Nat
  forest : Nat
  time : Tense.Calendar
  seen : List Nat
  party : Personal.Party
  associate : Option B018.Associate
  cattle : Nat
  prompts : List (Nat × Nat)
  depends : List (Nat × Nat) := []
  cue : B045.Cue
  target : Nat
  overtYat : List Nat := []
  stays : List (Nat × Nat × Nat) := []
  intended : List (Nat × Nat) := []

def Herding (x : Input) :=
  x.party.id ≠ x.cattle ∧ (x.party.id,x.cattle) ∈ x.prompts ∧
    ∀ k, (x.cattle,k) ∉ x.depends

def formed (x : Input) : Bool :=
  let a : RootFormation.Causing :=
    ⟨"car",.root,[x.cattle],x.depends,x.prompts,some x.party.id⟩
  x.party.id != x.cattle && RootFormation.run RootFormation.cause ⟨a,.add "car" .nic⟩

theorem formed_iff (x : Input) : formed x = true ↔ Herding x := by
  simp [formed,RootFormation.exactCause.iff_spec,RootFormation.causeSpec,Herding]
  intro _
  constructor
  · rintro ⟨_,_,p,rfl,rfl,h⟩
    exact ⟨p,h⟩
  · rintro ⟨p,h⟩
    exact ⟨_,_,p,rfl,rfl,h⟩

def Memory (x : Input) := x.event = x.target ∧ x.cue.reminds = true

def Linked (x : Input) :=
  ∃ e, (e,x.event) ∈ x.intended ∧ (e,x.forest,x.party.id) ∈ x.stays ∧ e ≠ x.event

def Occasion (x : Input) :=
  Herding x ∧ x.event ∈ x.seen ∧ Tense.Earlier x.time

def scene (x : Input) (r : Tense.Effect) : Tense.Scene :=
  {time := x.time, result := r, event := x.event, perceptions := x.seen,
   words := (if x.cue.reminds then [(x.target,.recall)] else []) ++
     x.overtYat.map (·,.yat),
   signs := x.intended.filter fun e =>
     e.2 == x.event && x.stays.contains (e.1,x.forest,x.party.id)}

theorem memory_iff (x : Input) (r : Tense.Effect) :
    Tense.Remembered (scene x r) ↔ Memory x ∧ Tense.Earlier x.time := by
  cases h : x.cue.reminds <;> simp [Tense.Remembered,Tense.Word,scene,h,Memory]

theorem yat_iff (x : Input) (r : Tense.Effect) :
    Tense.Word (scene x r) .yat ↔ x.event ∈ x.overtYat := by
  cases h : x.cue.reminds <;> simp [Tense.Word,scene,h]

theorem linked_iff (x : Input) (r : Tense.Effect) :
    Tense.Expectation (scene x r) ↔ Linked x := by
  simp only [Tense.Expectation,scene,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨a,b,⟨h,rfl,k⟩,n,_⟩
    exact ⟨a,h,k,n⟩
  · rintro ⟨a,h,k,n⟩
    exact ⟨a,x.event,⟨h,rfl,k⟩,n,.inr rfl⟩

inductive Mode where | lrt | lang
  deriving DecidableEq

def Reading (x : Input) : Mode → Prop
  | .lrt => Memory x ∧ (x.event ∉ x.overtYat ∨ Linked x)
  | .lang => ¬ Memory x ∨ x.event ∈ x.overtYat ∨ Linked x

def eligible (x : Input) :=
  formed x && x.seen.contains x.event &&
    Tense.imperfect (scene x (.give .lan)).toBase

def modes (x : Input) : List Mode :=
  if eligible x then
    if Tense.pairRecall (scene x (.give .lrt)) then [.lrt,.lang]
    else if Tense.ban (scene x (.cancel .lrt)) then [.lang]
    else if Tense.recall (scene x (.give .lrt)) then [.lrt] else [.lang]
  else []

theorem eligible_iff (x : Input) : eligible x = true ↔ Occasion x := by
  simp only [eligible,Bool.and_eq_true,formed_iff,List.contains_iff_mem,
    Tense.exactEarlier.iff_spec,Tense.ImperfectLaw,Occasion,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_iff_left rfl

theorem modes_iff (x : Input) (t : Mode) :
    t ∈ modes x ↔ Occasion x ∧ Reading x t := by
  by_cases e : Occasion x
  · have old := e.2.2
    have pair : Tense.pairRecall (scene x (.give .lrt)) = true ↔
        Linked x ∧ Memory x := by
      rw [Tense.exactExpectation.iff_spec,Tense.Choice,linked_iff,memory_iff]
      exact and_congr_right fun _ => (and_iff_left (.inr rfl)).trans (and_iff_left old)
    have veto : Tense.ban (scene x (.cancel .lrt)) = true ↔
        x.event ∈ x.overtYat ∧ Memory x := by
      rw [Tense.exactRecallBan.iff_spec,Tense.Veto,yat_iff,memory_iff]
      exact and_congr_right fun _ => (and_iff_left rfl).trans (and_iff_left old)
    have recall : Tense.recall (scene x (.give .lrt)) = true ↔ Memory x := by
      rw [Tense.exactRecall.iff_spec,Tense.Recollection,memory_iff]
      exact (and_iff_left rfl).trans (and_iff_left old)
    by_cases m : Memory x <;> by_cases l : Linked x <;>
      by_cases y : x.event ∈ x.overtYat <;> cases t <;>
      simp [modes,eligible_iff,e,pair,veto,recall,Reading,l,m,y]
  · simp [modes,eligible_iff,e]

/- The same instigator used for ṇic has to control the inflection. -/

inductive Group where | two | many
  deriving DecidableEq

def Group.column : Group → RootLoss.Cell
  | .two => .firstDual
  | .many => .firstPlural

def Group.raw (g : Group) := RootLoss.assigned g.column

def group (x : Input) : Option Group :=
  match RootLoss.lookup (Personal.controller x.party x.associate) with
  | some .firstDual => some .two
  | some .firstPlural => some .many
  | _ => none

def Fits (x : Input) (g : Group) :=
  Agreement.CertifiedChoice x.party x.associate .parasmai g.raw

theorem group_iff (x : Input) (g : Group) : group x = some g ↔ Fits x g := by
  rw [Fits,Agreement.controls]
  have k : g.raw = Agreement.make .parasmai g.raw.person g.raw.number := rfl
  rw [and_iff_left k]
  change group x = some g ↔ Personal.controller x.party x.associate =
    some (RootLoss.person g.column)
  rw [← RootLoss.lookup_iff]
  unfold group
  cases RootLoss.lookup (Personal.controller x.party x.associate) with
  | none => cases g <;> decide
  | some c => cases c <;> cases g <;> decide

def Size (x : Input) : Group → Prop
  | .two => x.party.count = 2
  | .many => 3 ≤ x.party.count

theorem fits_iff (x : Input) (g : Group) :
    Fits x g ↔ .uttama = B018.agree x.party.id x.associate ∧ Size x g := by
  rw [Fits,Agreement.controls,Personal.controller_iff]
  have k : g.raw = Agreement.make .parasmai g.raw.person g.raw.number := rfl
  rw [and_iff_left k]
  cases g <;> rfl

def Domain (x : Input) :=
  Occasion x ∧ .uttama = B018.agree x.party.id x.associate ∧ 2 ≤ x.party.count

structure Frame where
  mode : Mode
  people : Group
  deriving DecidableEq

def Licensed (x : Input) (f : Frame) :=
  Occasion x ∧ Fits x f.people ∧ Reading x f.mode

def openings (x : Input) :=
  (group x).toList.flatMap fun g =>
    (modes x).map fun t => (g.raw,Frame.mk t g)

-- connects: Panini.Certified.RootFormation | Panini.Whole.Agreement | openings_iff | The group prompting these cattle controls the marked ending of this very past predicate.
theorem openings_iff (x : Input) (a : Agreement.Ending) (f : Frame) :
    (a,f) ∈ openings x ↔ Licensed x f ∧ a = f.people.raw := by
  rcases f with ⟨t,g⟩
  simp only [openings,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,group_iff,
    modes_iff,Prod.mk.injEq,Frame.mk.injEq]
  constructor
  · rintro ⟨_,h,_,⟨e,m⟩,rfl,rfl,rfl⟩
    exact ⟨⟨e,h,m⟩,rfl⟩
  · rintro ⟨⟨e,h,m⟩,rfl⟩
    exact ⟨g,h,t,⟨e,m⟩,rfl,rfl,rfl⟩

theorem exists_frame (x : Input) : Domain x ↔ ∃ f, Licensed x f := by
  constructor
  · rintro ⟨e,p,n⟩
    have g : ∃ a, Fits x a := by
      by_cases h : x.party.count = 2
      · exact ⟨.two,(fits_iff ..).mpr ⟨p,h⟩⟩
      · exact ⟨.many,(fits_iff ..).mpr ⟨p,show 3 ≤ x.party.count by omega⟩⟩
    obtain ⟨a,h⟩ := g
    by_cases r : Memory x ∧ x.event ∉ x.overtYat
    · exact ⟨⟨.lrt,a⟩,e,h,r.1,.inl r.2⟩
    · refine ⟨⟨.lang,a⟩,e,h,?_⟩
      by_cases m : Memory x
      · exact .inr (.inl (Classical.byContradiction fun y => r ⟨m,y⟩))
      · exact .inl m
  · rintro ⟨⟨_,g⟩,e,h,_⟩
    obtain ⟨p,n⟩ := (fits_iff _ g).mp h
    refine ⟨e,p,?_⟩
    cases g <;> simp only [Size] at n <;> omega

def start : Pass Input Agreement.Ending Frame where
  accepts := Domain
  allows x a f := Licensed x f ∧ a = f.people.raw
  run := openings
  checked := openings_iff
  progress := by
    intro x
    rw [exists_frame]
    exact ⟨fun ⟨f,h⟩ => ⟨_,f,h,rfl⟩,fun ⟨_,f,h,_⟩ => ⟨f,h⟩⟩

/-! The two ṇic histories use the same base and then diverge at both ends. -/

def cell (f : Frame) : AgreementEndings.Cell :=
  ⟨if f.mode = .lang then .lang else .lrt,.para,.uttama,
    Personal.number62 f.people.raw.number⟩

def label (f : Frame) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (if f.mode = .lang then .lang else .lrt,
    RootLoss.address f.people.column), markers := [], out := [.sarvadhatuka]}

def base := MakerBase.grade (['c'] ++ ['a','r']) [] ++ MakerBase.ni.text

theorem base_eq : base = ['c','A','r','i'] := by
  unfold base
  rw [MakerBase.marker.1,(MakerBase.shield ['c'] 'a' 'r').2]
  rfl

def augment (t : Mode) : StemChanges.Past :=
  ⟨if t = .lang then .lang else .other,.other,'c',base.drop 1,('a' :: base,some 0)⟩

def beforeSign (t : Mode) :=
  if StemChanges.addPast 'a' (augment t) then (augment t).out else (base,none)

-- connects: Panini.Whole.MakerBase | Panini.Certified.StemChanges | beforeSign_eq | The same ṇic grade enters the past augment test on either reading of the earlier event.
theorem beforeSign_eq (t : Mode) : beforeSign t =
    match t with
    | .lang => (['a','c','A','r','i'],some 0)
    | .lrt => (['c','A','r','i'],none) := by
  cases t <;> simp [beforeSign,StemChanges.exactPast.iff_spec,StemChanges.AddPast,
    StemChanges.PastDomain,augment,base_eq]

def future (t : Mode) : Bool :=
  let r : RootFormation.Frame :=
    ⟨⟨"car",[.localAffix .nic]⟩,false,if t = .lang then .lan else .lrt⟩
  RootFormation.run RootFormation.future ⟨r,RootFormation.between r .sya⟩

def ordinary (f : Frame) : PastStems.Input :=
  {root := .nic "car", form := .vocalized [.c "c",.v .longA,.c "r"] .i [],
   current := none, next := .other f.people.raw.citation,
   sarva := Absolutives.assigns (label f) .sarvadhatuka}

def sap (f : Frame) := PastStems.run PastStems.sap (PastStems.trial (ordinary f) .sap)

theorem sarva (f : Frame) : Absolutives.assigns (label f) .sarvadhatuka = true :=
  (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.PastStems | competition | Both modes have an agent tiṅ. Only the recall lṛṭ has the more specific sya insertion.
theorem competition (f : Frame) : (future f.mode = true ↔ f.mode = .lrt) ∧ sap f = true := by
  constructor
  · have v : RootFormation.FinalSanadi ⟨"car",[.localAffix .nic]⟩ := ⟨[],.nic,rfl⟩
    unfold future
    rw [RootFormation.exactFuture.iff_spec]
    cases f.mode <;> simp [RootFormation.futureSpec,RootFormation.between,
      RootFormation.Verbal,v]
  · apply (PastStems.exactSap.iff_spec _).mpr
    exact ⟨⟨⟨sarva f,rfl⟩,.inl rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def sya : AugmentChoices.Query :=
  {root := "cAri", onset := 's', tail := ['y','a'], affix := .sya, pada := .para,
   out := ['i','s','y','a']}

def suffix : Option String :=
  if AugmentChoices.defaultRun sya && SibilantLimits.suffixS (FutureTime.retro sya.out)
  then some (SecondaryRoots.iast (sya.out.set 1 'z')) else none

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.SibilantLimits | suffix_eq | For the derived root it is affixal iṭ that supplies the immediate trigger of ṣ.
theorem suffix_eq : suffix = some "iṣya" := by
  have k : AugmentChoices.DefaultIt sya :=
    ⟨⟨rfl,rfl,by unfold AugmentChoices.Val; decide⟩,rfl⟩
  have s : SibilantLimits.SuffixSSpec (FutureTime.retro sya.out) :=
    (SibilantLimits.exactSuffixS.iff_spec _).mp rfl
  simp only [suffix,Bool.and_eq_true,AugmentChoices.exactDefault.iff_spec,
    SibilantLimits.exactSuffixS.iff_spec,k,s,and_true,if_true]
  rfl

def augmentedSign : B175.Affix :=
  {kind := .ardha, first := 'i', rest := AugmentChoices.body sya}

def stems (f : Frame) :=
  let b := (beforeSign f.mode).1
  if future f.mode then
    suffix.toList.flatMap (SecondaryRoots.contacts (B175.regular b .simple augmentedSign))
  else if sap f then SecondaryRoots.contacts (B175.regular b .simple B175.sap) "a"
  else []

def thematic : Mode → String
  | .lang => "acāraya"
  | .lrt => "cārayiṣya"

-- connects: Panini.Certified.RootFormation | Panini.Derivation.SecondaryRoots | stems_eq | The lṛṭ insertion preempts śap, so the final guṇa e meets i instead of a in a recollection.
theorem stems_eq (f : Frame) : stems f = [thematic f.mode] := by
  simp only [stems,(competition f).1,(competition f).2,if_true,beforeSign_eq,suffix_eq]
  cases f.mode with
  | lang => exact (SecondaryRoots.contacts_eq ['a','c','A','r'] []).1
  | lrt =>
    change SecondaryRoots.contacts (B175.regular (['c','A','r'] ++ ['i'])
      .simple augmentedSign) "iṣya" = _
    rw [B175.regularFinal _ _ _ _ (by decide) (by decide)]
    exact (SecondaryRoots.contacts_eq ['c','A','r'] ['ṣ','y','a']).2.1

/-! The nominative person and number are stable. Laṅ removes the s
that would otherwise be available to the pause rules. -/

def raw (f : Frame) := B062.raw .para .uttama (cell f).number
def secondary (f : Frame) := B062.secondary .para .uttama (cell f).number
def loses (f : Frame) := AgreementEndings.sharedRun .s ⟨cell f,secondary f⟩

theorem loses_iff (f : Frame) : loses f = true ↔ f.mode = .lang := by
  have h : (cell f).number ≠ .sg := by
    rcases f with ⟨t,g⟩
    cases t <;> cases g <;> decide
  have a := (B062.secondary_s _ h).2.1
  rw [loses,AgreementEndings.exactSecondaryS.iff_spec]
  change (cell f).mode ∈ [.lang,.ling,.wish,.lung,.lrng] ∧
    (cell f).pada = .para ∧ (cell f).person = .uttama ∧
    (cell f).number ≠ .sg ∧ secondary f ++ [.s] = raw f ↔ _
  rw [and_iff_left ⟨rfl,rfl,h,a⟩]
  simp only [cell]
  cases f.mode <;> decide

def residue (f : Frame) := if loses f then secondary f else raw f

def ending (g : Group) (t : Mode) : B062.Sounds :=
  (match g with | .two => B062.Sound.v | .many => .m) ::
  .a :: (if t = .lang then [] else [.s])

theorem residue_eq (f : Frame) : residue f = ending f.people f.mode := by
  simp only [residue,loses_iff]
  rcases f with ⟨t,g⟩
  cases t <;> cases g <;> rfl

def vowel (f : Frame) (s : String) : VowelStrength.Query :=
  {last := if s.toList.getLast? = some 'a' then .a else .other,
   ending := if Absolutives.assigns (label f) .sarvadhatuka then .sarvadhatuka else .other,
   right := (residue f).filterMap fun c => Phonemes.readSound? (WishMood.slp c),
   proposed := VowelStrength.change .aa}

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.VowelStrength | prolong | The secondary s loss leaves the initial v or m. Test the actual output against the thematic vowel of each stem.
theorem prolong (f : Frame) : VowelStrength.verbal (vowel f (thematic f.mode)) = true := by
  rw [VowelStrength.exactVerbal.iff_spec]
  simp only [VowelStrength.verbalSpec,vowel,sarva,if_true,residue_eq]
  refine ⟨trivial,?_,?_,rfl⟩
  · cases f.mode <;> rfl
  · rcases f with ⟨t,g⟩
    cases g
    · refine ⟨.v,if t = .lang then [.a] else [.a,.s],?_,by unfold VowelStrength.Yan; decide⟩
      cases t <;> rfl
    · refine ⟨.m,if t = .lang then [.a] else [.a,.s],?_,by unfold VowelStrength.Yan; decide⟩
      cases t <;> rfl

structure Trace where
  stem : String
  high : Option Nat
  left : B062.Sounds
  deriving DecidableEq

def toPause (f : Frame) (s : String) :=
  let a := if VowelStrength.verbal (vowel f s) then 'ā' else 'a'
  Perfect.atPause (s.toList.dropLast ++ a :: (AgreementEndings.spell (residue f)).toList)

def inflect (f : Frame) : List (Trace × String) :=
  (stems f).filterMap fun s =>
    (toPause f s).map fun w => (⟨s,(beforeSign f.mode).2,residue f⟩,w)

def record (f : Frame) : Trace :=
  ⟨thematic f.mode,if f.mode = .lang then some 0 else none,ending f.people f.mode⟩

def word (t : Mode) (g : Group) :=
  (if t = .lang then "acārayā" else "cārayiṣyā") ++
  (if g = .two then "va" else "ma") ++ (if t = .lang then "" else "ḥ")

-- connects: Panini.Certified.AgreementEndings | Panini.Grammar.Perfect | paused | The blocked recall loses the final s before the pausal conversion. Retaining s in the other mode gives visarga.
theorem paused (f : Frame) :
    toPause f (thematic f.mode) = some (word f.mode f.people) := by
  simp only [toPause,prolong,if_true,residue_eq]
  rcases f with ⟨t,g⟩
  cases t <;> cases g
  · exact (Perfect.pause_window "cārayiṣyāva".toList).1
  · exact (Perfect.pause_window "cārayiṣyāma".toList).1
  · exact (Perfect.pause_window "acārayāv".toList).2
  · exact (Perfect.pause_window "acārayām".toList).2

theorem inflect_eq (f : Frame) :
    inflect f = [(record f,word f.mode f.people)] := by
  simp only [inflect,stems_eq,List.filterMap_cons,paused,Option.map_some,
    beforeSign_eq,residue_eq]
  rcases f with ⟨t,g⟩
  cases t <;> rfl

def finish : Pass Frame Trace String where
  accepts _ := True
  allows f a w := a = record f ∧ w = word f.mode f.people
  run := inflect
  checked := by
    intro f a w
    rw [inflect_eq,List.mem_singleton,Prod.mk.injEq]
  progress f := iff_of_true trivial ⟨_,_,rfl,rfl⟩

def grammar := start.chain finish (fun _ _ _ _ => trivial)
def run := grammar.outputs

def number (x : Input) := if x.party.count = 2 then Group.two else .many

theorem licensed_iff (x : Input) (f : Frame) :
    Licensed x f ↔ Domain x ∧ Reading x f.mode ∧ f.people = number x := by
  rw [Licensed,fits_iff]
  have s : Size x f.people ↔ 2 ≤ x.party.count ∧ f.people = number x := by
    unfold number
    cases f.people <;> split <;> simp [Size] <;> omega
  rw [s]
  simp only [Domain,and_assoc,and_left_comm,and_comm]

theorem trace_iff (x : Input) (e : Agreement.Ending) (f : Frame) (a : Trace) (w : String) :
    ((e,f,a),w) ∈ grammar.run x ↔
      (Licensed x f ∧ e = f.people.raw) ∧ a = record f ∧ w = word f.mode f.people :=
  grammar.checked x (e,f,a) w

-- connects: Panini.Certified.Tense | Panini.Certified.AgreementEndings | surface_iff | Expectancy restores a future-shaped verb even under overt yat. The choice survives in both the formative and the treatment of vas or mas.
-- connects: Panini.Certified.Tense | Panini.Certified.StemChanges | surface_iff | The remembered earlier event alone cannot predict the high augment. The ordinary and restored branches differ at their left edge.
theorem surface_iff (x : Input) (w : String) :
    w ∈ run x ↔ Domain x ∧
      ((Memory x ∧ (x.event ∉ x.overtYat ∨ Linked x)) ∧ w = word .lrt (number x) ∨
       (¬ Memory x ∨ x.event ∈ x.overtYat ∨ Linked x) ∧ w = word .lang (number x)) := by
  rw [run,Pass.realizes]
  change (∃ q : Agreement.Ending × Frame × Trace,
    (Licensed x q.2.1 ∧ q.1 = q.2.1.people.raw) ∧
      q.2.2 = record q.2.1 ∧ w = word q.2.1.mode q.2.1.people) ↔ _
  constructor
  · rintro ⟨⟨_,⟨t,g⟩,_⟩,⟨h,_⟩,_,y⟩
    obtain ⟨d,m,n⟩ := (licensed_iff _ _).mp h
    change g = number x at n
    subst g
    cases t
    · exact ⟨d,.inl ⟨m,y⟩⟩
    · exact ⟨d,.inr ⟨m,y⟩⟩
  · rintro ⟨d,⟨m,y⟩|⟨m,y⟩⟩
    · exact ⟨((number x).raw,⟨.lrt,number x⟩,record ⟨.lrt,number x⟩),
        ⟨(licensed_iff ..).mpr ⟨d,m,rfl⟩,rfl⟩,rfl,y⟩
    · exact ⟨((number x).raw,⟨.lang,number x⟩,record ⟨.lang,number x⟩),
        ⟨(licensed_iff ..).mpr ⟨d,m,rfl⟩,rfl⟩,rfl,y⟩

/-- A pair of distinct results detects the speaker's link even if the
presence of an overt complementizer is hidden from the observer. -/
theorem ambiguity (x : Input) :
    (word .lrt (number x) ∈ run x ∧ word .lang (number x) ∈ run x) ↔
      Domain x ∧ Memory x ∧ Linked x := by
  have sep : word .lrt (number x) ≠ word .lang (number x) := by
    cases number x <;> decide
  simp only [surface_iff,sep,Ne.symm sep,and_false,and_true,or_false,false_or]
  constructor
  · rintro ⟨⟨d,h,k⟩,_,l⟩
    rcases l with n|y|a
    · exact False.elim (n h)
    · exact ⟨d,h,k.resolve_left (fun n => n y)⟩
    · exact ⟨d,h,a⟩
  · rintro ⟨d,h,a⟩
    exact ⟨⟨d,h,.inr a⟩,d,.inr (.inr a)⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues (x : Input) (a : Agreement.Ending) (f : Frame)
    (h : (a,f) ∈ openings x) :
    ((a,f,record f),word f.mode f.people) ∈ grammar.run x :=
  (trace_iff ..).mpr ⟨(openings_iff ..).mp h,rfl,rfl⟩

/-- All scans are structural on finite lists. One controller, at most
two modes and exactly one continuation per frame. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  have single (f : Frame) : finish.outputs f = [word f.mode f.people] := by
    change (inflect f).map Prod.snd = _
    rw [inflect_eq]
    rfl
  have branches : (modes x).length ≤ 2 := by
    unfold modes
    repeat' first | decide | split
  rw [run,grammar,Pass.outputs_chain]
  rw [show finish.outputs = (fun f => [word f.mode f.people]) from funext single,
    ← List.map_eq_flatMap,List.length_map,Pass.outputs,List.length_map]
  change (openings x).length ≤ 2
  unfold openings
  cases group x <;> simp [branches]

def forest : Input :=
  {event := 7, forest := 4, time := ⟨40,30,20,⟨23,some 4⟩,[]⟩, seen := [7],
   party := ⟨2,3⟩, associate := some ⟨.asmad,2,.understood⟩,
   cattle := 5, prompts := [(2,5)], cue := .smarasi, target := 7,
   stays := [(6,4,2)], intended := [(6,7)]}

theorem examples :
    run forest = ["cārayiṣyāmaḥ","acārayāma"] ∧
    run {forest with overtYat := [7]} = ["cārayiṣyāmaḥ","acārayāma"] ∧
    run {forest with party := ⟨2,2⟩} = ["cārayiṣyāvaḥ","acārayāva"] ∧
    run {forest with intended := [], overtYat := [7]} = ["acārayāma"] ∧
    run {forest with intended := [], overtYat := [6]} = ["cārayiṣyāmaḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    run {forest with cue := .budhyase false} = ["acārayāma"] ∧
    run {forest with intended := [(7,6)]} = ["cārayiṣyāmaḥ"] ∧
    run {forest with stays := [(6,8,2)], overtYat := [7]} = ["acārayāma"] ∧
    run {forest with stays := [(7,4,2)], intended := [(7,7)]} = ["cārayiṣyāmaḥ"] ∧
    run {forest with depends := [(5,9)]} = [] ∧
    run {forest with associate := some ⟨.asmad,5,.spoken⟩} = [] ∧
    run {forest with seen := [6]} = [] ∧
    run {forest with time := {forest.time with more := [⟨30,some 1⟩]}} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.RecalledPast
