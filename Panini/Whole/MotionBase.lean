import Panini.Whole.Pass
import Panini.Whole.PrefixStack
import Panini.Whole.BhujSuffix
import Panini.Derivation.Reduplication
import Panini.Certified.ActionNouns
import Panini.Certified.RootFormation
import Panini.Certified.LexicalChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.VrddhiBases
import Panini.Certified.Retroflexion

/-!
# The place of ā in six graded roots

Two constructions share one grade and substitution stage. Take a bhāva
proposal with sphur or sphul in motion, either alone or with one adjacent
vi, ni or pra, or an unprefixed induced action with krīñ, ji, sidh of
accomplishment or sidh of motion. Input identifies the lexical entry
after any initial normalization. A proposed preverb must be linked to
this action. Analyzed purposes attach to events, so a subsequent gift
does not by itself make preparing the food a pāralaukika use of sidh.

The outputs in SLP1 are a ghañ stem with the local choice of initial
s/ṣ, or the causative base through the surviving i of ṇic. In particular
the latter is before any further conjugation. No competing kṛt readings,
nis junction, stacked preverbs, iṅ, gerunds, Vedic variation, accent,
external junction or inflection are covered. Here 6.1.47–49 operate on
graded ec. The lexical-final provision 6.1.45 cannot grant this edit.
The special y, j, l and ṣ augments do not concern these six entries.

Kāśikā, Puṣpā recension
* [3.3.18](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/)
* [3.1.26](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/)
* [6.1.45–49 including the later-gift contrast](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/)
* [7.2.115](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/)
* [7.3.36 and 86](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/)
* [8.3.76](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
-/

namespace Panini.Whole.MotionBase
open Batch Certified
open B123 (Block V)
open Derivation
open Derivation.Reduplication (consonant slp)

inductive Liquid where | r | l
  deriving DecidableEq

inductive Particle where | vi | ni | pra
  deriving DecidableEq

def Particle.name : Particle → String
  | .vi => "vi" | .ni => "ni" | .pra => "pra"

def Particle.nominal : Particle → ActionNouns.Preverb
  | .vi => .vi | .ni => .ni | .pra => .pra

structure Link where
  word : Particle
  related : List Nat
  reference : Particles.Reference := .nonSubstantial

structure Noun where
  node : Nat
  final : Liquid
  meaning : ActionNouns.Meaning
  left : Option Link := none

inductive Root where | trade | conquer | move | accomplish
  deriving DecidableEq

structure Event where
  node : Nat
  root : Root
  actors : List Nat
  dependencies : List (Nat × Nat)
  prompts : List (Nat × Nat)
  initiator : Option Nat
  otherworldly : List Nat := []
  subsequent : List (Nat × Nat) := []

inductive Input where
  | nominal (n : Noun)
  | causative (e : Event)

inductive Aim where | direct | later | ordinary
  deriving DecidableEq

/-- The last two fields of Event are sets of purpose-bearing event IDs
and directed event-to-later-event edges, respectively. -/
def aim (e : Event) : Aim :=
  if e.otherworldly.contains e.node then .direct
  else if e.subsequent.any fun p => p.1 == e.node && e.otherworldly.contains p.2 then .later
  else .ordinary

def Later (e : Event) := ∃ j, (e.node,j) ∈ e.subsequent ∧ j ∈ e.otherworldly

def Purpose (e : Event) (a : Aim) :=
  (e.node ∈ e.otherworldly ∧ a = .direct) ∨
  (e.node ∉ e.otherworldly ∧ ((Later e ∧ a = .later) ∨ (¬Later e ∧ a = .ordinary)))

theorem aim_iff (e : Event) (a : Aim) : Purpose e a ↔ a = aim e := by
  have f : (e.subsequent.any fun p => p.1 == e.node && e.otherworldly.contains p.2) = true ↔
      Later e := by
    simp only [List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,Later]
    exact ⟨by rintro ⟨_,j,h,rfl,k⟩; exact ⟨j,h,k⟩,fun ⟨j,h,k⟩ => ⟨_,j,h,rfl,k⟩⟩
  have d : e.otherworldly.contains e.node = true ↔ e.node ∈ e.otherworldly :=
    List.contains_iff_mem
  unfold aim
  split
  · next h => simp [Purpose,d.mp h]
  · next h =>
    have n := mt d.mpr h
    split
    · next k => simp [Purpose,n,f.mp k]
    · next k => simp [Purpose,n,mt f.mpr k]

inductive Head where
  | motion (final : Liquid) (left : Option Particle)
  | trade | conquer | move
  | accomplish (a : Aim)
  deriving DecidableEq

def citation : Liquid → String
  | .r => "sphur" | .l => "sphul"

def rootKey : Root → String
  | .trade => "krī" | .conquer => "ji" | .move | .accomplish => "sidh"

def attachment (n : Noun) : ActionNouns.Query :=
  let ps := n.left.toList.map fun x => x.word.nominal
  let s := citation n.final
  ⟨{key := s,sounds := s,preverbs := ps,meaning := n.meaning},⟨ps,s,.ghan⟩⟩

def linked (n : Noun) (t : Link) :=
  Stack.marked ⟨n.node,.other (citation n.final),true⟩
    {word := t.word.name,reference := t.reference,related := t.related}

def Attached (n : Noun) :=
  ∀ t, n.left = some t → t.reference = .nonSubstantial ∧ n.node ∈ t.related

theorem link_iff (n : Noun) :
    n.left.all (linked n) = true ↔ Attached n := by
  have pradi (t : Link) : t.word.name ∈ B015.pradi := by cases t.word <;> decide
  cases h : n.left with
  | none => simp [Attached,h]
  | some t => simp [Attached,h,linked,Stack.marked_iff,Stack.Member,pradi]

def request (e : Event) : RootFormation.Query RootFormation.Causing RootFormation.Step :=
  let s := rootKey e.root
  ⟨⟨s,.root,e.actors,e.dependencies,e.prompts,e.initiator⟩,.add s .nic⟩

def Induced (e : Event) :=
  ∃ h x, (h,x) ∈ e.prompts ∧ e.initiator = some h ∧ x ∈ e.actors ∧
    ∀ y, (x,y) ∉ e.dependencies

def admit : Input → Bool
  | .nominal n => ActionNouns.action (attachment n) && n.left.all (linked n)
  | .causative e => RootFormation.run RootFormation.cause (request e)

def Domain : Input → Prop
  | .nominal n => n.meaning = .action ∧ Attached n
  | .causative e => Induced e

theorem admit_iff (i : Input) : admit i = true ↔ Domain i := by
  cases i with
  | nominal n =>
    simp [admit,Domain,ActionNouns.exactAction.iff_spec,ActionNouns.Event,ActionNouns.Gives,
      ActionNouns.Result,attachment,link_iff]
  | causative e =>
    simp [admit,Domain,RootFormation.exactCause.iff_spec,RootFormation.causeSpec,request,Induced]

def caused (a : Aim) : Root → Head
  | .trade => .trade | .conquer => .conquer | .move => .move
  | .accomplish => .accomplish a

def select : Input → Head
  | .nominal n => .motion n.final (n.left.map Link.word)
  | .causative e => caused (aim e) e.root

def Reads : Input → Head → Prop
  | .nominal n,h => h = .motion n.final (n.left.map Link.word)
  | .causative e,h => ∃ a, Purpose e a ∧ h = caused a e.root

theorem reads_iff (i : Input) (h : Head) : Reads i h ↔ h = select i := by
  cases i <;> simp [Reads,aim_iff,select]

def grant : Pass Input Unit Head where
  accepts := Domain
  allows i _ h := Domain i ∧ Reads i h
  run i := if admit i then [((),select i)] else []
  checked := by
    rintro i ⟨⟩ h
    by_cases d : Domain i <;> simp [admit_iff,d,reads_iff]
  progress i := ⟨fun d => ⟨(),_,d,(reads_iff i _).mpr rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

/-! Both stages below use the marker history of the granted affix.
Only the residue is appended to the transformed base. -/
inductive Ending where | ghan | nic
  deriving DecidableEq

def ending : Head → Ending
  | .motion .. => .ghan
  | _ => .nic

open B008 (Phone oral)

def initial : Ending → Phone
  | .ghan => .c (.stop .velar .voicedAsp)
  | .nic => .c (.stop .retroflex .nasal)

def last : Ending → Phone
  | .ghan => .c (.stop .palatal .nasal)
  | .nic => .c (.stop .palatal .voiceless)

def vowel : Ending → Phone
  | .ghan => oral .a | .nic => oral .i

def teaching (a : Ending) := [initial a,vowel a,last a]
def log (a : Ending) := Markers.parse (.affix false false) (teaching a)
def tags (a : Ending) := (Markers.spell (Markers.deleted (log a))).toList
def residue (a : Ending) := (Markers.spell (Markers.audible (log a))).toList
def designation (a : Ending) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := tags a,out := [.ardhadhatuka]}

def position (a : Ending) (k : Nat) (x : Phone) : ItMarkers.Site :=
  {domain := .affix false false,text := teaching a,pos := k,span := [x]}

def First : Ending → Prop
  | .ghan => ItMarkers.startSpec ItMarkers.lashakuSpec (position .ghan 0 (initial .ghan))
  | .nic => RemainingVoices.markSpec ⟨.affix .other,true,[.«ṇ»,.i,.c],0,.«ṇ»⟩

def Marked (a : Ending) :=
  First a ∧ ItMarkers.finalSpec (position a 2 (last a)) ∧
  ItMarkers.deletionSpec ⟨[.it (initial a) [],.sound (vowel a),.it (last a) []],
    Markers.audible (log a)⟩ ∧
  Absolutives.RemainderSpec (designation a) ∧
  (tags a,residue a) = (if a = .ghan then (['g','h','ñ'],['a']) else (['ṇ','c'],['i']))

theorem markers (a : Ending) : Marked a := by
  refine ⟨?_,(ItMarkers.exactFinal.iff_spec _).mp ?_,(ItMarkers.exactDeletion.iff_spec _).mp ?_,
    (Absolutives.exactRemainder.iff_spec _).mp ?_,?_⟩
  · cases a
    · exact (ItMarkers.exactLashaku.iff_spec _).mp rfl
    · exact (RemainingVoices.exactCutu.iff_spec _).mp rfl
  all_goals cases a <;> rfl

def following (a : Ending) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation a) .ardhadhatuka then .ardha else .other,
   text := residue a, marks := (if (tags a).contains 'ñ' then [.ny] else []) ++
     (if (tags a).contains 'ṇ' then [.nn] else [])}

def raw : Head → Block
  | .motion .r _ => ⟨[.s,.ph],.u,[.r]⟩
  | .motion .l _ => ⟨[.s,.ph],.u,[.l]⟩
  | .trade => ⟨[.k,.r],.ii,[]⟩
  | .conquer => ⟨[.j],.i,[]⟩
  | .move | .accomplish _ => ⟨[.s],.i,[.dh]⟩

def withV (h : Head) (v : V) : Block := {raw h with vowel := v}

def site (h : Head) (v : V) : VerbAlternation.Site :=
  let b := raw h
  {left := b.onset.map (B175.code ∘ consonant),
   trial := ((slp b)[b.onset.length]?).getD ' ',
   right := b.coda.map (B175.code ∘ consonant),a := following (ending h),
   out := slp (withV h v)}

def medial (h : Head) : V := if (raw h).vowel = .u then .o else .e

def grade (h : Head) :=
  if VerbAlternation.lastRun (site h .ai) then withV h .ai
  else if VerbAlternation.internalRun (site h (medial h)) then withV h (medial h)
  else raw h

def Ordinary (h : Head) (g : Block) :=
  (VerbAlternation.Last (site h .ai) ∧ g = withV h .ai) ∨
  (VerbAlternation.Internal (site h (medial h)) ∧ g = withV h (medial h))

theorem one_grade (h : Head) :
    VerbAlternation.lastRun (site h .ai) = true ↔
    VerbAlternation.internalRun (site h (medial h)) ≠ true := by
  cases h with
  | motion x p =>
    cases x <;> cases p with
    | none => decide
    | some y => cases y <;> decide
  | accomplish a => cases a <;> decide
  | _ => decide

theorem grade_iff (h : Head) (g : Block) : Ordinary h g ↔ g = grade h := by
  rw [Ordinary,← VerbAlternation.exactLast.iff_spec,← VerbAlternation.exactInternal.iff_spec]
  simp only [grade,one_grade]
  cases VerbAlternation.internalRun (site h (medial h)) <;> simp

def entry : Head → LexicalChanges.Entry
  | .motion .r _ => .sphurMove
  | .motion .l _ => .sphulMove
  | .trade => .kriTrade
  | .conquer => .jiVictory
  | .move => .sidhGo
  | .accomplish _ => .sidhDiv

def useOf : Head → LexicalChanges.Use
  | .accomplish .direct => .afterlife
  | .accomplish .later => .laterMerit
  | .accomplish .ordinary => .mundane
  | .motion .. | .move => .motion
  | _ => .other

def preverb : Head → Option Particle
  | .motion _ p => p
  | _ => none

def replaceSite (h : Head) (g : Block) : LexicalChanges.Grade :=
  let facts : LexicalChanges.Environment :=
    {entry := entry h,meaning := useOf h,preverbs := (preverb h).toList.map Particle.name,
     suffix := if ending h = .ghan then LexicalChanges.ghan else LexicalChanges.ni}
  ⟨facts,g,LexicalChanges.replaceA g⟩

section
open LexicalChanges (gradeRun Graded replaceA)

def changes (h : Head) (g : Block) :=
  let q := replaceSite h g
  gradeRun LexicalChanges.motion false q || gradeRun LexicalChanges.triad false q ||
    gradeRun LexicalChanges.worldly false q

def Licensed (h : Head) (g : Block) :=
  let q := replaceSite h g
  Graded LexicalChanges.Motion false q ∨ Graded LexicalChanges.Triad false q ∨
    Graded LexicalChanges.Worldly false q

theorem changes_iff (h : Head) (g : Block) : changes h g = true ↔ Licensed h g := by
  simp only [changes,Licensed,Bool.or_eq_true,LexicalChanges.exactMotion.iff_spec,
    LexicalChanges.exactTriad.iff_spec,LexicalChanges.exactWorldly.iff_spec,or_assoc]

def alter (h : Head) (g : Block) := if changes h g then replaceA g else g
def Effective (h : Head) (g b : Block) :=
  (Licensed h g ∧ b = replaceA g) ∨ (¬Licensed h g ∧ b = g)

theorem effective_iff (h : Head) (g b : Block) : Effective h g b ↔ b = alter h g := by
  by_cases p : Licensed h g <;> simp [Effective,alter,changes_iff,p]

end

/-- Segment the actual edited block at its last sound. An internal ā in
sādh or sphār cannot be passed to puk as an ā-final stem. -/
def expansion (h : Head) (b : Block) : VrddhiBases.Verb :=
  let word := slp b
  {key := String.mk (slp (raw h)),stem := word.dropLast,final := word.getLast?.getD ' ',
   affix := if ending h = .nic then ⟨.nic,['R','c'],"Ric"⟩ else ⟨.krt,['G','Y'],"GaY"⟩,
   preverbs := (preverb h).toList.map Particle.name,out := word ++ ['p']}

def Augmented (h : Head) (b : Block) (p : Bool) :=
  p = true ↔ VrddhiBases.Puk (expansion h b)

theorem augmented_iff (h : Head) (b : Block) (p : Bool) :
    Augmented h b p ↔ p = VrddhiBases.pukRun (expansion h b) := by
  rw [Augmented,← VrddhiBases.exactPuk.iff_spec]
  exact Bool.eq_iff_iff.symm

/-- A one-letter window, located at the first sound of the edited
block. The only possible adjacent preverb was validated by grant. -/
def onsetSite (h : Head) (b : Block) : Retroflexion.Prefixed :=
  {site := {focus := (b.onset.head?.map (Retroflexion.lit ∘ consonant)).getD .other,
            out := [Retroflexion.lit .«ṣ»]},
   prep := match preverb h with
     | some .vi => .vi
     | some .ni => .ni
     | _ => .other,
   isUpasarga := (preverb h).isSome,
   root := match h with
     | .motion .r _ => .sphur
     | .motion .l _ => .sphul
     | _ => .other}

def edited (h : Head) := alter h (grade h)
def sharp (h : Head) := Retroflexion.flicker (onsetSite h (edited h))
def insertP (h : Head) := VrddhiBases.pukRun (expansion h (edited h))

def assemble (h : Head) (b : Block) (p z : Bool) : String :=
  let before := ((preverb h).map Particle.name).getD ""
  let stem := if z then 'z' :: (slp b).drop 1 else slp b
  before ++ String.mk (stem ++ (if p then ['p'] else []) ++ residue (ending h))

def word (h : Head) (z : Bool) := assemble h (edited h) (insertP h) z

/-- Existential witnesses are constrained by the separate relational
laws. Retention requires failure of all three lexical substitution
grounds. An optional change at the initial never revives a lost grade. -/
def Spells (h : Head) (z : Bool) (w : String) :=
  Marked (ending h) ∧ ∃ g b p, Ordinary h g ∧ Effective h g b ∧ Augmented h b p ∧
    (z = false ∨ Retroflexion.FlickerSpec (onsetSite h b)) ∧ w = assemble h b p z

theorem spells_iff (h : Head) (z : Bool) (w : String) :
    Spells h z w ↔ (z = false ∨ sharp h = true) ∧ w = word h z := by
  simp only [Spells,markers,true_and,grade_iff,effective_iff,augmented_iff,
    ← Retroflexion.exactFlicker.iff_spec,sharp,word,edited,insertP]
  constructor
  · rintro ⟨_,_,_,rfl,rfl,rfl,k⟩
    exact k
  · exact fun k => ⟨_,_,_,rfl,rfl,rfl,k⟩

def finish : Pass Head Bool String where
  accepts _ := True
  allows := Spells
  run h := (false,word h false) :: if sharp h then [(true,word h true)] else []
  checked := by
    intro h z w
    rw [spells_iff]
    cases z <;> cases sharp h <;> simp
  progress h := ⟨fun _ => ⟨false,_,(spells_iff h false _).mpr ⟨.inl rfl,rfl⟩⟩,fun _ => trivial⟩

theorem feeds : grant.Feeds finish := fun _ _ _ _ => trivial

def derive := grant.chain finish feeds

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.LexicalChanges | history | Use the licensed affix at the very same block for ordinary grade, lexical replacement, possible puk and the optional initial.
theorem history (i : Input) (h : Head) (z : Bool) (w : String) :
    (((),h,z),w) ∈ derive.run i ↔ Domain i ∧ Reads i h ∧ Spells h z w := by
  rw [derive.checked]
  exact and_assoc

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Retroflexion | exact_forms | Validate the preverb against the event before using it again for optional ṣ in the derived motion noun.
theorem exact_forms (i : Input) (w : String) :
    w ∈ derive.outputs i ↔ Domain i ∧ ∃ h z, Reads i h ∧ Spells h z w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨⟨⟩,h,z⟩,⟨d,r⟩,s⟩
    exact ⟨d,h,z,r,s⟩
  · rintro ⟨d,h,z,r,s⟩
    exact ⟨((),h,z),⟨d,r⟩,s⟩

/-- A second criterion at the spelling level, independent of the
executables and all candidate tests. Use the original consonants and
their actual order, except at the eligible initial. -/
def SharpSite (h : Head) :=
  preverb h = some .vi ∨ preverb h = some .ni

def expectedVowel : Head → Char
  | .move | .accomplish .direct => 'e'
  | _ => 'A'

def skeleton (h : Head) (z : Bool) : String :=
  let b := raw h
  let onset := b.onset.map (B175.code ∘ consonant)
  let first := if z then 'z' :: onset.drop 1 else onset
  let coda := b.coda.map (B175.code ∘ consonant)
  let affix := if ending h = .ghan then ['a'] else ['i']
  let bridge := if b.coda.isEmpty then ['p'] else []
  ((preverb h).map Particle.name).getD "" ++
    String.mk (first ++ [expectedVowel h] ++ coda ++ bridge ++ affix)

theorem sharp_iff (h : Head) : sharp h = true ↔ SharpSite h := by
  unfold SharpSite
  cases h with
  | motion x p =>
    cases x <;> cases p with
    | none => decide
    | some y => cases y <;> decide
  | accomplish a => cases a <;> decide
  | _ => decide

theorem shape (h : Head) (z : Bool) : word h z = skeleton h z := by
  cases z <;> cases h with
  | motion x p =>
    cases x <;> cases p with
    | none => decide +kernel
    | some y => cases y <;> decide +kernel
  | accomplish a => cases a <;> decide +kernel
  | _ => decide +kernel

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.VrddhiBases | output_iff | Recover exactly the vowel and p distributions with no rule names or edit proposals in the output criterion.
theorem output_iff (i : Input) (w : String) :
    w ∈ derive.outputs i ↔ Domain i ∧ ∃ h, Reads i h ∧
      (w = skeleton h false ∨ (SharpSite h ∧ w = skeleton h true)) := by
  rw [exact_forms]
  simp only [spells_iff,sharp_iff,shape]
  constructor
  · rintro ⟨d,h,z,r,(rfl|a),e⟩
    · exact ⟨d,h,r,.inl e⟩
    · cases z
      · exact ⟨d,h,r,.inl e⟩
      · exact ⟨d,h,r,.inr ⟨a,e⟩⟩
  · rintro ⟨d,h,r,e|⟨a,e⟩⟩
    · exact ⟨d,h,false,r,.inl rfl,e⟩
    · exact ⟨d,h,true,r,.inr a,e⟩

/-- The lexical contrast can be read back from the causative. Any later
event can bear the otherworldly purpose without changing this answer. -/
theorem accomplishment (e : Event) :
    "sADi" ∈ derive.outputs (.causative e) ↔
      Induced e ∧ e.root = .accomplish ∧ e.node ∉ e.otherworldly := by
  rw [output_iff]
  simp only [Domain,reads_iff,exists_eq_left,select]
  have use : aim e = .direct ↔ e.node ∈ e.otherworldly := by
    rw [← show Purpose e .direct ↔ aim e = .direct from (aim_iff e .direct).trans eq_comm]
    simp [Purpose]
  rw [← use]
  cases e.root <;> cases aim e <;>
    simp [caused,skeleton,SharpSite,preverb,raw,ending,expectedVowel,consonant,B175.code]

theorem progress (i : Input) :
    Domain i ↔ ∃ w, (((),select i,false),w) ∈ derive.run i := by
  constructor
  · intro d
    exact ⟨_,(history i _ _ _).mpr ⟨d,(reads_iff i _).mpr rfl,
      (spells_iff _ _ _).mpr ⟨.inl rfl,rfl⟩⟩⟩
  · rintro ⟨w,h⟩
    exact ((history ..).mp h).1

/-- No iteration on the edited root. The two passes scan the finite
argument lists and then use only bounded lexical operations. The whole
run has at most two paths, including the dental alternative. -/
theorem bounded (i : Input) : (derive.run i).length ≤ 2 := by
  change (((if admit i then [((),select i)] else []) : List (Unit × Head)).flatMap
    fun (t,h) => (finish.run h).map fun (z,w) => ((t,h,z),w)).length ≤ 2
  cases admit i <;> simp [finish]
  split <;> simp

def motionNoun (x : Liquid) (p : Option Link) : Noun := ⟨7,x,.action,p⟩
def cause (r : Root) : Event :=
  {node := 5,root := r,actors := [2],dependencies := [],prompts := [(8,2)],initiator := some 8}

theorem noun_controls :
    derive.outputs (.nominal (motionNoun .r none)) = ["sPAra"] ∧
    derive.outputs (.nominal (motionNoun .r (some ⟨.vi,[7],.nonSubstantial⟩))) =
      ["visPAra","vizPAra"] ∧
    derive.outputs (.nominal (motionNoun .l (some ⟨.ni,[7],.nonSubstantial⟩))) =
      ["nisPAla","nizPAla"] ∧
    derive.outputs (.nominal (motionNoun .r (some ⟨.pra,[7],.nonSubstantial⟩))) =
      ["prasPAra"] ∧
    derive.outputs (.nominal (motionNoun .r (some ⟨.vi,[9],.nonSubstantial⟩))) = [] ∧
    derive.outputs (.nominal {(motionNoun .r none) with meaning := .other}) = [] := by
  decide +kernel

theorem cause_controls :
    let food := cause .accomplish
    derive.outputs (.causative (cause .trade)) = ["krApi"] ∧
    derive.outputs (.causative (cause .conquer)) = ["jApi"] ∧
    derive.outputs (.causative food) = ["sADi"] ∧
    derive.outputs (.causative {food with otherworldly := [6],subsequent := [(5,6)]}) =
      ["sADi"] ∧
    derive.outputs (.causative {food with otherworldly := [5],subsequent := [(5,6)]}) =
      ["seDi"] ∧
    derive.outputs (.causative (cause .move)) = ["seDi"] ∧
    derive.outputs (.causative {food with dependencies := [(2,4)]}) = [] ∧
    derive.outputs (.causative {food with initiator := some 9}) = [] := by
  decide +kernel

end Panini.Whole.MotionBase
