import Panini.Whole.KinName
import Panini.Certified.Habitual
import Panini.Certified.Tense
import Panini.Certified.AugmentBans
import Panini.Derivation.Markers

/-!
# Three characteristic kṛt endings, three places for udātta

Unprefixed bhī in fear, īś in mastery and pis in motion, with piṣ
(grinding) as a lexical control. The input supplies the predication's
time spans, role and readings. A role already analyzed as object-as-agent
counts as in Habitual. No inference of that analysis is attempted.
The scope is the contributions of 3.2.174 and the īś and pis entries of
175 after 134. We omit krukan of the supplement, other competing kṛts,
the remaining varac entries, preverbs, inflection and dependent pitch.

This is simplex primary derivation. FearBase studies finite causative bhī,
VerbIt finite īś, Samula piṣ in an adverbial construction. FinalLoss works
on kvip and nominal endings. KinName supplies a reusable segmentation and
the *default* suffix accent test. Here k on a kṛt blocks grade and has
no taddhita pitch effect. The n on klukan still accents the initial vowel.
Only original edges are scanned for markers, so the newly exposed l stays.

Lexical keys and the iṭ check use IAST. The grade site and final stems
use SLP1. The kṛts are ordinary ārdhadhātukas. We use the vaś ban on
all three exposed onsets without asserting it is the only reason for
absence of iṭ. The short i of pis is internal, in contrast to the long
final ī of bhī and the long internal ī of īś.

Kāśikā on the three readings, the two bhī endings and the varac stems,
Bālamanoramā on kit, and Nyāsa on īśvara and the vaś ban
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.174.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.175.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm

Kāśikā and Nyāsa on initial affix udātta and its two exceptions
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.163.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
-/

namespace Panini.Whole.MarkKrt
open Batch Certified Derivation
open KinName (Segments)
open B132 (Pattern nuclei)

inductive Root where
  | fear | master | move | grind
  deriving DecidableEq

def Root.key : Root → String
  | .fear => "bhī"
  | .master => "īś"
  | .move => "pis"
  | .grind => "piṣ"

inductive Ending where
  | kru | klukan | varac
  deriving DecidableEq

def Ending.key : Ending → String
  | .kru => "kru"
  | .klukan => "klukan"
  | .varac => "varac"

structure Frame where
  root : Root
  whenAt : Tense.Calendar
  readings : List Habitual.Reading
  role : Habitual.Role := .agent

def Qualified (x : Frame) :=
  Tense.Present x.whenAt ∧ (x.role = .agent ∨ x.role = .objectAsAgent) ∧
    (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def Pairing (r : Root) (a : Ending) :=
  (r = .fear ∧ (a = .kru ∨ a = .klukan)) ∨
  ((r = .master ∨ r = .move) ∧ a = .varac)

def Domain (x : Frame) := Qualified x ∧ x.root ≠ .grind

def question (x : Frame) (a : Ending) : Habitual.Query :=
  {stem := .root x.root.key, present := Tense.going x.whenAt, role := x.role,
   readings := x.readings, result := .give [.base (.root x.root.key),.krt a.key]}

def permit (x : Frame) (a : Ending) :=
  let q := question x a
  Habitual.fearful q || Habitual.listed q Habitual.varacSet "varac"

private theorem takes (x : Frame) (a : Ending) (k : String) :
    Habitual.Takes (question x a) k ↔ a.key = k := by
  rw [← Habitual.takes_iff]
  simp [question,Habitual.attach,Habitual.assemble]

-- connects: Panini.Certified.Tense | Panini.Certified.Habitual | permit_iff | Each actual kṛt needs present spans and a qualified agent of the selected lexical action.
theorem permit_iff (x : Frame) (a : Ending) :
    permit x a = true ↔ Qualified x ∧ Pairing x.root a := by
  have b : (question x a).stem = .root "bhī" ↔ x.root = .fear := by
    change Habitual.Stem.root x.root.key = _ ↔ _
    cases x.root <;> decide
  have v : ((question x a).stem = .root "sthā" ∨ (question x a).stem = .root "īś" ∨
      (question x a).stem = .root "bhās" ∨ (question x a).stem = .root "pis" ∨
      (question x a).stem = .root "kas") ↔ x.root = .master ∨ x.root = .move := by
    simp only [question]
    cases x.root <;> decide
  have k : (a.key = "kru" ∨ a.key = "klukan") ↔ a = .kru ∨ a = .klukan := by
    cases a <;> decide
  have c : a.key = "varac" ↔ a = .varac := by cases a <;> decide
  have ok : ((question x a).present = true ∧ Habitual.Relevant (question x a)) ↔
      Qualified x := by
    simp only [question,Tense.going_iff,Habitual.Relevant,Habitual.Typical,Qualified]
  simp only [permit,Bool.or_eq_true,Habitual.exactFearful.iff_spec,
    Habitual.exactVarac.iff_spec,Habitual.FearfulSpec,Habitual.Licensed,takes,b,v,k,c]
  constructor
  · rintro (⟨h,t,r,s⟩ | ⟨h,t,r,s⟩)
    · exact ⟨ok.mp ⟨t,r⟩,.inl ⟨h,s⟩⟩
    · exact ⟨ok.mp ⟨t,r⟩,.inr ⟨h,s⟩⟩
  · rintro ⟨q,hp⟩
    obtain ⟨t,r⟩ := ok.mpr q
    rcases hp with ⟨h,s⟩|⟨h,s⟩
    · exact .inl ⟨h,t,r,s⟩
    · exact .inr ⟨h,t,r,s⟩

def choices (x : Frame) := [Ending.kru,.klukan,.varac].filter (permit x)

theorem choices_iff (x : Frame) (a : Ending) :
    a ∈ choices x ↔ Qualified x ∧ Pairing x.root a := by
  have all : a ∈ [Ending.kru,.klukan,.varac] := by cases a <;> decide
  simp only [choices,List.mem_filter,all,true_and,permit_iff]

def alternatives : Root → List Ending
  | .fear => [.kru,.klukan]
  | .master | .move => [.varac]
  | .grind => []

theorem offered (x : Frame) (h : Qualified x) : choices x = alternatives x.root := by
  cases e : x.root <;>
    simp [choices,List.filter_cons,permit_iff,h,e,Pairing,alternatives]

/-! ## The surviving suffix and its history go to different tests. -/

open B008 (Phone oral)
def teaching : Ending → List Phone
  | .kru => [.c (.stop .velar .voiceless),.c .r,oral .u]
  | .klukan => [.c (.stop .velar .voiceless),.c .l,oral .u,
      .c (.stop .velar .voiceless),oral .a,.c (.stop .dental .nasal)]
  | .varac => [.c .v,oral .a,.c .r,oral .a,.c (.stop .palatal .voiceless)]

def letter : Phone → Char
  | .c (.stop .velar .voiceless) => 'k'
  | .c (.stop .palatal .voiceless) => 'c'
  | .c (.stop .dental .nasal) => 'n'
  | .c .l => 'l'
  | .c .v => 'v'
  | .c .r => 'r'
  | .v .u .. => 'u'
  | .v .a .. => 'a'
  | _ => '?'

def log (a : Ending) := Markers.parse (.affix false false) (teaching a)
def tags (a : Ending) := (Markers.deleted (log a)).map letter
def body (a : Ending) := String.mk ((Markers.audible (log a)).map letter)

theorem residues (a : Ending) :
    Markers.source (log a) = teaching a ∧ String.mk ((teaching a).map letter) = a.key ∧
    (body a,tags a) = match a with
      | .kru => ("ru",['k'])
      | .klukan => ("luka",['k','n'])
      | .varac => ("vara",['c']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl⟩

def boundary (r : Root) (a : Ending) : AugmentBans.Input :=
  {root := .lex r.key, host := r.key, affix := .krt a.key, suffix := body a,
   markers := (tags a).map String.singleton, kit := (tags a).contains 'k'}

section
open AugmentBans

-- connects: Panini.Derivation.Markers | Panini.Certified.AugmentBans | bare_iff | The surviving r, l and v satisfy vaś only after consulting the actual teaching form.
theorem bare_iff (r : Root) (a : Ending) (y : Output) :
    y ∈ vas (boundary r a) ↔ y = result (boundary r a) false := by
  let q : Query := ⟨boundary r a,y⟩
  have f : Krt q.x.affix := ⟨a.key,.inl rfl⟩
  have o : Begins "vrlñmṅṇnjbgḍd" q.x.suffix := by
    rw [← onset_iff]
    change onset _ (body a) = true
    cases a <;> decide
  change q.y ∈ vas q.x ↔ q.y = result q.x false
  rw [← run_iff vas q,exactVas.iff_spec,Vas,and_iff_right f,and_iff_right o,
    AugmentBans.bare_iff]

end

structure VowelSite where
  left : List Char
  vowel : Char
  right : List Char

def locus : Root → VowelSite
  | .fear => ⟨['B'],'I',[]⟩
  | .master => ⟨[],'I',['S']⟩
  | .move => ⟨['p'],'i',['s']⟩
  | .grind => ⟨['p'],'i',['z']⟩

def base (r : Root) := (locus r).left ++ (locus r).vowel :: (locus r).right

def probe (r : Root) (a : Ending) (right : String) : VerbAlternation.Site :=
  let t := locus r
  {left := t.left, trial := t.vowel, right := t.right,
   a := {cls := .ardha, text := right.data, marks := if (tags a).contains 'k' then [.k] else []},
   out := t.left ++ B175.guna t.vowel ++ t.right}

def strengthen (u : VerbAlternation.Site) :=
  VerbAlternation.regularRun u || VerbAlternation.internalRun u

def Changes (u : VerbAlternation.Site) :=
  VerbAlternation.Regular u ∨ VerbAlternation.Internal u

theorem change_iff (u : VerbAlternation.Site) : strengthen u = true ↔ Changes u := by
  rw [strengthen,Bool.or_eq_true,VerbAlternation.exactRegular.iff_spec,
    VerbAlternation.exactInternal.iff_spec,Changes]

/-- Read the full suffix off the output of the iṭ stage. In this inventory
all its characters have the same value in IAST and SLP1. -/
def tailText (r : Root) (y : AugmentBans.Output) :=
  String.mk (y.body.drop r.key.length)

def segment (r : Root) (a : Ending) (y : AugmentBans.Output) : Segments :=
  let right := tailText r y
  let t := probe r a right
  ⟨String.mk (if strengthen t then t.out else base r),right,tags a⟩

def matter (r : Root) (a : Ending) :=
  (AugmentBans.vas (boundary r a)).map (segment r a)

def Material (r : Root) (a : Ending) (s : Segments) :=
  ∃ y, AugmentBans.Vas ⟨boundary r a,y⟩ ∧ s.ending = tailText r y ∧
    s.marks = tags a ∧
    let t := probe r a s.ending
    ((Changes t ∧ s.base = String.mk t.out) ∨ (¬ Changes t ∧ s.base = String.mk (base r)))

-- connects: Panini.Certified.AugmentBans | Panini.Certified.VerbAlternation | material_iff | Grade is decided at the exact unaugmented boundary with the removed k carried into the grade test.
theorem material_iff (r : Root) (a : Ending) (s : Segments) :
    s ∈ matter r a ↔ Material r a s := by
  rw [matter,List.mem_map,Material]
  apply exists_congr
  intro y
  have it := (AugmentBans.run_iff AugmentBans.vas ⟨boundary r a,y⟩).symm.trans
    (AugmentBans.exactVas.iff_spec _)
  rw [it]
  apply and_congr_right
  intro _
  rcases s with ⟨b,e,m⟩
  simp only [segment,KinName.Segments.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨rfl,rfl,?_⟩
    split
    · exact .inl ⟨(change_iff _).mp ‹_›,rfl⟩
    · exact .inr ⟨mt (change_iff _).mpr ‹_›,rfl⟩
  · rintro ⟨rfl,rfl,(⟨h,rfl⟩ | ⟨h,rfl⟩)⟩
    · rw [if_pos ((change_iff _).mpr h)]
      exact ⟨rfl,rfl,rfl⟩
    · rw [if_neg (mt (change_iff _).mp h)]
      exact ⟨rfl,rfl,rfl⟩

def splitAt (r : Root) (a : Ending) :=
  segment r a (AugmentBans.result (boundary r a) false)

theorem singleton (r : Root) (a : Ending) : matter r a = [splitAt r a] := by
  cases a <;> rfl

theorem material_eq (r : Root) (a : Ending) (s : Segments) :
    Material r a s ↔ s = splitAt r a := by
  rw [← material_iff,singleton,List.mem_singleton]

def prepare (x : Frame) : List (Ending × Segments) :=
  (choices x).flatMap fun a => (matter x.root a).map (a,·)

def Path (x : Frame) (a : Ending) (s : Segments) :=
  (Qualified x ∧ Pairing x.root a) ∧ Material x.root a s

theorem prepare_iff (x : Frame) (a : Ending) (s : Segments) :
    (a,s) ∈ prepare x ↔ Path x a s := by
  simp [prepare,List.mem_flatMap,List.mem_map,choices_iff,material_iff,Path]

theorem first_progress (x : Frame) : Domain x ↔ ∃ a s, Path x a s := by
  constructor
  · rintro ⟨q,h⟩
    have ex : ∃ a, Pairing x.root a := by
      cases e : x.root with
      | fear => exact ⟨.kru,.inl ⟨rfl,.inl rfl⟩⟩
      | master => exact ⟨.varac,.inr ⟨.inl rfl,rfl⟩⟩
      | move => exact ⟨.varac,.inr ⟨.inr rfl,rfl⟩⟩
      | grind => exact (h e).elim
    obtain ⟨a,hp⟩ := ex
    exact ⟨a,_,⟨q,hp⟩,(material_eq _ _ _).mpr rfl⟩
  · rintro ⟨_,_,⟨q,hp⟩,_⟩
    refine ⟨q,fun e => ?_⟩
    simp [Pairing,e] at hp

def derive : Pass Frame Ending Segments where
  accepts := Domain
  allows := Path
  run := prepare
  checked := prepare_iff
  progress := first_progress

-- connects: Panini.Certified.Habitual | Panini.Certified.VerbAlternation | graded | Both bhī alternatives preserve ī, while only short internal i in the motion reading changes grade.
theorem graded {x : Frame} {a : Ending} {s : Segments}
    (h : (a,s) ∈ prepare x) : Changes (probe x.root a s.ending) ↔ x.root = .move := by
  obtain ⟨⟨_,hp⟩,hs⟩ := (prepare_iff ..).mp h
  rw [(material_eq ..).mp hs,← change_iff]
  revert hp
  generalize x.root = r
  intro hp
  rcases hp with ⟨rfl,(rfl|rfl)⟩ | ⟨(rfl|rfl),rfl⟩ <;> decide

/-! ## The default and the two exceptions

The input to this pass can be any stem with a vocalic ending and a
log in the stated inventory. Neither lexical identity nor a requested
pitch determines the branch. The k is an it in all bhī histories, but
only a surviving n signal displaces the affix pitch onto the root. -/

inductive Ground where
  | ordinary | initial | final
  deriving DecidableEq

abbrev Word := String × Pattern

def tier (s : Segments) : AccentBases.Form :=
  {base := s.base,ending := s.ending,markers := s.marks}

def Ready (s : Segments) :=
  0 < nuclei s.ending ∧ s.marks ∈ [['k'],['k','n'],['c']]

def ready (s : Segments) :=
  decide (0 < nuclei s.ending) && [['k'],['k','n'],['c']].contains s.marks

theorem ready_iff (s : Segments) : ready s = true ↔ Ready s := by
  simp [ready,Ready]

def defaultTone (s : Segments) : Pattern :=
  B132.lows (nuclei s.base) ++
    (B032.markFirst .udatta (KinName.suffixInput s).sounds).filterMap KinName.readMark

def raised (s : Segments) (i : Nat) :=
  (B130.place .acute i (AccentBases.word (tier s))).map AccentBases.readTone

def pick (s : Segments) : Ground × Pattern :=
  let first := raised s 0
  let last := raised s ((AccentBases.word (tier s)).length - 1)
  if AccentBases.nasal ⟨tier s,first⟩ then (.initial,first)
  else if AccentBases.cit ⟨tier s,last⟩ then (.final,last)
  else (.ordinary,defaultTone s)

def Accent (s : Segments) (g : Ground) (p : Pattern) :=
  (g = .ordinary ∧ s.marks = ['k'] ∧ KinName.Unchanged s p) ∨
  (g = .initial ∧ AccentBases.Nasal ⟨tier s,p⟩) ∨
  (g = .final ∧ AccentBases.Cit ⟨tier s,p⟩)

private theorem ordinary_iff (s : Segments) (p : Pattern) :
    KinName.Unchanged s p ↔ p = defaultTone s := by
  simp [KinName.Unchanged,← RootFormation.exactAcute.iff_spec,RootFormation.run_iff,
    RootFormation.marked,defaultTone]

private theorem peak (s : Segments) (i : Nat) (p : Pattern)
    (h : i < (AccentBases.word (tier s)).length) :
    AccentBases.Peak ⟨tier s,p⟩ i ↔ p = raised s i := by
  rw [← AccentBases.put_iff]
  simp [AccentBases.put,h,raised]

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | pitch_iff | The overt ending keeps its 3.1.3 default precisely on the sole k log. Dental n and c instead require opposite edges of the full tier.
theorem pitch_iff (s : Segments) (h : Ready s) (g : Ground) (p : Pattern) :
    (g,p) = pick s ↔ Accent s g p := by
  have pos : 0 < (AccentBases.word (tier s)).length := by
    rw [AccentBases.size_iff,AccentBases.size]
    exact Nat.add_pos_right _ h.1
  have last : (AccentBases.word (tier s)).length - 1 <
      (AccentBases.word (tier s)).length := by omega
  have ni (q : Pattern) : AccentBases.Nasal ⟨tier s,q⟩ ↔
      ('Y' ∈ s.marks ∨ 'n' ∈ s.marks) ∧ q = raised s 0 := by
    simp only [AccentBases.Nasal,AccentBases.Initial,peak s _ q pos,
      show (tier s).elided = false from rfl,show (tier s).markers = s.marks from rfl,
      true_and]
  have ci (q : Pattern) : AccentBases.Cit ⟨tier s,q⟩ ↔
      'c' ∈ s.marks ∧ q = raised s ((AccentBases.word (tier s)).length - 1) := by
    simp only [AccentBases.Cit,AccentBases.Ult,← AccentBases.size_iff,peak s _ q last,
      show (tier s).elided = false from rfl,show (tier s).markers = s.marks from rfl,
      true_and]
  simp only [Ready,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h.2 with e|e|e <;>
    simp [pick,Accent,AccentBases.exactNasals.iff_spec,AccentBases.exactCit.iff_spec,
      ni,ci,ordinary_iff,e]

def WordLaw (s : Segments) (g : Ground) (o : Word) :=
  Ready s ∧ o.1 = s.base ++ s.ending ∧ Accent s g o.2

def sing (s : Segments) : List (Ground × Word) :=
  if ready s then [((pick s).1,s.base ++ s.ending,(pick s).2)] else []

theorem sing_iff (s : Segments) (g : Ground) (o : Word) :
    (g,o) ∈ sing s ↔ WordLaw s g o := by
  rcases o with ⟨w,p⟩
  by_cases h : Ready s
  · rw [WordLaw,← pitch_iff s h]
    simp only [sing,ready_iff,h,if_true,List.mem_singleton,Prod.mk.injEq,true_and]
    cases pick s
    simp [and_comm,and_assoc,and_left_comm]
  · simp [sing,ready_iff,h,WordLaw]

def accentuate : Pass Segments Ground Word where
  accepts := Ready
  allows := WordLaw
  run := sing
  checked := sing_iff
  progress := by
    intro s
    constructor
    · intro h
      exact ⟨(pick s).1,(_, (pick s).2),h,rfl,(pitch_iff s h _ _).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : derive.Feeds accentuate := by
  intro x a s h
  change Path x a s at h
  change Ready s
  rw [(material_eq ..).mp h.2,← ready_iff]
  cases x.root <;> cases a <;> decide

abbrev Trace := Ending × Segments × Ground
def grammar : Pass Frame Trace Word := derive.chain accentuate feeds

-- connects: Panini.Certified.Habitual | Panini.Certified.AccentBases | sound_complete | A lexical grant, the very same marker history and the full accented output must agree on one derivation.
theorem sound_complete (x : Frame) (a : Ending) (s : Segments) (g : Ground) (o : Word) :
    ((a,s,g),o) ∈ grammar.run x ↔ Path x a s ∧ WordLaw s g o :=
  grammar.checked x (a,s,g) o

theorem progress (x : Frame) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues {x : Frame} {a : Ending} {s : Segments} (h : (a,s) ∈ prepare x) :
    ∃ g o, ((a,s,g),o) ∈ grammar.run x :=
  derive.continues accentuate feeds h

/-- A test on the *actual output*, including the change from first
suffix vowel to the final syllable of vara. -/
theorem retained {x : Frame} {a : Ending} {s : Segments} {g : Ground} {o : Word}
    (h : ((a,s,g),o) ∈ grammar.run x) : KinName.Unchanged s o.2 ↔ a = .kru := by
  obtain ⟨⟨⟨_,hp⟩,hs⟩,ok,_,ha⟩ := (sound_complete ..).mp h
  have t : o.2 = (pick s).2 := congrArg Prod.snd ((pitch_iff s ok g o.2).mpr ha)
  rw [ordinary_iff,t,(material_eq ..).mp hs]
  generalize x.root = r at hp ⊢
  rcases hp with ⟨rfl,(rfl|rfl)⟩ | ⟨(rfl|rfl),rfl⟩ <;> decide

/-! ## Observable language, without markers or search traces -/

def bhiru : Word := ("BIru",[.low,.udatta])
def bhiluka : Word := ("BIluka",[.udatta,.low,.low])
def ishvara : Word := ("ISvara",[.low,.low,.udatta])
def pesvara : Word := ("pesvara",[.low,.low,.udatta])

def paradigm : Root → List Word
  | .fear => [bhiru,bhiluka]
  | .master => [ishvara]
  | .move => [pesvara]
  | .grind => []

theorem forms (x : Frame) (h : Qualified x) : grammar.outputs x = paradigm x.root := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare x).map Prod.snd).flatMap accentuate.outputs = _
  rw [prepare,offered x h]
  cases x.root <;> rfl

private theorem absent (x : Frame) (h : ¬ Qualified x) : grammar.run x = [] := by
  apply Classical.byContradiction
  intro ne
  exact h ((progress x).mpr ne).1

def Realizes (x : Frame) (o : Word) :=
  Qualified x ∧ ((x.root = .fear ∧ (o = bhiru ∨ o = bhiluka)) ∨
     (x.root = .master ∧ o = ishvara) ∨ (x.root = .move ∧ o = pesvara))

theorem outputs_iff (x : Frame) (o : Word) :
    o ∈ grammar.outputs x ↔ Realizes x o := by
  by_cases h : Qualified x
  · rw [forms x h]
    cases e : x.root <;> simp [Realizes,e,h,paradigm]
  · simp [Pass.outputs,absent x h,Realizes,h]

/-- Three fixed suffix trials. Each survivor gives one bare attachment
and one accent. Every traversal of supplied readings and time spans is
structural. No recursive derivation or search fuel is used. -/
theorem bound (x : Frame) : (grammar.run x).length ≤ 2 := by
  by_cases h : Qualified x
  · have len : (grammar.outputs x).length = (grammar.run x).length := by simp [Pass.outputs]
    rw [← len,forms x h]
    cases x.root <;> decide
  · rw [absent x h]
    decide

def sample (r : Root) : Frame :=
  {root := r,whenAt := ⟨10,6,9,⟨7,some 3⟩,[]⟩,readings := [.disposition]}

theorem examples :
    grammar.outputs (sample .fear) = [bhiru,bhiluka] ∧
    grammar.outputs (sample .master) = [ishvara] ∧
    grammar.outputs (sample .move) = [pesvara] := by decide

theorem controls :
    grammar.outputs (sample .grind) = [] ∧
    grammar.outputs {sample .move with role := .object} = [] ∧
    grammar.outputs {sample .master with readings := [.ability]} = [] ∧
    grammar.outputs {sample .fear with whenAt := ⟨11,6,9,⟨7,some 3⟩,[]⟩} = [] ∧
    ("BIluka",[.low,.udatta,.low]) ∉ grammar.outputs (sample .fear) ∧
    ("ISivara",[.low,.low,.low,.udatta]) ∉ grammar.outputs (sample .master) ∧
    ("pisvara",[.low,.low,.udatta]) ∉ grammar.outputs (sample .move) := by decide

end Panini.Whole.MarkKrt
