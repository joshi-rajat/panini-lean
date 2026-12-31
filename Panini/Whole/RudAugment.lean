import Panini.Whole.WeakGrade
import Panini.Whole.VerbIt
import Panini.Whole.FinalLoss
import Panini.Certified.StemChanges

/-!
# Why the i in roditi cannot survive as short i in arodīt

Ordinary unprefixed rud 'shed tears', agent, active laṭ or laṅ, second
or third person, singular or dual. The reading, tense and active series
are supplied. Check the lexical class and a vacant formative position.
The controller has a raw count and at most one associated pronoun.
Exclude prohibitives, Vedic usage and sentential sandhi. Display at
pause with final t written voiceless, without accent or pause variants.

WeakGrade supplies the actual marked and replaced tiṅ but its yu and
ūrṇu have no iṭ. VerbIt treats middle se and dhve. KitSan and VoicePrefix
concern desideratives. Here the ordinary short augment competes with
two mutually exclusive realizations of the *same* exposed single
consonant. Both grammatical accounts are collected. The stem's initial
past a and the a of the second account occupy different positions.

Kāśikā 7.2.76 gives roditi and excludes vowel-initial anti (the plural
is outside this fragment). Bālamanoramā there gives rodiṣi, rudithaḥ
and the absence of guṇa in the dual. Nyāsa 7.3.98 explicitly displaces
7.2.76. Kāśikā 98 and 99 give arodīt, arodīḥ and arodat, arodaḥ.
The dual spellings below are consequences of the same composition.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.99.htm
For śap-luk, secondary endings, the past augment and light penultimate
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
For the non-final restriction on affixal s in internal saṃhitā
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

namespace Panini.Whole.RudAugment

open Batch Certified Grammar
open WeakGrade (Slot Address affix)
open VerbAlternation (Suffix Text)

structure Input where
  tense : WeakGrade.Tense
  actor : Personal.Party
  associate : Option B018.Associate := none
  gana : PastStems.Class := .ad
  current : Option PastStems.Marker := none

def pick (x : Input) := (Personal.controller x.actor x.associate).bind WeakGrade.decode

def Agrees (x : Input) (k : Slot) :=
  Agreement.CertifiedChoice x.actor x.associate .parasmai k.raw

theorem pick_iff (x : Input) (k : Slot) : pick x = some k ↔ Agrees x k := by
  rw [Agrees,Agreement.controls]
  change pick x = some k ↔ Personal.controller x.actor x.associate = some k.origin ∧
    k.raw = k.raw
  rw [and_iff_left rfl,pick]
  cases Personal.controller x.actor x.associate with
  | none => simp
  | some v =>
    rcases v with ⟨p,n⟩
    rcases k with ⟨r,m⟩
    cases p <;> cases n <;> cases r <;> cases m <;> decide

def theme (x : Input) (a : Address) : PastStems.Query :=
  PastStems.trial
    {root := .lex "rud", form := .vocalized [.c "r"] .u ["d"], gana := x.gana,
     current := x.current, next := .other (AgreementEndings.spell a.body),
     sarva := a.sarva} .sap

def loss (q : PastStems.Query) : RootChanges.Theme :=
  ⟨if q.x.gana == .ad then .adadi else .other,
   if q.out.slot == .sap then .sap else .other,.luk⟩

def exposed (x : Input) (a : Address) :=
  WeakGrade.validate a a.body && PastStems.run PastStems.sap (theme x a) &&
    RootChanges.sapBy .luk (loss (theme x a))

def Clear (x : Input) := x.current = none ∧ x.gana = .ad

theorem sarva (a : Address) : a.sarva = true :=
  (WeakGrade.sarva_iff _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | exposed_iff | A classified ending licenses śap in the vacant formative slot, and only the adādi loss of this very sign opens the augment site.
theorem exposed_iff (x : Input) (a : Address) : exposed x a = true ↔ Clear x := by
  have valid := (WeakGrade.validate_iff a a.body).mpr ((WeakGrade.ending_iff ..).mpr rfl)
  have put : PastStems.Gives (theme x a) .sap := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [exposed,Bool.and_eq_true,Bool.and_eq_true,and_iff_right valid,
    PastStems.exactSap.iff_spec,PastStems.Sap,and_iff_left put,RootChanges.exactAd.iff_spec]
  change (((a.sarva = true ∧ x.current = none) ∧
    (PastStems.Use.agent = .agent ∨ PastStems.Use.agent = .objectAgent)) ∧
    ((if x.gana == .ad then RootChanges.Class.adadi else .other) = .adadi ∧
      RootChanges.Suffix.sap = .sap ∧ RootChanges.Operation.luk = .luk)) ↔ _
  by_cases h : x.gana = .ad <;> simp [sarva,Clear,h]

def Domain (x : Input) := Clear x ∧ ∃ k, Agrees x k

def prepare (x : Input) : List (Slot × Address) :=
  (pick x).toList.flatMap fun k =>
    let a : Address := ⟨x.tense,k⟩
    if exposed x a then [(k,a)] else []

def Ready (x : Input) (k : Slot) (a : Address) :=
  Clear x ∧ Agrees x k ∧ a = ⟨x.tense,k⟩

theorem prepare_iff (x : Input) (k : Slot) (a : Address) :
    (k,a) ∈ prepare x ↔ Ready x k a := by
  by_cases h : Clear x
  · simp only [prepare,List.mem_flatMap,Option.mem_toList,exposed_iff,h,if_true,
      List.mem_singleton,Prod.mk.injEq,Ready,true_and]
    constructor
    · rintro ⟨_,g,rfl,rfl⟩
      exact ⟨(pick_iff ..).mp g,rfl⟩
    · rintro ⟨g,rfl⟩
      exact ⟨k,(pick_iff ..).mpr g,rfl,rfl⟩
  · simp [prepare,exposed_iff,h,Ready]

def opening : Pass Input Slot Address where
  accepts := Domain
  allows := Ready
  run := prepare
  checked := prepare_iff
  progress x := by
    constructor
    · rintro ⟨h,k,g⟩
      exact ⟨k,_,h,g,rfl⟩
    · rintro ⟨k,_,h,g,_⟩
      exact ⟨h,k,g⟩

/-! All three proposals are tested on the same unaugmented sounds.
The two named teachers share one realization. A successful exception
removes the general proposal even when the latter's local test succeeds. -/

def shortSite (s : Suffix) : AugmentChoices.Query :=
  {root := "rud",gana := 2,pada := .para,
   category := if s.cls == .sarva then .sarva else .other,
   onset := s.text.headD '?',tail := s.text.tail,out := 'i' :: s.text}

def special (s : Suffix) (t : VerbAlternation.Teacher) (v : Char) :
    VerbAlternation.Boundary :=
  {word := "rud",a := s,teacher := t,out := v :: s.text,vikLuk := true}

def ordinary (s : Suffix) := VerbAlternation.rudRun (special s .common 'I')
def alternative (s : Suffix) :=
  VerbAlternation.namedRun (special s .gargya 'a') ||
  VerbAlternation.namedRun (special s .galava 'a')

def vowels (s : Suffix) : List Char :=
  let overrides := (if ordinary s then ['I'] else []) ++
    (if alternative s then ['a'] else [])
  if overrides.isEmpty then
    if AugmentChoices.rudadiRun (shortSite s) then ['i'] else []
  else overrides

theorem override_iff (s : Suffix) :
    (ordinary s = true ↔ VerbAlternation.Single s) ∧
    (alternative s = true ↔ VerbAlternation.Single s) := by
  simp [ordinary,alternative,VerbAlternation.exactRud.iff_spec,
    VerbAlternation.exactNamed.iff_spec,VerbAlternation.Rud,VerbAlternation.Named,
    VerbAlternation.RudGroup,VerbAlternation.Adds,special]

theorem short_available (a : Address) (b : B062.Sounds) (e : WeakGrade.Ending a b) :
    AugmentChoices.rudadiRun (shortSite (affix a b)) = true := by
  rw [AugmentChoices.exactRudadi.iff_spec,(WeakGrade.ending_iff _ _).mp e]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;>
    exact ⟨⟨rfl,rfl,by unfold AugmentChoices.Val; decide⟩,rfl,.inl rfl,rfl⟩

def Exceptional (a : Address) := a.tense = .imperfect ∧ a.slot.count = .one

def Permitted (a : Address) (c : Char) :=
  (Exceptional a ∧ (c = 'I' ∨ c = 'a')) ∨ (¬ Exceptional a ∧ c = 'i')

-- connects: Panini.Whole.WeakGrade | Panini.Certified.AugmentChoices | priority | The contracted singular and the retained or replaced longer endings still meet the val test for iṭ.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.VerbAlternation | priority | Only after final i loss leaves one consonant do īṭ and aṭ jointly exhaust the alternatives to the general short iṭ.
theorem priority (a : Address) (b : B062.Sounds) (h : WeakGrade.Ending a b) :
    vowels (affix a b) =
      if a.tense = .imperfect ∧ a.slot.count = .one then ['I','a'] else ['i'] := by
  have o := override_iff (affix a b)
  simp only [vowels,o.1,o.2,WeakGrade.single _ _ h,short_available a b h]
  split <;> rfl

def suffix (a : Address) := affix a a.body

theorem vowels_iff (a : Address) (c : Char) :
    c ∈ vowels (suffix a) ↔ Permitted a c := by
  rw [suffix,priority _ _ ((WeakGrade.ending_iff ..).mpr rfl)]
  unfold Permitted Exceptional
  split <;> simp_all

/-! The effective affix now begins with the selected vowel. The original
markers survive that insertion. Compute both the grade and the internal
s contact from the resulting suffix. -/

def attach (a : Address) (c : Char) : Suffix :=
  {suffix a with text := c :: (suffix a).text}

def past (a : Address) : StemChanges.Past :=
  ⟨if a.cell.mode == .lang then .lang else .other,.other,'r',['u','d'],
    (['a','r','u','d'],some 0)⟩

def onset (a : Address) : Text :=
  if StemChanges.addPast 'a' (past a) then ['a','r'] else ['r']

theorem onset_eq (a : Address) :
    onset a = if a.tense = .imperfect then ['a','r'] else ['r'] := by
  have legal : StemChanges.addPast 'a' (past a) = true ↔ a.tense = .imperfect := by
    rw [StemChanges.exactPast.iff_spec]
    rcases a with ⟨t,k⟩
    cases t <;> simp [past,WeakGrade.Address.cell,StemChanges.AddPast,StemChanges.PastDomain]
  simp only [onset,legal]

def site (a : Address) (c : Char) : VerbAlternation.Site :=
  {left := onset a,trial := 'u',right := ['d'],a := attach a c,out := onset a ++ ['o','d']}

-- connects: Panini.Whole.WeakGrade | Panini.Certified.VerbAlternation | strong_iff | Insertion preserves the original non-pit ṅit of a dual, preventing the strong rod even with a vocalic onset.
theorem strong_iff (a : Address) (c : Char) :
    VerbAlternation.internalRun (site a c) = true ↔ a.slot.count = .one := by
  have light : VerbAlternation.Light (site a c) :=
    .intro (.inr (.inl rfl)) ⟨'d',by decide,rfl⟩
  have grade : VerbAlternation.Graded (site a c) :=
    ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  have cls : (affix a a.body).cls = .sarva := by simp [affix,sarva]
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal,
    or_iff_left_of_imp (fun _ => light),and_iff_left grade,and_iff_left light]
  change VerbAlternation.Free (attach a c) ↔ _
  simp only [VerbAlternation.Free,VerbAlternation.Verbal,attach,cls,suffix,WeakGrade.marks]
  cases a.slot.count <;> simp

def stem (a : Address) (c : Char) : Text :=
  if VerbAlternation.internalRun (site a c) then (site a c).out else onset a ++ ['u','d']

def sSite (s : Suffix) : SibilantLimits.Source :=
  let l := (s.text.take 1).map VerbIt.readLetter
  let r := (s.text.drop 2).map VerbIt.readLetter
  {inAffix := s.tin,
   site := {before := l,focus := VerbIt.readLetter (s.text[1]?.getD '?'),after := r,
            padaFinal := r.isEmpty,out := l ++ Retroflexion.lit .«ṣ» :: r}}

def InternalS (a : Address) :=
  a.tense = .present ∧ a.slot.row = .second ∧ a.slot.count = .one

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.SibilantLimits | retro_iff | Short iṭ creates the iṇ trigger before internal s of si. The equally adjacent s left by imperfect i loss is final even after īṭ.
theorem retro_iff (a : Address) (c : Char) (h : c ∈ vowels (suffix a)) :
    SibilantLimits.suffixS (sSite (attach a c)) = true ↔ InternalS a := by
  have p := (vowels_iff a c).mp h
  rw [SibilantLimits.exactSuffixS.iff_spec,SibilantLimits.SuffixSSpec]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;>
    simp [Permitted,Exceptional] at p <;>
    first | subst c | rcases p with rfl | rfl
  all_goals
    simp only [InternalS,Retroflexion.Input,← SibilantLimits.triggered_iff,
      Retroflexion.Result]
    decide

def right (s : Suffix) : Text :=
  if SibilantLimits.suffixS (sSite s) then s.text.set 1 'z' else s.text

def print (text : Text) := (Phonemes.slpToIAST? (String.mk text)).map FinalLoss.pause

def finish (a : Address) (c : Char) :=
  print (stem a c ++ right (attach a c))

/-- Independent of the insertion and grade procedures. Take the licensed
ending, read number and tense to give the left part, and read the
personal address for the sole internal ṣ. Require a real pausal spelling. -/
def spelled (a : Address) (b : B062.Sounds) (c : Char) :=
  (if a.tense = .imperfect then ['a'] else []) ++
  (if a.slot.count = .one then "rod".toList else "rud".toList) ++
  (c :: (if a.tense = .present ∧ a.slot.row = .second ∧ a.slot.count = .one
    then (b.map WeakGrade.code).set 0 'z' else b.map WeakGrade.code))

def Spelling (a : Address) (c : Char) (w : String) :=
  ∃ b u, WeakGrade.Ending a b ∧
    Phonemes.slpToIAST? (String.mk (spelled a b c)) = some u ∧ FinalLoss.Paused u w

theorem spelling_iff (a : Address) (c : Char) (w : String) :
    Spelling a c w ↔ print (spelled a a.body c) = some w := by
  simp only [Spelling,WeakGrade.ending_iff,FinalLoss.pause_iff,print,
    Option.map_eq_some',exists_and_left,exists_eq_left]
  simp [eq_comm]

theorem finish_eq (a : Address) (c : Char) (h : c ∈ vowels (suffix a)) :
    finish a c = print (spelled a a.body c) := by
  simp only [finish,stem,strong_iff,site,onset_eq,right,retro_iff a c h,
    InternalS,spelled]
  congr 1
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;> rfl

theorem printable (a : Address) (c : Char) (p : Permitted a c) :
    ∃ w, Spelling a c w := by
  simp only [spelling_iff,← Option.isSome_iff_exists]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;>
    simp [Permitted,Exceptional] at p <;>
    first | subst c | rcases p with rfl | rfl
  all_goals rfl

def close (a : Address) : List (Char × String) :=
  (vowels (suffix a)).filterMap fun c => (finish a c).map fun w => (c,w)

def Output (a : Address) (c : Char) (w : String) := Permitted a c ∧ Spelling a c w

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.FinalLoss | close_iff | The same single-consonant branch that selects īṭ or aṭ exposes final s to ru and visarga, with inherited grade determined before pause.
theorem close_iff (a : Address) (c : Char) (w : String) :
    (c,w) ∈ close a ↔ Output a c w := by
  simp only [close,List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq,Output]
  constructor
  · rintro ⟨v,h,u,z,rfl,rfl⟩
    rw [finish_eq _ _ h] at z
    exact ⟨(vowels_iff ..).mp h,(spelling_iff ..).mpr z⟩
  · rintro ⟨p,s⟩
    have h := (vowels_iff ..).mpr p
    exact ⟨c,h,w,(finish_eq _ _ h).trans ((spelling_iff ..).mp s),rfl,rfl⟩

def closing : Pass Address Char String where
  accepts _ := True
  allows := Output
  run := close
  checked := close_iff
  progress a := by
    refine ⟨fun _ => ?_,fun _ => trivial⟩
    obtain ⟨c,p⟩ : ∃ c, Permitted a c := by
      by_cases h : Exceptional a
      · exact ⟨'I',.inl ⟨h,.inl rfl⟩⟩
      · exact ⟨'i',.inr ⟨h,rfl⟩⟩
    obtain ⟨w,s⟩ := printable a c p
    exact ⟨c,w,p,s⟩

theorem feeds : opening.Feeds closing := fun _ _ _ _ => trivial

def grammar := opening.chain closing feeds
def run (x : Input) := grammar.outputs x

def Reading (x : Input) (w : String) :=
  Clear x ∧ ∃ k c, Agrees x k ∧ Permitted ⟨x.tense,k⟩ c ∧ Spelling ⟨x.tense,k⟩ c w

-- connects: Panini.Whole.Agreement | Panini.Certified.AugmentChoices | sound_complete | The counted controller determines the actual ending that survives śap loss and competes for the rudādi augment on the way to a pausal word.
-- connects: Panini.Certified.StemChanges | Panini.Certified.SibilantLimits | sound_complete | A single laṅ history adds initial a and makes the s of sip final, preventing the internal ṣ seen in the present.
theorem sound_complete (x : Input) (w : String) : w ∈ run x ↔ Reading x w := by
  rw [run,Pass.realizes]
  change (∃ p : Slot × Address × Char, Ready x p.1 p.2.1 ∧ Output p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨k,a,c⟩,⟨ok,g,e⟩,z⟩
    change a = ⟨x.tense,k⟩ at e
    subst a
    exact ⟨ok,k,c,g,z⟩
  · rintro ⟨ok,k,c,g,z⟩
    exact ⟨⟨k,⟨x.tense,k⟩,c⟩,⟨ok,g,rfl⟩,z⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ run x := by
  simp only [run,Pass.realizes]
  exact (grammar.progress x).trans exists_comm

private theorem visible (a : Address) (c : Char) (p : Permitted a c) :
    Spelling a c "rodiṣi" ↔ InternalS a := by
  rw [spelling_iff]
  rcases a with ⟨t,⟨r,n⟩⟩
  cases t <;> cases r <;> cases n <;>
    simp [Permitted,Exceptional] at p <;>
    first | subst c | rcases p with rfl | rfl
  all_goals unfold InternalS; decide

/-- Read back the *controller* from the word. An unrelated pronoun in
the scene cannot supply the internal s, even when the count is one. -/
theorem readback (x : Input) :
    "rodiṣi" ∈ run x ↔ Clear x ∧ x.tense = .present ∧
      B018.agree x.actor.id x.associate = .madhyama ∧ x.actor.count = 1 := by
  have agree : Agrees x ⟨.second,.one⟩ ↔
      B018.agree x.actor.id x.associate = .madhyama ∧ x.actor.count = 1 := by
    rw [Agrees,Agreement.controls,Personal.controller_iff]
    change ((B018.Person.madhyama = B018.agree x.actor.id x.associate ∧
      x.actor.count = 1) ∧ _ = _) ↔ _
    exact ⟨fun h => ⟨h.1.1.symm,h.1.2⟩,fun h => ⟨⟨h.1.symm,h.2⟩,rfl⟩⟩
  rw [sound_complete]
  constructor
  · rintro ⟨ok,⟨r,n⟩,c,g,p,s⟩
    obtain ⟨t,hr,hn⟩ := (visible _ _ p).mp s
    change r = .second at hr
    change n = .one at hn
    subst r n
    exact ⟨ok,t,agree.mp g⟩
  · rintro ⟨ok,t,g⟩
    have p : Permitted ⟨x.tense,⟨.second,.one⟩⟩ 'i' := by simp [Permitted,Exceptional,t]
    exact ⟨ok,⟨.second,.one⟩,'i',agree.mpr g,p,(visible _ _ p).mpr ⟨t,rfl,rfl⟩⟩

/-- Every permitted augmentation of every opened cell has an output. -/
theorem continues {x : Input} {k : Slot} {a : Address} {c : Char}
    (h : (k,a) ∈ prepare x) (v : c ∈ vowels (suffix a)) :
    ∃ w, ((k,a,c),w) ∈ grammar.run x := by
  have p := (vowels_iff ..).mp v
  obtain ⟨w,s⟩ := printable _ _ p
  exact ⟨w,(grammar.checked ..).mpr ⟨(prepare_iff ..).mp h,p,s⟩⟩

/-- A single optional address, at most two augment choices and one
bounded transliteration per choice. The composition has no recursion. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  have l (a : Address) : (closing.outputs a).length ≤ 2 := by
    change ((close a).map Prod.snd).length ≤ 2
    rw [List.length_map,close]
    apply Nat.le_trans (List.length_filterMap_le _ _)
    rw [suffix,priority _ _ ((WeakGrade.ending_iff ..).mpr rfl)]
    split <;> decide
  rw [run,grammar,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap closing.outputs).length ≤ 2
  unfold prepare
  cases pick x with
  | none => simp
  | some k =>
    by_cases h : exposed x ⟨x.tense,k⟩ = true
    · simpa [h] using l ⟨x.tense,k⟩
    · simp [h]

private def sample (t : WeakGrade.Tense) (n : Nat) (addressed := false) : Input :=
  {tense := t,actor := ⟨7,n⟩,
   associate := if addressed then some ⟨.yusmad,7,.spoken⟩ else none}

theorem witnesses :
    run (sample .present 1) = ["roditi"] ∧
    run (sample .present 1 true) = ["rodiṣi"] ∧
    run (sample .present 2) = ["ruditaḥ"] ∧
    run (sample .present 2 true) = ["rudithaḥ"] ∧
    run (sample .imperfect 1) = ["arodīt","arodat"] ∧
    run (sample .imperfect 1 true) = ["arodīḥ","arodaḥ"] ∧
    run (sample .imperfect 2) = ["aruditām"] ∧
    run (sample .imperfect 2 true) = ["aruditam"] := by decide

theorem controls :
    "arodit" ∉ run (sample .imperfect 1) ∧
    "arodīṣ" ∉ run (sample .imperfect 1 true) ∧
    "rodisi" ∉ run (sample .present 1 true) ∧
    "roditaḥ" ∉ run (sample .present 2) ∧
    "arudītām" ∉ run (sample .imperfect 2) ∧
    run {sample .present 1 with gana := .bhu} = [] ∧
    run {sample .present 1 with current := some .sic} = [] ∧
    run (sample .present 3) = [] ∧
    run {sample .present 1 with associate := some ⟨.asmad,7,.spoken⟩} = [] := by decide

end Panini.Whole.RudAugment
