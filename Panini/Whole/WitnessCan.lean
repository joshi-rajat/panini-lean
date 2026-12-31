import Panini.Whole.StudyStem
import Panini.Whole.AoristStem
import Panini.Whole.CopyStem
import Panini.Derivation.SecondaryRoots
import Panini.Certified.RootFormation
import Panini.Certified.AugmentChoices
import Panini.Certified.InitialGrade
import Panini.Certified.RootDoubling

/-!
# Two histories of kam 'desire' under agentive caṅ

Unprefixed, ordinary middle, third singular. The caller supplies an analysed
lexeme, use, subject count, slot, calendar and indexed words. As in PastContext
we project the luṅ reading of direct past narration or a prohibition. The
middle series is supplied for both histories (ṅ of ṇiṅ or anudātta marker
of the simple entry). No inference of voice, Vedic options, other persons,
causation, accent, preverb or external junction. A rejection is local to
this reading. Only the two augmented forms below are claimed as citations.

* Kāśikā and Bālamanoramā on the ṇiṅ of kam, and the optional **formation**
  in an intended ārdhadhātuka environment (Nyāsa). We take this environment
  from the prospective luṅ stem sign, before replacement.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.30.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.31.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
* Kāśikā at 3.1.48 calls caṅ an exception to sic and adds kam by
  upasaṃkhyāna when ṇiṅ was never taken. This supplement is separate from
  PastStems.exactCan. It gives acakamata beside acīkamata with ṇiṅ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.48.htm
* Kāśikā at 6.1.11 orders ṇi loss, shortening and doubling. Nyāsa at
  6.4.51 includes ṇiṅ. The lost ṇi continues to condition 7.4.1.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.11.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.1.htm
* Kāśikā excludes simple acakamata from **both** san-like change and
  lengthening. Bālamanoramā gives the ki → kī and palatalization analysis.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.93.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.94.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm

SecondaryRoots.raw_eq supplies the earlier kam / kāmi contrast. Its
present and luṭ branches do not take this path. AoristFormation handles
other lexical entries. Here both routes have the *same* host and reduced
copy before the two additional tests. Only history recovers the difference.
-/

namespace Panini.Whole.WitnessCan

open Certified Derivation Batch
open B126 (Form Phone)

structure Input where
  root : RootFormation.Entry
  sense : RootFormation.Use
  time : Tense.Calendar
  event : Nat
  words : List PastContext.Token := []
  count : Nat := 1
  role : PastStems.Use := .agent
  current : Option PastStems.Marker := none

inductive History where
  | extended | simple
  deriving DecidableEq

structure Frame where
  path : History
  sign : PastStems.Marker
  blocked : Bool
  deriving DecidableEq

def Linked (i : Input) := ∃ l r, i.words = l ++ PastContext.Token.mang i.event :: r

def Occasion (i : Input) := Linked i ∨ (Tense.Past i.time ∧ ¬ Tense.Earlier i.time)

def Domain (i : Input) :=
  i.root = .kam ∧ i.sense = .desire ∧ i.count = 1 ∧
  i.role = .agent ∧ i.current = none ∧ Occasion i

/-- At this point only date and indexed words are queried. The actual
host for the augment is delivered by the copy pass below. -/
def scene (i : Input) : PastContext.Input :=
  ⟨i.event,i.words,i.time,fun _ => ⟨.p .k,[.p .a,.p .m]⟩⟩

def isAorist (i : Input) := (PastContext.select (scene i)).contains .aorist

theorem tense_iff (i : Input) : isAorist i = true ↔ Occasion i := by
  rw [isAorist,List.contains_iff_mem,PastContext.select_iff]
  rfl

def secondary (marks : List Char) :=
  Absolutives.assigns
    {basis := .dhatoh,personal := none,markers := marks,out := [.ardhadhatuka]}
    .ardhadhatuka

theorem secondary_iff (marks : List Char) : secondary marks = true ↔ 'ś' ∉ marks := by
  rw [secondary,Absolutives.exactRemainder.iff_spec]
  simp [Absolutives.RemainderSpec]

def selection (i : Input) : RootFormation.Selection :=
  ⟨i.root,i.sense,secondary ['c']⟩

def ext : History → RootFormation.Extension
  | .extended => .affixed .nin
  | .simple => .bare

def offers (i : Input) (h : History) : Bool :=
  RootFormation.run (RootFormation.choose .nin) ⟨selection i,.affixed .nin⟩ &&
  RootFormation.run RootFormation.alternativesBefore ⟨selection i,ext h⟩

theorem offers_iff (i : Input) (h : History) :
    offers i h = true ↔ i.root = .kam ∧ i.sense = .desire := by
  rw [offers,Bool.and_eq_true,RootFormation.exactKam.iff_spec,
    RootFormation.exactOmission.iff_spec]
  constructor
  · exact fun k => k.1.1
  · intro k
    refine ⟨⟨k,rfl⟩,(secondary_iff ['c']).mpr (by decide),.inr (.inr ⟨k,?_⟩)⟩
    cases h
    · exact .inl rfl
    · exact .inr rfl

def key : History → PastStems.Base
  | .extended => .nin "kam"
  | .simple => .lex "kam"

def vacant (i : Input) (h : History) : PastStems.Input :=
  {root := key h,meaning := i.role,current := i.current,
   next := if isAorist i then .lung .middle .third .sg else .other "outside"}

def enters (i : Input) (h : History) :=
  offers i h && i.count == 1 && i.role == .agent &&
    PastStems.run PastStems.cli (PastStems.trial (vacant i h) .cli)

theorem enters_iff (i : Input) (h : History) : enters i h = true ↔ Domain i := by
  have g : PastStems.Gives (PastStems.trial (vacant i h) .cli) .cli :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [enters,Bool.and_eq_true,PastStems.exactCli.iff_spec,PastStems.Cli,and_iff_left g]
  simp only [Bool.and_eq_true,beq_iff_eq,offers_iff,Domain,← tense_iff]
  cases t : isAorist i <;> simp [PastStems.Lung,PastStems.trial,vacant,t,and_assoc,and_comm,
    and_left_comm]

def placed (i : Input) (h : History) :=
  AoristStem.install (vacant i h) (PastStems.trial (vacant i h) .cli).out

def general (x : PastStems.Input) :=
  PastStems.run PastStems.can (PastStems.trial x .can)

def supplement (x : PastStems.Input) :=
  PastStems.activeCli x && x.root == .lex "kam"

/-- Inspect the ordinary sigmatic proposal, then resolve the exception
on the same occupied slot. This is only a competition for these entries. -/
def winner (x : PastStems.Input) : Option PastStems.Marker :=
  if PastStems.run PastStems.sic (PastStems.trial x .sic) then
    if general x || supplement x then some .can else some .sic
  else none

theorem grounds (i : Input) (h : History) (d : Domain i) :
    PastStems.run PastStems.sic (PastStems.trial (placed i h) .sic) = true ∧
    (general (placed i h) = true ↔ h = .extended) ∧
    (supplement (placed i h) = true ↔ h = .simple) := by
  let x := placed i h
  have r : PastStems.Replacing x := by
    refine ⟨⟨.middle,.third,.sg,?_⟩,rfl⟩
    change (vacant i h).next = _
    exact if_pos ((tense_iff i).mpr d.2.2.2.2.2)
  have a : PastStems.AgentCli x := ⟨r,.inl d.2.2.2.1⟩
  have e : (PastStems.trial x .can).x.root = key h := rfl
  have c : PastStems.Gives (PastStems.trial x .can) .can :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  refine ⟨(PastStems.exactSic.iff_spec _).mpr
    ⟨r,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩,?_,?_⟩
  · change general x = true ↔ _
    rw [general,PastStems.exactCan.iff_spec,PastStems.Can,and_iff_left c,
      and_iff_right (show PastStems.AgentCli (PastStems.trial x .can).x from a),e]
    cases h <;> simp [PastStems.NiStem,key] <;> decide
  · change supplement x = true ↔ _
    rw [supplement,Bool.and_eq_true,PastStems.activeCli_iff,and_iff_right a,beq_iff_eq]
    change key h = _ ↔ _
    cases h <;> simp [key]

-- connects: Panini.Certified.RootFormation | Panini.Certified.PastStems | priority | An omitted ṇiṅ cannot invoke the regular grant. Only the supplement displaces sic on that route.
theorem priority (i : Input) (h : History) (ok : enters i h = true) :
    winner (placed i h) = some .can := by
  obtain ⟨s,g,k⟩ := grounds i h ((enters_iff ..).mp ok)
  rw [winner,if_pos s,if_pos]
  rw [Bool.or_eq_true,g,k]
  cases h <;> simp

def scheduled (i : Input) (h : History) : Frame :=
  ⟨h,.can,PastContext.prohibit (scene i)⟩

def send (i : Input) (h : History) : Option (History × Frame) :=
  if enters i h then
    (winner (placed i h)).map fun m => (h,⟨h,m,PastContext.prohibit (scene i)⟩)
  else none

def starts (i : Input) := [History.extended,.simple].filterMap (send i)

theorem starts_eq (i : Input) (d : Domain i) :
    starts i = [(.extended,scheduled i .extended),(.simple,scheduled i .simple)] := by
  have ok h := (enters_iff i h).mpr d
  have one h : send i h = some (h,scheduled i h) := by
    rw [send,if_pos (ok h),priority _ _ (ok h)]
    rfl
  simp [starts,one]

theorem rejects (i : Input) (d : ¬ Domain i) : starts i = [] := by
  have no h : send i h = none := if_neg (mt (enters_iff i h).mp d)
  simp [starts,no]

def Begins (i : Input) (h : History) (f : Frame) :=
  Domain i ∧ f.path = h ∧ f.sign = .can ∧ (f.blocked = true ↔ Linked i)

theorem begins_iff (i : Input) (h : History) (f : Frame) :
    (h,f) ∈ starts i ↔ Begins i h f := by
  have k : PastContext.prohibit (scene i) = true ↔ Linked i := PastContext.prohibit_iff _
  by_cases d : Domain i
  · rw [starts_eq i d,Begins,and_iff_right d,← k]
    rcases f with ⟨p,m,b⟩
    have e : (b = true ↔ PastContext.prohibit (scene i) = true) ↔
        b = PastContext.prohibit (scene i) := by
      cases b <;> cases PastContext.prohibit (scene i) <;> decide
    cases h <;> simp [scheduled,e]
  · simp [rejects i d,Begins,d]

def opening : Pass Input History Frame where
  accepts := Domain
  allows := Begins
  run := starts
  checked := begins_iff
  progress := by
    intro i
    constructor
    · intro d
      exact ⟨.extended,scheduled i .extended,d,rfl,rfl,PastContext.prohibit_iff _⟩
    · exact fun ⟨_,_,k⟩ => k.1

/-! ## Which base reaches the copy pass?

The audible portion of caṅ is a. As a non-śit sign under dhātoḥ it is
secondary. Its vowel onset defeats the val condition on ordinary iṭ.
Only the route with an attached ṇi ever supplies an i for 6.4.51. -/

def itSite : AugmentChoices.Query :=
  {root := "kAmi",onset := 'a',out := ['i','a'],markers := ['c','N'],
   category := if secondary ['c','ṅ'] then .ardha else .other}

def loss (b : List Char) : StemChanges.NiSite :=
  {before := b,source := .nin,out := b,
   following :=
     {tag := .other,sounds := [itSite.onset],marks := itSite.markers,
      secondary := secondary ['c','ṅ'],it := AugmentChoices.defaultRun itSite}}

def strip (b : List Char) :=
  if StemChanges.niRun
      (fun q => !q.following.it && ![StemChanges.Tag.kta,.ktavatu].contains q.following.tag)
      [[]] (loss b) then (loss b).out else b ++ ['i']

theorem loss_eq (b : List Char) : strip b = b := by
  have a : secondary ['c','ṅ'] = true := (secondary_iff _).mpr (by decide)
  have n : AugmentChoices.defaultRun itSite = false := by
    rw [Bool.eq_false_iff,Ne,AugmentChoices.exactDefault.iff_spec]
    exact fun t => (by unfold AugmentChoices.Val; decide : ¬ AugmentChoices.Val 'a') t.1.2.2
  have e : StemChanges.PlainNi (loss b) :=
    ⟨⟨a,.inr rfl⟩,n,by simp [StemChanges.Nistha,loss],rfl⟩
  exact if_pos ((StemChanges.exactNi.iff_spec _).mpr e)

def residual : History → Option (List Char)
  | .simple => SecondaryRoots.raw .kam SecondaryRoots.Root.kam.bare
  | .extended => do
    let xs ← SecondaryRoots.raw .kam SecondaryRoots.Root.kam.full
    guard (xs.getLast? == some 'i')
    return strip xs.dropLast

-- connects: Panini.Derivation.SecondaryRoots | Panini.Certified.StemChanges | residual_eq | The actual kāmi has i to lose before the new vowel-initial sign, leaving the long penult intact at this step.
theorem residual_eq (h : History) :
    residual h = some (if h = .extended then ['k','A','m'] else ['k','a','m']) := by
  cases h with
  | simple => exact (SecondaryRoots.raw_eq .kam).1
  | extended =>
    rw [residual,(SecondaryRoots.raw_eq .kam).2.1]
    change some (strip ['k','A','m']) = _
    rw [loss_eq]
    rfl

def context (h : History) (xs : List Char) : InitialGrade.Aorist :=
  {entry := .root "kam",
   stem := ⟨xs.take 1,if xs[1]? == some 'A' then .aa else .a,xs.drop 2⟩,
   chain := if h = .extended then [.ni,.cang] else [.cang]}

def trim (h : History) (xs : List Char) :=
  let x := context h xs
  let y := InitialGrade.spell x.stem [InitialGrade.brief x.stem.v]
  if InitialGrade.shorten ⟨x,y⟩ then y else xs

theorem trim_eq (h : History) (xs : List Char) (size : xs.length = 3) :
    trim h xs = if h = .extended then xs.take 1 ++ 'a' :: xs.drop 2 else xs := by
  let x := context h xs
  let y := InitialGrade.spell x.stem [InitialGrade.brief x.stem.v]
  have ok : InitialGrade.shorten ⟨x,y⟩ = true ↔ h = .extended := by
    rw [InitialGrade.exactShorten.iff_spec,InitialGrade.Shorten,
      and_iff_left ((InitialGrade.reduced_iff x.stem y).mp rfl)]
    have e : ∃ a, x.stem.right = [a] := by
      apply List.length_eq_one_iff.mp
      simp [x,context,size]
    rw [InitialGrade.AtCang,and_iff_right e]
    cases h <;> simp [x,context]
  change (if InitialGrade.shorten ⟨x,y⟩ then y else xs) = _
  simp only [ok]
  by_cases k : h = .extended
  · rw [if_pos k,if_pos k]
    unfold y x context
    simp only [InitialGrade.spell,List.append_assoc]
    split <;> rfl
  · rw [if_neg k,if_neg k]

def kam : B123.Host := .one ⟨[.k],.a,[.m]⟩

def asHost : List Char → Option B123.Host
  | ['k','a','m'] => some kam
  | ['k','A','m'] => some (.one ⟨[.k],.aa,[.m]⟩)
  | _ => none

def host (h : History) :=
  (residual h).bind fun xs => asHost (trim h xs)

theorem host_eq (h : History) : host h = some kam := by
  rw [host,residual_eq,Option.some_bind,trim_eq _ _ (by split <;> rfl)]
  cases h <;> rfl

abbrev Copy := CopyStem.Trace × Form

def trigger (s : PastStems.Marker) : CopyStem.Context :=
  {outside := if s = .can then .cang else .other}

def copies (f : Frame) : List Copy :=
  (host f.path).toList.flatMap fun b => CopyStem.pipeline.run (trigger f.sign,.root 0 b)

def common : Copy := CopyStem.witness (trigger .can) kam

-- connects: Panini.Certified.InitialGrade | Panini.Whole.CopyStem | copies_eq | After shortening only the earlier long input, the two lexical routes now coincide even in the selected interval and its reduced first copy.
theorem copies_eq (f : Frame) :
    copies f = if f.sign = .can then [common] else [] := by
  rw [copies,host_eq]
  change CopyStem.pipeline.run (trigger f.sign,.root 0 kam) ++ [] = _
  rw [List.append_nil]
  by_cases e : f.sign = .can
  · rw [if_pos e,e]
    exact CopyStem.progress _ _ _ (.inr ⟨rfl,.inr (.inr rfl)⟩)
  · rw [if_neg e,CopyStem.rejects]
    intro k
    have a := k.1
    simp [CopyStem.Licensed,trigger,e] at a

/-! ## Transfer and length are separate decisions

The reduced abhyāsa is read from the trace. Its actual length determines
the boundary in the rendered text, so the weight checks receive precisely
the sounds of the second occurrence. -/

def left (z : Copy) := z.1.2.2.2
def right (z : Copy) := z.2.drop (left z).length

def ka : Form := [.p .k,.p .a]
def ki : Form := [.p .k,.p .i]
def kii : Form := [.p .k,.ii]
def radical : Form := [.p .k,.p .a,.p .m]

theorem split_common : left common = ka ∧ right common = radical := ⟨rfl,rfl⟩

def origin : History → RepeatedBase.Trigger
  | .extended => .niCan
  | .simple => .can

def stage (h : History) (b prev next : Form) : RootDoubling.Stage :=
  {current := {trigger := origin h,root := "kam",form := prev,base := b,out := next},
   losses := if h = .extended then [.ni] else []}

theorem domain_iff (h : History) (b u v : Form) :
    RootDoubling.Domain (stage h b u v) ↔ h = .extended ∧ RootDoubling.Light b := by
  cases h <;> simp [RootDoubling.Domain,stage,origin]

theorem transfer_iff (h : History) (b : Form) :
    RootDoubling.transfer (stage h b ka ki) = true ↔
    h = .extended ∧ RootDoubling.Light b := by
  rw [RootDoubling.exactTransfer.iff_spec,RootDoubling.Transferred,domain_iff]
  exact and_iff_left (.inl ⟨rfl,[.p .k],rfl,rfl⟩)

theorem long_iff (h : History) (b : Form) (p q : Phone)
    (short : p.short = true) (mate : RootDoubling.LongForm p q) :
    RootDoubling.longCopy (stage h b [.p .k,p] [.p .k,q]) = true ↔
    h = .extended ∧ RootDoubling.Light b ∧ ¬RootDoubling.Cluster b := by
  rw [RootDoubling.exactLongCopy.iff_spec,RootDoubling.LongCopy,domain_iff]
  exact ⟨fun ⟨⟨e,l⟩,c,_⟩ => ⟨e,l,c⟩,
    fun ⟨e,l,c⟩ => ⟨⟨e,l⟩,c,[.p .k],p,q,rfl,short,mate,rfl⟩⟩

def changeVowel (h : History) (b u : Form) :=
  let v := u.dropLast ++ [.p .i]
  if RootDoubling.transfer (stage h b u v) then v else u

def stretch (h : History) (b u : Form) :=
  match u.getLast? >>= RootDoubling.stretch with
  | none => u
  | some t =>
    let v := u.dropLast ++ [t]
    if RootDoubling.longCopy (stage h b u v) then v else u

def palatal (h : History) : Form → Form
  | [] => []
  | x :: xs =>
    let y := Phone.p .c :: xs
    if RepeatedBase.toPalatal
        {trigger := origin h,root := "kam",focus := x,rest := xs,out := y} then y else x :: xs

theorem palatal_eq (h : History) (xs : Form) :
    palatal h (.p .k :: xs) = .p .c :: xs := by
  have ok : RepeatedBase.InScope (origin h) := by
    cases h <;> simp [RepeatedBase.InScope,origin]
  rw [palatal,if_pos]
  exact (RepeatedBase.exactPalatal.iff_spec _).mpr
    ⟨ok,.p .c,.inl ⟨rfl,rfl⟩,rfl⟩

def edited (h : History) (z : Copy) :=
  let b := right z
  palatal h (stretch h b (changeVowel h b (left z))) ++ b

theorem light : RootDoubling.Light radical :=
  (RootDoubling.light_iff _).mp rfl

theorem single : ¬ RootDoubling.Cluster radical :=
  mt (RootDoubling.cluster_iff _).mpr (by decide)

theorem shift (h : History) :
    changeVowel h radical ka = if h = .extended then ki else ka := by
  change (if RootDoubling.transfer (stage h radical ka ki) then ki else ka) = _
  simp only [transfer_iff,and_iff_left light]

theorem quantity (h : History) :
    stretch h radical (changeVowel h radical ka) =
      if h = .extended then kii else ka := by
  rw [shift]
  cases h with
  | extended =>
    change (if RootDoubling.longCopy (stage .extended radical ki kii) then kii else ki) = kii
    exact if_pos ((long_iff _ _ (.p .i) .ii rfl
      ((RootDoubling.stretch_iff ..).mp rfl)).mpr ⟨rfl,light,single⟩)
  | simple =>
    change (if RootDoubling.longCopy (stage .simple radical ka [.p .k,.aa])
      then [.p .k,.aa] else ka) = ka
    exact if_neg (mt (long_iff _ _ (.p .a) .aa rfl
      ((RootDoubling.stretch_iff ..).mp rfl)).mp (fun k => by cases k.1))

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.RootDoubling | edited_eq | Both routes give ka plus kam. Only the lost ṇi history licenses ka to ki and independent lengthening, before the copy's palatal onset.
theorem edited_eq (h : History) :
    edited h common = [.p .c,if h = .extended then .ii else .p .a] ++ radical := by
  simp only [edited,split_common.1,split_common.2,quantity]
  cases h <;> simp [kii,ka,palatal_eq]

/-! ## Inflection, augment and the two complete histories

StudyStem.tail is used only in the singular, whose ordinary ta has no
jha adjustment. We attach the audible a of caṅ in front of that ta.
PastContext then operates on the actual new onset after palatalization. -/

def assemble (blocked : Bool) : Form → Option String
  | [] => none
  | p :: ps => (StudyStem.tail (p :: ps ++ [.p .a]) .eka).bind fun ending =>
    let w : PastContext.Host := ⟨p,ps ++ [.p .a] ++ ending⟩
    (PastContext.edit ⟨.aorist,w,blocked⟩).map fun m =>
      Integration.Nasal.spell ((PastContext.raw w m).1.map Grammar.Phonemes.from126)

def word (h : History) (blocked : Bool) :=
  (if blocked then "" else "a") ++ (if h = .extended then "cī" else "ca") ++ "kamata"

theorem assemble_eq (h : History) (blocked : Bool) :
    assemble blocked (edited h common) = some (word h blocked) := by
  simp only [edited_eq,List.cons_append,assemble,StudyStem.tail_eq,Option.some_bind,
    PastContext.edit_eq]
  cases h <;> cases blocked <;> rfl

def closeRun (f : Frame) : List (Copy × String) :=
  (copies f).filterMap fun z => (assemble f.blocked (edited f.path z)).map (z,·)

theorem close_eq (f : Frame) :
    closeRun f = if f.sign = .can then [(common,word f.path f.blocked)] else [] := by
  rw [closeRun,copies_eq]
  split <;> simp [assemble_eq]

def Closes (f : Frame) (z : Copy) (s : String) :=
  f.sign = .can ∧ CopyStem.Derivation (trigger .can,.root 0 kam) z.1 z.2 ∧
    s = word f.path f.blocked

theorem common_iff (z : Copy) :
    CopyStem.Derivation (trigger .can,.root 0 kam) z.1 z.2 ↔ z = common := by
  rw [← CopyStem.sound_complete,
    CopyStem.progress _ _ _ (.inr ⟨rfl,.inr (.inr rfl)⟩),List.mem_singleton]
  rfl

theorem closes_iff (f : Frame) (z : Copy) (s : String) :
    (z,s) ∈ closeRun f ↔ Closes f z s := by
  by_cases e : f.sign = .can <;> simp [Closes,common_iff,close_eq,e]

def closing : Pass Frame Copy String where
  accepts f := f.sign = .can
  allows := Closes
  run := closeRun
  checked := closes_iff
  progress := by
    intro f
    simp [Closes,common_iff]

theorem feeds : opening.Feeds closing :=
  fun _ _ _ k => k.2.2.1

def grammar := opening.chain closing feeds

theorem trace_iff (i : Input) (h : History) (f : Frame) (z : Copy) (s : String) :
    ((h,f,z),s) ∈ grammar.run i ↔ Begins i h f ∧ Closes f z s :=
  grammar.checked _ _ _

theorem every_branch (i : Input) (d : Domain i) (h : History) :
    ∃ z s, ((h,scheduled i h,z),s) ∈ grammar.run i := by
  exact opening.continues closing feeds ((begins_iff ..).mpr
    ⟨d,rfl,rfl,PastContext.prohibit_iff _⟩)

theorem output_list (i : Input) (d : Domain i) :
    grammar.outputs i =
      [word .extended (PastContext.prohibit (scene i)),word .simple (PastContext.prohibit (scene i))] := by
  rw [grammar,Pass.outputs_chain]
  simp [Pass.outputs,opening,closing,starts_eq i d,close_eq,scheduled]

theorem progress (i : Input) : Domain i ↔ grammar.outputs i ≠ [] := by
  change grammar.accepts i ↔ _
  rw [grammar.productive]
  simp [Pass.outputs]

/-- The direct surface test mentions no marker, scan, copy stage or
intermediate representation. -/
def Reading (i : Input) (s : String) :=
  Domain i ∧ ((Linked i ∧ (s = "cīkamata" ∨ s = "cakamata")) ∨
    (¬ Linked i ∧ (s = "acīkamata" ∨ s = "acakamata")))

-- connects: Panini.Certified.PastStems | Panini.Whole.CopyStem | output_iff | The lexical competition installs caṅ by two different grounds and actually doubles the resulting host in each history.
-- connects: Panini.Certified.RootDoubling | Panini.Whole.PastContext | output_iff | The independent history of ṇi survives at the copy vowel in both the augmented and māṅ-linked realizations.
theorem output_iff (i : Input) (s : String) :
    s ∈ grammar.outputs i ↔ Reading i s := by
  by_cases d : Domain i
  · have k : PastContext.prohibit (scene i) = true ↔ Linked i := PastContext.prohibit_iff _
    rw [output_list i d,Reading,and_iff_right d,← k]
    cases PastContext.prohibit (scene i) <;> simp [word]
  · have e : grammar.outputs i = [] := Classical.byContradiction (mt (progress i).mpr d)
    simp [e,Reading,d]

/-- Total, acyclic passes. Only finite calendar and token scans and
fixed-size edits occur. Each of two starts has one continuation. -/
theorem bound (i : Input) :
    (grammar.run i).length ≤ 2 ∧ ((grammar.run i).length = 2 ↔ Domain i) := by
  have size : (grammar.outputs i).length = (grammar.run i).length := List.length_map _
  rw [← size]
  by_cases d : Domain i
  · simp [output_list i d,d]
  · have e : grammar.outputs i = [] := Classical.byContradiction (mt (progress i).mpr d)
    simp [e,d]

theorem recover (i : Input) (h k : History) (f g : Frame) (z w : Copy) (s : String)
    (u : ((h,f,z),s) ∈ grammar.run i) (v : ((k,g,w),s) ∈ grammar.run i) :
    h = k ∧ z = w := by
  obtain ⟨⟨_,hp,_,hb⟩,_,hz,hs⟩ := (trace_iff ..).mp u
  obtain ⟨⟨_,kp,_,kb⟩,_,kw,ks⟩ := (trace_iff ..).mp v
  have same : f.blocked = g.blocked := by
    apply Bool.eq_iff_iff.mpr
    exact hb.trans kb.symm
  have eq := hs.symm.trans ks
  rw [hp,kp,same] at eq
  refine ⟨?_,((common_iff _).mp hz).trans ((common_iff _).mp kw).symm⟩
  cases h <;> cases k <;> cases b : g.blocked <;> simp [word,b] at eq ⊢

private def today : Input :=
  {root := .kam,sense := .desire,event := 7,time := ⟨60,30,35,⟨42,some 1⟩,[]⟩}

private def old := {today with time := {today.time with first := ⟨20,some 2⟩}}

/-- Both are cited by Kāśikā 3.1.48. The two unaugmented words
in the next theorem are predictions. -/
theorem cited : grammar.outputs today = ["acīkamata","acakamata"] := by decide

theorem predictions :
    grammar.outputs {old with words := [.mang 7,.other]} = ["cīkamata","cakamata"] ∧
    grammar.outputs {old with words := [.mang 8,.other]} = [] ∧
    grammar.outputs {old with words := [.ma]} = [] := by decide

theorem controls :
    grammar.outputs {today with sense := .motion} = [] ∧
    grammar.outputs {today with root := .gupu} = [] ∧
    grammar.outputs {today with role := .object} = [] ∧
    grammar.outputs {today with current := some .sic} = [] ∧
    copies ⟨.simple,.sic,false⟩ = [] ∧
    "acikamata" ∉ grammar.outputs today ∧
    "acīkāmata" ∉ grammar.outputs today ∧
    "akakamata" ∉ grammar.outputs today := by
  rw [copies_eq,if_neg (by decide),cited]
  simp only [true_and,eq_self]
  decide

end Panini.Whole.WitnessCan
