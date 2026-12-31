import Panini.Whole.AoristStem
import Panini.Whole.StudyStem
import Panini.Whole.AccentIt
import Panini.Whole.NasalPlace
import Panini.Certified.Sandhi

/-!
# When does aglucat tell us what happened?

Ordinary, unprefixed third-person agent narration as in PastContext, with
no intervening particle or independent overriding licence. The caller
gives a calendar, agent count, one of five normalized simple seṭ entries
and the intended sense. We assume parasmaipada entitlement and select
only its singular luṅ cell. An unlisted pairing lies outside the study.
The calendar need not have only one interpretation. We do not supply
the sign, nasal loss, grade, iṭ, īṭ, surviving s or an inflected stem.

Kāśikā 3.1.58, entries from mrucu to gluñcu and closing discussion.
The first four pairs are amrucat/amrocīt, amlucat/amlocīt,
agrucat/agrocīt and aglucat/aglocīt. For the motion entry gluñc the
listed pair is agluñcat/agluñcīt. The Nyāsa also reasons from a reading
where the motion and theft entries share aglucat. Bālamanoramā explains
the absent guṇa and the loss between augments. Keep the two analyses
of nasal survival separate, never add an unrestricted third choice.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm

The Nyāsa on 8.2.28 explains the effect of 7.2.4. Follow the supplement
in Bālamanoramā there making sic deletion visible to contraction.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm

The internal n of glunc is written before the anusvāra and place steps.
The outer result is unaccented IAST as a list of characters. No external
sandhi, Vedic variants, māṅ, other endings, homonyms or caṅ. Work on śvi
in AoristFormation and the middle ciṇ pairs in AoristWitness is separate.
-/

namespace Panini.Whole.WitnessAn
open Certified Batch Grammar

abbrev Text := List Char

inductive Root where
  | mruc | mluc | gruc | gluc | glunc
  deriving DecidableEq

inductive Sense where
  | motion | theft
  deriving DecidableEq

inductive Reading where
  | regular | distinct
  deriving DecidableEq

def Root.onset : Root → Text
  | .mruc => ['m','r']
  | .mluc => ['m','l']
  | .gruc => ['g','r']
  | .gluc | .glunc => ['g','l']

def Root.nasal (r : Root) := r == .glunc

def Root.coda (r : Root) : List String := if r.nasal then ["n","c"] else ["c"]

def Root.key (r : Root) (s : Sense) :=
  String.mk r.onset ++ (if r.nasal then "uñcu." else "ucu.") ++
    (if s == .motion then "move" else "steal")

def Fits (r : Root) (s : Sense) :=
  (s = .motion ∧ (r = .mruc ∨ r = .mluc ∨ r = .glunc)) ∨
  (s = .theft ∧ (r = .gruc ∨ r = .gluc))

structure Input where
  root : Root
  sense : Sense
  reading : Reading
  time : Tense.Calendar
  agents : Nat := 1

def Occasion (x : Input) := Tense.Past x.time ∧ ¬ Tense.Earlier x.time ∧ x.agents = 1

def Domain (x : Input) := Occasion x ∧ Fits x.root x.sense

def scene (x : Input) : PastContext.Input :=
  ⟨0,[],x.time,fun _ => ⟨.p (if x.root.onset.head? == some 'm' then .m else .g),
    [.p (if x.root.onset[1]? == some 'r' then .r else .l),.p .u] ++
      (if x.root.nasal then [.p .n] else []) ++ [.p .c]⟩⟩

def active (x : Input) :=
  (PastContext.select (scene x)).contains .aorist &&
    Personal.number x.agents == some .eka && AoristStem.validEnding .para

theorem active_iff (x : Input) : active x = true ↔ Occasion x := by
  have none : ¬ PastContext.Linked (scene x) := by
    rintro ⟨l,r,h⟩
    cases l <;> cases h
  rw [active,Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    PastContext.select_iff,PastContext.Licensed,or_iff_right none,beq_iff_eq,
    StudyStem.number_iff,AoristStem.ending_ok,and_iff_left rfl,and_assoc]
  rfl

def vacant (x : Input) : PastStems.Input :=
  {root := .lex (x.root.key x.sense), current := none,
   form := .vocalized (x.root.onset.map fun c => .c (String.singleton c)) .u x.root.coda,
   next := if active x then .lung .para .third .sg else .other "outside"}

def insert (x : Input) := PastStems.run PastStems.cli (PastStems.trial (vacant x) .cli)

def site (x : Input) : PastStems.Input :=
  {vacant x with current := some (PastStems.trial (vacant x) .cli).out.slot}

theorem insert_iff (x : Input) : insert x = true ↔ Occasion x := by
  rw [insert,PastStems.exactCli.iff_spec,PastStems.Cli,← active_iff]
  have g : PastStems.Gives (PastStems.trial (vacant x) .cli) .cli :=
    (PastStems.shape_iff _ _ _ _ none).mp rfl
  rw [and_iff_left g,and_iff_left (show (PastStems.trial (vacant x) .cli).x.current = none from rfl)]
  change PastStems.Lung (vacant x) ↔ _
  cases e : active x <;> simp [PastStems.Lung,vacant,e]

inductive Sign where
  | ang | sic
  deriving DecidableEq

/-- The negative branch still has cli in place. Only there is the
independent general rule allowed to replace that same occupant. -/
def decision (x : Input) : Sign → PastStems.Query
  | .ang => PastStems.trial (site x) .an
  | .sic => PastStems.denial (site x) .an

def pending (x : Input) :=
  {site x with current := some (decision x .sic).out.slot}

def fallback (x : Input) :=
  PastStems.run PastStems.sic (PastStems.trial (pending x) .sic)

theorem general {x : Input} (h : Occasion x) : fallback x = true := by
  apply (PastStems.exactSic.iff_spec _).mpr
  refine ⟨⟨⟨.para,.third,.sg,?_⟩,rfl⟩,(PastStems.shape_iff _ _ _ _ none).mp rfl⟩
  change (vacant x).next = _
  simp [vacant,(active_iff x).mpr h]

private theorem names (r : Root) (s : Sense) :
    let k := PastStems.Base.lex (r.key s)
    (k = .lex "jṝ.age" ∨ k = .lex "stambhu.sūtra" ∨ k = .lex "mrucu.move" ∨
     k = .lex "mlucu.move" ∨ k = .lex "grucu.steal" ∨ k = .lex "glucu.steal" ∨
     k = .lex "gluñcu.move" ∨ k = .lex "śvi.moveGrow") ↔ Fits r s := by
  unfold Fits
  cases r <;> cases s <;> decide

theorem option_iff {x : Input} (h : Occasion x) (s : Sign) :
    PastStems.run PastStems.age (decision x s) = true ↔ Fits x.root x.sense := by
  rw [PastStems.exactAge.iff_spec,PastStems.Age]
  have atSite : PastStems.PadaCli (decision x s).x .para := by
    have cell : (vacant x).next = .lung .para .third .sg := by
      simp [vacant,(active_iff x).mpr h]
    cases s <;> exact ⟨rfl,.inl rfl,.third,.sg,cell⟩
  have moves : PastStems.Allows (decision x s) .an := by
    cases s with
    | ang => exact .inl ((PastStems.shape_iff _ _ _ _ none).mp rfl)
    | sic => exact .inr ((PastStems.shape_iff _ _ _ _ (some .an)).mp rfl)
  rw [and_iff_right atSite,and_iff_left moves]
  cases s <;> exact names x.root x.sense

structure Frame where
  root : Root
  reading : Reading
  sign : Sign
  deriving DecidableEq

def frame (x : Input) (s : Sign) : Frame := ⟨x.root,x.reading,s⟩

def choose (x : Input) (s : Sign) :=
  insert x && PastStems.run PastStems.age (decision x s) &&
    (s == .ang || fallback x)

theorem choose_iff (x : Input) (s : Sign) : choose x s = true ↔ Domain x := by
  by_cases h : Occasion x
  · simp [choose,insert_iff,h,option_iff h,general h,Domain]
  · simp [choose,insert_iff,h,Domain]

def proposals (x : Input) :=
  ([Sign.ang,.sic].filter (choose x)).map fun s => (s,frame x s)

theorem available {x : Input} (h : Domain x) :
    proposals x = [(.ang,frame x .ang),(.sic,frame x .sic)] := by
  simp [proposals,List.filter_cons,choose_iff,h]

theorem rejected {x : Input} (h : ¬ Domain x) : proposals x = [] := by
  simp [proposals,List.filter_cons,choose_iff,h]

def HandOff (x : Input) (s : Sign) (f : Frame) := Domain x ∧ f = frame x s

-- connects: Panini.Whole.PastContext | Panini.Certified.PastStems | proposals_iff | Calendar, count and lexical sense jointly licence the positive substitution and the return to general sic.
theorem proposals_iff (x : Input) (s : Sign) (f : Frame) :
    (s,f) ∈ proposals x ↔ HandOff x s f := by
  by_cases h : Domain x
  · cases s <;> simp [available h,HandOff,h]
  · simp [rejected h,HandOff,h]

def opening : Pass Input Sign Frame where
  accepts := Domain
  allows := HandOff
  run := proposals
  checked := proposals_iff
  progress x := ⟨fun h => ⟨.ang,frame x .ang,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

/-! ## The live suffix, n and competing grades -/

def bare (r : Root) := r.onset ++ ['u'] ++ r.coda.map (fun t => t.toList.headD ' ')

def augment (f : Frame) : AugmentChoices.Query :=
  let a := f.sign == .ang
  let c := if a then 'a' else 's'
  {root := String.mk (bare f.root), onset := c, out := ['i',c], pada := .para,
   affix := if a then .other else .sic,
   category := if a || StudyStem.ardha then .ardha else .other}

def shortI (f : Frame) := AugmentChoices.defaultRun (augment f)

theorem short_iff (f : Frame) : shortI f = true ↔ f.sign = .sic := by
  rw [shortI,AugmentChoices.exactDefault.iff_spec]
  cases h : f.sign
  · have n : ¬ AugmentChoices.Val 'a' := by unfold AugmentChoices.Val; decide
    simp [augment,h,AugmentChoices.DefaultIt,AugmentChoices.Site,n]
  · refine iff_of_true ⟨⟨rfl,?_,?_⟩,rfl⟩ rfl
    · simp [augment,h,StudyStem.ardha_true]
    · simp only [augment,h,reduceCtorEq,beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
      unfold AugmentChoices.Val
      decide

def suffix (f : Frame) : Text :=
  if shortI f then (augment f).out else [(augment f).onset]

def nasalSite (f : Frame) : StemChanges.Middle :=
  let n := f.root.nasal
  let a := f.sign == .ang
  let l := f.root.onset ++ (if n then ['u'] else [])
  {left := l, penult := if n then 'n' else 'u', last := 'c', out := l ++ ['c'],
   following := {tag := if a then .ang else .other, sounds := suffix f,
                 marks := if a then ['N'] else ['c'], it := shortI f, secondary := true}}

def deletes (f : Frame) :=
  StemChanges.edit StemChanges.Middle.applicable .drop (nasalSite f)

theorem deletes_iff (f : Frame) :
    deletes f = true ↔ f.root.nasal = true ∧ f.sign = .ang := by
  have c : StemChanges.Hal 'c' := .inl (.inl (by decide))
  rw [deletes,StemChanges.exactRegularN.iff_spec]
  cases s : f.sign <;> cases n : f.root.nasal <;>
    simp [StemChanges.RegularN,StemChanges.General,StemChanges.Marked,StemChanges.Loss,
      nasalSite,n,s,c] <;> decide

/-- The distinct-mention argument protects just gluñc. General loss
can propose deletion on either reading, before this restriction. -/
def nasal (f : Frame) :=
  f.root.nasal && !(deletes f && f.reading == .regular)

def coda (n : Bool) : Text := if n then ['n','c'] else ['c']

def trial (f : Frame) (n : Bool) : VerbAlternation.Site :=
  {left := f.root.onset, trial := 'u', right := coda n,
   a := {cls := .ardha, text := suffix f, marks := if f.sign == .ang then [.ng] else []},
   out := f.root.onset ++ ['o'] ++ coda n}

theorem guna_iff (f : Frame) (n : Bool) :
    VerbAlternation.internalRun (trial f n) = true ↔ f.sign = .sic ∧ n = false := by
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal]
  have g : VerbAlternation.Graded (trial f n) :=
    ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),by simp [trial]⟩
  have c : 'c' ∈ B175.consonants := by decide
  rw [and_iff_left g]
  cases s : f.sign <;> cases n <;>
    simp [VerbAlternation.Free,VerbAlternation.Verbal,VerbAlternation.Light,trial,coda,s,c]

def strength (f : Frame) : AugmentBans.Site :=
  {root := .lex (String.mk (bare f.root)), before := f.root.onset.map fun c => .c (String.singleton c),
   peak := .u, coda := f.root.coda, withIt := shortI f,
   following := if f.sign == .sic then "sic" else "aṅ"}

def strong (f : Frame) :=
  (AccentIt.choices (strength f)).contains (AugmentBans.form (strength f) .ordinary)

private theorem ordinary (r : Root) :
    ¬ AugmentBans.Selected {root := .lex (String.mk (bare r)),before := [],
                            peak := .u,coda := r.coda} := by
  unfold AugmentBans.Selected
  cases r <;> decide

/-- The grade that would be au is genuinely proposed on every sic
branch. Reuse the full competition of AccentIt, with the actual u. -/
-- connects: Panini.Whole.AccentIt | Panini.Certified.AugmentChoices | priority | The iṭ borne by the selected sic prevents ordinary vṛddhi from preempting guṇa.
theorem priority (f : Frame) (s : f.sign = .sic) :
    let q := strength f
    AugmentBans.check AugmentBans.beforeCluster ⟨q,AugmentBans.form q .ordinary⟩ = true ∧
      strong f = false := by
  let q := strength f
  have act : AugmentBans.Active q := ⟨by simp [q,strength,s],rfl⟩
  have ne : q.coda ≠ [] := by
    change f.root.coda ≠ []
    unfold Root.coda
    split <;> decide
  have sel : ¬ AugmentBans.Selected q := ordinary f.root
  have block : AugmentBans.BlockCoda ⟨q,AugmentBans.form q .prohibit⟩ :=
    ⟨⟨act,(short_iff f).mpr s⟩,ne,(AugmentBans.untouched _).mp rfl⟩
  constructor
  · apply (AugmentBans.exactBeforeCluster.iff_spec _).mpr
    exact ⟨act,ne,.inr ⟨sel,(AugmentBans.formed _ .ordinary (by decide)).mp rfl⟩⟩
  · rw [strong,Bool.eq_false_iff,Ne,List.contains_iff_mem,AccentIt.choices_iff]
    rintro (a|⟨_,b|⟨_,c|⟨_,d|⟨_,e|⟨k,_⟩⟩⟩⟩⟩)
    · exact (by decide : AugmentBans.Force.ordinary ≠ .prohibit) a.2.2.1
    · exact (by decide : AugmentBans.Vowel.u ≠ .a) b.2.1
    · exact sel c.1
    · exact (by decide : AugmentBans.Vowel.u ≠ .a) d.2.2.1
    · exact (by decide : AugmentBans.Force.ordinary ≠ .prohibit) e.2.2.1
    · exact k ⟨_,block⟩

def nucleus (f : Frame) :=
  if f.sign == .sic && strong f then 'O'
  else if VerbAlternation.internalRun (trial f (nasal f)) then 'o' else 'u'

theorem nasal_eq (f : Frame) : nasal f =
    (if f.sign = .ang ∧ f.reading = .regular then false else f.root.nasal) := by
  cases s : f.sign <;> cases n : f.root.nasal <;> cases a : f.reading <;>
    simp [nasal,deletes_iff,s,n,a,Bool.eq_false_iff]

theorem nucleus_eq (f : Frame) :
    nucleus f = if f.sign = .sic ∧ f.root.nasal = false then 'o' else 'u' := by
  unfold nucleus
  cases s : f.sign with
  | ang => simp [guna_iff,s]
  | sic => simp [guna_iff,s,(priority f s).2,nasal_eq]

/-! ## The two augments and the single surviving vowel -/

def host (f : Frame) := f.root.onset ++ [nucleus f] ++ coda (nasal f)

def endSite (f : Frame) : VerbAlternation.Boundary :=
  {word := String.mk (host f ++ suffix f), sic := f.sign == .sic,
   a := {cls := .sarva, text := ['t'], tin := true}, out := ['I','t']}

def longI (f : Frame) := VerbAlternation.asRun (endSite f)

theorem long_iff (f : Frame) : longI f = true ↔ f.sign = .sic := by
  have no : (endSite f).word ≠ "as" := by
    intro h
    have k := congrArg (fun w : String => w.toList.head?) h
    change (f.root.onset ++ [nucleus f] ++ coda (nasal f) ++ suffix f).head? = some 'a' at k
    cases e : f.root <;> simp [e,Root.onset] at k
  have one : VerbAlternation.Single (endSite f).a := ⟨rfl,'t',by decide,rfl⟩
  have add : VerbAlternation.Adds (endSite f) 'I' := rfl
  rw [longI,VerbAlternation.exactAs.iff_spec,VerbAlternation.AsEnding,
    or_iff_right no,and_iff_left add,and_iff_right one]
  simp [endSite]

/-- A local seam beginning after the radical c. If short i is absent,
c itself is exposed on the left. Record whether the following vowel
is an augment, since mere long quantity does not suffice. -/
def seam (i : Bool) (a : B186.After) :
    FinalConsonants.Proposal FinalConsonants.Sigmatic B186.Form :=
  let l := if i then B186.Before.it [] else .anga [] (.basic .c)
  ⟨⟨l,.sic,a⟩,l.sounds ++ a.sounds⟩

def losesS (i : Bool) (a : B186.After) :=
  FinalConsonants.test (FinalConsonants.dropS .augments) (seam i a)

theorem loss_iff (i : Bool) (a : B186.After) :
    losesS i a = true ↔ i = true ∧ ∃ t, a = .iit t := by
  rw [losesS,FinalConsonants.exactAugments.iff_spec]
  cases i <;> simp [FinalConsonants.lossSpec,FinalConsonants.environment,seam]

def right (b : Bool) : B186.After :=
  if b then .iit [.basic .t] else .suffix (.basic .t) []

def gap (f : Frame) :=
  f.sign == .sic && losesS (shortI f) (right (longI f))

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.FinalConsonants | gap_iff | īṭ on the one-consonant ending provides the second necessary neighbor of s.
theorem gap_iff (f : Frame) : gap f = true ↔ f.sign = .sic := by
  rw [gap,Bool.and_eq_true,beq_iff_eq,loss_iff,short_iff]
  constructor
  · exact And.left
  · intro h
    exact ⟨h,h,[.basic .t],by simp [right,(long_iff f).mpr h]⟩

def merge := Sandhi.homogeneous ⟨Sandhi.basic .i,Sandhi.ii,true,[Sandhi.ii]⟩

theorem long_contact : merge = true :=
  (Sandhi.exactHomogeneous.iff_spec _).mpr
    ⟨rfl,_,.inr (.inl ⟨rfl,rfl⟩),.inr (.inl ⟨rfl,rfl⟩),rfl⟩

def ending (f : Frame) : Text :=
  if gap f then
    (if merge then ['ī'] else ['i','ī']) ++ ['t']
  else suffix f ++ (if longI f then ['ī','t'] else ['t'])

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.Sandhi | ending_eq | Only the disappearance of s lets iṭ and īṭ contract.
theorem ending_eq (f : Frame) :
    ending f = if f.sign = .sic then ['ī','t'] else ['a','t'] := by
  cases s : f.sign <;>
    simp [ending,gap_iff,long_contact,suffix,short_iff,long_iff,augment,s]

theorem palatal : NasalPlace.assimilate .n .c = some (.bare .«ñ») := by
  apply (NasalPlace.assimilate_iff ..).mpr
  constructor
  · exact ⟨rfl,rfl,.inl rfl,⟨.c,rfl,by decide⟩,rfl⟩
  · exact ⟨rfl,rfl,.bare .«ñ»,.inr (.inl ⟨by decide,rfl⟩),.inl rfl⟩

def contact (n : Bool) : Text :=
  if n then
    if NasalPlace.assimilate .n .c == some (.bare .«ñ») then ['ñ','c'] else ['n','c']
  else ['c']

def addPast : Text → Text
  | [] => []
  | h :: t =>
    let q : StemChanges.Past := ⟨.lung,.other,h,t,('a' :: h :: t,some 0)⟩
    if StemChanges.addPast 'a' q then q.out.1 else h :: t

theorem add_eq (h : Char) (t : Text) : addPast (h :: t) = 'a' :: h :: t := by
  have yes : StemChanges.addPast 'a' ⟨.lung,.other,h,t,('a' :: h :: t,some 0)⟩ = true :=
    (StemChanges.exactPast.iff_spec _).mpr ⟨.inl rfl,rfl,rfl⟩
  simp [addPast,yes]

structure Record where
  it : Bool
  retained : Bool
  vowel : Char
  iit : Bool
  lost : Bool
  deriving DecidableEq

def record (f : Frame) : Record := ⟨shortI f,nasal f,nucleus f,longI f,gap f⟩

def word (f : Frame) :=
  addPast (f.root.onset ++ [nucleus f] ++ contact (nasal f)) ++ ending f

/-- A surface criterion in terms of the dictionary consonants and
the reading. In particular no stage, test or sign is needed to ask
whether the weak form and the ī-form are compatible with a word. -/
def weak (r : Root) (a : Reading) : Text :=
  'a' :: (r.onset ++ ['u'] ++
    (if r = .glunc ∧ a = .distinct then ['ñ'] else []) ++ ['c','a','t'])

def other (r : Root) : Text :=
  'a' :: (r.onset ++ (if r = .glunc then ['u','ñ'] else ['o']) ++ ['c','ī','t'])

def Evidence (f : Frame) (d : Record) (w : Text) :=
  (f.sign = .ang ∧
    d = ⟨false,decide (f.root = .glunc ∧ f.reading = .distinct),'u',false,false⟩ ∧
    w = weak f.root f.reading) ∨
  (f.sign = .sic ∧
    d = ⟨true,decide (f.root = .glunc),if f.root = .glunc then 'u' else 'o',true,true⟩ ∧
    w = other f.root)

theorem spelling (f : Frame) :
    word f = if f.sign = .ang then weak f.root f.reading else other f.root := by
  have past (t : Text) : addPast (f.root.onset ++ t) = 'a' :: (f.root.onset ++ t) := by
    cases f.root <;> exact add_eq _ _
  simp only [word,List.append_assoc,past,ending_eq,nucleus_eq,nasal_eq]
  cases h : f.sign <;> cases e : f.reading <;>
    by_cases k : f.root = .glunc <;>
      simp [weak,other,contact,palatal,Root.nasal,k,e,h,List.append_assoc]

theorem record_eq (f : Frame) :
    record f = if f.sign = .ang then
      ⟨false,decide (f.root = .glunc ∧ f.reading = .distinct),'u',false,false⟩
    else ⟨true,decide (f.root = .glunc),if f.root = .glunc then 'u' else 'o',true,true⟩ := by
  have b : shortI f = decide (f.sign = .sic) := by rw [Bool.eq_iff_iff,short_iff,decide_eq_true_eq]
  have c : longI f = decide (f.sign = .sic) := by rw [Bool.eq_iff_iff,long_iff,decide_eq_true_eq]
  have d : gap f = decide (f.sign = .sic) := by rw [Bool.eq_iff_iff,gap_iff,decide_eq_true_eq]
  rw [record,b,c,d,nasal_eq,nucleus_eq]
  cases h : f.sign <;> cases e : f.reading <;> by_cases k : f.root = .glunc <;>
    simp [Root.nasal,k]

def close (f : Frame) := [(record f,word f)]

theorem close_iff (f : Frame) (d : Record) (w : Text) :
    (d,w) ∈ close f ↔ Evidence f d w := by
  simp only [close,List.mem_singleton,Prod.mk.injEq,record_eq,spelling]
  cases s : f.sign <;> simp [Evidence,s]

def closing : Pass Frame Record Text where
  accepts _ := True
  allows := Evidence
  run := close
  checked := close_iff
  progress f := ⟨fun _ => ⟨_,_,(close_iff f _ _).mp (.head _)⟩,fun _ => trivial⟩

theorem feeds : opening.Feeds closing := fun _ _ _ _ => trivial

def grammar := opening.chain closing feeds

-- connects: Panini.Certified.PastStems | Panini.Certified.StemChanges | trace_iff | The accepted aṅ bears ṅ for the penultimate nasal test, the declined aṅ leaves sic with no such marker.
theorem trace_iff (x : Input) (s : Sign) (f : Frame) (d : Record) (w : Text) :
    ((s,f,d),w) ∈ grammar.run x ↔ HandOff x s f ∧ Evidence f d w :=
  grammar.checked x (s,f,d) w

theorem every_branch {x : Input} {s : Sign} {f : Frame} (h : (s,f) ∈ proposals x) :
    ∃ d w, ((s,f,d),w) ∈ grammar.run x := opening.continues closing feeds h

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem rows {x : Input} (h : Domain x) :
    grammar.outputs x = [weak x.root x.reading,other x.root] := by
  rw [grammar,Pass.outputs_chain]
  change ((proposals x).map Prod.snd).flatMap closing.outputs = _
  rw [available h]
  change [word (frame x .ang),word (frame x .sic)] = _
  rw [spelling,spelling]
  rfl

theorem empty {x : Input} (h : ¬ Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((proposals x).map Prod.snd).flatMap closing.outputs = _
  rw [rejected h]
  rfl

def Result (x : Input) (w : Text) :=
  Occasion x ∧ Fits x.root x.sense ∧ (w = weak x.root x.reading ∨ w = other x.root)

-- connects: Panini.Certified.PastStems | Panini.Certified.FinalConsonants | output_iff | After the lexical aṅ choice, only the fallback both grades a light u and loses s between iṭ and īṭ.
theorem output_iff (x : Input) (w : Text) : w ∈ grammar.outputs x ↔ Result x w := by
  by_cases h : Domain x
  · simp [rows h,Result,h.1,h.2]
  · rw [empty h]
    simp only [List.not_mem_nil,false_iff]
    exact fun r => h ⟨r.1,r.2.1⟩

/-- A finite calendar scan, at most two slot histories, one forward
sequence of local decisions per history. No re-entry after deletion. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have h : (grammar.outputs x).length ≤ 2 := by
    by_cases d : Domain x
    · simp [rows d]
    · simp [empty d]
  simpa only [Pass.outputs,List.length_map] using h

def sample (r : Root) (s : Sense) (a : Reading := .distinct) : Input :=
  ⟨r,s,a,⟨100,60,85,⟨70,some 10⟩,[]⟩,1⟩

private theorem today (r : Root) (s : Sense) (a : Reading) : Occasion (sample r s a) :=
  (active_iff _).mp (by rfl)

-- connects: Panini.Certified.StemChanges | Panini.Whole.NasalPlace | ambiguity | The two entries share exactly aglucat under the regular deletion reading. Retention distinguishes every form of the pair.
theorem ambiguity (a : Reading) (w : Text) :
    (w ∈ grammar.outputs (sample .gluc .theft a) ∧
      w ∈ grammar.outputs (sample .glunc .motion a)) ↔
    a = .regular ∧ w = "aglucat".toList := by
  have g : Domain (sample .gluc .theft a) := ⟨today ..,.inr ⟨rfl,.inr rfl⟩⟩
  have n : Domain (sample .glunc .motion a) := ⟨today ..,.inl ⟨rfl,.inr (.inr rfl)⟩⟩
  rw [rows g,rows n]
  cases a <;> simp only [List.mem_cons,List.not_mem_nil,or_false] <;> constructor
  · rintro ⟨h|h,k|k⟩ <;> subst w
    · exact ⟨trivial,rfl⟩
    all_goals revert k; decide
  · rintro ⟨_,rfl⟩
    exact ⟨.inl rfl,.inl rfl⟩
  · rintro ⟨h|h,k|k⟩ <;> subst w <;> revert k <;> decide
  · rintro ⟨h,_⟩
    contradiction

theorem cited :
    grammar.outputs (sample .mruc .motion) = ["amrucat".toList,"amrocīt".toList] ∧
    grammar.outputs (sample .mluc .motion) = ["amlucat".toList,"amlocīt".toList] ∧
    grammar.outputs (sample .gruc .theft) = ["agrucat".toList,"agrocīt".toList] ∧
    grammar.outputs (sample .gluc .theft) = ["aglucat".toList,"aglocīt".toList] ∧
    grammar.outputs (sample .glunc .motion) = ["agluñcat".toList,"agluñcīt".toList] := by
  decide

theorem controls :
    grammar.outputs (sample .glunc .theft) = [] ∧
    grammar.outputs {sample .gluc .theft with agents := 2} = [] ∧
    grammar.outputs {sample .mruc .motion with time := ⟨100,60,85,⟨20,some 10⟩,[]⟩} = [] ∧
    "amrocat".toList ∉ grammar.outputs (sample .mruc .motion) ∧
    "amraucīt".toList ∉ grammar.outputs (sample .mruc .motion) ∧
    "agloñcīt".toList ∉ grammar.outputs (sample .glunc .motion) ∧
    losesS true (.suffix .«ī» [.basic .t]) = false := by
  decide

end Panini.Whole.WitnessAn
