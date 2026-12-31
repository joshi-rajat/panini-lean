import Panini.Whole.PastContext
import Panini.Certified.Voices
import Panini.Certified.RemainingVoices
import Panini.Certified.CompoundGender
import Panini.Certified.RootChanges
import Panini.Certified.PastStems
import Panini.Certified.Absolutives
import Panini.Certified.AugmentBans
import Panini.Certified.AugmentChoices
import Panini.Certified.Retention
import Panini.Certified.StemChanges

/-!
# Han in the sigmatic aorist

One simple agentive han, unprefixed or with āṅ alone. The argument list
includes silent objects. The intransitive āṅ construction is the only
special middle ground here. Exclude the own-limb supplement, derived
roots, special voice grants and Vedic readings. Use the ordinary past
and prohibitive contexts of PastContext. We project only the luṅ reading,
even if māṅ sma also admits laṅ. The two third singular series probes
are for the same event. No agreement or ending spelling is inferred.

We assume the ordinary cli → sic route has no special substitute, luk
or other iṭ override on this reading. Its intended designation conditions
the earlier root choice. The result is the changed aṅga and the separate
exponent of sic in SLP1 **before** any junction, īṭ, sic loss, ṣatva or
ending treatment. The preverb and past augment are outside this window.
In particular vaD represents vadh, with D a single aspirated stop.

Kāśikā on the residue and on āṅ + han, including the transitive contrast
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.28.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
Kāśikā 2.4.42–44 identifies the a-final substitute and contrasts
āvadhiṣṭa with āhata. Its final a must be counted before 6.4.48.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
Kāśikā and Nyāsa on the middle sic, and nasal loss displacing lengthening
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.14.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
Kāśikā on the ordinary sic and the general iṭ proposal
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
-/

namespace Panini.Whole.HanStem
open Certified Batch
open B029 (Pada)

structure Input where
  time : Tense.Calendar
  event : Nat
  words : List PastContext.Token := []
  ang : Bool := false
  args : List Voices.Argument := []

/-- The two independent tests on the original discourse and role list. -/
def Aorist (x : Input) : Prop :=
  (∃ l r, x.words = l ++ PastContext.Token.mang x.event :: r) ∨
  (Tense.Past x.time ∧ ¬ Tense.Earlier x.time)

def Middle (x : Input) : Prop :=
  x.ang = true ∧ ¬ ∃ a ∈ x.args, a.event = x.event ∧ a.role = .object

def Reading (x : Input) : Pada → Prop
  | .atmane => Middle x
  | .parasmai => ¬ Middle x

/-- Only the selector is used. Neither a prepared aorist nor its
post-substitution onset is needed to evaluate the calendar. -/
def context (x : Input) : PastContext.Input :=
  ⟨x.event,x.words,x.time,fun _ => ⟨.p .h,[.p .a,.p .n]⟩⟩

def lung (x : Input) := (PastContext.select (context x)).contains .aorist

theorem lung_iff (x : Input) : lung x = true ↔ Aorist x := by
  rw [lung,List.contains_iff_mem,PastContext.select_iff]
  rfl

def request (x : Input) : Voices.Query :=
  {root := .han, left := if x.ang then [.preverb .aang] else [],
   event := x.event, args := x.args, proposed := .ting 9}

def grant (x : Input) := Voices.run Voices.drawStrike (request x)

theorem grant_iff (x : Input) : grant x = true ↔ Middle x := by
  have m : Voices.Grant (request x) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have before : Voices.Before (request x) .aang ↔ x.ang = true := by
    constructor
    · rintro ⟨n,t,h⟩
      cases a : x.ang with
      | true => rfl
      | false => cases n <;> simp [request,a,List.replicate_succ] at h
    · intro h
      exact ⟨0,[],by simp [request,h]⟩
  rw [grant,Voices.exactPair.iff_spec,Voices.AngPair,before,and_iff_right m]
  simp [request,Voices.Transitive,Voices.Linked,Middle,and_assoc]

def residue (x : Input) : RemainingVoices.Residual :=
  ⟨{occurrence := x.event,facts := [],
    grounds := if grant x then [⟨x.event,28,.atmane,[]⟩] else []},
   {member := .ting 0}⟩

-- connects: Panini.Certified.Voices | Panini.Certified.RemainingVoices | active_iff | An object attached to this occurrence defeats the āṅ grant and reopens the agent residual.
theorem active_iff (x : Input) :
    RemainingVoices.defaultRun (residue x) = true ↔ ¬ Middle x := by
  have p : RemainingVoices.acceptP (residue x).test := ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,and_iff_left p,
    ← grant_iff]
  cases h : grant x <;> simp [RemainingVoices.valid,residue,h]

def choose (x : Input) : Pada :=
  if RemainingVoices.defaultRun (residue x) then .parasmai else .atmane

theorem choose_iff (x : Input) (p : Pada) : choose x = p ↔ Reading x p := by
  cases p <;> by_cases h : Middle x <;> simp [choose,Reading,active_iff,h]

/-! ## Intended suffix and early root choice -/

inductive Base where
  | han | vadha
  deriving DecidableEq

def Base.name : Base → String
  | .han => "han"
  | .vadha => "vadha"

def designation : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := ['c'],out := [.ardhadhatuka]}

def secondary := Absolutives.assigns designation .ardhadhatuka

theorem secondary_ok : secondary = true :=
  (Absolutives.exactRemainder.iff_spec designation).mpr ⟨rfl,rfl,by decide,rfl⟩

/-- The affirmative rule is compulsory in the residual series. The
middle rule independently licenses both the edit and the unchanged root. -/
def propose (x : Input) (b : Base) : Bool :=
  match choose x with
  | .parasmai =>
    CompoundGender.check (CompoundGender.rootActions .strike)
      ⟨⟨.strike,if lung x then .lung else .other,
        if secondary then .ardha else .none,.parasmai⟩, b.name⟩
  | .atmane =>
    RootChanges.hanOptions
      {root := .han,first := if lung x then .lung else .other,ardha := secondary,
       edit := if b = .han then .keep else .vadha,pada := .atmane}

def Allowed (x : Input) (b : Base) := Aorist x ∧ (b = .vadha ∨ Middle x)

-- connects: Panini.Whole.PastContext | Panini.Certified.RootChanges | proposal_iff | A calendar or targeted prohibition must supply luṅ before unchanged han can survive the middle exception.
theorem proposal_iff (x : Input) (b : Base) : propose x b = true ↔ Allowed x b := by
  cases h : choose x with
  | parasmai =>
    have a : ¬ Middle x := (choose_iff x _).mp h
    unfold propose
    rw [h]
    simp only [CompoundGender.exactHanLung.iff_spec,CompoundGender.rootSpec,
      CompoundGender.prescription,secondary_ok]
    cases b <;> cases t : lung x <;> simp [Allowed,← lung_iff,t,a,Base.name]
  | atmane =>
    have m : Middle x := (choose_iff x _).mp h
    unfold propose
    rw [h]
    simp only [RootChanges.exactHan.iff_spec,RootChanges.hanSpec,secondary_ok]
    cases b <;> cases t : lung x <;> simp [Allowed,← lung_iff,t,m]

structure Site where
  base : Base
  pada : Pada
  deriving DecidableEq

def start (x : Input) : List (Base × Site) :=
  ([Base.han,.vadha].filter (propose x)).map fun b => (b,⟨b,choose x⟩)

def Selected (x : Input) (b : Base) (s : Site) :=
  Allowed x b ∧ s.base = b ∧ Reading x s.pada

theorem start_iff (x : Input) (b : Base) (s : Site) :
    (b,s) ∈ start x ↔ Selected x b s := by
  cases s with
  | mk root p =>
    cases b <;> simp [start,Selected,proposal_iff,choose_iff,and_assoc,eq_comm (a := root)]

def selection : Pass Input Base Site where
  accepts := Aorist
  allows := Selected
  run := start
  checked := start_iff
  progress x := by
    constructor
    · intro h
      exact ⟨.vadha,⟨.vadha,choose x⟩,⟨h,.inl rfl⟩,rfl,(choose_iff x _).mp rfl⟩
    · rintro ⟨_,_,k,_,_⟩
      exact k.1

/-! ## A sign introduced at the selected stem -/

def blank (s : Site) : PastStems.Input :=
  {root := .lex s.base.name, current := none,gana := .ad,
   form := match s.base with
     | .han => .vocalized [.c "h"] .a ["n"]
     | .vadha => .vocalized [.c "v",.v .a,.c "dh"] .a [],
   next := .lung (if s.pada = .atmane then .middle else .para) .third .sg}

def first (s : Site) := PastStems.trial (blank s) .cli

def next (s : Site) : PastStems.Query :=
  let w := (first s).out
  PastStems.trial {blank s with root := w.source, current := some w.slot, next := w.next} .sic

def sign (s : Site) : Option PastStems.Marker :=
  if PastStems.run PastStems.cli (first s) && PastStems.run PastStems.sic (next s)
  then some (next s).out.slot else none

theorem sign_eq (s : Site) : sign s = some .sic := by
  have a : PastStems.Cli (first s) :=
    ⟨⟨_,.third,.sg,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have b : PastStems.Sic (next s) :=
    ⟨⟨⟨_,.third,.sg,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [sign,(PastStems.exactCli.iff_spec _).mpr a,(PastStems.exactSic.iff_spec _).mpr b]
  rfl

def citation : Base → AugmentBans.Citation
  | .han => ⟨[.c "h"],.a,["n"],.low⟩
  | .vadha => ⟨[.c "v",.v .a,.c "dh"],.a,[],.unspecified⟩

def low (b : Base) := AugmentBans.trial
  {root := .lex b.name,host := b.name,affix := .other "sic",suffix := "s",
   citation := some (citation b)}

theorem low_iff (b : Base) :
    AugmentBans.run AugmentBans.low (low b) = true ↔ b = .han := by
  have bare : AugmentBans.Bare (low b) := ⟨rfl,rfl,rfl⟩
  rw [AugmentBans.exactLow.iff_spec,AugmentBans.Low,and_iff_left bare]
  change (∃ c, some (citation b) = some c ∧ AugmentBans.Single c ∧ c.accent = .low) ↔ _
  cases b <;> simp [citation,AugmentBans.Single]

def offer (s : Site) : AugmentChoices.Query :=
  {root := if s.base = .han then "han" else "vaDa", onset := 's',out := ['i','s'],
   category := if secondary then .ardha else .other,affix := .sic,
   pada := if s.pada = .atmane then .atma else .para}

def sounds (s : Site) : List Char :=
  if sign s = some .sic then
    if AugmentBans.run AugmentBans.low (low s.base) then ['s']
    else if AugmentChoices.defaultRun (offer s) then (offer s).out else []
  else []

-- connects: Panini.Certified.AugmentBans | Panini.Certified.AugmentChoices | sounds_eq | At this sic boundary only retained han vetoes the default iṭ proposal. The full two-vowel substitute is still present.
theorem sounds_eq (s : Site) :
    sounds s = if s.base = .han then ['s'] else ['i','s'] := by
  have val : AugmentChoices.Val 's' := by unfold AugmentChoices.Val; decide
  have a : AugmentChoices.defaultRun (offer s) = true :=
    (AugmentChoices.exactDefault.iff_spec _).mpr
      ⟨⟨rfl,by simp [offer,secondary_ok],val⟩,rfl⟩
  simp only [sounds,sign_eq,if_true,low_iff,a]
  rfl

/-! ## Effective kit and the two competing final segments -/

def entry : Base → Retention.Root
  | .han => ⟨.han,.h,[.a,.n],.other⟩
  | .vadha => ⟨.other,.v,[.a,.dh,.a],.other⟩

def status (s : Site) : Retention.Request :=
  {left := [some (entry s.base)],suffix := if sign s = some .sic then .sic else .other,
   front := if (sounds s).head? = some 'i' then .itAugment else .ordinary .s,
   result := .asK,pada := some (if s.pada = .atmane then .atmane else .parasmai)}

-- connects: Panini.Certified.PastStems | Panini.Certified.Retention | kit_iff | Only sic actually replacing cli beside the unchanged root in the middle receives kit from han.
theorem kit_iff (s : Site) :
    Retention.han (status s) = true ↔ s.base = .han ∧ s.pada = .atmane := by
  have left : Retention.After (status s) (fun r => r.entry = .han) ↔ s.base = .han := by
    constructor
    · rintro ⟨l,r,h,e⟩
      have same : entry s.base = r := by
        simpa [status] using congrArg List.getLast? h
      rw [← same] at e
      cases b : s.base <;> simp [b,entry] at e ⊢
    · intro h
      exact ⟨[],entry s.base,rfl,by simp [h,entry]⟩
  rw [Retention.exactHan.iff_spec,Retention.hanSpec,left]
  cases p : s.pada <;> simp [Retention.Sic,status,p,sign_eq]

def joint (s : Site) : StemChanges.Affix :=
  {tag := .other,sounds := sounds s,secondary := secondary,
   it := (sounds s).head? == some 'i',
   marks := if Retention.han (status s) then ['k'] else []}

def edge (s : Site) : StemChanges.Final :=
  let w := if s.base = .han then ['h','a'] else ['v','a','D']
  {left := w,last := if s.base = .han then 'n' else 'a',following := joint s,
   unaccentedTeaching := s.base == .han,out := w}

def nasal (s : Site) := StemChanges.lastRun StemChanges.standard [.omit] (edge s)
def vowel (s : Site) := StemChanges.lastRun StemChanges.shortA [.omit] (edge s)

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | losses | The kit decision and actual onset reach the nasal test. The a-final substitute instead loses its last vowel.
theorem losses (s : Site) :
    (nasal s = true ↔ s.base = .han ∧ s.pada = .atmane) ∧
    (vowel s = true ↔ s.base = .vadha) := by
  have k : StemChanges.Marked (joint s) ↔ s.base = .han ∧ s.pada = .atmane := by
    rw [← kit_iff]
    cases h : Retention.han (status s) <;> simp [StemChanges.Marked,joint,h]
  constructor
  · rw [nasal,StemChanges.exactStandard.iff_spec,StemChanges.Standard]
    constructor
    · exact fun h => k.mp h.2.2.1
    · intro h
      refine ⟨?_,⟨'s',[],?_,by simp [StemChanges.Jhal]⟩,k.mpr h,rfl⟩
      · simp [StemChanges.Classes,StemChanges.Nasal,edge,h.1]
      · change sounds s = _
        simp [sounds_eq,h.1]
  · rw [vowel,StemChanges.exactShortA.iff_spec,StemChanges.ShortA]
    cases h : s.base <;> simp [edge,joint,h,secondary_ok]

inductive Loss where
  | nasal | shortA
  deriving DecidableEq

structure Output where
  pada : Pada
  stem : List Char
  sign : List Char
  deriving DecidableEq

def retained : Output := ⟨.atmane,['h','a'],['s']⟩
def substituted (p : Pada) : Output := ⟨p,['v','a','D'],['i','s']⟩

def finish (s : Site) : List (Loss × Output) :=
  let w : Output := ⟨s.pada,(edge s).out,(joint s).sounds⟩
  if nasal s then [(.nasal,w)]
  else if vowel s then [(.shortA,w)] else []

def Possible (s : Site) := s.base = .han → s.pada = .atmane

def Changed (s : Site) (l : Loss) (o : Output) :=
  (s.base = .han ∧ s.pada = .atmane ∧ l = .nasal ∧ o = retained) ∨
  (s.base = .vadha ∧ l = .shortA ∧ o = substituted s.pada)

theorem finish_eq (s : Site) : finish s =
    if s.base = .vadha then [(.shortA,substituted s.pada)]
    else if s.pada = .atmane then [(.nasal,retained)] else [] := by
  obtain ⟨n,a⟩ := losses s
  cases b : s.base <;> cases p : s.pada <;>
    simp [finish,n,a,edge,joint,sounds_eq,b,p,retained,substituted]

def contraction : Pass Site Loss Output where
  accepts := Possible
  allows := Changed
  run := finish
  checked := by
    intro s l o
    rw [finish_eq]
    cases b : s.base <;> cases p : s.pada <;> simp [Changed,b,p]
  progress := by
    intro s
    cases b : s.base <;> cases p : s.pada <;> simp [Possible,Changed,b,p]

theorem feeds : selection.Feeds contraction := by
  intro x b s h
  change Selected x b s at h
  change Possible s
  intro k
  have r : b = .han := h.2.1.symm.trans k
  have m : Middle x := h.1.2.resolve_left (by simp [r])
  have same := (choose_iff _ _).mpr h.2.2
  exact same.symm.trans ((choose_iff x .atmane).mpr m)

def derivation := selection.chain contraction feeds

def run (x : Input) := derivation.outputs x

def Outcome (x : Input) (o : Output) : Prop :=
  Aorist x ∧
    ((Middle x ∧ (o = retained ∨ o = substituted .atmane)) ∨
     (¬ Middle x ∧ o = substituted .parasmai))

-- connects: Panini.Certified.CompoundGender | Panini.Certified.StemChanges | sound_complete | Every eligible active aorist has exactly the a-loss stem. Only the intransitive āṅ aorist also has nasal loss with bare sic.
theorem sound_complete (x : Input) (o : Output) : o ∈ run x ↔ Outcome x o := by
  rw [run,Pass.realizes]
  change (∃ t : Base × Site × Loss,
    Selected x t.1 t.2.1 ∧ Changed t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨b,s,l⟩,⟨⟨h,_⟩,_,p⟩,q⟩
    change Reading x s.pada at p
    change Changed s l o at q
    refine ⟨h,?_⟩
    rcases q with ⟨_,m,_,e⟩ | ⟨_,_,e⟩
    · rw [m] at p
      exact .inl ⟨p,.inl e⟩
    · cases a : s.pada with
      | atmane =>
        rw [a] at p e
        exact .inl ⟨p,.inr e⟩
      | parasmai =>
        rw [a] at p e
        exact .inr ⟨p,e⟩
  · rintro ⟨h,⟨m,e|e⟩ | ⟨p,e⟩⟩
    · exact ⟨(.han,⟨.han,.atmane⟩,.nasal),⟨⟨h,.inr m⟩,rfl,m⟩,.inl ⟨rfl,rfl,rfl,e⟩⟩
    · exact ⟨(.vadha,⟨.vadha,.atmane⟩,.shortA),⟨⟨h,.inl rfl⟩,rfl,m⟩,.inr ⟨rfl,rfl,e⟩⟩
    · exact ⟨(.vadha,⟨.vadha,.parasmai⟩,.shortA),⟨⟨h,.inl rfl⟩,rfl,p⟩,.inr ⟨rfl,rfl,e⟩⟩

theorem continues {x : Input} {b : Base} {s : Site} (h : (b,s) ∈ start x) :
    ∃ l o, ((b,s,l),o) ∈ derivation.run x :=
  selection.continues contraction feeds h

theorem progress (x : Input) : Aorist x ↔ run x ≠ [] := by
  change Aorist x ↔ (derivation.run x).map Prod.snd ≠ []
  simpa using derivation.productive x

/-- All context scans are structural. There are just two root candidates,
each with at most one continuation. Even retaining full paths gives this
bound, without removing duplicates. -/
theorem bound (x : Input) : (derivation.run x).length ≤ 2 := by
  have one (s : Site) : (finish s).length ≤ 1 := by
    rw [finish_eq]
    split
    · simp
    · split <;> simp
  have count (xs : List (Base × Site)) :
      (xs.flatMap fun (b,s) => (finish s).map fun (l,o) => ((b,s,l),o)).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨b,s⟩ := z
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      rw [Nat.add_comm zs.length 1]
      exact Nat.add_le_add (one s) ih
  apply Nat.le_trans (count (start x))
  rw [start,List.length_map]
  exact List.length_filter_le _ _

private def today : Input :=
  {time := ⟨18,10,8,⟨12,some 1⟩,[]⟩,event := 7,ang := true,
   args := [{event := 8,role := .object},{event := 7,role := .means}]}

private def older : Input := {today with time := {today.time with first := ⟨5,some 2⟩}}

theorem middle_pair : run today = [retained,substituted .atmane] ∧
    substituted .parasmai ∉ run today ∧
    (⟨.atmane,['h','a','n'],['s']⟩ : Output) ∉ run today ∧
    (⟨.atmane,['v','a','D'],['s']⟩ : Output) ∉ run today := by decide

theorem controls :
    run {today with args := {event := 7,role := .object,form := .silent} :: today.args} =
      [substituted .parasmai] ∧
    run {today with ang := false} = [substituted .parasmai] ∧
    run older = [] ∧ run {older with words := [.mang 8]} = [] ∧
    run {older with words := [.mang 7]} = [retained,substituted .atmane] := by decide

end Panini.Whole.HanStem
