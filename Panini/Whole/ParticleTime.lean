import Panini.Certified.AdverbialChanges
import Panini.Certified.Diminutives
import Panini.Whole.TimeWord
import Panini.Whole.RuGrammar

/-!
# Case adverbs, calendar words and their left-hand forms before bh

The normalized citations of B109 and B110 are intermediate data here.
In particular a citation for 5.3.14 is checked **before** realization in
saṃhitā. The Puṣpā Kāśikā pairs tasya bhavataḥ with tato bhavataḥ and
tatra bhavataḥ. The Nyāsa requires established usage. As in
Certified.Diminutives, only tad gets standing evidence in this projection.
Further citations are supplied independently, indexed by register and case.

The phonological projection stops immediately before a supplied initial bh.
Recover final s from the citation ḥ only in the tasil and fixed calendar
series considered here (including the edyus series of B110). For short as
use the visibility and priority of Whole.Ru.chosen. For us check the ru,
haś and visarga conditions. For parut check final voicing. Other endings
here are vowels before a consonant. This is a projection of derived forms,
without accent or a general reverse analysis of visarga.

* Kāśikā on 5.3.5, 7–10, 14, 22 and the local readings of Certified.Adverbs
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.14.htm
-/

namespace Panini.Whole.ParticleTime
open Batch Certified
open B084 (Case)
open B109 (Affix Extent)
open Adverbs (Host Tail gate mem_gate)

private theorem checked {X Y : Type} [DecidableEq Y] {ref : String} {f : X → List Y}
    {P : Adverbs.Query X Y → Prop} (h : RuleExact ref (Adverbs.test f) P) (x : X) (y : Y) :
    y ∈ f x ↔ P ⟨x,y⟩ :=
  (Adverbs.test_iff f ⟨x,y⟩).symm.trans (h.iff_spec _)

private def atBh (s : String) : Ru.Site := {body := s, right := [.p .bh]}

private def shortAs (s : String) :=
  (Ru.applyRules Ru.chosen (atBh s)).map fun t =>
    Ru.write {body := s} t

private theorem shortAs_iff (s w : String) : w ∈ shortAs s ↔ w = s ++ "o" := by
  have k (t : Ru.Treatment) : t ∈ Ru.applyRules Ru.chosen (atBh s) ↔ t = .beforeHash := by
    rw [Ru.applies]
    change (if True ∧ True then t = .beforeHash else Ru.Glide (atBh s) t) ↔ _
    simp
  simp only [shortAs,List.mem_map,k,exists_eq_left]
  change s ++ "o" = w ↔ _
  exact eq_comm

open Hiatus in
private def afterU : RSite :=
  ⟨lit .u,{x := lit .r,y := lit .bh,out := .replace [lit .u,lit .bh]},.ru⟩

private def shortUs (s : List Char) :=
  gate (Pause.ruRun ⟨s,'s',true,(s,.ru)⟩ &&
    !Hiatus.substitute Hiatus.hash afterU &&
    !Pause.visargaRun ⟨s,.ru,.across (.voiced .labial true),s ++ ['ḥ']⟩)
    [String.mk (s ++ ['r'])]

private theorem shortUs_iff (s : List Char) (w : String) :
    w ∈ shortUs s ↔ w = String.mk (s ++ ['r']) := by
  have noGrade : Hiatus.substitute Hiatus.hash afterU ≠ true := by
    rw [ne_eq,Hiatus.exactRuHash.iff_spec]
    intro h
    exact (by simp [Hiatus.ShortA,Hiatus.lit] : ¬ Hiatus.ShortA (Hiatus.lit .u)) h.1.2.1
  have noBreath :
      Pause.visargaRun ⟨s,.ru,.across (.voiced .labial true),s ++ ['ḥ']⟩ ≠ true := by
    rw [ne_eq,Pause.exactVisarga.iff_spec]
    simp [Pause.Visarga,Pause.Environment,Pause.Hard]
  simp [shortUs,mem_gate,(Pause.ordinary s).1,Bool.eq_false_iff.mpr noGrade,
    Bool.eq_false_iff.mpr noBreath]

private def dental (s : String) :=
  gate (ConsonantChoice.finalVoiced {x := .t, right := [.bh], out := .d}) [s ++ "d"]

private theorem dental_iff (s w : String) : w ∈ dental s ↔ w = s ++ "d" := by
  rw [dental,mem_gate,ConsonantChoice.exactFinalVoiced.iff_spec]
  simp [ConsonantChoice.FinalVoicedSpec,ConsonantChoice.Voice]

private def beforeBh (citation : String) : List String :=
  match citation.toList.reverse with
  | 'ḥ' :: 'a' :: xs => shortAs (String.mk xs.reverse)
  | 'ḥ' :: 'u' :: xs => shortUs (xs.reverse ++ ['u'])
  | 't' :: xs => dental (String.mk xs.reverse)
  | _ => [citation]

private def connected (citation : String) : String :=
  match citation.toList.reverse with
  | 'ḥ' :: 'a' :: xs => String.mk xs.reverse ++ "o"
  | 'ḥ' :: 'u' :: xs => String.mk (xs.reverse ++ ['u','r'])
  | 't' :: xs => String.mk xs.reverse ++ "d"
  | _ => citation

private theorem beforeBh_iff (s w : String) : w ∈ beforeBh s ↔ w = connected s := by
  unfold beforeBh connected
  split <;> simp [shortAs_iff,shortUs_iff,dental_iff]

/-- Particle tasil uses extent, without a case ending or pronoun prerequisite. -/
def particles (h : Host) (e : Extent) :=
  (Adverbs.particle (h,e)).flatMap beforeBh

theorem particles_iff (h : Host) (e : Extent) (w : String) :
    w ∈ particles h e ↔
      (h = .named .pari ∧ e = .allSides ∧ w = "parito") ∨
      (h = .named .abhi ∧ e = .bothSides ∧ w = "abhito") := by
  simp only [particles,List.mem_flatMap,checked Adverbs.exactParticle,Adverbs.particleWord,
    Prod.mk.injEq,beforeBh_iff,or_and_right,exists_or,and_assoc,exists_and_left,exists_eq_left]
  rfl

def calendar (s : Adverbs.CalendarSource) :=
  (Adverbs.calendarRun s).flatMap beforeBh

def Year (b : Option B110.CalendarStem) (w : String) :=
  (b = some .puurva ∧ w = "parud") ∨ (b = some .puurvatara ∧ w = "parāri") ∨
  (b = some .idam ∧ w = "aiṣamo")

def Day (b : Option B110.CalendarStem) (w : String) :=
  (b = some .samaana ∧ w = "sadyo") ∨ (b = some .para ∧ w = "paredyavi") ∨
  (b = some .idam ∧ w = "adya") ∨ (b = some .puurva ∧ w = "pūrvedyur") ∨
  (b = some .anya ∧ w = "anyedyur") ∨ (b = some .anyatara ∧ w = "anyataredyur") ∨
  (b = some .itara ∧ w = "itaredyur") ∨ (b = some .apara ∧ w = "aparedyur") ∨
  (b = some .adhara ∧ w = "adharedyur") ∨ (b = some .ubhaya ∧ w = "ubhayedyur") ∨
  (b = some .uttara ∧ w = "uttaredyur")

-- connects: Panini.Certified.Adverbs | Panini.Certified.ConsonantChoice | calendar_iff | Year and day select distinct final consonants even for the same stem.
theorem calendar_iff (s : Adverbs.CalendarSource) (w : String) :
    w ∈ calendar s ↔ s.sourceCase = .loc ∧
      ((s.period = some .year ∧ Year s.stem w) ∨ (s.period = some .day ∧ Day s.stem w)) := by
  simp only [calendar,List.mem_flatMap,checked Adverbs.exactCalendar,Adverbs.calendarReading,
    Adverbs.yearForm,Adverbs.dayForm,beforeBh_iff,and_assoc,or_and_right,exists_or,
    exists_and_left,exists_eq_left]
  rfl

example : particles (.named .pari) .allSides = ["parito"] ∧
    particles (.named .pari) .bothSides = [] ∧
    calendar ⟨some .puurva,some .day,.loc⟩ = ["pūrvedyur"] ∧
    calendar ⟨some .puurva,some .year,.loc⟩ = ["parud"] ∧
    calendar ⟨some .puurva,some .year,.abl⟩ = [] := by decide

/-!
## Incoming tasi

The frame and the host classify the same nominal, for syntax and the
5.3.2 inventory respectively. Only the two fifth-case routes of 5.4.44–45
are supplied here. The former needs karmapravacanīya prati. The latter
excludes ruh and jahāti. An offer admits the phrase as well as the suffix.
Tasi and tasil have **identical** citation sounds in B109. Hence the
classification must inspect the affix after replacement.
-/

section Tasi

open AdverbialChanges

def eligible (f : Frame) : Prop :=
  f.ending = .fifth ∧ (f.link = .pratiKarmapravacaniya ∨
    (f.role = .source ∧ f.verb ≠ .ruh ∧ f.verb ≠ .jahati))

private def offered (f : Frame) (r : Result) :=
  tasi .fifth prati ⟨f,r⟩ || tasi .fifth source ⟨f,r⟩

private theorem offered_iff (f : Frame) (r : Result) (h : Allows ⟨f,r⟩ true .tasi) :
    offered f r = true ↔ eligible f := by
  rw [offered,Bool.or_eq_true,exactPrati.iff_spec,exactSource.iff_spec]
  simp only [WithPrati,FromSource,h,and_true,eligible]
  constructor
  · rintro (⟨hl,hc⟩|⟨hr,hc,hv,hj⟩)
    · exact ⟨hc,.inl hl⟩
    · exact ⟨hc,.inr ⟨hr,hv,hj⟩⟩
  · rintro ⟨hc,hl|⟨hr,hv,hj⟩⟩
    · exact .inl ⟨hl,hc⟩
    · exact .inr ⟨hr,hc,hv,hj⟩

private def changed (h : Host) : Tail :=
  if Adverbs.test Adverbs.replacementEvent ⟨(h,.known .tasi),.known .tasil⟩
  then .known .tasil else .known .tasi

/-- No suffix signifies the retained phrase. The flag records vibhakti status. -/
def incoming (f : Frame) (h : Host) : List (Option (Tail × Bool)) :=
  let t := changed h
  gate (offered f .phrase) [none] ++ gate (offered f (attach f true .tasi))
    [some (t,Adverbs.test Adverbs.designate ⟨t,.vibhakti⟩)]

def Status (h : Host) (x : Option (Tail × Bool)) : Prop :=
  x = none ∨ (Adverbs.inherited h ∧ x = some (.known .tasil,true)) ∨
    (¬ Adverbs.inherited h ∧ x = some (.known .tasi,false))

-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.Adverbs | incoming_iff | The fifth-case offer feeds replacement and designation while keeping the optional phrase.
theorem incoming_iff (f : Frame) (h : Host) (x : Option (Tail × Bool)) :
    x ∈ incoming f h ↔ eligible f ∧ Status h x := by
  have ph : Allows ⟨f,.phrase⟩ true .tasi := .inl rfl
  have af : Allows ⟨f,attach f true .tasi⟩ true .tasi := by
    right
    refine ⟨_,rfl,?_⟩
    simp [material]
  have y : Adverbs.test Adverbs.designate ⟨.known .tasil,.vibhakti⟩ = true := by
    rw [Adverbs.exactVibhakti.iff_spec]
    simp [Adverbs.inSection]
  have n : Adverbs.test Adverbs.designate ⟨.known .tasi,.vibhakti⟩ = false := by
    rw [Bool.eq_false_iff,ne_eq,Adverbs.exactVibhakti.iff_spec]
    simp [Adverbs.inSection]
  have event : Adverbs.test Adverbs.replacementEvent
      ⟨(h,.known .tasi),.known .tasil⟩ = true ↔ Adverbs.inherited h := by
    rw [Adverbs.exactTasi.iff_spec]
    simp [Adverbs.replacement]
  simp only [incoming,List.mem_append,mem_gate,List.mem_singleton,offered_iff _ _ ph,
    offered_iff _ _ af,changed]
  by_cases k : Adverbs.inherited h
  · simp [event.mpr k,Status,k,y,and_or_left]
  · simp [mt event.mp k,Status,k,n,and_or_left]

example : incoming {parts := ["etad"],ending := .fifth,role := .source} (.named .etad)
      = [none,some (.known .tasil,true)] ∧
    incoming {parts := ["dvi"],ending := .fifth,role := .source} (.named .dvi)
      = [none,some (.known .tasi,false)] ∧
    incoming {parts := ["etad"],ending := .fifth,role := .source,verb := .ruh}
      (.named .etad) = [] := by decide

end Tasi

private def etadStems (a : Affix) :=
  Adverbs.defaultStem .etad "a" (.named .etad,.known a)

private theorem etad_iff (a : Affix) (s : String) :
    s ∈ etadStems a ↔ Adverbs.inSection (.known a) ∧ s = "a" := by
  rw [etadStems,checked Adverbs.exactEtadDefault]
  simp

/-- Restrict the frame to simplex etad. Only the derived option continues. -/
def etadFromTasi (f : AdverbialChanges.Frame) :=
  (incoming {f with parts := ["etad"]} (.named .etad)).flatMap fun
    | some (.known a,true) => (etadStems a).flatMap fun s => beforeBh (B109.joinForm a s)
    | _ => []

theorem etadFromTasi_iff (f : AdverbialChanges.Frame) (w : String) :
    w ∈ etadFromTasi f ↔ eligible f ∧ w = "ato" := by
  have allowed : Adverbs.inherited (.named .etad) := by simp [Adverbs.inherited]
  have sectionT : Adverbs.inSection (.known .tasil) := by simp [Adverbs.inSection]
  simp only [etadFromTasi,List.mem_flatMap,incoming_iff,Status,allowed,not_true_eq_false,
    true_and,false_and,or_false,and_assoc,or_and_right,exists_and_left,exists_or,exists_eq_left]
  simp only [List.mem_flatMap,List.not_mem_nil,false_or,etad_iff,sectionT,true_and,exists_eq_left,
    beforeBh_iff]
  rfl

/-!
## The bhavat construction

Here the base is tad, yad or etad. Restrict place to an ordinary spatial
locative. The ordinary ablative and locative options remain available,
with 5.3.14 supplying the *other* cases. The two candidates use their
own actual stems to check the corpus and to build the eventual surface
form. Bhavat is given its masculine singular spelling in the source case.
The input does not supply the adverb stem.
-/

inductive Base where
  | tad | yad | etad
  deriving DecidableEq

def Base.host : Base → Host
  | .tad => .named .tad
  | .yad => .named .yad
  | .etad => .named .etad

def Base.key : Base → String
  | .tad => "tad"
  | .yad => "yad"
  | .etad => "etad"

inductive Form where
  | tasil | tral
  deriving DecidableEq

def Form.affix : Form → Affix
  | .tasil => .tasil
  | .tral => .tral

def Form.ending : Form → TimeWord.Ending
  | .tasil => .tasil
  | .tral => .tral

def Form.usual : Form → Case
  | .tasil => .abl
  | .tral => .loc

private def stems (b : Base) (a : Form) :=
  match b with
  | .etad => etadStems a.affix
  | .tad => TimeWord.relatives 't' a.ending
  | .yad => TimeWord.relatives 'y' a.ending

private def stem : Base → String
  | .tad => "ta"
  | .yad => "ya"
  | .etad => "a"

private theorem stems_iff (b : Base) (a : Form) (s : String) :
    s ∈ stems b a ↔ s = stem b := by
  cases b with
  | tad => exact TimeWord.dental_iff 't' (.inl rfl) a.ending s
  | yad => exact TimeWord.dental_iff 'y' (.inr rfl) a.ending s
  | etad => cases a <;> simp [stems,etad_iff,Form.affix,Adverbs.inSection,stem]

structure Input where
  base : Base
  sourceCase : Case
  vedic : Bool := false
  corpus : List Diminutives.Evidence := []

def companion : Case → String
  | .nom => "bhavān"
  | .acc => "bhavantam"
  | .instr => "bhavatā"
  | .dat => "bhavate"
  | .gen | .abl => "bhavataḥ"
  | .loc => "bhavati"

private def context (i : Input) (s : String) : Diminutives.Context :=
  {host := if i.base = .tad then .tad else .furtherPronoun i.base.key s
   sourceCase := i.sourceCase, vedic := i.vedic, corpus := i.corpus, companion := "bhavat"}

private def regular (i : Input) (a : Form) :=
  match a with
  | .tasil => Adverbs.test Adverbs.fromAblative ⟨(i.base.host,i.sourceCase),a.affix⟩
  | .tral => Adverbs.test Adverbs.fromLocative ⟨(i.base.host,i.sourceCase),a.affix⟩

private theorem regular_iff (i : Input) (a : Form) :
    regular i a = true ↔ i.sourceCase = a.usual := by
  have k : Adverbs.inherited i.base.host := by
    cases i.base <;> simp [Adverbs.inherited,Base.host]
  cases a <;> simp [regular,Adverbs.exactAblative.iff_spec,Adverbs.exactLocative.iff_spec,
    Adverbs.ablativeLicense,Adverbs.locativeLicense,k,Form.affix,Form.usual]

def citation : Base → Form → String
  | .tad,.tasil => "tataḥ"
  | .tad,.tral => "tatra"
  | .yad,.tasil => "yataḥ"
  | .yad,.tral => "yatra"
  | .etad,.tasil => "ataḥ"
  | .etad,.tral => "atra"

def surface : Base → Form → String
  | .tad,.tasil => "tato"
  | .tad,.tral => "tatra"
  | .yad,.tasil => "yato"
  | .yad,.tral => "yatra"
  | .etad,.tasil => "ato"
  | .etad,.tral => "atra"

def Established (i : Input) (a : Form) :=
  i.base = .tad ∨ ∃ r ∈ i.corpus, r.honorific = "bhavat" ∧ r.phraseCase = i.sourceCase ∧
    r.lexicalKey = i.base.key ∧ r.vedic = i.vedic ∧ r.adverb = citation i.base a

private theorem extension_iff (i : Input) (a : Form) :
    Diminutives.run Diminutives.extend ⟨context i (stem i.base),a.affix⟩ = true ↔
    i.sourceCase ≠ a.usual ∧ Established i a := by
  rw [Diminutives.exactBhavat.iff_spec]
  cases h : i.base <;> cases a <;>
    simp [Diminutives.extensionSpec,Diminutives.Locative,Diminutives.Witnessed,
      Diminutives.AdverbHost.parts,context,h,Established,Form.affix,Form.usual,
      Base.key,stem,citation] <;> rfl

private theorem realization (i : Input) (a : Form) :
    connected (Diminutives.word (context i (stem i.base)) a.affix) = surface i.base a := by
  cases i with
  | mk b c v rs => cases b <;> cases a <;> rfl

private def attempt (i : Input) (a : Form) :=
  (stems i.base a).flatMap fun s =>
    let x := context i s
    gate (regular i a || Diminutives.run Diminutives.extend ⟨x,a.affix⟩)
      (beforeBh (Diminutives.word x a.affix))

private theorem attempt_iff (i : Input) (a : Form) (w : String) :
    w ∈ attempt i a ↔ (i.sourceCase = a.usual ∨ Established i a) ∧
      w = surface i.base a := by
  simp only [attempt,List.mem_flatMap,stems_iff,exists_eq_left,mem_gate,Bool.or_eq_true,
    regular_iff,extension_iff,beforeBh_iff,realization]
  by_cases h : i.sourceCase = a.usual <;> simp [h]

def phrases (i : Input) :=
  ([Form.tasil,.tral].flatMap (attempt i)).map fun s => s ++ " " ++ companion i.sourceCase

-- connects: Panini.Certified.Adverbs | Panini.Certified.Diminutives | phrases_iff | The generated pre-junction pronoun stem controls the citation test for each extra case.
theorem phrases_iff (i : Input) (w : String) :
    w ∈ phrases i ↔ ∃ a, (i.sourceCase = a.usual ∨ Established i a) ∧
      w = surface i.base a ++ " " ++ companion i.sourceCase := by
  have all (a : Form) : a ∈ [Form.tasil,.tral] := by cases a <;> decide
  simp only [phrases,List.mem_map,List.mem_flatMap,attempt_iff,all,true_and]
  constructor
  · rintro ⟨s,⟨a,h,rfl⟩,rfl⟩
    exact ⟨a,h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨_,⟨a,h,rfl⟩,rfl⟩

/-- The identical bhavataḥ of the ablative and genitive can be misleading.
An ablative phrase is always possible here. The same surface has a genitive
analysis precisely when *that* case has an independent normalized citation. -/
theorem ato_bhavatah (c : Case) (v : Bool) (rs : List Diminutives.Evidence) :
    "ato bhavataḥ" ∈ phrases ⟨.etad,c,v,rs⟩ ↔
      c = .abl ∨ (c = .gen ∧ ⟨"etad",v,.gen,"bhavat","ataḥ"⟩ ∈ rs) := by
  rw [phrases_iff]
  constructor
  · rintro ⟨a,h,w⟩
    have shape : a = .tasil ∧ (c = .abl ∨ c = .gen) := by
      change "ato bhavataḥ" = surface .etad a ++ " " ++ companion c at w
      cases c <;> cases a <;> simp [surface,companion] at w ⊢
    rcases shape with ⟨rfl,rfl|rfl⟩
    · exact .inl rfl
    rcases h with hc|hb|⟨⟨k,t,d,b,s⟩,hm,hh,hd,hk,ht,hs⟩
    · contradiction
    · contradiction
    simp only [Base.key,citation] at hh hd hk ht hs
    subst k t d b s
    exact .inr ⟨rfl,hm⟩
  · rintro (rfl|⟨rfl,hm⟩)
    · exact ⟨.tasil,.inl rfl,rfl⟩
    · exact ⟨.tasil,.inr (.inr ⟨_,hm,rfl,rfl,rfl,rfl,rfl⟩),rfl⟩

example : phrases ⟨.tad,.gen,false,[]⟩ = ["tato bhavataḥ","tatra bhavataḥ"] ∧
    phrases ⟨.yad,.loc,false,[]⟩ = ["yatra bhavati"] ∧
    phrases ⟨.etad,.abl,false,[]⟩ = ["ato bhavataḥ"] := by decide

/-- Synthetic evidence tests, including a wrong case, a wrong register and a
connected form supplied where a normalized citation was required. -/
example :
    phrases ⟨.etad,.gen,false,[⟨"etad",false,.abl,"bhavat","ataḥ"⟩,
      ⟨"etad",true,.gen,"bhavat","ataḥ"⟩,⟨"etad",false,.gen,"bhavat","ato"⟩]⟩ = [] ∧
    phrases ⟨.etad,.gen,false,[⟨"etad",false,.gen,"bhavat","ataḥ"⟩]⟩ =
      ["ato bhavataḥ"] ∧
    phrases ⟨.etad,.abl,false,[⟨"etad",false,.abl,"bhavat","atra"⟩]⟩ =
      ["ato bhavataḥ","atra bhavataḥ"] := by decide

/-- Even when the source rule is unavailable with ruh, an independently
analysed prati link can license the substitution. The case remains decisive. -/
example :
    let f : AdverbialChanges.Frame := {parts := ["etad"],ending := .fifth,role := .source}
    let g := {f with link := .pratiKarmapravacaniya}
    etadFromTasi f = ["ato"] ∧ etadFromTasi g = ["ato"] ∧
    etadFromTasi {f with verb := .ruh} = [] ∧
    etadFromTasi {g with verb := .ruh} = ["ato"] ∧
    etadFromTasi {g with ending := .seventh} = [] := by decide

end Panini.Whole.ParticleTime
