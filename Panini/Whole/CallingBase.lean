import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Certified.Tense
import Panini.Certified.Voices
import Panini.Certified.ActiveChoice
import Panini.Certified.RemainingVoices
import Panini.Certified.LexicalChanges
import Panini.Certified.Sandhi
import Panini.Certified.RepeatedBase
import Panini.Certified.FinalAlternations
import Panini.Certified.VerbAlternation
import Panini.Certified.StemChanges
import Panini.Certified.Declension

/-!
# Calling in the perfect

One agentive, simple hveñ, third singular, ordinary non-today past
without speaker perception. The preverbs are supplied in the analysis,
nearest first. The output is the verb without the preverbs. Sense,
beneficiary and word evidence are indexed by occurrence. Assume no
further grants, withdrawals, lexical variants or special discourse
constructions. Neither the causative nor the Vedic options are included.

Kāśikā 1.3.30–31 on the independent grounds, including a competitive
purpose of calling with āṅ. For the optional explicit indication of
fruit we follow the scope of 1.3.77 used in Panini.Whole.NayaVoice.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.31.htm

Kāśikā and Bālamanoramā, under abhyastasya ca (6.1.33 in the project).
The vocalization yielding hu precedes doubling. Compare juhāva and
juhuve. The two descriptions use the same copy-visible basis.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.33.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
The internal grade in ṇal takes precedence over uvaṅ. In eś there
is no ṇ marker. In either case jh of the copy is treated separately
from the root h, with deaspiration left until the end.
-/

namespace Panini.Whole.CallingBase
open Batch Certified Grammar Derivation
open B018 (Pada)
open B008 (oral)

structure Input where
  root : String
  party : Personal.Party
  event : Nat
  time : Tense.Calendar
  associate : Option B018.Associate := none
  seen : List Nat := []
  between : List String := []
  left : List Voices.Left := []
  senses : List (Nat × Voices.Meaning) := []
  facts : List (Nat × ActiveChoice.Fact) := []

def citation : List B008.Phone :=
  [.c .h,.c .v,oral .e,.c (.stop .palatal .nasal)]
def log := Markers.parse .root citation

theorem source :
    ItMarkers.finalSpec {domain := .root,text := citation,pos := 3,span := citation.drop 3} ∧
    Markers.spell (Markers.source log) = "hveñ" ∧
    Markers.spell (Markers.audible log) = "hve" ∧
    log.any Markers.byBenefit = true ∧ log.any Markers.fixed = false :=
  ⟨(ItMarkers.exactFinal.iff_spec _).mp rfl,rfl,rfl,rfl,rfl⟩

def perfectSite (x : Input) : Tense.Scene :=
  {time := x.time,event := x.event,perceptions := x.seen,result := .give .lit}

def Occasion (x : Input) :=
  x.event ∉ x.seen ∧ Tense.Earlier x.time ∧
  B018.agree x.party.id x.associate = .prathama ∧ x.party.count = 1

def applicable (x : Input) :=
  Tense.perfect (perfectSite x) &&
    decide (Personal.controller x.party x.associate = some ⟨.prathama,.eka⟩)

theorem applicable_iff (x : Input) : applicable x = true ↔ Occasion x := by
  simp only [applicable,Bool.and_eq_true,Tense.exactPerfect.iff_spec,Tense.PerfectLaw,
    Tense.Indirect,decide_eq_true_eq,Personal.controller_iff,Personal.CountFits]
  simp [Occasion,perfectSite,and_assoc,eq_comm]

def first (p : Pada) := Agreement.make p .prathama .eka

def context (x : Input) : Voices.Query :=
  {root := .hve,actor := x.party.id,event := x.event,left := x.left,
   senses := x.senses,proposed := .ting (first .atmane).index}

def purpose (x : Input) : ActiveChoice.Query :=
  {stem := .plain .other,actor := x.party.id,event := x.event,facts := x.facts,
   marks := if log.any Markers.byBenefit then [.nya] else [],
   candidate := .ting (first .atmane).index}

def Near (x : Input) (w : B016.Word) :=
  ∃ n tail, x.left = List.replicate n .augment ++ .preverb w :: tail

def Forced (x : Input) :=
  (Near x .ni ∨ Near x .sam ∨ Near x .upa ∨ Near x .vi) ∨
  (Near x .aang ∧ (x.event, Voices.Meaning.rivalry) ∈ x.senses)

def Fruit (x : Input) :=
  ∃ i, (x.event, ActiveChoice.Fact.principal i x.party.id) ∈ x.facts

def Said (x : Input) :=
  ∃ i, (x.event, ActiveChoice.Fact.principal i x.party.id) ∈ x.facts ∧
    (x.event, ActiveChoice.Fact.cue i x.party.id) ∈ x.facts

def requiresMiddle (x : Input) :=
  Voices.run Voices.calls (context x) || Voices.run Voices.challenge (context x) ||
    ActiveChoice.benefitMiddle ActiveChoice.marked (purpose x)
def explicit (x : Input) := ActiveChoice.both ActiveChoice.explicitWord (purpose x)

theorem grants (x : Input) :
    (requiresMiddle x = true ↔ Forced x ∨ (Fruit x ∧ ¬Said x)) ∧
    (explicit x = true ↔ Said x) := by
  have v : Voices.Grant (context x) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have m : ActiveChoice.Middle (purpose x) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have k : ActiveChoice.MarkedBase (purpose x) := .inr (.head _)
  simp only [requiresMiddle,explicit,Bool.or_eq_true,Voices.exactCalls.iff_spec,
    Voices.exactChallenge.iff_spec,Voices.Calling,Voices.RivalCall,v,
    ActiveChoice.exactMarked.iff_spec,ActiveChoice.ForActor,ActiveChoice.exactWord.iff_spec,
    ActiveChoice.Explicit,m,k,true_or,or_true,true_and,and_true]
  simp [Forced,Near,Voices.Before,Voices.Means,context,Fruit,Said,
    ActiveChoice.VerbEvidence,ActiveChoice.WordEvidence,ActiveChoice.Has,purpose]

/-- One surviving reason suffices to defeat the residue. Its full
disjunction is computed before testing whether this ledger is empty. -/
def ledger (x : Input) : RemainingVoices.Residual :=
  ⟨{occurrence := x.event,facts := [],
    grounds := if requiresMiddle x then [⟨x.event,0,.atmane,[]⟩] else []},
   {member := .ting (first .parasmai).index}⟩

theorem residual (x : Input) :
    RemainingVoices.defaultRun (ledger x) = true ↔ ¬(Forced x ∨ (Fruit x ∧ ¬Said x)) := by
  have p : RemainingVoices.acceptP (ledger x).test :=
    ⟨rfl,rfl,.inl ⟨0,rfl,by decide⟩⟩
  rw [RemainingVoices.exactResidual.iff_spec,RemainingVoices.defaultSpec,
    and_iff_left p,← (grants x).1]
  cases e : requiresMiddle x <;> simp [RemainingVoices.valid,ledger,e]

def Available (x : Input) : Pada → Prop
  | .parasmai => ¬Forced x ∧ (¬Fruit x ∨ Said x)
  | .atmane => Forced x ∨ Fruit x

def voices (x : Input) : List Pada :=
  if RemainingVoices.defaultRun (ledger x) then
    if explicit x then [.parasmai,.atmane] else [.parasmai]
  else [.atmane]

-- connects: Panini.Certified.Voices | Panini.Certified.ActiveChoice | voice_iff | An upasarga can defeat the word-based option even when the word and principal result refer to the same event.
theorem voice_iff (x : Input) (p : Pada) : p ∈ voices x ↔ Available x p := by
  have help : Said x → Fruit x := fun ⟨i,h,_⟩ => ⟨i,h⟩
  classical
  unfold voices
  simp only [residual,(grants x).2]
  by_cases h : Forced x <;> by_cases a : Fruit x <;> by_cases b : Said x <;>
    cases p <;> simp_all [Available]

theorem some_voice (x : Input) : ∃ p, Available x p := by
  simp only [← voice_iff]
  unfold voices
  split
  · split <;> exact ⟨.parasmai,by simp⟩
  · exact ⟨.atmane,by simp⟩

/-! ## The selected ending and the root on which copying operates -/

def cell (p : Pada) : AgreementEndings.Cell :=
  ⟨.lit,Personal.to62 p,.prathama,.sg⟩

def substitute : Pada → String
  | .parasmai => (B061.perfectActive .praSg).citation
  | .atmane => (B061.middle .lit .praSg).citation

def Substitution (p : Pada) (s : String) :=
  AgreementEndings.assignment ⟨cell p,(first p).citation⟩ ∧
  match p with
  | .parasmai => AgreementEndings.perfectSpec ⟨cell p,s⟩
  | .atmane => AgreementEndings.middleSpec .perfect ⟨cell p,s⟩

theorem substitute_iff (p : Pada) (s : String) :
    Substitution p s ↔ s = substitute p := by
  have h : AgreementEndings.assignment ⟨cell p,(first p).citation⟩ := by
    apply (AgreementEndings.exactTing.iff_spec _).mp
    cases p <;> rfl
  unfold Substitution
  rw [and_iff_right h]
  cases p
  · rw [← AgreementEndings.exactPerfectActive.iff_spec]
    change AgreementEndings.test AgreementEndings.perfect ⟨cell .parasmai,s⟩ = true ↔ _
    rw [AgreementEndings.test_iff]
    exact List.mem_singleton
  · rw [← AgreementEndings.exactPerfectMiddle.iff_spec]
    change (true && true && ((AgreementEndings.Middle.perfect,substitute .atmane) ==
      (AgreementEndings.Middle.perfect,s))) = true ↔ _
    simp only [Bool.true_and,beq_iff_eq,Prod.mk.injEq,true_and]
    exact eq_comm

def retro : B008.Phone := .c (.stop .retroflex .nasal)
def teaching (s : String) : List B008.Phone :=
  if s = "ṇal" then [retro,oral .a,.c .l]
  else if s = "eś" then [oral .e,.c .sh]
  else []

def parsed (s : String) := Markers.parse Markers.inflection (teaching s)
def ending (s : String) := (Markers.spell (Markers.audible (parsed s))).toList
def marked (s : String) := (Markers.deleted (parsed s)).contains retro

def Known (s : String) := s = "ṇal" ∨ s = "eś"

def Analyzed (s : String) : Prop :=
  Markers.spell (Markers.source (parsed s)) = s ∧
  ((s = "ṇal" ∧
    RemainingVoices.markSpec ⟨.affix .other,true,[.«ṇ»,.a,.l],0,.«ṇ»⟩ ∧
    ItMarkers.finalSpec {domain := Markers.inflection,text := teaching s,pos := 2,span := [.c .l]} ∧
    ItMarkers.deletionSpec ⟨[.it retro [],.sound (oral .a),.it (.c .l) []],
      Markers.audible (parsed s)⟩ ∧ marked s = true ∧ ending s = ['a']) ∨
   (s = "eś" ∧
    ItMarkers.finalSpec {domain := Markers.inflection,text := teaching s,pos := 1,span := [.c .sh]} ∧
    ItMarkers.deletionSpec ⟨[.sound (oral .e),.it (.c .sh) []],
      Markers.audible (parsed s)⟩ ∧ marked s = false ∧ ending s = ['e']))

theorem analyzed (s : String) (h : Known s) : Analyzed s := by
  rcases h with rfl | rfl
  · exact ⟨rfl,.inl ⟨rfl,(RemainingVoices.exactCutu.iff_spec _).mp rfl,
      (ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl,
      rfl,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨rfl,(ItMarkers.exactFinal.iff_spec _).mp rfl,
      (ItMarkers.exactDeletion.iff_spec _).mp rfl,rfl,rfl⟩⟩

def hva : B123.Block := ⟨[.h,.v],.aa,[]⟩

def atA (s : String) : LexicalChanges.FinalSite :=
  ⟨.upadesaRoot,B123.consonants Reduplication.hve.onset,.vow Reduplication.hve.vowel,
   some ⟨.lit,if marked s then some .nn else none,if marked s then [.l] else [.sh]⟩,
   hva.text⟩

def contract : Sandhi.Samprasarana :=
  ⟨⟨Sandhi.basic .u,Sandhi.aa,true,[Sandhi.basic .u]⟩,some .v,.atVocalization,false⟩

def host (s : String) :=
  B123.vocalise (if LexicalChanges.lexA (atA s) then hva else Reduplication.hve)

theorem preparation (s : String) (h : Known s) :
    LexicalChanges.FinalA (atA s) ∧ Sandhi.Vocalized contract ∧ host s = Reduplication.hu := by
  refine ⟨(LexicalChanges.exactFinalA.iff_spec _).mp ?_,
    (Sandhi.exactVocalized.iff_spec _).mp rfl,?_⟩ <;> rcases h with rfl | rfl <;> rfl

def twice := B123.double (.one Reduplication.hu)

structure Joint where
  affix : String
  pair : B123.Copies
  deriving DecidableEq, Repr

def supply (p : Pada) : Joint :=
  let s := substitute p
  ⟨s,B123.double (.one (host s))⟩

def site (x : Input) (d : B123.Copies) : LexicalChanges.HveSite :=
  ⟨x.root,some .lit,x.between,(d.first,d.second)⟩

def ask (j : Joint) : Reduplication.Doubling :=
  ⟨.root 0 (.one (host j.affix)),.other,.lit,.other,false,.copied j.pair⟩

def Direct (x : Input) := x.root = "hveñ" ∧ x.between = []
def Valid (x : Input) := Occasion x ∧ Direct x

def Prepared (x : Input) (p : Pada) (j : Joint) :=
  Occasion x ∧ Available x p ∧ Substitution p j.affix ∧ Analyzed j.affix ∧
  LexicalChanges.FinalA (atA j.affix) ∧ Sandhi.Vocalized contract ∧
  LexicalChanges.Calls (site x j.pair) ∧ Reduplication.Perfect (ask j)

theorem supplied (p : Pada) : Known (substitute p) ∧ (supply p).pair = twice := by
  cases p
  · exact ⟨.inl rfl,rfl⟩
  · exact ⟨.inr rfl,rfl⟩

theorem copy_iff (j : Joint) :
    Reduplication.Perfect (ask j) ↔ j.pair = B123.double (.one (host j.affix)) := by
  rw [← Reduplication.exactLit.iff_spec]
  simp [ask,Reduplication.perform,Reduplication.litSite,Reduplication.choices,
    List.contains_iff_mem]

theorem direct_iff (x : Input) :
    LexicalChanges.Calls (site x twice) ↔ Direct x := by
  simp [LexicalChanges.Calls,site,Direct,twice,B123.double,B123.choose]

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.Reduplication | prepared_iff | The pre-copy proposal must agree in both occurrences with the actual ordinary liṭ doubling of the effective host.
theorem prepared_iff (x : Input) (p : Pada) (j : Joint) :
    Prepared x p j ↔ Valid x ∧ Available x p ∧ j = supply p := by
  have k := (supplied p).1
  obtain ⟨ha,hc,_⟩ := preparation _ k
  rw [Prepared,substitute_iff,copy_iff]
  constructor
  · rintro ⟨o,v,e,_,_,_,g,h⟩
    have id : j = supply p := by
      rcases j with ⟨a,d⟩
      simp only at e h
      subst a d
      rfl
    rw [id,(supplied p).2] at g
    exact ⟨⟨o,(direct_iff x).mp g⟩,v,id⟩
  · rintro ⟨⟨o,g⟩,v,rfl⟩
    refine ⟨o,v,rfl,analyzed _ k,ha,hc,?_,rfl⟩
    rw [(supplied p).2,direct_iff]
    exact g

def start (x : Input) :=
  if applicable x && LexicalChanges.preCopy (site x twice) then
    (voices x).map fun p => (p,supply p)
  else []

theorem start_iff (x : Input) (p : Pada) (j : Joint) :
    (p,j) ∈ start x ↔ Prepared x p j := by
  classical
  simp only [start,Bool.and_eq_true,applicable_iff,LexicalChanges.exactCall.iff_spec,
    direct_iff,prepared_iff,Valid]
  split <;> simp_all [List.mem_map,voice_iff,eq_comm,and_assoc]
  exact ⟨fun ⟨_,a,e,h⟩ => e.symm ▸ And.intro a h,
    fun ⟨a,h⟩ => ⟨p,a,rfl,h⟩⟩

def beginCall : Pass Input Pada Joint where
  accepts := Valid
  allows := Prepared
  run := start
  checked := start_iff
  progress x := by
    obtain ⟨p,v⟩ := some_voice x
    exact ⟨fun h => ⟨p,supply p,(prepared_iff ..).mpr ⟨h,v,rfl⟩⟩,
      fun ⟨_,_,h⟩ => ((prepared_iff ..).mp h).1⟩

/-! ## Resolve the two vowel treatments on the second occurrence -/

def Ready (j : Joint) := Known j.affix ∧ j.pair = twice

/-- Restricted alphabet. The entry check excludes all other inputs
before these projections are used. -/
def sound : B123.Phone → Option Sound
  | .con .h => some .h
  | .vow .u => some .u
  | _ => none

def earlier (j : Joint) := j.pair.first.text.filterMap sound
def later (j : Joint) := j.pair.second.text.filterMap sound

theorem reading (j : Joint) (h : Ready j) :
    earlier j = [.h,.u] ∧ later j = [.h,.u] ∧
    (earlier j).length + (later j).length = j.pair.text.length := by
  obtain ⟨_,e⟩ := h
  unfold earlier later
  rw [e]
  exact ⟨rfl,rfl,rfl⟩

def copyMark (j : Joint) : Reduplication.Mark :=
  ⟨.chapter j.pair,⟨0,(earlier j).length⟩⟩

def palate (j : Joint) (pal : Sound) : RepeatedBase.Site :=
  let xs := (earlier j).tail.map B126.Phone.p
  {trigger := .lit,root := "hveñ",focus := .p ((earlier j).head?.getD .a),
   rest := xs,out := .p pal :: xs}

def unaspirate (j : Joint) (pal finalStop : Sound) : FinalAlternations.Copy :=
  ⟨Reduplication.mark false (copyMark j),pal,finalStop⟩

def Initial (j : Joint) (pal finalStop : Sound) :=
  Reduplication.Abhyasa (copyMark j) ∧
  RepeatedBase.PalatalSpec (palate j pal) ∧ FinalAlternations.CopySpec (unaspirate j pal finalStop)

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.FinalAlternations | initial_iff | Only the earlier hu is marked, so the jh it yields is the target for deaspiration.
theorem initial_iff (j : Joint) (h : Ready j) (pal finalStop : Sound) :
    Initial j pal finalStop ↔ pal = .jh ∧ finalStop = .j := by
  have hm : Reduplication.mark false (copyMark j) = true := by
    rcases j with ⟨s,d⟩
    obtain ⟨_,rfl⟩ := h
    rfl
  have hp : RepeatedBase.PalatalSpec (palate j pal) ↔ pal = .jh := by
    constructor
    · rintro ⟨_,y,m,e⟩
      simp [RepeatedBase.PalatalMate,palate,(reading j h).1] at m
      simp [RepeatedBase.SiteResult,palate,(reading j h).1,m] at e
      exact e
    · rintro rfl
      apply (RepeatedBase.exactPalatal.iff_spec _).mp
      unfold palate
      rw [(reading j h).1]
      rfl
  rw [Initial,← Reduplication.exactAbhyasa.iff_spec,hm,hp,
    ← FinalAlternations.exactCopy.iff_spec,FinalAlternations.copyRun,unaspirate]
  simp only [hm,true_and,Bool.true_and,beq_iff_eq]
  apply and_congr_right
  rintro rfl
  change some Sound.j = some finalStop ↔ _
  exact Option.some.injEq .. |>.to_iff |>.trans eq_comm

def before (j : Joint) (pal : Sound) :=
  (pal :: (earlier j).tail ++ (later j).dropLast).map B175.code

def lastChar (j : Joint) := B175.code ((later j).getLast?.getD .a)

def rise (j : Joint) (pal : Sound) (out : List Char) : VerbAlternation.Site :=
  {left := before j pal,trial := lastChar j,right := [],abhyasta := true,
   a := {cls := .ardha, text := ending j.affix, tin := true,
         marks := if marked j.affix then [.nn] else [],
         tag := if marked j.affix then .nal else .other},out}

def extendU (j : Joint) (pal : Sound) (out : List Char) : StemChanges.Simple :=
  {left := before j pal,last := lastChar j,source := .root,
   following := {tag := .other,sounds := ending j.affix},out}

def edge (s : String) (vowel : Sound) (z : B126.Form) : Sandhi.Window :=
  let y := Sandhi.basic (if ending s = ['a'] then .a else .e)
  ⟨Sandhi.basic vowel,y,true,z.map Sandhi.Letter.ordinary ++ [y]⟩

def slp (xs : B126.Form) := (Phonemes.slp (xs.map Phonemes.from126)).toList

def spell (finalStop : Sound) (xs : List Char) :=
  (Phonemes.slpToIAST? (String.mk (B175.code finalStop :: xs.tail))).getD ""

inductive Route where
  | vrddhi | uvang
  deriving DecidableEq, Repr

/-- The independent specification quantifies over whole grade candidates,
expansions and possible uvaṅ results. An extension is legitimate only
when *no* final-grade proposal is possible at this very boundary. -/
def Contact (j : Joint) (pal finalStop : Sound) (r : Route) (w : String) : Prop :=
  match r with
  | .vrddhi =>
    ∃ vowel z, VerbAlternation.Last (rise j pal (before j pal ++ [B175.code vowel])) ∧
      Sandhi.BeforeVowel Sandhi.ecRows (edge j.affix vowel z) ∧
      w = spell finalStop (before j pal ++ slp z ++ ending j.affix)
  | .uvang =>
    (∀ g, ¬VerbAlternation.Last (rise j pal g)) ∧
    ∃ u, StemChanges.Extended (extendU j pal u) ∧ w = spell finalStop (u ++ ending j.affix)

def Finished (j : Joint) (r : Route) (w : String) :=
  Ready j ∧ ∃ pal finalStop, Initial j pal finalStop ∧ Contact j pal finalStop r w

def activeJoint : Joint := ⟨"ṇal",twice⟩
def middleJoint : Joint := ⟨"eś",twice⟩

theorem alternatives (j : Joint) :
    Ready j ↔ j = activeJoint ∨ j = middleJoint := by
  rcases j with ⟨s,d⟩
  simp [Ready,Known,activeJoint,middleJoint,or_and_right]

theorem grade_iff (j : Joint) (h : Ready j) (g : List Char) :
    VerbAlternation.Last (rise j .jh g) ↔ j.affix = "ṇal" ∧ g = ['J','u','h','O'] := by
  rw [← VerbAlternation.exactLast.iff_spec]
  rcases (alternatives j).mp h with rfl | rfl
  · change (true && true && (true && (g == ['J','u','h','O']))) = true ↔
      "ṇal" = "ṇal" ∧ _
    simp
  · exact iff_of_false Bool.false_ne_true (fun z => (by decide : "eś" ≠ "ṇal") z.1)

theorem extension_iff (j : Joint) (h : Ready j) (u : List Char) :
    StemChanges.Extended (extendU j .jh u) ↔ u = ['J','u','h','u','v'] := by
  rw [← StemChanges.exactExtended.iff_spec]
  rcases (alternatives j).mp h with rfl | rfl <;>
    change ([['J','u','h','u','v']].contains u = true ↔ _) <;>
    simp [List.contains_iff_mem]

theorem expansion_iff (z : B126.Form) :
    Sandhi.BeforeVowel Sandhi.ecRows (edge "ṇal" .au z) ↔ z = [.aa,.p .v] := by
  rw [← Sandhi.exactExpansion.iff_spec]
  change (true && true && [[Sandhi.aa,Sandhi.basic .v,Sandhi.basic .a]].contains
    (z.map Sandhi.Letter.ordinary ++ [Sandhi.basic .a])) = true ↔ _
  have inj : ∀ x y, Sandhi.Letter.ordinary x = Sandhi.Letter.ordinary y → x = y := by
    intro pal finalStop h
    exact Sandhi.Letter.ordinary.inj h
  have t : [Sandhi.aa,Sandhi.basic .v,Sandhi.basic .a] =
      [B126.Phone.aa,.p .v].map Sandhi.Letter.ordinary ++ [Sandhi.basic .a] := rfl
  simp only [Bool.true_and,List.contains_iff_mem,List.mem_singleton,t,
    List.append_cancel_right_eq]
  exact List.map_inj_right inj

/-- The raw positive uvaṅ test succeeds *even in the active*. Applying it
first would lose the environment for 7.2.115. -/
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.StemChanges | conflict | Both prescriptions see the same u before the active pal, but the extension ceases to apply on the raised stem.
theorem conflict :
    StemChanges.Extended (extendU activeJoint .jh "Juhuv".toList) ∧
    VerbAlternation.Last (rise activeJoint .jh "JuhO".toList) ∧
    ∀ w, ¬StemChanges.Extended {extendU activeJoint .jh w with last := 'O'} := by
  refine ⟨(extension_iff _ ⟨.inl rfl,rfl⟩ _).mpr rfl,
    (grade_iff _ ⟨.inl rfl,rfl⟩ _).mpr ⟨rfl,rfl⟩,fun w => ?_⟩
  rw [← StemChanges.exactExtended.iff_spec]
  exact Bool.false_ne_true

theorem contact_iff (j : Joint) (h : Ready j) (r : Route) (w : String) :
    Contact j .jh .j r w ↔
    (j = activeJoint ∧ r = .vrddhi ∧ w = "juhāva") ∨
    (j = middleJoint ∧ r = .uvang ∧ w = "juhuve") := by
  have hcode (x : Sound) : B175.code x = 'O' ↔ x = .au := by cases x <;> decide
  cases r
  · simp only [Contact,grade_iff j h]
    rcases (alternatives j).mp h with rfl | rfl
    · have letter (vowel : Sound) :
          before activeJoint .jh ++ [B175.code vowel] = ['J','u','h','O'] ↔ vowel = .au := by
        change ['J','u','h',B175.code vowel] = ['J','u','h','O'] ↔ _
        simp [hcode]
      have word : spell .j (before activeJoint .jh ++ slp [.aa,.p .v] ++ ending "ṇal")
          = "juhāva" := rfl
      have e : activeJoint.affix = "ṇal" := rfl
      simp [letter,e,expansion_iff]
      exact iff_of_eq (congrArg (w = ·) word)
    · have e : middleJoint.affix ≠ "ṇal" := by decide
      have n : middleJoint ≠ activeJoint := by decide
      simp [e,n]
  · simp only [Contact,grade_iff j h,extension_iff j h]
    rcases (alternatives j).mp h with rfl | rfl
    · have e : activeJoint.affix = "ṇal" := rfl
      have n : activeJoint ≠ middleJoint := by decide
      simp [e,n]
    · have e : middleJoint.affix ≠ "ṇal" := by decide
      have word : spell .j (['J','u','h','u','v'] ++ ending middleJoint.affix)
          = "juhuve" := rfl
      simp [e]
      exact iff_of_eq (congrArg (w = ·) word)

/-- Another competing proposal on the provisional hvā would have targeted
ṇal itself. Check the actual root unchanged by deletion of the new copy.
This compares the inputs of 7.1.34, without proposing a second chronology.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.34.htm -/
-- connects: Panini.Certified.LexicalChanges | Panini.Certified.Declension | lost_au_site | After the prospective contraction has supplied hu, no outcome of the ā-final ṇal substitution remains.
theorem lost_au_site (x : Input) (j : Joint) (h : Prepared x .parasmai j) :
    Declension.perfectSpec ⟨"hvā".toList,j.affix,"hvāau".toList⟩ ∧
    ∀ z, ¬Declension.perfectSpec ⟨(later j).map B175.code,j.affix,z⟩ := by
  obtain ⟨_,_,rfl⟩ := (prepared_iff ..).mp h
  refine ⟨(Declension.perfectAu.iff_spec _).mp rfl,fun z => ?_⟩
  rw [← Declension.perfectAu.iff_spec]
  exact Bool.false_ne_true

/-! ## Execution and certification of the composite -/

/-- Build the full grade candidate, then expand its final diphthong.
Only on failure of the grade test do we attempt the uvaṅ candidate. -/
def join (j : Joint) (pal : Sound) : Option (Route × List Char) := do
  let base := before j pal
  let g := VerbAlternation.vrddhi (lastChar j)
  if VerbAlternation.lastRun (rise j pal (base ++ g)) then
    let vowel ← [Sound.e,.o,.ai,.au].find? fun x => [B175.code x] == g
    let z := B126.ecExpansion vowel
    guard (Sandhi.beforeVowel Sandhi.ec (edge j.affix vowel z))
    return (.vrddhi,base ++ slp z ++ ending j.affix)
  else
    let u := base ++ ['u','v']
    guard (StemChanges.extended (extendU j pal u))
    return (.uvang,u ++ ending j.affix)

def finish (j : Joint) : Option (Route × String) := do
  guard (Reduplication.mark false (copyMark j))
  guard (RepeatedBase.toPalatal (palate j .jh))
  let (r,letters) ← join j .jh
  let stop ← FinalAlternations.grade .jh
  guard (FinalAlternations.copyRun (unaspirate j .jh stop))
  return (r,spell stop letters)

def lastPass (j : Joint) :=
  if (j.affix == "ṇal" || j.affix == "eś") && j.pair == twice then (finish j).toList
  else []

theorem final_iff (j : Joint) (r : Route) (w : String) :
    (r,w) ∈ lastPass j ↔ Finished j r w := by
  classical
  have gate : ((j.affix == "ṇal" || j.affix == "eś") && j.pair == twice) = true ↔ Ready j := by
    simp [Ready,Known]
  by_cases h : Ready j
  · have k : Finished j r w ↔ Contact j .jh .j r w := by
      unfold Finished
      constructor
      · rintro ⟨_,pal,stop,e,c⟩
        obtain ⟨rfl,rfl⟩ := (initial_iff j h pal stop).mp e
        exact c
      · exact fun c => ⟨h,.jh,.j,(initial_iff j h ..).mpr ⟨rfl,rfl⟩,c⟩
    rw [k,contact_iff j h]
    have n : activeJoint ≠ middleJoint := by decide
    rcases (alternatives j).mp h with rfl | rfl
    · rw [show lastPass activeJoint = [(.vrddhi,"juhāva")] from rfl]
      simp [n]
    · rw [show lastPass middleJoint = [(.uvang,"juhuve")] from rfl]
      simp [Ne.symm n]
  · simp [lastPass,gate,h,Finished]

def realize : Pass Joint Route String where
  accepts := Ready
  allows := Finished
  run := lastPass
  checked := final_iff
  progress j := by
    constructor
    · intro h
      rcases (alternatives j).mp h with rfl | rfl
      · exact ⟨.vrddhi,"juhāva",(final_iff ..).mp List.mem_cons_self⟩
      · exact ⟨.uvang,"juhuve",(final_iff ..).mp List.mem_cons_self⟩
    · exact fun ⟨_,_,h⟩ => h.1

theorem feeds : beginCall.Feeds realize := by
  intro x p j h
  obtain ⟨_,_,rfl⟩ := (prepared_iff x p j).mp h
  exact supplied p

def derive := beginCall.chain realize feeds

/-- The record includes the pada, the complete marked replacement, the
two actual occurrences before modification, and the winning treatment. -/
-- connects: Panini.Certified.Reduplication | Panini.Certified.VerbAlternation | exact_trace | Preserve each licensed liṭ copy and carry precisely its ending through competing vowel treatments.
theorem exact_trace (x : Input) (p : Pada) (j : Joint) (r : Route) (w : String) :
    ((p,j,r),w) ∈ derive.run x ↔ Prepared x p j ∧ Finished j r w :=
  derive.checked x (p,j,r) w

theorem no_dead_branch (x : Input) (p : Pada) (j : Joint)
    (h : (p,j) ∈ start x) : ∃ r w, ((p,j,r),w) ∈ derive.run x :=
  beginCall.continues realize feeds h

def Reading (x : Input) (w : String) :=
  Valid x ∧
    ((¬Forced x ∧ (¬Fruit x ∨ Said x)) ∧ w = "juhāva" ∨
     (Forced x ∨ Fruit x) ∧ w = "juhuve")

def result : Pada → String
  | .parasmai => "juhāva"
  | .atmane => "juhuve"

/-- Every structural recursion (including voice and time scans) is over
a finite list. There are two acyclic passes, with one finish per voice. -/
theorem outcomes (x : Input) :
    derive.outputs x =
    if applicable x && LexicalChanges.preCopy (site x twice)
    then (voices x).map result else [] := by
  rw [derive,Pass.outputs_chain]
  change (((start x).map Prod.snd).flatMap realize.outputs) = _
  unfold start
  split
  · unfold voices
    split
    · split <;> rfl
    · rfl
  · rfl

-- connects: Panini.Certified.Voices | Panini.Certified.StemChanges | exact | The licensed unprefixed spelling of the verbal part is characterized by time, agreement, lexical adjacency, preverb and event evidence alone.
theorem exact (x : Input) (w : String) : w ∈ derive.outputs x ↔ Reading x w := by
  classical
  rw [outcomes]
  simp only [Bool.and_eq_true,applicable_iff,LexicalChanges.exactCall.iff_spec,direct_iff]
  split
  · rename_i h
    rw [List.mem_map,Reading,Valid,and_iff_right h]
    constructor
    · rintro ⟨p,m,rfl⟩
      have v := (voice_iff x p).mp m
      cases p
      · exact Or.inl ⟨v,rfl⟩
      · exact Or.inr ⟨v,rfl⟩
    · rintro (⟨v,rfl⟩|⟨v,rfl⟩)
      · exact ⟨.parasmai,(voice_iff ..).mpr v,rfl⟩
      · exact ⟨.atmane,(voice_iff ..).mpr v,rfl⟩
  · rename_i h
    simp [Reading,Valid,h]

theorem progress (x : Input) :
    Valid x ↔ ∃ p j r w, ((p,j,r),w) ∈ derive.run x := by
  constructor
  · intro h
    obtain ⟨p,v⟩ := some_voice x
    have startRun := (start_iff x p (supply p)).mpr ((prepared_iff ..).mpr ⟨h,v,rfl⟩)
    exact ⟨p,supply p,no_dead_branch x p _ startRun⟩
  · rintro ⟨p,j,r,w,e⟩
    exact ((prepared_iff x p j).mp ((exact_trace ..).mp e).1).1

theorem bounded (x : Input) :
    (derive.run x).length ≤ 2 ∧ (derive.outputs x).Nodup := by
  have len : (derive.outputs x).length = (derive.run x).length := List.length_map Prod.snd
  rw [← len,outcomes]
  split
  · unfold voices
    split
    · split <;> decide
    · decide
  · decide

/-- Only indication of the very same result by a word permits both
outcomes, and a separate calling ground still prevents that choice. -/
theorem both_iff (x : Input) :
    ("juhāva" ∈ derive.outputs x ∧ "juhuve" ∈ derive.outputs x) ↔
      Valid x ∧ ¬Forced x ∧ Said x := by
  rw [exact,exact]
  have ne : "juhāva" ≠ "juhuve" := by decide
  simp only [Reading,ne,Ne.symm ne,and_false,or_false,false_or,and_true]
  constructor
  · rintro ⟨⟨h,n,f⟩,_,k⟩
    exact ⟨h,n,f.resolve_left (not_not_intro (k.resolve_left n))⟩
  · rintro ⟨h,n,s⟩
    obtain ⟨i,r,u⟩ := s
    exact ⟨⟨h,n,Or.inr ⟨i,r,u⟩⟩,h,Or.inr ⟨i,r⟩⟩

private def request : Input :=
  {root := "hveñ",party := ⟨4,1⟩,event := 8,
   time := {now := 12,dawn := 10,recent := 7,first := ⟨4,some 2⟩}}

private def spoken : Input :=
  {request with facts := [(8,.principal 2 4),(8,.cue 2 4)]}

theorem worked :
    derive.outputs request = ["juhāva"] ∧
    derive.outputs {request with left := [.preverb .upa]} = ["juhuve"] ∧
    derive.outputs spoken = ["juhāva","juhuve"] ∧
    derive.outputs {spoken with left := [.preverb .aang],senses := [(8,.rivalry)]} = ["juhuve"] ∧
    derive.outputs {spoken with left := [.preverb .aang],senses := [(9,.rivalry)]} =
      ["juhāva","juhuve"] := by
  simp only [outcomes]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    derive.outputs {request with seen := [8]} = [] ∧
    derive.outputs {request with root := "hu"} = [] ∧
    derive.outputs {request with between := ["ṇvul","kyac"]} = [] ∧
    derive.outputs {request with party := ⟨4,2⟩} = [] ∧
    derive.outputs {request with facts := [(8,.principal 2 4),(8,.cue 3 4)]} = ["juhuve"] ∧
    derive.outputs {request with left := [.particle .upa]} = ["juhāva"] ∧
    lastPass {activeJoint with pair := B123.double (.one hva)} = [] ∧
    lastPass {middleJoint with affix := "te"} = [] := by
  simp only [outcomes]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CallingBase
