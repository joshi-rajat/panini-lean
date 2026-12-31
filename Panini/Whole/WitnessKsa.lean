import Panini.Whole.AoristStem
import Panini.Whole.MoodEnding
import Panini.Certified.RootGrades
import Panini.Certified.AugmentBans
import Panini.Certified.Sandhi
import Panini.Certified.SibilantLimits
import Panini.Grammar.Visarga

/-!
# A proposed ksa can be barred, retained or lost

Ordinary third singular agent luṅ. Two short-i, one-vowel, low-accent
citations. We distinguish the lexically svarita-marked dih in upacaya
from puṣādi śliṣ, with ā and optionally outer sam. The latter is the
active joining entry, excluding the seṭ burning homonym. An exhaustive
event analysis supplies embraces with both participants, and principal
results, beneficiaries and indicating words. A joining event outside
the embrace reports means simple adhesion in this two-sense domain.
No inference of these reports from text. No other pada or iṭ grounds,
passives, māṅ, Vedic readings, accent realization, external sandhi or
optional doubling. The reported final t is at the pre-junction stage.

AoristFormation takes the sense as an argument, stops short of the
preverbs and omits dih. Here the linked event supplies the sense and
the series. The competing grants refer to one installed cli, and it
is the actual residue opposite the personal ending which decides
voicing. MoodEnding's series test uses only agent, result reports,
marked status and agreement. We reuse it on the identical marked
query, without carrying over its Vedic ending formation.

Kāśikā and Nyāsa at 3.1.46 contrast āślikṣat with samāśliṣaj jatu.
Our isolated second verb is samāśliṣat. The opposite prefix/sense
pairings are mechanical predictions conditional on those readings.
The Nyāsa's split allows ksa to defeat puṣādi aṅ only for embracing.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.46.htm
https://www.ashtadhyayi.com/sutraani/plsk371
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm

Dih, teaching mark and two series. Kāśikā at 7.3.73 places adigdha
and adhikṣata after the four examples for duh. The active adhikṣat
is also in the third-singular luṅ row of the cited paradigm.
https://ashtadhyayi.com/dhatu/02.0005
https://samsaadhanii-concordance.vipran.in/dhatu/1505-xihaz-upacaye-xih1
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.41.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.53.htm
-/

namespace Panini.Whole.WitnessKsa
open Batch Certified Derivation
open PastStems (Pada)
open Grammar.Visarga (iast)

inductive Root where
  | dih
  | slis (sam : Bool)
  deriving DecidableEq

def Root.front : Root → List Sound
  | .dih => [.d]
  | .slis _ => [.«ś»,.l]

def Root.last : Root → Sound
  | .dih => .h
  | .slis _ => .«ṣ»

def Root.preverbs : Root → List String
  | .dih => []
  | .slis false => ["ā"]
  | .slis true => ["sam","ā"]

def Root.key : Root → String
  | .dih => "dih.increase"
  | .slis _ => "śliṣ.join"

def Root.host (r : Root) :=
  String.join ((r.front ++ [.i,r.last]).map iast)

structure Input where
  root : Root
  token : Nat := 0
  actor : Nat := 1
  object : Nat := 2
  embraces : List (Nat × Nat × Nat) := []
  reports : List (Nat × ActiveChoice.Fact) := []
  mode : AgreementEndings.Mode := .lung
  role : PastStems.Use := .agent
  current : Option PastStems.Marker := none

def Domain (x : Input) := x.mode = .lung ∧ x.role = .agent ∧ x.current = none

def Hug (x : Input) := (x.token,x.actor,x.object) ∈ x.embraces
def clasp (x : Input) := x.embraces.contains (x.token,x.actor,x.object)

theorem clasp_iff (x : Input) : clasp x = true ↔ Hug x := by
  simp [clasp,Hug]

def event (x : Input) : MoodEnding.Event :=
  ⟨⟨x.actor,1⟩,none,x.token,x.reports⟩

def agreement : Grammar.Personal.Agreement := ⟨.prathama,.eka⟩

theorem marked_query (x : Input) :
    MoodEnding.ask (event x) agreement =
    ({stem := .plain .other,actor := x.actor,event := x.token,
      facts := x.reports,marks := [.svarita],candidate := .ting 9} : ActiveChoice.Query) := rfl

def Benefit (x : Input) :=
  ∃ z, (x.token,ActiveChoice.Fact.principal z x.actor) ∈ x.reports

def Cue (x : Input) :=
  ∃ z, (x.token,ActiveChoice.Fact.principal z x.actor) ∈ x.reports ∧
       (x.token,ActiveChoice.Fact.cue z x.actor) ∈ x.reports

def Voice (x : Input) (p : Pada) : Prop :=
  match x.root with
  | .dih => match p with
    | .para => ¬ Benefit x ∨ Cue x
    | .middle => Benefit x
  | .slis _ => p = .para

def voiced (x : Input) (p : Pada) : Bool :=
  match x.root with
  | .dih => (MoodEnding.series (event x) agreement).contains
      (if p == .para then .parasmai else .atmane)
  | .slis _ => p == .para

theorem voiced_iff (x : Input) (p : Pada) : voiced x p = true ↔ Voice x p := by
  unfold voiced Voice
  cases x.root with
  | dih =>
    rw [List.contains_iff_mem,MoodEnding.voice_iff]
    cases p <;> rfl
  | slis => exact beq_iff_eq

def ban (r : Root) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex r.key,host := r.host,preverbs := r.preverbs,
     affix := .other "sic",suffix := "s",
     citation := some ⟨r.front.map (fun phon => .c (iast phon)),.i,[iast r.last],.low⟩}

def withIt (r : Root) := !AugmentBans.run AugmentBans.low (ban r)

theorem noIt (r : Root) : withIt r = false := by
  have h : AugmentBans.Low (ban r) := by
    refine ⟨⟨_,rfl,?_,rfl⟩,(AugmentBans.bare_iff _).mp rfl⟩
    intro v
    simp [List.mem_map]
  rw [withIt,(AugmentBans.exactLow.iff_spec _).mpr h]
  rfl

def slot (r : Root) (p : Pada) (hug : Bool) : PastStems.Input :=
  {root := .lex r.key, preverbs := r.preverbs,
   form := .vocalized (r.front.map (fun phon => .c (iast phon))) .i [iast r.last],
   gana := if r == .dih then .ad else .div,
   groups := if r == .dih then [] else [.pusadi],
   senses := if hug then [.embracing] else [],
   withIt := withIt r, next := .lung p .third .sg}

def vacant (x : Input) (p : Pada) : PastStems.Input :=
  {slot x.root p (clasp x) with
   meaning := x.role,current := x.current,
   next := if x.mode == .lung then .lung p .third .sg else .other "outside"}

def install (x : Input) (p : Pada) :=
  AoristStem.install (vacant x p) (PastStems.trial (vacant x p) .cli).out

def enter (x : Input) (p : Pada) :=
  x.role == .agent && voiced x p &&
    PastStems.run PastStems.cli (PastStems.trial (vacant x p) .cli)

-- connects: Panini.Whole.MoodEnding | Panini.Certified.PastStems | enter_iff | An entitled series and a vacant luṅ slot must meet on the same agent occurrence.
theorem enter_iff (x : Input) (p : Pada) :
    enter x p = true ↔ Domain x ∧ Voice x p := by
  have g : PastStems.Gives (PastStems.trial (vacant x p) .cli) .cli :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [enter,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,voiced_iff,
    PastStems.exactCli.iff_spec,PastStems.Cli,and_iff_left g]
  by_cases h : x.mode = .lung <;>
    simp [Domain,PastStems.trial,PastStems.Lung,vacant,h,and_assoc,and_comm,and_left_comm]

theorem installed (x : Input) (p : Pada) (d : Domain x) :
    install x p = slot x.root p (clasp x) := by
  unfold install vacant
  rw [d.1,d.2.1]
  rfl

inductive Sign where
  | ksa | ang
  deriving DecidableEq

/-- Withdrawal leaves cli. The aṅ test reads that word. If the
restricted positive grant fires instead, it defeats competing aṅ. -/
def resolve (q : PastStems.Input) : Option Sign :=
  let denial := PastStems.denial q .ksa
  let restored := AoristStem.install q denial.out
  if PastStems.run PastStems.ksa (PastStems.trial q .ksa) then
    if PastStems.run PastStems.slis denial then
      if PastStems.run PastStems.pus (PastStems.trial restored .an) then some .ang else none
    else if PastStems.run PastStems.slis (PastStems.trial q .ksa) ||
        !PastStems.run PastStems.pus (PastStems.trial q .an) then some .ksa
    else none
  else none

-- connects: Panini.Certified.AugmentBans | Panini.Certified.PastStems | offered | A one-vowel low citation blocks iṭ on the ordinary sigmatic proposal and opens the ksa test.
theorem offered (r : Root) (p : Pada) (b : Bool) :
    PastStems.run PastStems.ksa (PastStems.trial (slot r p b) .ksa) = true := by
  apply (PastStems.exactKsa.iff_spec _).mpr
  refine ⟨⟨⟨⟨p,.third,.sg,rfl⟩,rfl⟩,noIt r,?_⟩,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩
  apply (PastStems.ksaEnd_iff _).mp
  cases r <;> rfl

theorem restriction (r : Root) (p : Pada) (b : Bool) :
    let q := slot r p b
    (PastStems.run PastStems.slis (PastStems.denial q .ksa) = true ↔
      r ≠ .dih ∧ b = false) ∧
    (PastStems.run PastStems.slis (PastStems.trial q .ksa) = true ↔
      r ≠ .dih ∧ b = true) := by
  let q := slot r p b
  have ctx : PastStems.KsaContext q :=
    ((PastStems.exactKsa.iff_spec _).mp (offered r p b)).1
  have grant : PastStems.Gives (PastStems.trial q .ksa) .ksa :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  have veto : PastStems.Veto (PastStems.denial q .ksa) .ksa :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  have ng : ¬PastStems.Gives (PastStems.denial q .ksa) .ksa :=
    fun h => by cases h.2.2.2.1
  have nv : ¬PastStems.Veto (PastStems.trial q .ksa) .ksa :=
    fun h => by cases h.2.2.2.1
  dsimp only [q,PastStems.trial,PastStems.denial] at ctx grant veto ng nv
  simp only [PastStems.exactSlis.iff_spec,PastStems.Slis,PastStems.trial,PastStems.denial,ctx,grant,veto,ng,nv,
    and_false,or_false,false_or,and_true,true_and]
  cases r <;> cases b <;> simp [slot,Root.key,PastStems.denial,PastStems.trial]

theorem competitor (r : Root) (p : Pada) (b : Bool) :
    PastStems.run PastStems.pus (PastStems.trial (slot r p b) .an) = true ↔
      p = .para ∧ r ≠ .dih := by
  have g : PastStems.Gives (PastStems.trial (slot r p b) .an) .an :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [PastStems.exactPus.iff_spec,PastStems.Pus,and_iff_left g]
  cases r <;> simp [PastStems.PadaCli,PastStems.Agent,PastStems.trial,slot]

theorem priority (r : Root) (p : Pada) (b : Bool) (v : r = .dih ∨ p = .para) :
    resolve (slot r p b) = some (if r = .dih ∨ b = true then .ksa else .ang) := by
  let q := slot r p b
  have back : AoristStem.install q (PastStems.denial q .ksa).out = q := rfl
  unfold q at back
  unfold resolve
  simp only [back,offered,(restriction r p b).1,(restriction r p b).2,
    Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,competitor,if_true]
  cases r <;> cases b <;> simp_all

/-- Only the two actual shapes of the moving boundary can cross
this interface. In particular dih cannot carry aṅ. -/
inductive Cell where
  | dih (p : Pada)
  | slis (sam : Bool) (sign : Sign)
  deriving DecidableEq

def Cell.root : Cell → Root
  | .dih _ => .dih
  | .slis b _ => .slis b

def Cell.pada : Cell → Pada
  | .dih p => p
  | .slis .. => .para

def Cell.sign : Cell → Sign
  | .dih _ => .ksa
  | .slis _ s => s

def pack : Root → Pada → Sign → Option Cell
  | .dih,p,.ksa => some (.dih p)
  | .slis sam,.para,s => some (.slis sam s)
  | _,_,_ => none

def issue (x : Input) (p : Pada) :=
  if enter x p then (resolve (install x p)).bind (pack x.root p) else none

def Fits (x : Input) (p : Pada) (c : Cell) :=
  Domain x ∧ Voice x p ∧
    match x.root with
    | .dih => c = .dih p
    | .slis sam => (Hug x ∧ c = .slis sam .ksa) ∨ (¬Hug x ∧ c = .slis sam .ang)

theorem issue_iff (x : Input) (p : Pada) (c : Cell) :
    issue x p = some c ↔ Fits x p c := by
  unfold issue Fits
  split
  · rename_i ok
    have h := (enter_iff ..).mp ok
    have pv : x.root = .dih ∨ p = .para := by
      have v := h.2
      unfold Voice at v
      cases hr : x.root <;> simp_all
    rw [installed x p h.1,priority _ _ _ pv]
    simp only [h.1,h.2,true_and]
    rcases pv with e | rfl
    · rw [e]
      change some (Cell.dih p) = some c ↔ c = .dih p
      rw [Option.some.injEq,eq_comm]
    · cases hr : x.root with
      | dih =>
        change some (Cell.dih .para) = some c ↔ c = .dih .para
        rw [Option.some.injEq,eq_comm]
      | slis =>
        cases hc : clasp x <;> simp [← clasp_iff,hc,pack,eq_comm]
  · rename_i h
    simp only [reduceCtorEq,false_iff]
    exact fun a => h ((enter_iff ..).mpr ⟨a.1,a.2.1⟩)

def opening : Pass Input Pada Cell where
  accepts := Domain
  allows := Fits
  run x := [Pada.para,.middle].flatMap fun p => (issue x p).toList.map fun c => (p,c)
  checked x p c := by
    have m : p ∈ [Pada.para,.middle] := by cases p <;> decide
    simp only [List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
      Prod.mk.injEq,issue_iff]
    constructor
    · rintro ⟨q,_,d,f,rfl,rfl⟩
      exact f
    · exact fun f => ⟨p,m,c,f,rfl,rfl⟩
  progress x := by
    constructor
    · intro d
      cases hr : x.root with
      | dih =>
        by_cases b : Benefit x
        · exact ⟨.middle,.dih .middle,d,by simpa [Voice,hr] using b,by rw [hr]⟩
        · exact ⟨.para,.dih .para,d,by simp [Voice,hr,b],by rw [hr]⟩
      | slis sam =>
        have v : Voice x .para := by simp [Voice,hr]
        by_cases h : Hug x
        · exact ⟨.para,.slis sam .ksa,d,v,by simp [hr,h]⟩
        · exact ⟨.para,.slis sam .ang,d,v,by simp [hr,h]⟩
    · rintro ⟨_,_,d,_⟩
      exact d

/-! At the right edge the t of the active and the t of the middle
share a place. The licensed series still matters to whole loss. -/

def ending (p : Pada) : List Sound :=
  if AoristStem.validEnding p then
    match B062.secondary (if p == .para then .para else .atma) .prathama .sg with
    | [.t] => [.t]
    | [.t,.a] => [.t,.a]
    | _ => []
  else []

theorem ending_eq (p : Pada) : ending p = if p = .para then [.t] else [.t,.a] := by
  rw [ending,AoristStem.ending_ok]
  cases p <;> rfl

def lossTest (c : Cell) : RootGrades.Ksa :=
  ⟨c.root.host,if c.sign == .ksa then .ksa else .other,
   if c.pada == .middle then .middle else .active,
   B175.code ((ending c.pada).headD .a),[]⟩

def choices (c : Cell) :=
  if RootGrades.ksaLukRun (lossTest c) then [true,false] else [false]

def Loss (c : Cell) (gone : Bool) := gone = false ∨ c = .dih .middle

-- connects: Panini.Whole.AoristStem | Panini.Certified.RootGrades | choices_iff | Both secondary endings begin with t. Only middle dih licenses whole ksa loss.
theorem choices_iff (c : Cell) (gone : Bool) :
    gone ∈ choices c ↔ Loss c gone := by
  have test : RootGrades.ksaLukRun (lossTest c) = true ↔ c = .dih .middle := by
    rw [RootGrades.exactKsaLuk.iff_spec]
    unfold RootGrades.KsaLuk lossTest
    rw [ending_eq]
    cases c with
    | dih p => cases p <;> decide
    | slis sam s => cases sam <;> cases s <;> decide
  simp only [choices,test]
  by_cases h : c = .dih .middle <;> cases gone <;> simp [Loss,h]

def teaching : Sign → List B008.Phone
  | .ksa => [.c (.stop .velar .voiceless),.c .s,B008.oral .a]
  | .ang => AoristStem.teaching .an

def audible (s : Sign) :=
  Markers.spell (Markers.audible (Markers.parse (.affix false false) (teaching s)))

def residue (c : Cell) (gone : Bool) : List Sound :=
  if gone then [] else
    match audible c.sign with
    | "sa" => [.s,.a]
    | "a" => [.a]
    | _ => []

def adjacent (c : Cell) (gone : Bool) := residue c gone ++ ending c.pada

def edge (c : Cell) (gone : Bool) : B187.Joint :=
  let r := c.root
  let verb := B187.verb (String.mk ((r.front ++ [Sound.i,r.last]).map B175.code))
  let x : B187.Joint :=
    ⟨(r.front ++ [Sound.i]).map B175.code,B175.code r.last,(adjacent c gone).map B175.code⟩
  let y := B187.shift verb {x with last := (B187.finals verb x).headD x.last}
  B187.beforeS y

def dental (c : Cell) (gone : Bool) : FinalConsonants.Proposal FinalConsonants.Site B187.Joint :=
  let j := edge c gone
  ⟨⟨j,some c.root.host,false⟩,{j with right := 'D' :: j.right.tail}⟩

def dentalChange (c : Cell) (gone : Bool) :=
  FinalConsonants.test FinalConsonants.dentalActions (dental c gone)

def stop (c : Cell) (gone : Bool) : Sound :=
  match (edge c gone).last with
  | 'G' => .gh
  | 'k' => .k
  | _ => c.root.last

def right (c : Cell) (gone : Bool) : List Sound :=
  if dentalChange c gone then .dh :: (adjacent c gone).tail else adjacent c gone

def contact (c : Cell) (gone : Bool) (out : Sound) : ConsonantChoice.Contact :=
  {x := stop c gone,right := right c gone,padaEnd := false,root := some c.root.host,out}

theorem dental_iff (c : Cell) (gone : Bool) (h : Loss c gone) :
    dentalChange c gone = true ↔ gone = true := by
  rw [dentalChange,FinalConsonants.exactDental.iff_spec]
  cases gone
  · have no (s : FinalConsonants.dentalSpec (dental c false)) : False := by
      obtain ⟨_,_,a,t,e,k,_⟩ := s
      have a0 : (dental c false).site.x.right.head? = some a := by rw [e]; rfl
      have first : (dental c false).site.x.right.head? =
          some (if c.sign = .ksa then 's' else 'a') := by
        cases c with
        | dih p => cases p <;> rfl
        | slis _ s => cases s <;> rfl
      rw [first] at a0
      rcases k with rfl | rfl <;> split at a0 <;> revert a0 <;> decide
    exact iff_of_false no (by decide)
  · have he : c = .dih .middle := h.resolve_left (by decide)
    subst c
    exact iff_of_true ⟨by decide,by decide,'t',['a'],rfl,.inl rfl,rfl⟩ rfl

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | voiced_stop | The new dh after whole loss is what triggers the change of gh to g.
theorem voiced_stop (c : Cell) (gone : Bool) (h : Loss c gone) :
    ConsonantChoice.beforeVoiced (contact c gone .g) = true ↔ gone = true := by
  rw [ConsonantChoice.exactBeforeVoiced.iff_spec]
  unfold ConsonantChoice.BeforeVoicedSpec contact right
  simp only [dental_iff c gone h]
  cases gone
  · have no : ¬∃ z zs, adjacent c false = z :: zs ∧
        z ∈ [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d] := by
      rintro ⟨z,zs,eq,m⟩
      have first : (adjacent c false).head? = some (if c.sign = .ksa then .s else .a) := by
        cases c with
        | dih p => cases p <;> rfl
        | slis _ s => cases s <;> rfl
      rw [eq] at first
      have e := Option.some.inj first
      rw [e] at m
      split at m <;> revert m <;> decide
    exact iff_of_false (fun a => no a.1) (by decide)
  · have he : c = .dih .middle := h.resolve_left (by decide)
    subst c
    exact iff_of_true ⟨⟨.dh,[.a],rfl,by decide⟩,.inl ⟨by decide,rfl⟩⟩ rfl

def sibilant (z : Sound) (ys : List Sound) : SibilantLimits.Source :=
  let t := ys.tail.map Retroflexion.lit
  {site := {focus := Retroflexion.lit (ys.headD .a),before := [Retroflexion.lit z],
            after := t,out := Retroflexion.lit z :: Retroflexion.lit .«ṣ» :: t},
   inAffix := true}

def consonants (c : Cell) (gone : Bool) : String :=
  let z := stop c gone
  let ys := right c gone
  let t := if SibilantLimits.suffixS (sibilant z ys) then .«ṣ» :: ys.tail else ys
  let finalSound := if ConsonantChoice.beforeVoiced (contact c gone .g) then .g
    else if ConsonantChoice.hardContact {contact c gone .k with right := t} then .k else z
  let start := (edge c gone).lead.map fun
    | 'D' => "dh" | 'S' => "ś" | a => String.singleton a
  String.join (start ++ (finalSound :: t).map iast)

def merged : Sandhi.Window := ⟨Sandhi.aa,Sandhi.basic .a,true,[Sandhi.aa]⟩

def beginWord (r : Root) :=
  let j := (r.front ++ [.i,r.last]).map B175.code
  let site : StemChanges.Past := ⟨.lung,.other,j.headD ' ',j.tail,('a' :: j,some 0)⟩
  if StemChanges.addPast 'a' site then
    if r.preverbs.getLast? == some "ā" && Sandhi.homogeneous merged then
      String.join r.preverbs.dropLast ++ "ā"
    else String.join r.preverbs ++ "a"
  else ""

def write (c : Cell) (gone : Bool) :=
  beginWord c.root ++ consonants c gone

def heading (sam : Bool) := if sam then "samā" else "ā"

def expected : Cell → Bool → String
  | .dih .para,_ => "adhikṣat"
  | .dih .middle,true => "adigdha"
  | .dih .middle,false => "adhikṣata"
  | .slis sam .ksa,_ => heading sam ++ "ślikṣat"
  | .slis sam .ang,_ => heading sam ++ "śliṣat"

theorem onset (r : Root) :
    beginWord r = match r with | .dih => "a" | .slis sam => heading sam := by
  have h : Sandhi.homogeneous merged = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  unfold beginWord
  simp only [h]
  cases r with
  | dih => rfl
  | slis sam => cases sam <;> rfl

theorem transfer (c : Cell) (gone : Bool) (h : Loss c gone) :
    write c gone = expected c gone := by
  unfold write consonants
  simp only [voiced_stop c gone h,onset]
  cases gone
  · cases c with
    | dih p => cases p <;> rfl
    | slis sam s => cases sam <;> cases s <;> rfl
  · have he : c = .dih .middle := h.resolve_left (by decide)
    subst c
    rfl

def closing : Pass Cell Bool String where
  accepts _ := True
  allows c gone s := Loss c gone ∧ s = expected c gone
  run c := (choices c).map fun gone => (gone,write c gone)
  checked c gone s := by
    simp only [List.mem_map,Prod.mk.injEq,choices_iff]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,transfer _ _ h⟩
    · rintro ⟨h,rfl⟩
      exact ⟨gone,h,rfl,transfer _ _ h⟩
  progress c := iff_of_true trivial ⟨false,_,.inl rfl,rfl⟩

def grammar := opening.chain closing (fun _ _ _ _ => trivial)
def run (x : Input) := grammar.outputs x

def Reading (x : Input) (w : String) := Domain x ∧
  match x.root with
  | .dih => ((¬Benefit x ∨ Cue x) ∧ w = "adhikṣat") ∨
      (Benefit x ∧ (w = "adigdha" ∨ w = "adhikṣata"))
  | .slis sam => (Hug x ∧ w = heading sam ++ "ślikṣat") ∨
      (¬Hug x ∧ w = heading sam ++ "śliṣat")

theorem trace_iff (x : Input) (p : Pada) (c : Cell) (gone : Bool) (w : String) :
    ((p,c,gone),w) ∈ grammar.run x ↔ Fits x p c ∧ Loss c gone ∧ w = expected c gone :=
  grammar.checked x (p,c,gone) w

-- connects: Panini.Certified.PastStems | Panini.Certified.RootGrades | run_iff | Sense can withdraw a proposed ksa before realization. Dih retains ksa as its source even on the voiced outcome after luk.
theorem run_iff (x : Input) (w : String) : w ∈ run x ↔ Reading x w := by
  rw [run,Pass.realizes]
  change (∃ t : Pada × Cell × Bool, Fits x t.1 t.2.1 ∧
    Loss t.2.1 t.2.2 ∧ w = expected t.2.1 t.2.2) ↔ _
  unfold Reading Fits Voice
  cases hr : x.root with
  | dih =>
    constructor
    · rintro ⟨⟨p,c,b⟩,⟨d,v,e⟩,l,k⟩
      change c = .dih p at e
      subst c
      refine ⟨d,?_⟩
      cases p with
      | para => exact .inl ⟨v,k⟩
      | middle =>
        exact .inr ⟨v,by cases b; exact .inr k; exact .inl k⟩
    · rintro ⟨d,⟨h,k⟩ | ⟨h,k|k⟩⟩
      · exact ⟨⟨.para,.dih .para,false⟩,⟨d,h,rfl⟩,.inl rfl,k⟩
      · exact ⟨⟨.middle,.dih .middle,true⟩,⟨d,h,rfl⟩,.inr rfl,k⟩
      · exact ⟨⟨.middle,.dih .middle,false⟩,⟨d,h,rfl⟩,.inl rfl,k⟩
  | slis sam =>
    constructor
    · rintro ⟨⟨p,c,b⟩,⟨d,_,⟨h,e⟩ | ⟨h,e⟩⟩,_,k⟩
      · change c = .slis sam .ksa at e
        subst c
        exact ⟨d,.inl ⟨h,k⟩⟩
      · change c = .slis sam .ang at e
        subst c
        exact ⟨d,.inr ⟨h,k⟩⟩
    · rintro ⟨d,⟨h,k⟩ | ⟨h,k⟩⟩
      · exact ⟨⟨.para,.slis sam .ksa,false⟩,⟨d,rfl,.inl ⟨h,rfl⟩⟩,.inl rfl,k⟩
      · exact ⟨⟨.para,.slis sam .ang,false⟩,⟨d,rfl,.inr ⟨h,rfl⟩⟩,.inl rfl,k⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ run x := by
  simp only [run,Pass.realizes]
  exact (grammar.progress x).trans exists_comm

theorem continues {x : Input} {p : Pada} {c : Cell} (h : (p,c) ∈ opening.run x) :
    ∃ b w, ((p,c,b),w) ∈ grammar.run x :=
  opening.continues closing (fun _ _ _ _ => trivial) h

/-- Two fixed passes. Both series are tried once. Only the second
can admit whole loss. All evidence searches recurse on finite lists. -/
theorem bounded (x : Input) : (run x).length ≤ 3 := by
  have first (c : Cell) (h : issue x .para = some c) :
      (closing.outputs c).length ≤ 1 := by
    have f := ((issue_iff ..).mp h).2.2
    cases hr : x.root with
    | dih =>
      rw [hr] at f
      change c = .dih .para at f
      subst c
      exact Nat.le_refl _
    | slis sam =>
      rw [hr] at f
      rcases f with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> cases sam <;> exact Nat.le_refl _
  have second (c : Cell) : (closing.outputs c).length ≤ 2 := by
    change (((choices c).map _).map _).length ≤ 2
    rw [List.length_map,List.length_map,choices]
    split <;> decide
  rw [run,grammar,Pass.outputs_chain]
  simp only [Pass.outputs,List.length_map] at first second
  cases a : issue x .para <;> cases b : issue x .middle <;>
    simp [Pass.outputs,opening,a,b]
  · exact Nat.le_trans (second _) (by decide)
  · exact Nat.le_trans (first _ a) (by decide)
  · exact Nat.add_le_add (first _ a) (second _)

def grow : Input := {root := .dih}
def self : Input := {grow with reports := [(0,.principal 3 1)]}
def wrap : Input := {root := .slis false,embraces := [(0,1,2)]}
def stick : Input := {root := .slis true}

theorem examples :
    run grow = ["adhikṣat"] ∧ run self = ["adigdha","adhikṣata"] ∧
    run {self with reports := [(0,.principal 3 1),(0,.cue 3 1)]} =
      ["adhikṣat","adigdha","adhikṣata"] ∧
    run wrap = ["āślikṣat"] ∧ run stick = ["samāśliṣat"] := by decide

theorem controls :
    run {wrap with embraces := [(0,2,1),(1,1,2)]} = ["āśliṣat"] ∧
    "samāślikṣat" ∉ run stick ∧ "āśliṣat" ∉ run wrap ∧
    "adigdha" ∉ run grow ∧ "adightha" ∉ run self ∧ "adhigdha" ∉ run self ∧
    "adhikṣat" ∉ run {self with reports := [(0,.principal 3 1),(0,.cue 4 1)]} ∧
    run {grow with current := some .cli} = [] ∧
    run {grow with mode := .lang} = [] ∧ run {wrap with role := .object} = [] := by decide

end Panini.Whole.WitnessKsa
