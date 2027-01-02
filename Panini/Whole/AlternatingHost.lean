import Panini.Certified.Absolutives
import Panini.Certified.StemElisions
import Panini.Certified.Adverbs
import Panini.Certified.Feminines
import Panini.Certified.StemOptions
import Panini.Certified.FamilyNames
import Panini.Certified.RootChanges
import Panini.Certified.Retention
import Panini.Certified.PastStems
import Panini.Certified.CompoundGender
import Panini.Certified.UsageConditions

/-!
# Which host survives a replacement in 2.4?

At each window below, the input is an analysed lexical and affix
sequence. We keep the identity of a loss or replacement so that the
next operation can distinguish segmentally identical results. These are
local derivations. Silence only excludes the indicated route. See the
Kāśikā readings and contrasts in Certified.StemOptions, RootChanges,
CompoundGender, UsageConditions and the cited downstream modules.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/

## Two different uses of a prospective vowel

The family windows use an already introduced affix. A young descendant's
suffix can disappear while the earlier layer survives. The exception
61 countermands 60 alone. A prospective prāgdīvyatīya derivative can
subsequently remove a surviving yuvan layer, but protects a gotra layer
against pending loss. See Certified.FamilyNames on 4.1.89–91. We take
the original gotra sense for this protection and omit the supplementary
singular and dual cases, tadrāja plural rule and independent coordination
options. We return the effects of positive loss and retention rules
only. An unlisted silence makes no prediction of general retention.
-/

namespace Panini.Whole.AlternatingHost
open Batch Certified

namespace Family
open StemOptions

structure Intent where
  rule : Nat
  onset : Option Sound

def Ahead (i : Intent) : Prop :=
  41083 < i.rule ∧ i.rule < 44002 ∧ ∃ sym, i.onset = some sym ∧
    sym ∈ [Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

structure Junior where
  before : List String
  inner : String
  name : String
  suffix : String
  after : List String := []
  meaning : Meaning := .young
  isGotra : Bool := true
  markers : List String := []
  warrior : Bool := false
  seer : Bool := false
  tadraja : Bool := false
  origin : Origin := .other
  references : List Nat := []

def prior (x : Junior) := x.before ++ [x.inner]

def juniorSite (x : Junior) (keep : Bool) : Young :=
  {left := prior x,token := x.suffix,tail := x.after,
   result := if keep then (.retain,prior x ++ x.suffix :: x.after)
             else (.luk,prior x ++ x.after),
   meaning := x.meaning,stem := x.name,isGotra := x.isGotra,inner := x.inner,
   markers := x.markers,warrior := x.warrior,seer := x.seer,tadraja := x.tadraja,
   origin := x.origin,pailaReferences := x.references}

def initialLoss (x : Junior) :=
  lineage (juniorSite x false) || pailaRun (juniorSite x false) ||
    easternRun (juniorSite x false)

def Eligible (x : Junior) := x.isGotra = true ∧ x.meaning = .young
def East (x : Junior) := x.inner = "iñ" ∧ x.origin = .eastern
def Lose (x : Junior) :=
  Eligible x ∧
  (((x.suffix = "aṇ" ∨ x.suffix = "iñ") ∧
    (x.inner = "ṇya" ∨ x.warrior = true ∨ x.seer = true ∨ "ñ" ∈ x.markers)) ∨
   x.name ∈ pailadi ∨ (∃ r, r ∈ x.references) ∨ (x.tadraja = true ∧ x.inner = "aṇ") ∨
   (East x ∧ x.name ∉ taulvali))

def Survives (x : Junior) :=
  ¬Lose x ∧ Eligible x ∧ East x ∧ x.name ∈ taulvali

theorem initial_iff (x : Junior) : initialLoss x = true ↔ Lose x := by
  rw [initialLoss,Bool.or_eq_true,Bool.or_eq_true,exactLineage.iff_spec,
    exactPaila.iff_spec,exactEastern.iff_spec]
  by_cases e : Eligible x <;>
    simp only [Lineage,Paila,Prac,Eastern,Younger,juniorSite,Removed,Lose,East,
      Eligible] at e ⊢ <;> simp [e,or_assoc,and_assoc]

def intervening (x : Junior) := !initialLoss x && taulvaliRun (juniorSite x true)

theorem intervening_iff (x : Junior) : intervening x = true ↔ Survives x := by
  rw [intervening,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    initial_iff,exactTaulvali.iff_spec]
  simp [Survives,Eligible,East,Taulvali,Eastern,Younger,Retained,juniorSite,and_assoc]

def marked (t : String) : FamilyNames.Mark :=
  if t = "phak" then .known .phak else if t = "phiñ" then .known .«phiñ» else .other t

def subsequent (x : Junior) (i : Intent) : FamilyNames.Next :=
  ⟨i.rule,i.onset,[⟨.gotra,marked x.inner⟩],⟨.young,marked x.suffix⟩,false⟩

def later (x : Junior) (i : Intent) :=
  let n := subsequent x i
  FamilyNames.youngLoss false ⟨n,n.earlier⟩

def relax (x : Junior) (i : Intent) :=
  let n := subsequent x i
  FamilyNames.youngLoss true ⟨n,n.last :: n.earlier⟩

theorem later_iff (x : Junior) (i : Intent) : later x i = true ↔ Ahead i := by
  simp [later,FamilyNames.exactYoungLoss.iff_spec,FamilyNames.youthReading,
    FamilyNames.Ahead,subsequent,Ahead]

theorem relax_iff (x : Junior) (i : Intent) :
    relax x i = true ↔ Ahead i ∧ (x.suffix = "phak" ∨ x.suffix = "phiñ") := by
  by_cases h : x.suffix = "phak" <;> by_cases k : x.suffix = "phiñ" <;>
    simp [relax,FamilyNames.exactOptionalLoss.iff_spec,FamilyNames.optionalReading,
      FamilyNames.Ahead,subsequent,Ahead,marked,h,k]

inductive Point where | early | late | kept
  deriving DecidableEq

def youth (x : Junior) (i : Intent) : List (Point × List String) :=
  if initialLoss x then [(.early,(juniorSite x false).result.2)]
  else if intervening x then
    let k := (Point.kept,(juniorSite x true).result.2)
    if later x i then
      (.late,prior x ++ x.after) :: (if relax x i then [k] else [])
    else [k]
  else []

def YouthReading (x : Junior) (i : Intent) (p : Point) (w : List String) :=
  match p with
  | .early => Lose x ∧ w = prior x ++ x.after
  | .late => Survives x ∧ Ahead i ∧ w = prior x ++ x.after
  | .kept => Survives x ∧ (¬Ahead i ∨ x.suffix = "phak" ∨ x.suffix = "phiñ") ∧
      w = prior x ++ x.suffix :: x.after

-- connects: Panini.Certified.StemOptions | Panini.Certified.FamilyNames | youth_iff | The eastern exception can feed a second loss, with the phak and phiñ alternatives kept only if the outer suffix escaped independent deletion.
theorem youth_iff (x : Junior) (i : Intent) (p : Point) (w : List String) :
    (p,w) ∈ youth x i ↔ YouthReading x i p w := by
  have guard : initialLoss x = true → intervening x = false := by
    intro h
    simp [intervening,h]
  cases d : initialLoss x
  · cases s : intervening x <;> cases a : later x i <;> cases p <;>
      simp [youth,YouthReading,← initial_iff,← intervening_iff,← later_iff x i,d,s,a,
        juniorSite,List.mem_ite_nil_right,relax_iff]
  · cases p <;> simp [youth,YouthReading,← initial_iff,← intervening_iff,d,guard d,
      juniorSite]

/-- The input is an ordinary gotra, before testing the intended next
derivative. A witness for 70 focuses on the whole pair. The other
requests focus on the suffix alone. -/
structure Senior where
  before : List String := []
  key : String
  base : String
  suffix : String
  after : List String := []
  phones : B123.Text := []
  origin : Origin := .other
  gender : Gender := .masc
  number : Nat
  counted : Nat
  owner : Nat

def site (x : Senior) (action : Act) (replacement : Option String := none) :
    StemOptions.Family :=
  {left := if replacement.isSome then x.before else x.before ++ [x.base],
   token := x.suffix,tail := x.after,
   result := (action,x.before ++ (replacement.getD x.base) ::
      (if action = .retain then x.suffix :: x.after else x.after)),
   key := x.key,meaning := .gotra,origin := x.origin,stem := x.phones,
   number := x.number,counted := x.counted,suffixReferent := x.owner,gender := x.gender}

def Plurality (x : Senior) :=
  3 ≤ x.number ∧ x.owner = x.counted ∧ (x.gender = .masc ∨ x.gender = .neut)

def General (x : Senior) :=
  x.key ∈ yaskadi ∨
  ((x.suffix = "yañ" ∨ x.suffix = "añ") ∧ (x.suffix = "añ" → x.key ∉ gopavana)) ∨
  x.key ∈ seers ∨
  (x.suffix = "iñ" ∧ (x.origin = .eastern ∨ x.origin = .bharata) ∧
    ∃ v b c rest, B123.nuclei x.phones = v :: b :: c :: rest)

def gain (x : Senior) :=
  let q := site x .luk
  yaskaRun q || eitherRun q || seerRun q || longRun q

theorem gain_iff (x : Senior) : gain x = true ↔ Plurality x ∧ General x := by
  have gate : Gotra (site x .luk) ↔ Plurality x := by
    simp [Gotra,Several,site,Plurality,Veto]
  have del : Removed (site x .luk).toSite := by simp [site,Removed]
  simp only [gain,Bool.or_eq_true,exactYaska.iff_spec,exactEither.iff_spec,
    exactSeers.iff_spec,exactLong.iff_spec,YaskaLoss,EitherLoss,SeerLoss,LongLoss,
    gate,del,and_true]
  by_cases h : Plurality x <;> simp [General,h,site,seers,or_assoc]

def Fixed (x : Senior) := Plurality x ∧ x.suffix = "añ" ∧ x.key ∈ gopavana
def fixed (x : Senior) := exceptionRun (site x .retain)

theorem fixed_iff (x : Senior) : fixed x = true ↔ Fixed x := by
  rw [fixed,exactGopa.iff_spec]
  simp [Fixed,ExceptionHeld,Gotra,Several,Veto,Retained,site,Plurality]

def change (x : Senior) (b : String) := residueRun (site x .luk (some b))
def Special (x : Senior) (b : String) :=
  (x.key = "अगस्त्य" ∧ x.suffix = "aṇ" ∧ b = "agasti") ∨
  (x.key = "कुण्डिनी" ∧ x.suffix = "yañ" ∧ b = "kuṇḍinac")

theorem change_iff (x : Senior) (b : String) :
    change x b = true ↔ Plurality x ∧ Special x b := by
  rw [change,exactResidue.iff_spec]
  simp [Residue,Gotra,Several,Veto,site,Plurality,Special]

def proposed (x : Senior) :=
  if change x "agasti" then some "agasti"
  else if change x "kuṇḍinac" then some "kuṇḍinac"
  else if gain x then some x.base else none

def Removal (x : Senior) (b : String) :=
  Plurality x ∧ (Special x b ∨ ((¬∃ t, Special x t) ∧ General x ∧ b = x.base))

theorem proposed_iff (x : Senior) (b : String) :
    proposed x = some b ↔ Removal x b := by
  unfold proposed Removal
  split <;> rename_i a
  · obtain ⟨p,c⟩ := (change_iff ..).mp a
    rcases c with ⟨h,k,_⟩|⟨_,_,e⟩
    · simp [Special,p,h,k,eq_comm]
    · contradiction
  · split <;> rename_i d
    · obtain ⟨p,c⟩ := (change_iff ..).mp d
      rcases c with ⟨_,_,e⟩|⟨h,k,_⟩
      · contradiction
      · simp [Special,p,h,k,eq_comm]
    · by_cases p : Plurality x
      · have no (t) : ¬Special x t := by
          rintro (⟨e,f,_⟩|⟨e,f,_⟩)
          · exact a ((change_iff ..).mpr ⟨p,.inl ⟨e,f,rfl⟩⟩)
          · exact d ((change_iff ..).mpr ⟨p,.inr ⟨e,f,rfl⟩⟩)
        split <;> rename_i step
        · simp [p,no,((gain_iff x).mp step).2,eq_comm]
        · have off : ¬General x := fun h => step ((gain_iff _).mpr ⟨p,h⟩)
          simp [p,no,off]
      · have off : gain x ≠ true := fun h => p ((gain_iff _).mp h).1
        simp [off,p]

def laterSite (x : Senior) (i : Intent) : FamilyNames.Next :=
  ⟨i.rule,i.onset,[],⟨.gotra,marked x.suffix⟩,(proposed x).isSome⟩

def protectedNow (x : Senior) (i : Intent) :=
  let n := laterSite x i
  FamilyNames.protect ⟨n,n.last :: n.earlier⟩

theorem protected_iff (x : Senior) (i : Intent) :
    protectedNow x i = true ↔ Ahead i ∧ ∃ b, Removal x b := by
  simp [protectedNow,FamilyNames.exactProtect.iff_spec,FamilyNames.protectedReading,
    FamilyNames.Ahead,Ahead,laterSite,Option.isSome_iff_exists,proposed_iff]

def resolve (x : Senior) (i : Intent) : List Outcome :=
  if fixed x || protectedNow x i then [(site x .retain).result]
  else (proposed x).toList.map fun b => (Act.luk,x.before ++ b :: x.after)

def Resolution (x : Senior) (i : Intent) (o : Outcome) :=
  ((Fixed x ∨ (Ahead i ∧ ∃ b, Removal x b)) ∧
    o = (.retain,x.before ++ x.base :: x.suffix :: x.after)) ∨
  (¬Fixed x ∧ ¬Ahead i ∧ ∃ b, Removal x b ∧ o = (.luk,x.before ++ b :: x.after))

-- connects: Panini.Certified.StemOptions | Panini.Certified.FamilyNames | resolve_iff | A proposed plural gotra loss feeds the prospective vowel veto, blocking dependent substitution and recovering both members.
theorem resolve_iff (x : Senior) (i : Intent) (o : Outcome) :
    o ∈ resolve x i ↔ Resolution x i o := by
  have h : (fixed x || protectedNow x i) = true ↔
      Fixed x ∨ (Ahead i ∧ ∃ b, Removal x b) := by
    rw [Bool.or_eq_true,fixed_iff,protected_iff]
  unfold resolve Resolution
  split <;> rename_i test
  · rw [and_iff_right (h.mp test),List.mem_singleton]
    have k : (site x .retain).result =
        (.retain,x.before ++ x.base :: x.suffix :: x.after) := rfl
    rw [k]
    rcases h.mp test with a|⟨a,_⟩ <;> simp [a]
  · have no := mt h.mpr test
    simp only [no,false_and,false_or,List.mem_map,Option.mem_toList,Option.mem_def,
      proposed_iff]
    constructor
    · rintro ⟨b,hb,e⟩
      exact ⟨fun a => no (.inl a),fun a => no (.inr ⟨a,b,hb⟩),b,hb,e.symm⟩
    · rintro ⟨_,_,b,hb,e⟩
      exact ⟨b,hb,e.symm⟩

def desc : Junior :=
  {before := ["tulvala"],inner := "iñ",name := "तौल्वलि",suffix := "phak",origin := .eastern}

def kundini : Senior :=
  {key := "कुण्डिनी",base := "kuṇḍinī",suffix := "yañ",number := 4,counted := 7,owner := 7}

theorem contrasts :
    youth desc ⟨43120,some .i⟩ =
      [(.late,["tulvala","iñ"]),(.kept,["tulvala","iñ","phak"])] ∧
    youth {desc with references := [7]} ⟨43120,some .i⟩ = [(.early,["tulvala","iñ"])] ∧
    resolve kundini ⟨51005,some .i⟩ = [(.luk,["kuṇḍinac"])] ∧
    resolve kundini ⟨43120,some .i⟩ = [(.retain,["kuṇḍinī","yañ"])] ∧
    resolve {kundini with counted := 9} ⟨43120,some .i⟩ = [] := by decide +kernel

def bharata : Senior :=
  {key := "अर्जुन",base := "arjuna",suffix := "iñ",number := 3,counted := 1,owner := 1,
   origin := .bharata,phones := [.vow .a,.con .r,.con .j,.vow .u,.con .n,.vow .a]}

theorem plurality :
    resolve bharata ⟨0,none⟩ = [(.luk,["arjuna"])] ∧
    resolve {bharata with number := 2} ⟨0,none⟩ = [] ∧
    resolve {bharata with origin := .other} ⟨0,none⟩ = [] ∧
    resolve {key := "गोपवन",base := "gopavana",suffix := "añ",number := 6,counted := 1,
             owner := 1} ⟨0,none⟩ = [(.retain,["gopavana","añ"])] ∧
    resolve {key := "यस्क",base := "yaska",suffix := "aṇ",number := 4,counted := 1,
             owner := 1} ⟨0,none⟩ = [(.luk,["yaska"])] := by decide +kernel

end Family

/-! ## Three i entries and the marker-sensitive result

Follow the distinctions in Certified.RootChanges under 2.4.45–51
and the origin requirement of Certified.Retention under 1.2.1. The
caller gives the intended ārdhadhātuka domain and the markers of
the operative suffix. In the causative the initial ṇ of ṇic is
recoverable directly. The luṅ marker probe uses the ordinary sic
branch, before any subsequent loss. We test only the contribution
of 1.2.1, independently of any inherent ṅ. The phoneme representation
there projects long ā to a. -/

namespace Three
open RootChanges

structure Input where
  root : Root
  first : Affix
  rest : List Affix := []
  ardha : Bool := true
  bodhana : Bool := false
  pada : Pada := .parasmai
  markers : List Sound := []

def query (x : Input) (e : Edit) : Query :=
  {root := x.root,first := x.first,following := x.rest,edit := e,ardha := x.ardha,
   pada := x.pada,bodhana := x.bodhana}

def accepts (x : Input) (e : Edit) :=
  let q := query x e
  inAorist q || inCausative q || inDesiderative q || study .san q ||
    study .perfect q || study .aoristOrConditional q || study .causative q

def Motion (x : Input) := x.root = .iN ∨ x.root = .ik
def Across (x : Input) := x.first = .nic ∧
  (∃ rest, x.rest = .san :: rest ∨ x.rest = .cang :: rest)

def Allowed (x : Input) (e : Edit) :=
  x.ardha = true ∧
    ((Motion x ∧ x.first = .lung ∧ e = .ga) ∨
     (Motion x ∧ x.first = .nic ∧ x.bodhana = false ∧ e = .gam) ∨
     (Motion x ∧ x.first = .san ∧ x.bodhana = false ∧ e = .gam) ∨
     (x.root = .iNg ∧ x.first = .san ∧ e = .gam) ∨
     (x.root = .iNg ∧ x.first = .lit ∧ e = .gaNg) ∨
     (x.root = .iNg ∧ (x.first = .lung ∨ x.first = .lrng ∨ Across x) ∧
       (e = .keep ∨ e = .gaNg)))

theorem accepts_iff (x : Input) (e : Edit) : accepts x e = true ↔ Allowed x e := by
  simp only [accepts,Bool.or_eq_true,exactMotionAorist.iff_spec,exactMotionNic.iff_spec,
    exactMotionSan.iff_spec,exactStudySan.iff_spec,exactStudyLit.iff_spec,
    exactStudyLungLrng.iff_spec,exactStudyNic.iff_spec,inAoristSpec,motionGam,
    studySan,studyPerfect,studyOptional,studyDouble,query,Allowed,Motion,Across]
  cases e <;> simp [and_or_left,or_and_right,or_assoc,and_assoc]

def host : Edit → Retention.Root
  | .gaNg => ⟨.gaForIng,.g,[.a],.other⟩
  | .ga => ⟨.other,.g,[.a],.other⟩
  | .gam => ⟨.gam,.g,[.a,.m],.other⟩
  | _ => ⟨.other,.i,[],.other⟩

def designation (x : Input) (e : Edit) : Retention.Request :=
  {left := [some (host e)],suffix := match x.first with
    | .san => .san | .lung => .sic | .lit => .lit | _ => .other,
   front := .absent,result := .asNg,
   markers := if x.first = .nic then .«ṇ» :: x.markers else x.markers}

def Conferred (x : Input) (e : Edit) :=
  e = .gaNg ∧ x.first ≠ .nic ∧ Sound.«ñ» ∉ x.markers ∧ Sound.«ṇ» ∉ x.markers

theorem confers_iff (x : Input) (e : Edit) :
    Retention.fromGroup (designation x e) = true ↔ Conferred x e := by
  rw [Retention.exactGroup.iff_spec]
  have after : Retention.After (designation x e)
      (fun r => r.entry = .gaForIng ∨ r.entry = .kutadi) ↔ e = .gaNg := by
    unfold Retention.After
    constructor
    · rintro ⟨ys,r,h,hr⟩
      have k : [some (host e)].getLast? = some (some r) :=
        List.getLast?_eq_some_iff.mpr ⟨ys,h⟩
      have z := Option.some.inj (Option.some.inj k)
      rw [← z] at hr
      cases e <;> simp_all [host]
    · rintro rfl
      exact ⟨[],_,rfl,Or.inl rfl⟩
  rw [Retention.groupSpec,after]
  by_cases h : x.first = .nic <;> simp [designation,Conferred,h]

def run (x : Input) : List (Edit × Bool) :=
  ([Edit.ga,.gam,.gaNg,.keep].filter (accepts x)).map fun e =>
    (e,Retention.fromGroup (designation x e))

-- connects: Panini.Certified.RootChanges | Panini.Certified.Retention | transfers | The selected i replacement determines whether 1.2.1 can affect the suffix. Even gāṅ is blocked before ṇic.
theorem transfers (x : Input) (e : Edit) (b : Bool) :
    (e,b) ∈ run x ↔ Allowed x e ∧ (b = true ↔ Conferred x e) := by
  have options : Allowed x e → e ∈ [Edit.ga,.gam,.gaNg,.keep] := by
    cases e <;> simp [Allowed]
  have test : Retention.fromGroup (designation x e) = b ↔ (b = true ↔ Conferred x e) :=
    (Bool.eq_iff_iff).trans ((iff_congr (confers_iff _ _) Iff.rfl).trans iff_comm)
  simp only [run,List.mem_map,List.mem_filter,Prod.mk.injEq,accepts_iff]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,k⟩
    exact ⟨h,test.mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨e,⟨options h,h⟩,rfl,test.mpr k⟩

theorem contrasts :
    run {root := .iNg,first := .lit} = [(.gaNg,true)] ∧
    run {root := .iNg,first := .nic,rest := [.san]} = [(.gaNg,false),(.keep,false)] ∧
    run {root := .iNg,first := .nic,rest := [.other,.san]} = [] ∧
    run {root := .iN,first := .nic,rest := [.san]} = [(.gam,false)] ∧
    run {root := .ik,first := .nic,bodhana := true} = [] ∧
    run {root := .ik,first := .lung,pada := .atmane} = [(.ga,false)] := by decide +kernel

end Three

/-! ## The same zero before and after sic

At a vacant luṅ slot use the general route of 3.1.43–44 from
Certified.PastStems. Restrict to the comparison with Vedic cli loss
and the tanādi option, setting aside special replacements of cli,
the roots of 77–78, and independent alternative histories. In
particular the second zero is possible only on a history that actually
passed through sic. Root keys and the current phonemic analysis are
supplied before sign insertion. The following ending is an indexed
tiṅ and is never identified by spelling alone.
-/

namespace Aorist
open RootChanges

structure Input where
  key : String
  phones : B123.Text
  usage : StemOptions.Usage
  group : Class
  ending : Tin
  current : Option PastStems.Marker := none
  preverbs : List String := []

def next (t : Tin) : PastStems.Following :=
  .lung (if t.pada = .atmane then .middle else .para)
    (match t.person with | .prathama => .third | .madhyama => .second | .uttama => .first)
    (match t.num with | .sg => .sg | .du => .du | .pl => .pl)

def seed (x : Input) : PastStems.Input :=
  {root := .lex x.key,preverbs := x.preverbs,current := x.current,next := next x.ending,
   gana := if x.group = .tanadi then .tan else .other "outside tanādi",
   vedic := x.usage != .ordinary}

def assign (x : Input) := PastStems.trial (seed x) .cli

def formative : PastStems.Marker → String
  | .cli => "cli"
  | .sic => "sic"
  | _ => "other"

def lostCli (x : Input) : Bool :=
  let w := (assign x).out
  let l := w.preverbs ++ [x.key]
  StemOptions.cliRun
    {left := l,token := formative w.slot,result := (.luk,l),
     usage := x.usage,root := x.key,phones := x.phones}

def Early (x : Input) :=
  (x.usage = .mantra ∨ x.usage = .brahmana ∨ x.usage = .otherVedic) ∧
    (x.key ∈ StemOptions.roots ∨ ∃ ys, x.phones = ys ++ [.vow .aa])

theorem early_iff (x : Input) : lostCli x = true ↔ Early x := by
  simp [lostCli,StemOptions.exactCli.iff_spec,StemOptions.CliLoss,StemOptions.Removed,
    assign,PastStems.trial,PastStems.execute,PastStems.shape,formative,Early]

def substitute (x : Input) :=
  let w := (assign x).out
  PastStems.trial {(seed x) with current := some w.slot,next := w.next,root := w.source} .sic

def tan (x : Input) (o : Operation) :=
  sicRun .tanadi ⟨.other,x.group,
    if (substitute x).out.slot = .sic then .sic else .other,x.ending,o⟩

def Choice (x : Input) :=
  x.group = .tanadi ∧
  (x.ending = ⟨.atmane,.prathama,.sg⟩ ∨ x.ending = ⟨.atmane,.madhyama,.sg⟩)

theorem tan_iff (x : Input) (o : Operation) :
    tan x o = true ↔ Choice x ∧ (o = .retain ∨ o = .luk) := by
  rw [tan,exactTanadi.iff_spec]
  have eq : (substitute x).out.slot = .sic := rfl
  simp [tanChoice,Choice,eq,and_assoc]

theorem inserted (x : Input) : PastStems.run PastStems.cli (assign x) = true ↔
    x.current = none := by
  have put : PastStems.Gives (assign x) .cli := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have time : PastStems.Lung (assign x).x := ⟨_,_,_,rfl⟩
  rw [PastStems.exactCli.iff_spec,PastStems.Cli,and_iff_right time,and_iff_left put]
  rfl

theorem replaced (x : Input) : PastStems.run PastStems.sic (substitute x) = true :=
  (PastStems.exactSic.iff_spec _).mpr
    ⟨⟨⟨_,_,_,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

inductive History where | eraseCli | eraseSic | audible
  deriving DecidableEq

def run (x : Input) : List History :=
  if PastStems.run PastStems.cli (assign x) then
    if lostCli x then [.eraseCli]
    else if PastStems.run PastStems.sic (substitute x) then
      if tan x .luk then
        .eraseSic :: (if tan x .retain then [.audible] else [])
      else [.audible]
    else []
  else []

def Licenses (x : Input) (h : History) :=
  x.current = none ∧
  match h with
  | .eraseCli => Early x
  | .eraseSic => ¬Early x ∧ Choice x
  | .audible => ¬Early x

-- connects: Panini.Certified.StemOptions | Panini.Certified.RootChanges | histories | Vedic loss targets the inserted cli and precludes tanādi loss of the later sic in the same slot.
theorem histories (x : Input) (h : History) : h ∈ run x ↔ Licenses x h := by
  have t : tan x .luk = true ↔ Choice x := by simp [tan_iff]
  have k : tan x .retain = true ↔ Choice x := by simp [tan_iff]
  cases a : PastStems.run PastStems.cli (assign x) <;>
    cases b : lostCli x <;> cases d : tan x .luk <;> cases h <;>
    simp [run,Licenses,← inserted,← early_iff,← t,a,b,d,replaced,k]

def make (usage : StemOptions.Usage) (p : Pada) (person : Person) : Input :=
  {key := "kṛ",phones := [.con .k,.vow .rv],usage,group := .tanadi,ending := ⟨p,person,.sg⟩}

theorem contrasts :
    run (make .mantra .atmane .prathama) = [.eraseCli] ∧
    run (make .ordinary .atmane .prathama) = [.eraseSic,.audible] ∧
    run (make .ordinary .atmane .uttama) = [.audible] ∧
    run {(make .mantra .atmane .prathama) with current := some .sic} = [] := by decide +kernel

end Aorist

/-! ## The Vedic evidence window for ad

Separate the ordinary ghañ/ap grant from evidence for normalized Vedic
readings. We classify the intended nonpersonal suffix before testing
the ordinary substitution. In Vedic comparison the caller supplies
the settled domain and an affix at 6.4.100. We derive the penultimate
loss condition on the substituted radical. Citation keys, frames and
SLP1 normalization follow Certified.UsageConditions on 2.4.39.
-/

namespace Eating

def fieldTest (d : Absolutives.Designation) :=
  Absolutives.assigns {d with out := [.ardhadhatuka]} .ardhadhatuka

def noun (r : CompoundGender.Source) (a : CompoundGender.Cue)
    (d : Absolutives.Designation) :=
  CompoundGender.rootActions .noun
    ⟨r,a,if fieldTest d then .ardha else .sarva,.parasmai⟩

-- connects: Panini.Certified.Absolutives | Panini.Certified.CompoundGender | noun_iff | Only the residual nonpersonal suffix classification opens the ordinary ghañ and ap path to marked ghasḷ.
theorem noun_iff (r : CompoundGender.Source) (a : CompoundGender.Cue)
    (d : Absolutives.Designation) (w : String) :
    w ∈ noun r a d ↔
      d.basis = .dhatoh ∧ d.personal = none ∧ 'ś' ∉ d.markers ∧
      r = .eat ∧ (a = .ghan ∨ a = .ap) ∧ w = "ghasḷ" := by
  unfold noun
  rw [← CompoundGender.check_iff (CompoundGender.rootActions .noun) ⟨_,w⟩,
    CompoundGender.exactGhanAp.iff_spec]
  have h : fieldTest d = true ↔
      d.basis = .dhatoh ∧ d.personal = none ∧ 'ś' ∉ d.markers := by
    rw [fieldTest,Absolutives.exactRemainder.iff_spec]
    simp [Absolutives.RemainderSpec]
  have yes : (if fieldTest d then CompoundGender.Field.ardha
      else .sarva) = .ardha ↔ fieldTest d = true := by
    cases fieldTest d <;> decide
  simp only [CompoundGender.rootSpec,CompoundGender.prescription,yes]
  simp only [h,and_assoc]

/-- In this marker list G stands for the single aspirate gh. As in
Absolutives, ś is the indicator that disqualifies an affix at 114. -/
def intended (markers : List Char) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers,out := []}

theorem grants :
    noun .eat .ghan (intended ['G','ñ']) = ["ghasḷ"] ∧
    noun .eat .ap (intended ['p']) = ["ghasḷ"] ∧
    noun .eat .other (intended ['p']) = [] ∧
    noun .eat .ap {(intended ['p']) with basis := .nominal} = [] := by decide +kernel

open UsageConditions

def reduced (f : StemElisions.Affix) :=
  StemElisions.eat
    {verb := .ghasFromAd,left := ['G'],middle := 'a',last := 's',
     following := f,vedic := true,out := ['G','s']}

def Loses (f : StemElisions.Affix) :=
  (StemElisions.Vowel f ∨ StemElisions.Consonant f) ∧ StemElisions.Marked f

theorem reduced_iff (f : StemElisions.Affix) : reduced f = true ↔ Loses f := by
  rw [reduced,StemElisions.exactEat.iff_spec]
  simp [StemElisions.Eat,StemElisions.Lose,Loses]

def predicted (f : StemElisions.Affix) : Edit → Sounds
  | .keepAd => w "ad"
  | .substitute => if reduced f then w "Gs" else w "Gas"
  | .protectPenultimate => w "Gas"

def readings (r : Record) (f : StemElisions.Affix) (lex : String) (ardha : Bool) :=
  ([Edit.keepAd,.substitute,.protectPenultimate].filter fun e =>
    replaceAd ⟨true,lex,ardha,reduced f,r,e⟩).map fun e =>
      (e,r.left ++ predicted f e ++ r.right)

def Reading (r : Record) (f : StemElisions.Affix) (lex : String) (ardha : Bool)
    (e : Edit) (text : Sounds) :=
  ardha = true ∧ lex = "ad" ∧ (r.key,text) ∈ r.texts ∧
    ((e = .keepAd ∧ text = r.left ++ w "ad" ++ r.right) ∨
     (e = .substitute ∧ Loses f ∧ text = r.left ++ w "Gs" ++ r.right) ∨
     (((e = .substitute ∧ ¬Loses f) ∨ (e = .protectPenultimate ∧ Loses f)) ∧
        text = r.left ++ w "Gas" ++ r.right))

private theorem cited (r : Record) (a : Sounds) :
    Cited r a ↔ (r.key,r.left ++ a ++ r.right) ∈ r.texts := by
  rw [← seen_iff,seen,List.contains_iff_mem]

-- connects: Panini.Certified.StemElisions | Panini.Certified.UsageConditions | readings_iff | Compute the ordinary loss at the actual affix before distinguishing cited Vedic ghas with protected a from normal ghs.
theorem readings_iff (r : Record) (f : StemElisions.Affix) (lex : String) (ardha : Bool)
    (e : Edit) (text : Sounds) :
    (e,text) ∈ readings r f lex ardha ↔ Reading r f lex ardha e text := by
  have all (a : Edit) : a ∈ [Edit.keepAd,.substitute,.protectPenultimate] :=
    by cases a <;> decide
  simp only [readings,List.mem_map,List.mem_filter,all,true_and,Prod.mk.injEq,
    exactEating.iff_spec,EatingSpec,cited]
  have simplify (P : Edit → Prop) (g : Edit → Sounds) :
      (∃ a, P a ∧ a = e ∧ g a = text) ↔ P e ∧ g e = text := by
    constructor
    · rintro ⟨_,p,rfl,h⟩
      exact ⟨p,h⟩
    · rintro ⟨p,h⟩
      exact ⟨e,p,rfl,h⟩
  rw [simplify]
  cases h : reduced f <;> cases e <;>
    simp [Reading,← reduced_iff,h,predicted,and_assoc]
  all_goals
    intro _ _
    constructor <;> rintro ⟨p,rfl⟩ <;> exact ⟨p,rfl⟩

def citedVS : Record := ⟨"VS 21.43",[],w "tAm",[("VS 21.43",w "GastAm")]⟩
def ending : StemElisions.Affix := {sounds := w "tAm",marks := ['N']}

theorem protection :
    readings citedVS ending "ad" true = [(.protectPenultimate,w "GastAm")] ∧
    readings citedVS {ending with marks := []} "ad" true = [(.substitute,w "GastAm")] ∧
    readings {citedVS with key := "elsewhere"} ending "ad" true = [] := by decide +kernel

end Eating

/-! ## The two independent reversals of śap loss

A transmitted Vedic reading has to match the same comparison frame.
Starting with the ordinary 72 and 75 proposals, record exactly which
of the two zero decisions was reversed. The normalized base and
independently predicted copy are supplied as in UsageConditions.
One reading may reverse *both* decisions, as in dāti.
-/

namespace Theme
open UsageConditions

structure Input where
  group : Class
  base : Sounds
  copy : Sounds
  record : Record
  vedic : Bool := true
  affix : String := "śap"

def q (x : Input) (m : Mode) : UsageConditions.Theme :=
  ⟨x.vedic,x.affix,x.group,x.base,x.copy,x.record,m⟩

def previous (x : Input) (op : RootChanges.Operation) :=
  let group := match x.group with
    | .adadi => RootChanges.Class.adadi
    | .juhotyadi => .juhotyadi
    | .other => .other
  RootChanges.sapBy op ⟨group,if x.affix = "śap" then .sap else .other,op⟩

def usual (x : Input) :=
  if previous x .luk then Mode.luk else if previous x .slu then .slu else .keep

def regular : Class → Mode
  | .adadi => .luk
  | .juhotyadi => .slu
  | .other => .keep

theorem usual_eq (x : Input) (h : x.affix = "śap") : usual x = regular x.group := by
  have l : previous x .luk = true ↔ x.group = .adadi := by
    rw [previous,RootChanges.exactAd.iff_spec]
    cases x.group <;> simp [RootChanges.adSpec,h]
  have s : previous x .slu = true ↔ x.group = .juhotyadi := by
    rw [previous,RootChanges.exactHu.iff_spec]
    cases x.group <;> simp [RootChanges.huSpec,h]
  cases hg : x.group <;> simp [usual,l,s,hg,regular]

def changes (d m z : Mode) := (d == z) != (m == z)

def accepted (x : Input) (m : Mode) :=
  x.vedic && x.affix == "śap" && !x.copy.isEmpty &&
    (if changes (usual x) m .luk then reverseTheme .adadi .luk (q x m)
     else if changes (usual x) m .slu then reverseTheme .juhotyadi .slu (q x m)
     else seen x.record (realization (q x m) m))

def spoken (x : Input) : Mode → Sounds
  | .keep => x.base ++ ['a']
  | .luk => x.base
  | .slu => x.copy ++ x.base

def Ready (x : Input) := x.vedic = true ∧ x.affix = "śap" ∧ x.copy ≠ []

theorem accepted_iff (x : Input) (m : Mode) :
    accepted x m = true ↔ Ready x ∧ Cited x.record (spoken x m) := by
  have ordinary : seen x.record (realization (q x m) m) = true ↔
      Cited x.record (spoken x m) := by cases m <;> simp [seen_iff,realization,spoken,q]
  by_cases a : x.affix = "śap"
  · have l : reverseTheme .adadi .luk (q x m) = true ↔
        Ready x ∧ changes (usual x) m .luk = true ∧ Cited x.record (spoken x m) := by
      rw [exactLuk.iff_spec,usual_eq x a]
      cases g : x.group <;> cases m <;>
        simp +decide [Reversal,Supported,Ready,q,g,regular,changes,spoken,and_assoc]
    have s : reverseTheme .juhotyadi .slu (q x m) = true ↔
        Ready x ∧ changes (usual x) m .slu = true ∧ Cited x.record (spoken x m) := by
      rw [exactSlu.iff_spec,usual_eq x a]
      cases g : x.group <;> cases m <;>
        simp +decide [Reversal,Supported,Ready,q,g,regular,changes,spoken,and_assoc]
    cases hl : changes (usual x) m .luk <;> cases hs : changes (usual x) m .slu <;>
      simp [accepted,hl,hs,l,s,ordinary,Ready,a,and_assoc,and_left_comm,and_comm]
  · simp [accepted,a,Ready]

def run (x : Input) :=
  ([Mode.keep,.luk,.slu].filter (accepted x)).map fun m =>
    (m,changes (usual x) m .luk,changes (usual x) m .slu,spoken x m)

def Flips (g : Class) (k : Class) (m z : Mode) :=
  (g = k ∧ m ≠ z) ∨ (g ≠ k ∧ m = z)

-- connects: Panini.Certified.RootChanges | Panini.Certified.UsageConditions | reversals | Derive ordinary luk and ślu from the actual root class before recovering both Vedic deviations and the matching sound sequence.
theorem reversals (x : Input) (m : Mode) (l s : Bool) (w : Sounds) :
    (m,l,s,w) ∈ run x ↔ Ready x ∧ Cited x.record w ∧ w = spoken x m ∧
      (l = true ↔ Flips x.group .adadi m .luk) ∧
      (s = true ↔ Flips x.group .juhotyadi m .slu) := by
  have flags (g : Class) (a : Mode) (u v : Bool) :
      (changes (regular g) a .luk = u ∧ changes (regular g) a .slu = v) ↔
      (u = true ↔ Flips g .adadi a .luk) ∧ (v = true ↔ Flips g .juhotyadi a .slu) := by
    cases g <;> cases a <;> cases u <;> cases v <;> simp [regular,changes,Flips] <;> rfl
  have all (a : Mode) : a ∈ [Mode.keep,.luk,.slu] := by cases a <;> decide
  simp only [run,List.mem_map,List.mem_filter,all,true_and,accepted_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,⟨h,z⟩,rfl,rfl,rfl,rfl⟩
    refine ⟨h,z,rfl,(flags _ _ _ _).mp ?_⟩
    rw [usual_eq _ h.2.1]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,z,rfl,p⟩
    obtain ⟨l',s'⟩ := (flags _ _ _ _).mpr p
    exact ⟨m,⟨h,z⟩,rfl,by rw [usual_eq _ h.2.1,l'],by rw [usual_eq _ h.2.1,s'],rfl⟩

theorem cited_forms :
    run ⟨.adadi,w "han",w "ja",⟨"RV 8.89.3",[],w "ti",[("RV 8.89.3",w "hanati")]⟩,
      true,"śap"⟩ = [(.keep,true,false,w "hana")] ∧
    run ⟨.juhotyadi,w "dA",w "da",⟨"dāti",[],w "ti",[("dāti",w "dAti")]⟩,true,"śap"⟩ =
      [(.luk,true,true,w "dA")] := by decide +kernel

end Theme

/-! ## Recovering the demonstrative and its pitch instruction

Use a principal simplex demonstrative. The analysis supplies a case,
number, technical suffix citation and discourse. For the adverbial
derivation consider only non-temporal etad with tasil or tral in its
own source case, before extensions to other cases. The number applies
to the ordinary nominal alternative. See Certified.Adverbs at 5.3.7
and 5.3.10 and Certified.CompoundGender at 2.4.32–34. We keep the
accent instructions before gender-specific realization. An unchanged
suffix accent here leaves independent accent rules open.
-/

namespace Mention
open CompoundGender
open B029 (Pronoun Ending Number Change)

structure Input where
  earlier : List B029.Mention
  now : B029.Mention
  base : Pronoun
  source : B084.Case
  number : Number
  suffix : String

def ordinaryCase : B084.Case → B063.Case
  | .nom => .nom | .acc => .acc | .instr => .instr | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def grammaticalCase : B084.Case → B029.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def ordinaryNumber : Number → B063.Count
  | .sg => .sg | .du => .du | .pl => .pl

def host : Pronoun → String
  | .idam => "idam" | .etad => "etad"

def nominal (x : Input) :=
  Feminines.inflect ⟨.stem,host x.base,ordinaryCase x.source,ordinaryNumber x.number,
    host x.base,x.suffix⟩

def fromLoc (x : Input) :=
  x.base == .etad && x.suffix == "tral" &&
    Adverbs.test Adverbs.fromLocative ⟨(.named .etad,x.source),.tral⟩

def fromAbl (x : Input) :=
  x.base == .etad && x.suffix == "tasil" &&
    Adverbs.test Adverbs.fromAblative ⟨(.named .etad,x.source),.tasil⟩

def sites (x : Input) : List Ending :=
  (if nominal x then [.sup (grammaticalCase x.source) x.number] else []) ++
  (if fromLoc x then [.tra] else []) ++ (if fromAbl x then [.tas] else [])

def Site (x : Input) : Ending → Prop
  | .sup c n => c = grammaticalCase x.source ∧ n = x.number ∧
      x.suffix = B063.sup (ordinaryCase x.source) (ordinaryNumber x.number)
  | .tra => x.base = .etad ∧ x.suffix = "tral" ∧ x.source = .loc
  | .tas => x.base = .etad ∧ x.suffix = "tasil" ∧ x.source = .abl

theorem sites_iff (x : Input) (e : Ending) : e ∈ sites x ↔ Site x e := by
  cases e <;> simp [sites,List.mem_ite_nil_right,Site,nominal,Feminines.exactSup.iff_spec,
    Feminines.isInflection,Feminines.Nominal,fromLoc,fromAbl,
    Adverbs.exactLocative.iff_spec,Adverbs.exactAblative.iff_spec,
    Adverbs.locativeLicense,Adverbs.ablativeLicense,Adverbs.inherited,
    and_assoc,and_comm,and_left_comm]

def here (x : Input) (e : Ending) : Discourse :=
  ⟨x.earlier,x.now,some x.base,some e⟩

def granted (x : Input) (e : Ending) (r : Renewal) :=
  repeatRun r ⟨here x e,selectChange r⟩

def Again (x : Input) :=
  ∃ a ∈ x.earlier, a.refId = x.now.refId ∧ a.predId ≠ x.now.predId

def Specific : Ending → Prop
  | .sup c n => c = .acc ∨ c = .ins ∧ n = .sg ∨ (c = .gen ∨ c = .loc) ∧ n = .du
  | _ => False

def Reading (p : Pronoun) (e : Ending) : Renewal → Prop
  | .stem => p = .idam ∧ ¬Specific e ∧
      ∃ c n, e = .sup c n ∧ 3 ≤ c.index
  | .ena => Specific e
  | .both => p = .etad ∧ (e = .tra ∨ e = .tas)

theorem granted_iff (x : Input) (e : Ending) (r : Renewal) :
    granted x e r = true ↔ Again x ∧ Reading x.base e r := by
  have slots (p : Pronoun) : domain r p e ↔ Reading p e r := by
    cases e with
    | sup c n =>
      cases r <;> cases p <;> cases c <;> cases n <;>
        simp [domain,Reading,Specific,B029.Case.index]
    | _ => cases r <;> cases p <;> simp [domain,Reading,Specific]
  cases r <;> simp [granted,exactIdam.iff_spec,exactEtad.iff_spec,exactEna.iff_spec,
    repeatSpec,renewed,here,Again,selectChange,slots]

def run (x : Input) :=
  (sites x).flatMap fun e =>
    ([Renewal.stem,.both,.ena].filter (granted x e)).map fun r => (e,selectChange r)

def Instruction (r : Renewal) (a : Change) :=
  a.base = (if r = .ena then "ena" else "a") ∧ a.stemAccent = .anudatta ∧
    a.suffixAccent = (if r = .both then .anudatta else .unchanged)

theorem instruction_iff (r : Renewal) (a : Change) :
    selectChange r = a ↔ Instruction r a := by
  cases r <;> cases a <;> simp [selectChange,Instruction,eq_comm]

-- connects: Panini.Certified.Adverbs | Panini.Certified.CompoundGender | instructions | An ablative or locative source first licenses the actual adverbial suffix before renewed etad lowers both accents.
theorem instructions (x : Input) (e : Ending) (a : Change) :
    (e,a) ∈ run x ↔ Site x e ∧ Again x ∧
      ∃ r, Reading x.base e r ∧ Instruction r a := by
  have all (r : Renewal) : r ∈ [Renewal.stem,.both,.ena] := by cases r <;> decide
  simp only [run,List.mem_flatMap,List.mem_map,List.mem_filter,all,true_and,sites_iff,
    granted_iff,Prod.mk.injEq,instruction_iff]
  constructor
  · rintro ⟨_,s,r,⟨d,h⟩,rfl,k⟩
    exact ⟨s,d,r,h,k⟩
  · rintro ⟨s,d,r,h,k⟩
    exact ⟨e,s,r,⟨d,h⟩,rfl,k⟩

def place : Input := ⟨[⟨3,1⟩],⟨3,2⟩,.etad,.loc,.du,"tral"⟩

theorem contrasts :
    run place = [(.tra,⟨"a",.anudatta,.anudatta⟩)] ∧
    run {place with suffix := "tasil"} = [] ∧
    run {place with now := ⟨3,1⟩} = [] ∧
    run {place with base := .idam,suffix := "os"} =
      [(.sup .loc .du,⟨"ena",.anudatta,.unchanged⟩)] ∧
    run {place with base := .idam,number := .sg,suffix := "ṅi"} =
      [(.sup .loc .sg,⟨"a",.anudatta,.unchanged⟩)] := by decide +kernel

end Mention
end Panini.Whole.AlternatingHost
