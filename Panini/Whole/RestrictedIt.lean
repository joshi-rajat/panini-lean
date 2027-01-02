import Panini.Whole.ItArbitration
import Panini.Certified.VedicInsertions
import Panini.Certified.Feminines
import Panini.Certified.Sandhi

/-!
# When the Vedic list defeats the ordinary treatment of a boundary

Follow the Kāśikā and Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.34.htm
and the text in tools/sutras.tsv. The commentary identifies the three
udit entries behind the kta contrast, the two lengths of the agent
suffix and the separate evidence for abhyamīti. Take its first śap
analysis. In particular the Vedic condition ends before 7.2.35.

The input supplies an identified entry and a licensed formation, the
ordered preverbs before junction, and the IAST base including those
preverbs at the stage of the requested comparison. This includes any
prior nasal loss, grade and initial contact. We compare the complete
right members on that common base. Ordinary kta output is before
subsequent consonant contact, so e.g. stabh + ta still needs work.
No claim about unrelated roots, licensing an agent reading, ordinary
feminines outside the illustration, or subsequent case inflection.

In the kta group the unprefixed ktvā comparison tests the lexical
short u independently of the preverb at kta. The ordinary tṛc group
follows the comparison in Batch.B166.agentForms. The explicit feminine
illustration is checked separately by deriving ṅīp on the long member.
-/
namespace Panini.Whole.RestrictedIt

open Certified VedicInsertions

structure Input where
  vedic : Bool
  root : Root
  base : Text
  preverbs : List String := []
  reported : List Report := []

def last : Option String → Pre
  | none => .bare
  | some "vi" => .vi
  | some "ud" => .ud
  | some "abhi" => .abhi
  | _ => .other

def site (x : Input) (f : Formation) (y : Text) : Site :=
  ⟨x.vedic,x.root,last x.preverbs.getLast?,f,x.base,x.reported,y⟩

def special (x : Input) (f : Formation) : List Text :=
  if x.vedic then (tails (site x f [])).map (x.base ++ ·) else []

theorem special_iff (x : Input) (f : Formation) (y : Text) :
    y ∈ special x f ↔ Insert (site x f y) := by
  rw [← exactVedic.iff_spec,VedicInsertions.insert]
  have same : tails (site x f y) = tails (site x f []) := by cases f <;> rfl
  simp only [same,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,
    special,List.mem_ite_nil_right,List.mem_map,eq_comm (a := (site x f y).out)]
  rfl

/-! ## The independent ktvā test -/

def ktaRoots : List Root := [.grasEat,.skambh,.stambh,.catAsk,.kasMove]
def agents : List Root := [.shasHarm,.shamsPraise,.shaasTeach,.cross,.vrNg,.vrNy]
def tipRoots : List Root := [.jvalShine,.ksar,.ksam,.vam,.amMove]

def key : Root → String × String
  | .grasEat => ("gras","gras")
  | .skambh => ("skamB","skambh")
  | .stambh => ("stamB","stambh")
  | .catAsk => ("cat","cat")
  | .kasMove => ("kas","kas")
  | .shasHarm => ("Sas","śas")
  | .shamsPraise => ("SaMs","śaṃs")
  | .shaasTeach => ("SAs","śās")
  | .cross => ("tF","tṝ")
  | .vrNg | .vrNy => ("vf","vṛ")
  | _ => ("","")

def marks : Root → Text
  | .grasEat | .skambh | .stambh => ['u']
  | .vrNg => ['N']
  | .vrNy => ['Y']
  | _ => []

def gerund (r : Root) (b : Bool) : AugmentChoices.Query :=
  {root := (key r).1, markers := marks r, affix := .ktva, onset := 't',
   tail := ['v','A'], out := if b then "itvA".toList else "tvA".toList}

def evidence (r : Root) : AugmentBans.Trace :=
  let h := (key r).2
  let choices := [false,true].filter fun b => AugmentChoices.uditRun (gerund r b)
  ⟨.lex h, none, h, "tvā", choices.map fun b =>
    h.toList ++ (if b then "itvā".toList else "tvā".toList)⟩

def boundary (r : Root) : ItArbitration.Input :=
  {root := (key r).1, key := .lex (key r).2, host := (key r).2, markers := marks r,
   ending := .kta, traces := [evidence r]}

def Udit (r : Root) : Prop := r = .grasEat ∨ r = .skambh ∨ r = .stambh

theorem gerund_iff (r : Root) (b : Bool) :
    AugmentChoices.uditRun (gerund r b) = true ↔ Udit r := by
  rw [AugmentChoices.exactUdit.iff_spec]
  have atSite : AugmentChoices.Site (gerund r b) :=
    ⟨rfl,rfl,show 't' ∈ "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList from by decide⟩
  have out : AugmentChoices.Bare (gerund r b) ∨ AugmentChoices.Short (gerund r b) := by
    cases b
    · exact .inl rfl
    · exact .inr rfl
  simp only [AugmentChoices.Udit,atSite,out,true_and,and_true]
  rw [and_iff_right (show (gerund r b).affix = .ktva from rfl)]
  change ('u' ∈ marks r) ↔ _
  cases r <;> simp [marks,Udit]

theorem veto_iff (r : Root) :
    AugmentBans.run AugmentBans.variableIt (AugmentBans.trial (ItArbitration.left (boundary r))) =
      true ↔ Udit r := by
  rw [AugmentBans.exactVariableIt.iff_spec,AugmentBans.VariableIt]
  have v : AugmentBans.Varies (ItArbitration.left (boundary r)) (evidence r) ↔ Udit r := by
    by_cases h : Udit r <;>
      simp [AugmentBans.Varies,ItArbitration.left,boundary,evidence,gerund_iff,h]
  have n : AugmentBans.Nistha (ItArbitration.left (boundary r)) := .inl rfl
  have b : AugmentBans.Bare (AugmentBans.trial (ItArbitration.left (boundary r))) :=
    (AugmentBans.bare_iff _).mp rfl
  rw [and_iff_left b]
  simp only [AugmentBans.trial,n,true_and]
  change (∃ t ∈ [evidence r], AugmentBans.Varies (ItArbitration.left (boundary r)) t) ↔ _
  simpa only [List.mem_singleton,exists_eq_left] using v

theorem kta_iff (r : Root) (hr : r ∈ ktaRoots) (z : Text) :
    z ∈ ItArbitration.forms (boundary r) ↔
      (Udit r ∧ z = "ta".toList) ∨ (¬ Udit r ∧ z = "ita".toList) := by
  have v : ItArbitration.Exception (boundary r) ↔ Udit r := by
    rw [← ItArbitration.exception_iff,← veto_iff]
    simp [ktaRoots] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  have other : ¬ ItArbitration.Required (ItArbitration.added (boundary r)) ∧
      ¬ ItArbitration.Restored (ItArbitration.plain (boundary r)) ∧
      ¬ ItArbitration.Optional (ItArbitration.plain (boundary r)) ∧
      ¬ ItArbitration.Ban (boundary r) ∧
      ¬ AugmentChoices.GrahLength (ItArbitration.atLength (boundary r) 'I') ∧
      ¬ ItArbitration.Varies (boundary r) := by
    rw [← ItArbitration.required_iff,← ItArbitration.restored_iff,← ItArbitration.optional_iff,
      ← ItArbitration.ban_iff,← AugmentChoices.exactGrahLength.iff_spec,
      ← ItArbitration.bothLengths_iff]
    simp [ktaRoots] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨a,b,c,d,e,g⟩ := other
  have ok : ItArbitration.Domain (boundary r) := ⟨rfl,rfl⟩
  have text : ItArbitration.tail (boundary r) = ['t','a'] := rfl
  simp [ItArbitration.forms_iff,ItArbitration.Licensed,ItArbitration.Quantity,
    ItArbitration.MayOmit,ItArbitration.MayInsert,(ItArbitration.option_pair _).1,
    (ItArbitration.option_pair _).2,v,ok,text,a,b,c,d,e,g]

/-! ## The same competition for tṛc and śap-tip

The ordinary tṛc comparison asks first about iṭ and then, only on
the augmented branch, about its quantity. In the finite comparison
the ordinary exponent of śap is a and the marker-free ending is ti.
-/

def TwoLengths (r : Root) : Prop := r = .cross ∨ r = .vrNg ∨ r = .vrNy

def initial (r : Root) : AugmentChoices.Query :=
  {root := (key r).1, markers := marks r, onset := 't', tail := ['f'], out := ['i','t','f']}

def lengthSite (r : Root) : AugmentChoices.Query :=
  {initial r with prior := .ordinary, out := ['I','t','f']}

def trc (r : Root) : List Text :=
  if AugmentChoices.defaultRun (initial r) then
    ["itṛ".toList] ++
      (if AugmentChoices.vrLengthsRun (lengthSite r) then ["ītṛ".toList] else [])
  else []

theorem trc_iff (r : Root) (hr : r ∈ agents) (y : Text) :
    y ∈ trc r ↔ y = "itṛ".toList ∨ (TwoLengths r ∧ y = "ītṛ".toList) := by
  have d : AugmentChoices.DefaultIt (initial r) :=
    ⟨⟨rfl,rfl,show 't' ∈ "vrlYmNRnJBGQDjbgqdKPCWTcwtkpSzsh".toList from by decide⟩,rfl⟩
  have v : AugmentChoices.VrLengths (lengthSite r) ↔ TwoLengths r := by
    have body : AugmentChoices.Existing (lengthSite r) := ⟨rfl,rfl,d.1.2.2⟩
    have kind : (lengthSite r).lakara ≠ .lit := by intro h; cases h
    have ending : AugmentChoices.Short (lengthSite r) ∨ AugmentChoices.Long (lengthSite r) :=
      .inr rfl
    simp only [AugmentChoices.VrLengths,body,kind,ending,true_and,and_true]
    rw [← AugmentChoices.vrGroup_iff]
    simp [agents] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold TwoLengths <;> decide
  simp only [trc,List.mem_ite_nil_right,List.mem_append,List.mem_singleton,
    AugmentChoices.exactDefault.iff_spec,AugmentChoices.exactVrLengths.iff_spec,d,v,true_and]

def ordinary (x : Input) : Formation → List Text
  | .kta => if ktaRoots.contains x.root then
      (ItArbitration.forms (boundary x.root)).map (x.base ++ ·) else []
  | .trc => if agents.contains x.root then (trc x.root).map (x.base ++ ·) else []
  | .shapTip => if tipRoots.contains x.root then [x.base ++ "ati".toList] else []
  | _ => []

def Ordinary (x : Input) (f : Formation) (y : Text) : Prop :=
  match f with
  | .kta => x.root ∈ ktaRoots ∧
      ((Udit x.root ∧ y = x.base ++ "ta".toList) ∨ (¬ Udit x.root ∧ y = x.base ++ "ita".toList))
  | .trc => x.root ∈ agents ∧
      (y = x.base ++ "itṛ".toList ∨ (TwoLengths x.root ∧ y = x.base ++ "ītṛ".toList))
  | .shapTip => x.root ∈ tipRoots ∧ y = x.base ++ "ati".toList
  | _ => False

theorem ordinary_iff (x : Input) (f : Formation) (y : Text) :
    y ∈ ordinary x f ↔ Ordinary x f y := by
  cases f <;>
    simp only [ordinary,Ordinary,List.mem_ite_nil_right,List.contains_iff_mem,
      List.mem_map,List.mem_singleton,List.not_mem_nil]
  · refine and_congr_right fun h => ?_
    simp [kta_iff _ h,or_and_right,exists_or,and_assoc,eq_comm (b := y)]
  · refine and_congr_right fun h => ?_
    simp [trc_iff _ h,or_and_right,exists_or,and_assoc,eq_comm (b := y)]

def Tip (x : Input) : Prop :=
  (x.root = .jvalShine ∧ last x.preverbs.getLast? = .ud) ∨ x.root = .ksar ∨
    x.root = .ksam ∨ x.root = .vam ∨ x.root = .amMove

/-- The frame makes no mention of the proposed output or rare
testimony. The latter can add a form without extending the frame. -/
def Frame (x : Input) (f : Formation) : Prop :=
  x.vedic = true ∧
  match f with
  | .kta =>
    ((x.root = .grasEat ∨ x.root = .skambh) ∨
      (x.root = .stambh ∧ (last x.preverbs.getLast? = .bare ∨ last x.preverbs.getLast? = .ud))) ∨
    (x.root = .catAsk ∨ (x.root = .kasMove ∧ last x.preverbs.getLast? = .vi))
  | .trc =>
    ((x.root = .shasHarm ∧ last x.preverbs.getLast? = .vi) ∨
      x.root = .shamsPraise ∨ x.root = .shaasTeach) ∨ TwoLengths x.root
  | .trcNgip => x.root = .vrNg ∨ x.root = .vrNy
  | .shapTip => Tip x
  | .other => False

theorem frame_iff (x : Input) (f : Formation) :
    (∃ z, Insert (site x f z)) ↔ Frame x f := by
  cases f <;> simp [VedicInsertions.Insert,site,Frame,Tip,TwoLengths,exists_or]

def forms (x : Input) (f : Formation) : List Text :=
  ItArbitration.prefer (special x f) (ordinary x f)

def Licensed (x : Input) (f : Formation) (y : Text) : Prop :=
  Insert (site x f y) ∨ (Ordinary x f y ∧ ¬ Frame x f)

-- connects: Panini.Certified.VedicInsertions | Panini.Whole.ItArbitration | forms_iff | The Vedic citation displaces the entire ordinary choice even when the independently witnessed niṣṭhā veto points the other way.
theorem forms_iff (x : Input) (f : Formation) (y : Text) :
    y ∈ forms x f ↔ Licensed x f y := by
  rw [forms,ItArbitration.priority (special_iff x f) (ordinary_iff x f),
    ItArbitration.Wins,Licensed,frame_iff]

theorem unaffected (x : Input) (f : Formation) (h : ¬ Frame x f) :
    forms x f = ordinary x f := by
  have e : special x f = [] := by
    cases hs : special x f with
    | nil => rfl
    | cons a l =>
      have m : a ∈ special x f := hs.symm ▸ List.Mem.head _
      exact (h ((frame_iff _ _).mp ⟨a,(special_iff _ _ _).mp m⟩)).elim
  simp [forms,ItArbitration.prefer,e]

/-! ## What can an additional report change?

The built-in abhyamīti is identified by its full spelling. The input
records are independent evidence, never generated from the candidate
under test. Repeated reports do not generate repeated alternatives.
-/

def Matches (x : Input) (r : Report) : Prop :=
  r.verb = x.root ∧ r.pre = last x.preverbs.getLast? ∧ r.spelling = x.base ++ "īti".toList

def Recorded (x : Input) : Prop := ∃ r ∈ quoted :: x.reported, Matches x r

theorem builtIn (x : Input) : Matches x quoted ↔
    x.root = .amMove ∧ last x.preverbs.getLast? = .abhi ∧ x.base = "abhyam".toList := by
  change Root.amMove = x.root ∧ Pre.abhi = last x.preverbs.getLast? ∧
    "abhyam".toList ++ "īti".toList = x.base ++ "īti".toList ↔ _
  simp only [List.append_cancel_right_eq,eq_comm (a := Root.amMove),
    eq_comm (a := Pre.abhi),eq_comm (b := x.base)]

theorem tip_iff (x : Input) (y : Text) :
    y ∈ forms x .shapTip ↔
    (Frame x .shapTip ∧
      (y = x.base ++ "iti".toList ∨ (Recorded x ∧ y = x.base ++ "īti".toList))) ∨
    (x.root ∈ tipRoots ∧ y = x.base ++ "ati".toList) ∧ ¬ Frame x .shapTip := by
  simp only [forms_iff,Licensed,Ordinary,Frame,Tip,site,VedicInsertions.Insert,Recorded,Matches,
    and_assoc]

theorem new_report_iff (x : Input) (r : Report) (y : Text) :
    (y ∈ forms {x with reported := r :: x.reported} .shapTip ∧
      y ∉ forms x .shapTip) ↔
    Frame x .shapTip ∧ Matches x r ∧ ¬ Recorded x ∧ y = x.base ++ "īti".toList := by
  have more : Recorded {x with reported := r :: x.reported} ↔ Matches x r ∨ Recorded x := by
    change (∃ s ∈ quoted :: r :: x.reported, Matches x s) ↔ _
    simp [Recorded,or_left_comm]
  have diff : x.base ++ "īti".toList ≠ x.base ++ "iti".toList := by simp
  rw [tip_iff,tip_iff,more]
  constructor
  · rintro ⟨⟨f,h | ⟨m | e,h⟩⟩ | b,n⟩
    · exact (n (.inl ⟨f,.inl h⟩)).elim
    · exact ⟨f,m,fun e => n (.inl ⟨f,.inr ⟨e,h⟩⟩),h⟩
    · exact (n (.inl ⟨f,.inr ⟨e,h⟩⟩)).elim
    · exact (n (.inr b)).elim
  · rintro ⟨f,m,n,rfl⟩
    refine ⟨.inl ⟨f,.inr ⟨.inl m,rfl⟩⟩,?_⟩
    rintro (⟨_,e | ⟨k,_⟩⟩ | ⟨_,h⟩)
    · exact diff e
    · exact n k
    · exact h f

/-! ## Why the explicit feminine illustration has that spelling

Nyāsa derives it from the specified varūtṛ. Select the long member of
the resolved tṛc list, then apply 4.1.5. At the resulting contact the
audible member of ṅīp is ī and ṛ becomes r by 6.1.77 in saṃhitā.
This reconstructs the particular illustration, without vetoing the
ordinary feminine formation of any other stem.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

open Batch.B063 (Gender)

def ngip (g : Gender) (t : Text) : Feminines.Query :=
  ⟨{word := String.mk t, gender := g}, String.mk t, .ngip⟩

def contact (joined : Bool) : Sandhi.Window :=
  ⟨Sandhi.basic .«ṛ»,Sandhi.ii,joined,[Sandhi.basic .r,Sandhi.ii]⟩

def feminine (g : Gender) (joined : Bool) (t : Text) : List Text :=
  if Feminines.run Feminines.rn (ngip g t) && t.getLast? == some 'ṛ' &&
      Sandhi.beforeVowel Sandhi.yan (contact joined)
  then [t.dropLast ++ ['r','ī']] else []

theorem feminine_iff (g : Gender) (joined : Bool) (t y : Text) :
    y ∈ feminine g joined t ↔
      g = .feminine ∧ joined = true ∧ ∃ p, t = p ++ ['ṛ'] ∧ y = p ++ ['r','ī'] := by
  have slide : Sandhi.beforeVowel Sandhi.yan (contact joined) = true ↔ joined = true := by
    rw [Sandhi.exactGlide.iff_spec]
    exact ⟨fun h => h.1,fun h =>
      ⟨h,.inr (.inl (by unfold contact; decide +revert)),
        .«ṛ»,[Sandhi.basic .r],rfl,by decide,rfl⟩⟩
  simp only [feminine,List.mem_ite_nil_right,Bool.and_eq_true,beq_iff_eq,
    Feminines.exactRN.iff_spec,slide,List.mem_singleton,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨h,⟨p,rfl⟩⟩,j⟩,rfl⟩
    exact ⟨h.1.2,j,p,rfl,by simp⟩
  · rintro ⟨rfl,j,p,rfl,rfl⟩
    exact ⟨⟨⟨⟨⟨rfl,rfl⟩,.inl ⟨p,rfl⟩,rfl⟩,⟨p,rfl⟩⟩,j⟩,by simp⟩

def illustrate (x : Input) (g : Gender) (joined : Bool) : List Text :=
  if [Root.vrNg,.vrNy].contains x.root then
    ((forms x .trc).filter (· == x.base ++ "ūtṛ".toList)).flatMap (feminine g joined)
  else []

theorem long_member (x : Input) :
    x.base ++ "ūtṛ".toList ∈ forms x .trc ↔ x.vedic = true ∧ TwoLengths x.root := by
  simp [forms_iff,Licensed,site,VedicInsertions.Insert,Ordinary,TwoLengths]

-- connects: Panini.Certified.VedicInsertions | Panini.Certified.Feminines | illustrate_iff | Recover the cited feminine form from the long tṛc branch and the ṛ-final ṅīp grant.
-- connects: Panini.Certified.Feminines | Panini.Certified.Sandhi | illustrate_iff | The ṛ to r glide at the ī of ṅīp preserves the length of the selected ūṭ.
theorem illustrate_iff (x : Input) (g : Gender) (joined : Bool) (y : Text) :
    y ∈ illustrate x g joined ↔
      g = .feminine ∧ joined = true ∧ y ∈ forms x .trcNgip := by
  have quoted : y ∈ forms x .trcNgip ↔ x.vedic = true ∧
      (x.root = .vrNg ∨ x.root = .vrNy) ∧ y = x.base ++ "ūtrī".toList := by
    simp [forms_iff,Licensed,site,VedicInsertions.Insert,Ordinary]
  have cut (p : Text) :
      x.base ++ "ūtṛ".toList = p ++ ['ṛ'] ↔ p = x.base ++ ['ū','t'] := by
    change x.base ++ (['ū','t'] ++ ['ṛ']) = p ++ ['ṛ'] ↔ _
    rw [← List.append_assoc,List.append_cancel_right_eq,eq_comm]
  simp only [illustrate,List.mem_ite_nil_right,List.contains_iff_mem,List.mem_cons,
    List.not_mem_nil,or_false,List.mem_flatMap,List.mem_filter,beq_iff_eq,
    and_assoc,feminine_iff,quoted]
  constructor
  · rintro ⟨r,t,h,e,a,b,p,k,w⟩
    subst t
    rw [long_member] at h
    rw [cut] at k
    subst p
    exact ⟨a,b,h.1,r,by simpa only [List.append_assoc] using w⟩
  · rintro ⟨a,b,v,r,w⟩
    exact ⟨r,_,(long_member x).mpr ⟨v,.inr r⟩,rfl,a,b,_,(cut _).mpr rfl,
      by simpa only [List.append_assoc] using w⟩

/-! ## The nineteen members, with nominal inflection stripped

Use one of the two vṛ entries for the list. Both pass the illustration
test. The finite am comparison below checks the separate long reading
quoted by the Kāśikā outside the nineteen-member recital.
-/

private def sample (r : Root) (base : String) (pre : List String := []) : Input :=
  {vedic := true,root := r,base := base.toList,preverbs := pre}

private def recital : List (Input × Formation) :=
  [(sample .grasEat "gras",.kta),(sample .skambh "skabh",.kta),
   (sample .stambh "stabh",.kta),(sample .stambh "uttabh" ["ud"],.kta),
   (sample .catAsk "cat",.kta),(sample .kasMove "vikas" ["vi"],.kta),
   (sample .shasHarm "viśas" ["vi"],.trc),(sample .shamsPraise "śaṃs",.trc),
   (sample .shaasTeach "śās",.trc),(sample .cross "tar",.trc),
   (sample .vrNg "var",.trc),(sample .vrNg "var",.trcNgip),
   (sample .jvalShine "ujjval" ["ud"],.shapTip),(sample .ksar "kṣar",.shapTip),
   (sample .ksam "kṣam",.shapTip),(sample .vam "vam",.shapTip),(sample .amMove "am",.shapTip)]

example : (recital.flatMap fun (x,f) => forms x f).map String.mk =
    ["grasita","skabhita","stabhita","uttabhita","catta","vikasta",
     "viśastṛ","śaṃstṛ","śāstṛ","tarutṛ","tarūtṛ","varutṛ","varūtṛ","varūtrī",
     "ujjvaliti","kṣariti","kṣamiti","vamiti","amiti"] := by decide

private def common (x : Input) : Input := {x with vedic := false}

example : forms (common (sample .grasEat "gras")) .kta = ["grasta".toList] ∧
    forms (common (sample .kasMove "vikas" ["vi"])) .kta = ["vikasita".toList] ∧
    forms (common (sample .cross "tar")) .trc = ["taritṛ".toList,"tarītṛ".toList] ∧
    forms (common (sample .jvalShine "ujjval" ["ud"])) .shapTip = ["ujjvalati".toList] :=
  by decide

example : special (sample .stambh "viṣṭabh" ["vi"]) .kta = [] ∧
    special (sample .stambh "samuttabh" ["sam","ud"]) .kta = ["samuttabhita".toList] ∧
    special (sample .kasMove "kas") .kta = [] ∧
    forms (sample .shaasTeach "praśās" ["pra"]) .trc = ["praśāstṛ".toList] := by decide

private def approach : Input := sample .amMove "abhyam" ["abhi"]

example : forms approach .shapTip = ["abhyamiti".toList,"abhyamīti".toList] ∧
    forms {approach with reported := [quoted,quoted]} .shapTip = forms approach .shapTip ∧
    forms {approach with base := "samabhyam".toList, preverbs := ["sam","abhi"]}
      .shapTip = ["samabhyamiti".toList] ∧
    forms (common approach) .shapTip = ["abhyamati".toList] := by decide

example : illustrate (sample .vrNy "var") .feminine true = ["varūtrī".toList] ∧
    illustrate (sample .vrNg "var") .feminine false = [] ∧
    illustrate (sample .vrNy "var") .masculine true = [] ∧
    illustrate (sample .cross "tar") .feminine true = [] := by decide

end Panini.Whole.RestrictedIt
