import Panini.Whole.Pass
import Panini.Certified.Coordination
import Panini.Certified.VrddhiBases
import Panini.Certified.Sandhi

/-!
# A ritual pair, two grade sites and one surviving junction

The Kāśikā at 7.3.22 explicitly puts the operations on the two members
before the common substitute. Thus soma + indra has *e*, whereas an
equally placed graded *i* would present *ai* to the junction.
At 7.3.23 compare the current long ā of indrā with short i of agni.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.23.htm
* Kāśikā on 2.2.29 and on 6.1.87, 88, 101
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

Scope is the joined branch, two ordered deity occurrences, one already
licensed marked taddhita and one regular internal vowel junction. The
incidence lists give the persons praised by each hymn or recipients of
each offering, by occurrence. Member spelling in SLP1 is supplied at
the grade boundary, segmented at the first vowel. In particular earlier
member substitutions and length, including Agni's short i, are given.
No other order, intervening sound operations, special sandhi, suffix
realization, accent or inflection. The result is the joined graded base.
A consonant onset is copied across the vowel-junction stage. For an
empty onset only initial i/a after an independent final a/ā is in scope.
Rejection denies this particular path only.
-/

namespace Panini.Whole.CompoundGrade

open Panini.Certified
open VrddhiBases

structure Entry where
  id : Nat
  stem : Member
  deity : Bool
  slot : Option Batch.B023.Vibhakti := some .nom

def Entry.word (a : Entry) : Coordination.Word := ⟨a.id,name a.stem,a.slot⟩

structure Input where
  l : Entry
  r : Entry
  affix : Affix
  sense : Option Batch.B023.Ca
  hymns : List (List Nat) := []
  offerings : List (List Nat) := []

def pair (x : Input) :=
  x.l.id != x.r.id && x.l.deity && x.r.deity &&
    Coordination.coordinate ⟨⟨[x.l.word,x.r.word],x.sense⟩,
      .join .dvandva [x.l.id,x.r.id]⟩

def Pair (x : Input) :=
  x.l.id ≠ x.r.id ∧ x.l.deity ∧ x.r.deity ∧
  (∃ c, x.l.slot = some c) ∧ (∃ c, x.r.slot = some c) ∧
  (x.sense = some .itaretara ∨ x.sense = some .samahara)

theorem pair_iff (x : Input) : pair x = true ↔ Pair x := by
  simp [pair,Coordination.exactCoordination.iff_spec,Coordination.coordinateSpec,
    Coordination.Many,Coordination.Choice,Entry.word,Pair,and_assoc]

def common (x : Input) (rs : List (List Nat)) :=
  rs.any fun r => r.contains x.l.id && r.contains x.r.id

def Common (x : Input) (rs : List (List Nat)) :=
  ∃ r ∈ rs, x.l.id ∈ r ∧ x.r.id ∈ r

def facts (x : Input) : List Fact :=
  (if pair x then [.deityDvandva] else []) ++
  (if common x x.hymns then [.hymn] else []) ++
  (if common x x.offerings then [.offering] else [])

def Ground (x : Input) :=
  Marked x.affix ∧ Pair x ∧ (Common x x.hymns ∨ Common x x.offerings)

def Veto (x : Input) :=
  name x.r.stem = "indra" ∨ (name x.r.stem = "varuRa" ∧ AfterLong x.l.stem)

def candidate (x : Input) (b : Bool) : Answer :=
  ⟨true,b,render true x.l.stem,render b x.r.stem⟩

def site (x : Input) (b : Bool) : Query :=
  ⟨x.l.stem,x.r.stem,x.affix,facts x,candidate x b⟩

private theorem ritual_site (x : Input) (b : Bool) :
    Ritual (site x b) ↔ Pair x ∧ (Common x x.hymns ∨ Common x x.offerings) := by
  have both (rs : List (List Nat)) : common x rs = true ↔ Common x rs := by
    simp [common,Common]
  rw [← pair_iff,← both,← both]
  unfold Ritual site facts
  cases pair x <;> cases common x x.hymns <;> cases common x x.offerings <;> simp

private theorem hits (x : Input) (b : Bool) : Target (site x b) true b :=
  (form_iff _ _ _).mp rfl

def stopRight (x : Input) :=
  indraRun (site x false) || varunaRun (site x false)

-- connects: Panini.Certified.Coordination | Panini.Certified.VrddhiBases | general_iff | The two positions considered for grade must be licensed together and linked to the same hymn or offering.
theorem general_iff (x : Input) : doubleRun (site x true) = true ↔ Ground x := by
  rw [exactDouble.iff_spec,Double,ritual_site,and_iff_left (hits x true)]
  rfl

theorem stop_iff (x : Input) : stopRight x = true ↔ Ground x ∧ Veto x := by
  simp only [stopRight,Bool.or_eq_true,exactIndra.iff_spec,exactVaruna.iff_spec,
    Indra,Varuna,ritual_site,hits,and_true]
  constructor
  · rintro (⟨m,r,h⟩ | ⟨m,r,h⟩)
    · exact ⟨⟨m,r⟩,.inl h⟩
    · exact ⟨⟨m,r⟩,.inr h⟩
  · rintro ⟨⟨m,r⟩,h|h⟩
    · exact .inl ⟨m,r,h⟩
    · exact .inr ⟨m,r,h⟩

/-- This independent criterion retains both target flags, even if
the corresponding nucleus was already long. -/
def Placement (x : Input) (a : Answer) :=
  Ground x ∧ a.first = true ∧ (a.second = false ↔ Veto x) ∧
    Reads true x.l.stem a.left ∧ Reads a.second x.r.stem a.right

def select (x : Input) : Option Answer :=
  if doubleRun (site x true) then some (candidate x (!stopRight x)) else none

theorem select_iff (x : Input) (a : Answer) :
    select x = some a ↔ Placement x a := by
  obtain ⟨f,b,l,r⟩ := a
  unfold select
  by_cases h : Ground x
  · have e := (stop_iff x).trans (and_iff_right h)
    rw [if_pos ((general_iff x).mpr h),Option.some.injEq,eq_comm,Placement,← e]
    cases stopRight x <;> cases b <;>
      simp [h,candidate,← render_iff,and_assoc]
  · rw [if_neg (mt (general_iff x).mp h)]
    simp [Placement,h]

/-! A pre-grade shape check makes every successful placement consumable.
The final vowel involved in a contraction must be in the residue after
the first nucleus, so raising that nucleus cannot erase this final. -/

def onsets := "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList

def Geometry (x : Input) :=
  (∃ c t, x.r.stem.onset = c :: t ∧ c ∈ onsets) ∨
  ((∃ t c, x.l.stem.rest = t ++ [c] ∧ (c = 'a' ∨ c = 'A')) ∧
    x.r.stem.onset = [] ∧ (x.r.stem.vowel = .i ∨ x.r.stem.vowel = .a))

def geometry (x : Input) :=
  x.r.stem.onset.head?.any onsets.contains ||
    (x.l.stem.rest.getLast?.any (fun c => c == 'a' || c == 'A') &&
      x.r.stem.onset.isEmpty && [Nucleus.i,.a].contains x.r.stem.vowel)

theorem geometry_iff (x : Input) : geometry x = true ↔ Geometry x := by
  have head (s : Text) : s.head?.any onsets.contains = true ↔
      ∃ c t, s = c :: t ∧ c ∈ onsets := by cases s <;> simp
  have tail (s : Text) : s.getLast?.any (fun c => c == 'a' || c == 'A') = true ↔
      ∃ t c, s = t ++ [c] ∧ (c = 'a' ∨ c = 'A') := by
    rw [show (∃ t c, s = t ++ [c] ∧ (c = 'a' ∨ c = 'A')) ↔
      (s.getLast? = some 'a' ∨ s.getLast? = some 'A') by
        simp [List.getLast?_eq_some_iff, and_or_left, exists_or]]
    cases s.getLast? <;> simp
  simp only [geometry,Geometry,Bool.or_eq_true,Bool.and_eq_true,head,tail]
  simp [and_assoc]

def Domain (x : Input) := Geometry x ∧ Ground x

def place : Pass Input Unit Answer where
  accepts := Domain
  allows x _ a := Geometry x ∧ Placement x a
  run x := if geometry x then (select x).toList.map (fun a => ((),a)) else []
  checked := by
    rintro x ⟨⟩ a
    by_cases h : Geometry x <;> simp [geometry_iff,h,select_iff]
  progress := by
    intro x
    constructor
    · rintro ⟨s,h⟩
      exact ⟨(),candidate x (!stopRight x),s,(select_iff _ _).mp
        (by simp [select,general_iff,h])⟩
    · rintro ⟨_,_,s,h,_⟩
      exact ⟨s,h⟩

/-! Junction reads the actual lists. No access to the lexical key,
the occurrence pairing, the grade flags or the veto is needed. -/

inductive Contact where
  | keep | guna | vrddhi | longA
  deriving DecidableEq

def leftEnd (a : Answer) := a.left.getLast?.getD ' '
def rightStart (a : Answer) := a.right.head?.getD ' '

def AEnd (a : Answer) := leftEnd a = 'a' ∨ leftEnd a = 'A'

def Site (a : Answer) : Contact → Prop
  | .keep => rightStart a ∈ onsets
  | .guna => AEnd a ∧ rightStart a = 'i'
  | .vrddhi => AEnd a ∧ rightStart a = 'E'
  | .longA => AEnd a ∧ (rightStart a = 'a' ∨ rightStart a = 'A')

def readL (c : Char) : Sandhi.Letter :=
  if c == 'a' then Sandhi.basic .a else if c == 'A' then Sandhi.aa else .accessory

def readR (c : Char) : Sandhi.Letter :=
  if c == 'i' then Sandhi.basic .i else
  if c == 'E' then Sandhi.basic .ai else readL c

def window (a : Answer) (z : Sandhi.Letter) : Sandhi.Window :=
  ⟨readL (leftEnd a),readR (rightStart a),true,[z]⟩

def enabled (a : Answer) : Contact → Bool
  | .keep => onsets.contains (rightStart a)
  | .guna => Sandhi.basicGuna (window a (Sandhi.basic .e))
  | .vrddhi => Sandhi.elevated (window a (Sandhi.basic .ai))
  | .longA => Sandhi.homogeneous (window a Sandhi.aa)

theorem enabled_iff (a : Answer) (c : Contact) : enabled a c = true ↔ Site a c := by
  cases c with
  | keep => simp [enabled,Site]
  | guna | vrddhi | longA =>
    simp only [enabled,Sandhi.exactGuna.iff_spec,Sandhi.exactVrddhi.iff_spec,
      Sandhi.exactHomogeneous.iff_spec,Site,AEnd,window,readR,readL,beq_iff_eq]
    repeat' split
    all_goals simp_all [Sandhi.Guna,Sandhi.Elevated,Sandhi.Homogeneous,Sandhi.Family,
        Sandhi.A,Sandhi.Graded,Sandhi.Ec,Sandhi.gunaRows,Sandhi.vrddhiRows,
        Sandhi.Letter.base,Sandhi.basic,Sandhi.aa,Sandhi.ii,Batch.B126.Phone.radical]

def splice (a : Answer) (v : Char) := a.left.dropLast ++ v :: a.right.tail

def join (a : Answer) : Contact → Text
  | .keep => a.left ++ a.right
  | .guna => splice a 'e'
  | .vrddhi => splice a 'E'
  | .longA => splice a 'A'

def modes := [Contact.keep,.guna,.vrddhi,.longA]

def finish : Pass Answer Contact Text where
  accepts a := ∃ c, Site a c
  allows a c w := Site a c ∧ w = join a c
  run a := (modes.filter (enabled a)).map fun c => (c,join a c)
  checked := by
    intro a c w
    have m : c ∈ modes := by cases c <;> decide
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,enabled_iff]
    constructor
    · rintro ⟨_,⟨_,s⟩,rfl,rfl⟩
      exact ⟨s,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨c,⟨m,s⟩,rfl,rfl⟩
  progress := by
    intro a
    simp

theorem feeds : place.Feeds finish := by
  rintro x _ a ⟨s,_,_,_,l,r⟩
  have hl := (render_iff _ _ _).mpr l
  have hr := (render_iff _ _ _).mpr r
  rcases s with ⟨c,t,h,hc⟩ | ⟨⟨t,c,h,hc⟩,ho,hv⟩
  · refine ⟨.keep,?_⟩
    cases hb : a.second <;> simpa [Site,rightStart,hr,hb,render,Word,h] using hc
  · have last : AEnd a := by
      simpa [AEnd,leftEnd,hl,render,h] using hc
    rcases hv with hi | ha
    · cases hb : a.second
      · exact ⟨.guna,last,by simp [rightStart,hr,hb,render,Word,ho,hi,sound]⟩
      · exact ⟨.vrddhi,last,by simp [rightStart,hr,hb,render,ho,hi,
          raiseVowel,Batch.B171.gradeVowel,sound]⟩
    · refine ⟨.longA,last,?_⟩
      cases hb : a.second <;> simp [rightStart,hr,hb,render,Word,ho,ha,
        raiseVowel,Batch.B171.gradeVowel,sound]

def derive := place.chain finish feeds

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.Sandhi | exact_join | Resolve both exceptional prohibitions before testing the actual graded strings for internal coalescence.
theorem exact_join (x : Input) (w : Text) :
    w ∈ derive.outputs x ↔ Geometry x ∧
      ∃ a c, Placement x a ∧ Site a c ∧ w = join a c := by
  rw [derive.realizes]
  constructor
  · rintro ⟨⟨_,a,c⟩,⟨s,p⟩,h,e⟩
    exact ⟨s,a,c,p,h,e⟩
  · rintro ⟨s,a,c,p,h,e⟩
    exact ⟨((),a,c),⟨s,p⟩,h,e⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ derive.outputs x := by
  simp only [derive.realizes]
  rw [show Domain x = derive.accepts x from rfl,derive.progress,exists_comm]

/-- Eliminate both the intermediate grade analysis and the contact trace.
For every vowel-initial i-member in this family the second name alone
determines which one of e and ai survives. -/
theorem initial_i (x : Input) (ho : x.r.stem.onset = []) (hi : x.r.stem.vowel = .i)
    (w : Text) : w ∈ derive.outputs x ↔ Domain x ∧
      w = (render true x.l.stem).dropLast ++
        (if name x.r.stem = "indra" then 'e' else 'E') :: x.r.stem.rest := by
  have nv : name x.r.stem ≠ "varuRa" := by
    intro h
    have f := congrArg String.toList h
    change (String.mk (Word x.r.stem)).toList = 'v' :: "aruRa".toList at f
    simp [Word,ho,hi,sound] at f
  have unique (u : Text) (hu : u ∈ derive.outputs x) : u =
      (render true x.l.stem).dropLast ++
        (if name x.r.stem = "indra" then 'e' else 'E') :: x.r.stem.rest := by
    obtain ⟨_,a,c,⟨_,_,v,l,r⟩,s,rfl⟩ := (exact_join x u).mp hu
    have hl := (render_iff _ _ _).mpr l
    have hr := (render_iff _ _ _).mpr r
    simp only [Veto,nv,false_and,or_false] at v
    cases hb : a.second with
    | false =>
      have n := v.mp hb
      have i : 'i' ∉ onsets := by decide
      simp [hb,render,Word,ho,hi,sound] at hr
      cases c <;> simp [Site,rightStart,hr,i] at s
      simp [join,splice,hr,hl,n]
    | true =>
      have n : name x.r.stem ≠ "indra" := fun h => Bool.noConfusion (hb.symm.trans (v.mpr h))
      have i : 'E' ∉ onsets := by decide
      simp [hb,render,ho,hi,raiseVowel,Batch.B171.gradeVowel,sound] at hr
      cases c <;> simp [Site,rightStart,hr,i] at s
      simp [join,splice,hr,hl,n]
  constructor
  · exact fun h => ⟨(progress x).mpr ⟨_,h⟩,unique w h⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨u,hu⟩ := (progress x).mp d
    exact (unique u hu) ▸ hu

/-- One deterministic grade decision and a scan over four contact
descriptions. All other searches inspect finite input lists. -/
theorem bounded (x : Input) : (derive.run x).length ≤ 4 := by
  have bound (a : Answer) : (finish.run a).length ≤ 4 := by
    simp only [finish,List.length_map]
    exact List.length_filter_le _ _
  change ((place.run x).flatMap _).length ≤ 4
  unfold place
  dsimp only
  split
  · cases select x with
    | none => exact Nat.zero_le _
    | some a => simpa using bound a
  · exact Nat.zero_le _

private def rite (l r : Member) : Input :=
  {l := ⟨1,l,true,some .nom⟩,r := ⟨2,r,true,some .nom⟩,
   affix := ⟨.taddhita,['R'],"aR"⟩,sense := some .itaretara,offerings := [[1,2]]}

private def soma : Member := ⟨['s'],.o,['m','a']⟩
private def indra : Member := ⟨[],.i,"ndra".toList⟩
private def indraa : Member := ⟨[],.i,"ndrA".toList⟩
private def agni : Member := ⟨[],.a,"gni".toList⟩
private def varuna : Member := ⟨['v'],.a,"ruRa".toList⟩

example : derive.outputs (rite soma indra) = ["sOmendra".toList] := by decide
example : "sOmEndra".toList ∉ derive.outputs (rite soma indra) := by decide
example : derive.outputs (rite indraa agni) = ["EndrAgni".toList] := by decide
example : derive.outputs (rite indraa varuna) = ["EndrAvaruRa".toList] := by decide
example : derive.outputs (rite agni varuna) = ["AgnivAruRa".toList] := by decide
example : derive.outputs {rite soma indra with offerings := [[1],[2]]} = [] := by decide
example : derive.outputs {rite soma indra with sense := some .anvacaya} = [] := by decide
example : derive.outputs {rite soma indra with affix := ⟨.taddhita,[],"a"⟩} = [] := by decide

end Panini.Whole.CompoundGrade
