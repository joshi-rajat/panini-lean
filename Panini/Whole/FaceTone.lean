import Panini.Whole.FinalKap
import Panini.Certified.AccentDomains
import Panini.Certified.PronounScope

/-!
# Accenting a joined bahuvrīhi after the compound ending is resolved

A single pair of nominal tokens supplies the external relation, the 5.4
prescriptions and the accent site. Both residual outcomes continue. The
technical kap comes only from the generated list of constituents. We keep
its vowel separate from the last vowel of the second member.

Scope: binary joined 2.2.24 as in FinalKap. We require no prescription
before the 5.4.151–160 suffix phase (141–150 tested here via FinalKap,
68–140 excluded by the analysis). The inputs supply the correct ordered
SLP1 keys, senses, first lexical contour, affix identities, preverb history
and technical numeral, nadī and svāṅga features. These are primary tones
at the pre-sandhi vowel tier, with kap counted as ka. Excludes allomorphs
altering the tier, later shortening, inflection, recitation and independent
competing accents outside the selected families. No default is inferred
from failure. In particular the kta exceptions and vetoed transfers are
outside this positive fragment. No special compound formation for su/nañ
is assumed. We use 172–174 through the transfer to nominal bahu, excluding
116 and overlaps with the three direct families. No lexical additions to
the open guṇādi list. The 169 alternatives include first-member final
accent with prefixed niṣṭhā, and 168 takes priority even on comparisons.

Readings and examples follow the Kāśikā, and Nyāsa on 174–176.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.168.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.169.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.170.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.174.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.175.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.176.htm
-/

namespace Panini.Whole.FaceTone

open Certified PitchExceptions
open Batch.B132 (Pattern acute lows)

structure Input where
  pair : FinalKap.Input
  old : Pattern
  firstSuffix : Labels.Affix := .other
  lastSuffix : Labels.Affix := .other
  prefixes : List String := []
  direction : Bool := false
  comparison : Bool := false
  species : Bool := false
  covering : Bool := false
  timeWord : Bool := false
  manyOfRight : Bool := false
  partOfWhole : Bool := false

def form (i : Input) (ending : Ending) : Form :=
  {left := i.pair.left.1.key, right := i.pair.right.1.key, kind := .bahu,
   ending := ending, old := i.old, numeral := i.pair.numeral, vedic := i.pair.vedic,
   ownLimb := i.pair.a.svanga, direction := i.direction, comparison := i.comparison,
   firstNistha := PronounScope.tagged .nistha i.firstSuffix,
   firstPrefixed := !i.prefixes.isEmpty,
   formation := if i.lastSuffix == .kta then .kta else .other,
   species := i.species, covering := i.covering, timeWord := i.timeWord,
   manyOfRight := i.manyOfRight}

def Participial (f : Form) : Prop :=
  KtaSource f ∧ f.right ≠ "kfta" ∧ f.right ≠ "mita" ∧ f.right ≠ "pratipanna"

def Direct (f : Form) := Breast f ∨ Face f ∨ Participial f

def direct (f : Form) :=
  breast f || face f ||
    (ktaSource f && !["kfta","mita","pratipanna"].contains f.right)

theorem direct_iff (f : Form) : direct f = true ↔ Direct f := by
  simp [direct,Direct,Participial,breast_iff,face_iff,ktaSource_iff,or_assoc,and_assoc]

def Extension (i : Input) (f : Form) :=
  f.left = "bahu" ∧ f.manyOfRight = true ∧ f.kind = .bahu ∧
    ¬ (AccentDomains.Known AccentDomains.Parts.units [] f.right ∧ i.partOfWhole = true)

/-- Conditions at the input, independent of every proposed contour. -/
def Supported (i : Input) (f : Form) : Prop :=
  f.old.length = front f ∧ (∃ t ∈ f.old, t ≠ .low) ∧ middle f ≠ 0 ∧
  ((f.left ≠ "bahu" ∧ f.left ≠ "naY" ∧ f.left ≠ "su" ∧ Direct f) ∨
   (¬ Direct f ∧ f.right ∉ ["jara","mara","mitra","mfta"] ∧ Extension i f))

def preliminary (i : Input) (f : Form) : Bool :=
  f.old.length == front f && f.old.any (· != .low) && middle f != 0 &&
  ((f.left != "bahu" && f.left != "naY" && f.left != "su" && direct f) ||
   (!direct f && !["jara","mara","mitra","mfta"].contains f.right &&
    f.left == "bahu" && f.manyOfRight && bh f &&
    !(AccentDomains.known AccentDomains.Parts.units [] f.right && i.partOfWhole)))

theorem preliminary_iff (i : Input) (f : Form) :
    preliminary i f = true ↔ Supported i f := by
  simp only [preliminary,Supported,Extension,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true,
    AccentDomains.known_iff,direct_iff,bh_iff,List.contains_iff_mem,and_assoc]

def Ready (i : Input) :=
  i.pair.before = [] ∧ FinalKap.Unprescribed i.pair ∧ Supported i (form i .none)

def ready (i : Input) :=
  i.pair.before.isEmpty && (FinalKap.early i.pair).isEmpty && preliminary i (form i .none)

theorem ready_iff (i : Input) : ready i = true ↔ Ready i := by
  simp only [ready,Ready,Bool.and_eq_true,FinalKap.empty_iff,preliminary_iff,and_assoc]
  rw [List.isEmpty_iff]

/-! Independent surviving accent sites. Retention specifies the original
prefix of the contour and the length and content of its entire low tail. -/

def Counted (q : Ask) :=
  Breast q.f ∧ (EndMember q ∨ (q.f.vedic = true ∧ Keep q))

def Facial (i : Input) (q : Ask) : Prop :=
  let n := PronounScope.nisthaPair i.firstSuffix
  Face q.f ∧
    ((Excludes q.f ∧ Keep q) ∨
     (¬ Excludes q.f ∧ (EndMember q ∨
      ((n ∨ q.f.comparison = true) ∧
        (Keep q ∨ (n ∧ q.f.firstPrefixed = true ∧ LeftEdge q))))))

def Past (q : Ask) :=
  Participial q.f ∧ (EndMember q ∨ (q.f.right = "jAta" ∧ Keep q))

def Site (q : Ask) :=
  (q.f.ending ≠ .kap ∧ EndCompound q) ∨
  (q.f.ending = .kap ∧
    ((¬ ShortEnd q.f ∧ EndMember q) ∨ (ShortEnd q.f ∧ Retreat q)))

def Reading (i : Input) (q : Ask) :=
  Counted q ∨ Facial i q ∨ Past q ∨ (Extension i q.f ∧ Site q)

def countTest (q : Ask) := numeralStana q || vedicStana q

def faceTest (q : Ask) :=
  prohibitedFace q || (!excludes q.f && faceHigh q) || choices q

def pastTest (q : Ask) := ktaEnd q || born q

theorem count_iff (q : Ask) : countTest q = true ↔ Counted q := by
  rw [countTest,Bool.or_eq_true,exactStana.iff_spec,exactVedicStana.iff_spec]
  constructor
  · rintro (⟨b,m⟩ | ⟨v,b,m|k⟩)
    · exact ⟨b,.inl m⟩
    · exact ⟨b,.inl m⟩
    · exact ⟨b,.inr ⟨v,k⟩⟩
  · rintro ⟨b,m|⟨v,k⟩⟩
    · exact .inl ⟨b,m⟩
    · exact .inr ⟨v,b,.inr k⟩

theorem faceTest_iff (i : Input) (e : Ending) (p : Pattern) :
    faceTest ⟨form i e,p⟩ = true ↔ Facial i ⟨form i e,p⟩ := by
  have n : (form i e).firstNistha = true ↔ PronounScope.nisthaPair i.firstSuffix :=
    PronounScope.exactNistha.iff_spec _
  have b : excludes (form i e) = false ↔ ¬ Excludes (form i e) := by
    rw [← excludes_iff]; simp
  simp only [faceTest,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',b,
    exactBlocked.iff_spec,exactFace.iff_spec,exactFaces.iff_spec,ProhibitedFace,
    FaceHigh,Choices,n,Facial]
  constructor
  · rintro ((⟨f,x,k⟩ | ⟨x,f,m⟩) | ⟨f,x,y,d⟩)
    · exact ⟨f,.inl ⟨x,k⟩⟩
    · exact ⟨f,.inr ⟨x,.inl m⟩⟩
    · exact ⟨f,.inr ⟨x,d.imp_right (fun h => ⟨y,h⟩)⟩⟩
  · rintro ⟨f,⟨x,k⟩|⟨x,m|⟨y,d⟩⟩⟩
    · exact .inl (.inl ⟨f,x,k⟩)
    · exact .inl (.inr ⟨x,f,m⟩)
    · exact .inr ⟨f,x,y,.inr d⟩

theorem past_iff (q : Ask) : pastTest q = true ↔ Past q := by
  rw [pastTest,Bool.or_eq_true,exactKta.iff_spec,exactBorn.iff_spec]
  constructor
  · rintro (⟨s,a,b,c,m⟩ | ⟨s,j,d⟩)
    · exact ⟨⟨s,a,b,c⟩,.inl m⟩
    · have ok : Participial q.f := by
        refine ⟨s,?_⟩
        rw [j]
        decide
      exact ⟨ok,d.imp_right (fun k => ⟨j,k⟩)⟩
  · rintro ⟨⟨s,a,b,c⟩,m|⟨j,k⟩⟩
    · exact .inl ⟨s,a,b,c,m⟩
    · exact .inr ⟨s,j,.inr k⟩

/-- Test a transferred proposal and challenge that very contour. -/
def survives (i : Input) (t : Transfer) :=
  copyRule t && !AccentDomains.Parts.veto ⟨t,i.partOfWhole,[]⟩

theorem survives_iff (i : Input) (t : Transfer) :
    survives i t = true ↔ CopyRule t ∧
      ¬ (AccentDomains.Known AccentDomains.Parts.units [] t.q.f.right ∧
         i.partOfWhole = true) := by
  simp only [survives,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    exactTransfer.iff_spec,AccentDomains.Parts.exactUnits.iff_spec,AccentDomains.Parts.Veto]
  constructor
  · exact fun ⟨c,n⟩ => ⟨c,fun x => n ⟨c,x⟩⟩
  · exact fun ⟨c,n⟩ => ⟨c,fun x => n x.2⟩

def copied (i : Input) (q : Ask) :=
  if q.f.ending == .kap then
    if shortEnd q.f then survives i ⟨.shortKap,q⟩ else survives i ⟨.kap,q⟩
  else survives i ⟨.general,q⟩

theorem copied_iff (i : Input) (q : Ask) :
    copied i q = true ↔ Extension i q.f ∧ Site q := by
  by_cases e : q.f.ending = .kap
  · by_cases h : ShortEnd q.f <;>
      simp [copied,e,short_iff,h,survives_iff,CopyRule,Extension,Site,and_assoc,
        and_left_comm,and_comm]
  · simp [copied,e,survives_iff,CopyRule,Extension,Site,and_assoc,and_left_comm,and_comm]

def test (i : Input) (q : Ask) :=
  countTest q || faceTest q || pastTest q || copied i q

theorem test_iff (i : Input) (e : Ending) (p : Pattern) :
    test i ⟨form i e,p⟩ = true ↔ Reading i ⟨form i e,p⟩ := by
  simp only [test,Bool.or_eq_true,count_iff,faceTest_iff,past_iff,copied_iff,Reading,or_assoc]

/-! Search only five possible contours. The same tone sequence can be
obtained in different ways, e.g. when no suffix intervenes. Remove
coincident sites within a single compound derivation. -/

def atSite (f : Form) (n : Nat) := acute (n - 1) (total f - n)
def inherited (f : Form) := f.old ++ lows (middle f + Batch.B143.vowels f.ending.sound)

def pool (f : Form) : List Pattern :=
  [atSite f (stem f),inherited f,atSite f (front f),atSite f (total f),
   atSite f (stem f - 1)]

def unique : List Pattern → List Pattern
  | [] => []
  | p :: ps => p :: (unique ps).filter (· != p)

theorem unique_iff (ps : List Pattern) (p : Pattern) : p ∈ unique ps ↔ p ∈ ps := by
  induction ps with
  | nil => simp [unique]
  | cons q qs ih =>
    by_cases h : p = q <;> simp [unique,h,ih]

theorem unique_le (ps : List Pattern) : (unique ps).length ≤ ps.length := by
  induction ps with
  | nil => simp [unique]
  | cons q qs ih =>
    rw [unique,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) ih)

def contours (i : Input) (e : Ending) : List Pattern :=
  let f := form i e
  (unique (pool f)).filter (fun p => test i ⟨f,p⟩)

theorem exhaustive (i : Input) (f : Form) (p : Pattern) (h : Reading i ⟨f,p⟩) :
    p ∈ pool f := by
  have member : EndMember ⟨f,p⟩ → p ∈ pool f :=
    fun k => List.mem_cons.mpr (.inl k.2.2.2)
  have old : Keep ⟨f,p⟩ → p ∈ pool f := by
    rintro ⟨_,_,xs,hx,len,low⟩
    have ex : xs = lows (middle f + Batch.B143.vowels f.ending.sound) :=
      List.eq_replicate_iff.mpr ⟨len,low⟩
    have ep : p = inherited f := by rw [show p = f.old ++ xs from hx,ex]; rfl
    simp [pool,ep]
  have left : LeftEdge ⟨f,p⟩ → p ∈ pool f := by
    intro k
    have ep : p = atSite f (front f) := k.2.2
    simp [pool,ep]
  have last : EndCompound ⟨f,p⟩ → p ∈ pool f := by
    intro k
    have ep : p = atSite f (total f) := k.2.2
    simp [pool,ep]
  rcases h with ⟨_,a|⟨_,a⟩⟩ | ⟨_,⟨_,b⟩|⟨_,b⟩⟩ | ⟨_,c|⟨_,c⟩⟩ | ⟨_,d⟩
  · exact member a
  · exact old a
  · exact old b
  · rcases b with b | ⟨_,b|⟨_,_,b⟩⟩
    · exact member b
    · exact old b
    · exact left b
  · exact member c
  · exact old c
  · rcases d with ⟨_,d⟩ | ⟨_,⟨_,d⟩|⟨_,⟨_,d⟩|⟨_,d⟩⟩⟩
    · exact last d
    · exact member d
    · have ep : p = atSite f (stem f - 1) := d.2.2
      simp [pool,ep]
    · exact last d

theorem contours_iff (i : Input) (e : Ending) (p : Pattern) :
    p ∈ contours i e ↔ Reading i ⟨form i e,p⟩ := by
  simp only [contours,List.mem_filter,unique_iff,test_iff]
  exact ⟨And.right,fun h => ⟨exhaustive i _ _ h,h⟩⟩

theorem tones_exist (i : Input) (f : Form) (h : Supported i f) :
    ∃ p, Reading i ⟨f,p⟩ := by
  obtain ⟨len,natural,mid,domain⟩ := h
  have whole : total f = stem f + Batch.B143.vowels f.ending.sound := rfl
  have base : stem f = front f + middle f := rfl
  have member : EndMember ⟨f,atSite f (stem f)⟩ :=
    ⟨mid,by change 0 < stem f; omega,by change stem f ≤ total f; omega,rfl⟩
  have last : EndCompound ⟨f,atSite f (total f)⟩ :=
    ⟨by change 0 < total f; omega, Nat.le_refl _,rfl⟩
  have keepOld : Keep ⟨f,inherited f⟩ := by
    exact ⟨len,natural,lows (middle f + Batch.B143.vowels f.ending.sound),rfl,
      by simp [lows],by simp [lows,List.mem_replicate]⟩
  rcases domain with ⟨_,_,_,a|b|c⟩ | ⟨_,_,x⟩
  · exact ⟨_,.inl ⟨a,.inl member⟩⟩
  · by_cases e : Excludes f
    · exact ⟨_,.inr (.inl ⟨b,.inl ⟨e,keepOld⟩⟩)⟩
    · exact ⟨_,.inr (.inl ⟨b,.inr ⟨e,.inl member⟩⟩)⟩
  · exact ⟨_,.inr (.inr (.inl ⟨c,.inl member⟩))⟩
  · have lift (p : Pattern) (s : Site ⟨f,p⟩) : ∃ p, Reading i ⟨f,p⟩ :=
      ⟨p,.inr (.inr (.inr ⟨x,s⟩))⟩
    by_cases k : f.ending = .kap
    · by_cases s : ShortEnd f
      · by_cases m : 1 < middle f
        · have r : High ⟨f,atSite f (stem f - 1)⟩ (stem f - 1) :=
            ⟨by omega,by change stem f - 1 ≤ total f; omega,rfl⟩
          exact lift _ (.inr ⟨k,.inr ⟨s,.inl ⟨m,r⟩⟩⟩)
        · exact lift _ (.inr ⟨k,.inr ⟨s,.inr ⟨Nat.le_of_not_lt m,last⟩⟩⟩)
      · exact lift _ (.inr ⟨k,.inl ⟨s,member⟩⟩)
    · exact lift _ (.inl ⟨k,last⟩)

/-! Handoff from the actual ordered compound. Read the final piece of
the result, and prove that it corresponds to the technical affix on
every authorized path. No caller-provided kap switch occurs. -/

abbrev Trace := FinalKap.Trace × CompoundTails.Output
abbrev Result := Ending × Pattern

def endingOf (o : CompoundTails.Output) : Ending :=
  match o.1.items.reverse with
  | .suffix _ :: _ => .kap
  | _ => .none

def Tail (i : Input) (o : CompoundTails.Output) (e : Ending) :=
  (e = .kap ∧ CompoundTails.Added (FinalKap.ask i.pair o) CompoundTails.kap) ∨
  (e = .none ∧ CompoundTails.Unchanged (FinalKap.ask i.pair o))

theorem read_tail (i : Input) (o : CompoundTails.Output) (e : Ending)
    (h : Tail i o e) : e = endingOf o := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have a := h.2.2
    simp only [FinalKap.ask] at a
    rw [endingOf,a]
    rfl
  · have a := h.2.2
    simp only [FinalKap.ask] at a
    rw [endingOf,a]
    rfl

theorem classified (i : Input) (u : Ready i) (t : Trace)
    (h : FinalKap.Derives i.pair t.1 t.2) :
    Tail i t.2 (endingOf t.2) := by
  obtain ⟨r,o⟩ := t
  have g : FinalKap.Explains i.pair r o := h.2
  cases r with
  | prior a => exact (u.2.1 a o g).elim
  | suffix a =>
    change FinalKap.Conclusion i.pair a o at g
    rcases g.2 with ⟨x,_⟩ | ⟨x,_⟩
    · have v : Tail i o .kap := .inl ⟨rfl,x⟩
      exact read_tail _ _ _ v ▸ v
    · have v : Tail i o .none := .inr ⟨rfl,x⟩
      exact read_tail _ _ _ v ▸ v

def Evidence (i : Input) (t : Trace) (z : Result) :=
  Ready i ∧ FinalKap.Derives i.pair t.1 t.2 ∧ Tail i t.2 z.1 ∧
    Reading i ⟨form i z.1,z.2⟩

def extend (i : Input) (t : Trace) : List (Trace × Result) :=
  let e := endingOf t.2
  (contours i e).map (fun p => (t,e,p))

def run (i : Input) :=
  if ready i then (FinalKap.enumerate i.pair).flatMap (extend i) else []

-- connects: Panini.Whole.FinalKap | Panini.Certified.PitchExceptions | complete | On joined nominal tokens resolve competing compound endings before enumerating the surviving primary contours, including the kap-sensitive transfer.
theorem complete (i : Input) (t : Trace) (z : Result) :
    (t,z) ∈ run i ↔ Evidence i t z := by
  obtain ⟨e,p⟩ := z
  by_cases u : Ready i
  · simp only [run,ready_iff,u,if_true,List.mem_flatMap,extend,List.mem_map,
      Prod.mk.injEq,contours_iff]
    constructor
    · rintro ⟨x,h,w,k,rfl,rfl,rfl⟩
      have d := (FinalKap.complete _ x.1 x.2).mp h
      exact ⟨u,d,classified _ u x d,k⟩
    · rintro ⟨_,d,s,k⟩
      have eqn : e = endingOf t.2 := read_tail _ _ _ s
      subst e
      exact ⟨t,(FinalKap.complete ..).mpr d,p,k,rfl,rfl,rfl⟩
  · simp [run,ready_iff,u,Evidence]

theorem continues (i : Input) (h : Ready i) (t : Trace)
    (d : t ∈ FinalKap.enumerate i.pair) :
    ∃ p, (t,endingOf t.2,p) ∈ run i := by
  have g := (FinalKap.complete _ t.1 t.2).mp d
  have s : Supported i (form i (endingOf t.2)) := h.2.2
  obtain ⟨p,k⟩ := tones_exist i _ s
  exact ⟨p,(complete ..).mpr ⟨h,g,classified _ h t g,k⟩⟩

def Domain (i : Input) := Ready i ∧ FinalKap.Valid i.pair

theorem progress (i : Input) : Domain i ↔ ∃ t z, Evidence i t z := by
  constructor
  · rintro ⟨h,v⟩
    obtain ⟨r,o,x⟩ := FinalKap.progress i.pair
    obtain ⟨p,w⟩ := continues i h (r,o) ((FinalKap.complete ..).mpr ⟨v,x⟩)
    exact ⟨_,_,(complete ..).mp w⟩
  · rintro ⟨_,_,h,v,_⟩
    exact ⟨h,v.1⟩

def grammar : Pass Input Trace Result :=
  ⟨Domain,Evidence,run,complete,progress⟩

theorem productive (i : Input) : run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

/-- Total structural traversals. At most five trials per upstream trace,
including under inconsistent metadata still admitted by the input tests. -/
theorem bounded (i : Input) : (run i).length ≤ 100 := by
  have five (t : Trace) : (extend i t).length ≤ 5 := by
    simp only [extend,List.length_map,contours]
    exact Nat.le_trans (List.length_filter_le _ _) (unique_le _)
  have flat (ts : List Trace) : (ts.flatMap (extend i)).length ≤ ts.length * 5 := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := five t
      omega
  unfold run
  split
  · exact Nat.le_trans (flat _) (Nat.mul_le_mul_right 5 (FinalKap.bounded i.pair))
  · simp


private theorem added (i : Input) (o : CompoundTails.Output) :
    CompoundTails.Added (FinalKap.ask i.pair o) CompoundTails.kap ↔
      o = FinalKap.appended i.pair := by
  obtain ⟨x,y⟩ := o
  change (y = none ∧ CompoundsFinal.Ends ⟨FinalKap.frame i.pair,x⟩ CompoundTails.kap) ↔ _
  rw [← CompoundSuffixes.extension_iff,and_comm]
  exact Prod.mk.injEq .. |>.symm |> iff_of_eq

/-- Recover the underlying compound conditions from a pitch reading
that visibly includes kap, eliminating both the suffix issuer and log. -/
-- connects: Panini.Whole.FinalKap | Panini.Certified.PitchExceptions | kap_iff | A kap contour is attainable precisely when the independent lexical and withdrawal conditions hold and the pitch fits that actual ending.
theorem kap_iff (i : Input) (p : Pattern) :
    (.kap,p) ∈ grammar.outputs i ↔
      Ready i ∧ FinalKap.Live i.pair ∧ Reading i ⟨form i .kap,p⟩ := by
  rw [Pass.realizes,← FinalKap.visible_iff,Pass.realizes]
  change (∃ t, Evidence i t (.kap,p)) ↔ Ready i ∧
      (∃ r, FinalKap.Derives i.pair r (FinalKap.appended i.pair)) ∧ _
  constructor
  · rintro ⟨⟨r,o⟩,u,d,s,k⟩
    have a : o = FinalKap.appended i.pair := by
      rcases s with ⟨_,a⟩ | ⟨h,_⟩
      · exact (added ..).mp a
      · cases h
    subst o
    exact ⟨u,⟨r,d⟩,k⟩
  · rintro ⟨u,⟨r,d⟩,k⟩
    exact ⟨(r,FinalKap.appended i.pair),u,d,.inl ⟨rfl,(added ..).mpr rfl⟩,k⟩

/-- On a bahu analysis the competing initial and member-final readings
can be eliminated entirely. Shortness is checked on the right member
alone. A short monosyllable has no penult and sends the high to ka. -/
-- connects: Panini.Whole.FinalKap | Panini.Certified.AccentDomains | bahu_kap_iff | Eliminate the transfer prescription and underlying derivation to recover the permitted kap accent from multiplicity, the lexical veto and the actual vowel count.
theorem bahu_kap_iff (i : Input) (p : Pattern) (l : i.pair.left.1.key = "bahu") :
    let f := form i .kap
    let q : Ask := ⟨f,p⟩
    (.kap,p) ∈ grammar.outputs i ↔ Ready i ∧ FinalKap.Live i.pair ∧
      ((¬ ShortEnd f ∧ EndMember q) ∨
       (ShortEnd f ∧ ((1 < middle f ∧ High q (stem f - 1)) ∨
         (middle f ≤ 1 ∧ EndCompound q)))) := by
  rw [kap_iff]
  refine and_congr_right fun u => and_congr_right fun _ => ?_
  have s : Supported i (form i .kap) := u.2.2
  rcases s.2.2.2 with ⟨ne,_⟩ | ⟨no,_,ext⟩
  · exact (ne l).elim
  have b : ¬ Breast (form i .kap) := fun h => no (.inl h)
  have a : ¬ Face (form i .kap) := fun h => no (.inr (.inl h))
  have c : ¬ Participial (form i .kap) := fun h => no (.inr (.inr h))
  have e : (form i .kap).ending = .kap := rfl
  simp only [Reading,Counted,Facial,Past,b,a,c,ext,Site,e,Retreat,ne_eq,not_true_eq_false,
    false_and,false_or,true_and]

/-! Worked readings. The examples supply lexical pitch data as part
of the analysis. Assertions are about the pre-sandhi primary tier. -/
private def nominal (l r : String) : FinalKap.Input :=
  {left := (⟨1,l,some .nom⟩,5),right := (⟨2,r,some .nom⟩,5),
   target := 6, links := [(5,6,.gen)]}

private def plenty (r : String) : Input :=
  {pair := {nominal "bahu" r with numeral := true, a := {finalNumber := .pl}},
   old := acute 0 1, manyOfRight := true}

/-- In bahuyava the two alternatives move the high vowel. Before ka
the right member is short-final, so retaining the pre-kap site fails. -/
theorem grain :
    grammar.outputs (plenty "yava") = [(.kap,acute 2 2),(.none,acute 3 0)] ∧
      (.kap,acute 3 1) ∉ grammar.outputs (plenty "yava") := by
  decide +kernel

theorem nadi :
    let x := plenty "kumArI"
    let y := {x with pair.a.nadi := true}
    grammar.outputs y = [(.kap,acute 4 1)] ∧
    run {y with manyOfRight := false} = [] := by
  decide +kernel

theorem parts :
    let x := plenty "guRa"
    grammar.outputs x = [(.kap,acute 2 2),(.none,acute 3 0)] ∧
    run {x with partOfWhole := true} = [] ∧
    run {x with pair.links := [(5,6,.nom)]} = [] := by
  decide +kernel

private def stana : Input :=
  {pair := {nominal "dvi" "stana" with numeral := true, a := {finalNumber := .du}},
   old := [.udatta]}

theorem counted_options :
    grammar.outputs stana = [(.kap,acute 2 1),(.none,acute 2 0)] ∧
    grammar.outputs {stana with pair.vedic := true} =
      [(.kap,acute 2 1),(.kap,acute 0 3),(.none,acute 2 0),(.none,acute 0 2)] ∧
    run {stana with pair.numeral := false} = [] := by
  decide +kernel

private def washedFace : Input :=
  {pair := {nominal "prakzAlita" "muKa" with a := {svanga := true}},
   old := acute 0 3,firstSuffix := .kta,prefixes := ["pra"]}

theorem three_sites :
    grammar.outputs washedFace =
      [(.kap,acute 5 1),(.kap,acute 0 6),(.kap,acute 3 3),
       (.none,acute 5 0),(.none,acute 0 5),(.none,acute 3 2)] ∧
    (.none,acute 3 2) ∉ grammar.outputs {washedFace with prefixes := []} ∧
    run {washedFace with pair.a.svanga := false} = [] := by
  decide +kernel

theorem comparison_blocked :
    let x : Input :=
      {pair := {nominal "go" "muKa" with a := {svanga := true}},
       comparison := true,old := [.udatta]}
    grammar.outputs x = [(.kap,acute 0 3),(.none,acute 0 2)] ∧
      (.none,acute 2 0) ∉ grammar.outputs x := by
  decide +kernel

theorem participles :
    let x : Input :=
      {pair := nominal "mAsa" "jAta",timeWord := true,lastSuffix := .kta,old := acute 0 1}
    let y : Input :=
      {pair := nominal "surA" "pIta",species := true,lastSuffix := .kta,old := acute 1 0}
    grammar.outputs x =
      [(.kap,acute 3 1),(.kap,acute 0 4),(.none,acute 3 0),(.none,acute 0 3)] ∧
    grammar.outputs y = [(.kap,acute 3 1),(.none,acute 3 0)] ∧
    run {x with lastSuffix := .ktavatu} = [] ∧
    run {y with pair := nominal "vastra" "Canna",covering := true} = [] := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Panini.Whole.FaceTone
