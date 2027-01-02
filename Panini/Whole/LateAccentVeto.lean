import Panini.Certified.PitchExceptions
import Panini.Certified.AccentBases

/-!
# Which vowel can still carry udātta before and after kap?

Input is a PitchExceptions analysis in SLP1 and an independently
accented vowel tier for this word at the same stage. We require a vowel
in each effective member and check *all* the vowels, including the
ending, against the tier. The lexical keys need not coincide with the
allomorphs used to count. E.g. mUrDan can give mUrD plus a.

Following the Puṣpā Kāśikā as read in Certified.PitchExceptions,
6.2.172 assigns the last vowel including the samāsānta. Technical kap
moves it left by 173. With a short-final second member 174 excludes
that very site, even when a monosyllable forces a return to the vowel
of kap (Nyāsa on ajñaka and sujñaka). This arbitration is local to
172–174. The independent grounds under 157–161, 165–166, 182–183,
188–191 and 194–197 are also searched, with both readings of 191
kept as separate editorial inputs. The optional prescriptions at
161, 196 and 197 can target the first member. The far alternative
at 197 includes the ending, unlike 161 and 196.

The result enumerates distinct vowel tiers obtained by taking each
surviving site as winner under 6.1.158. Other accent prescriptions
and priorities, including 116, the transferred rules on bahu and
the usual first-member treatments, are outside the search. Failure
means no proposal here or an unaligned input. We assume the compound
analysis, sense, actual suffix and allomorphs. This precedes junction
sandhi, ordinary inflection and dependent svarita.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.174.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.LateAccentVeto

open Certified PitchExceptions Batch
open B130 (Seat)

/-! ## The kap competition -/

def resolve (q : Ask) :=
  if q.f.ending = .kap then
    if shortEnd q.f then shortKap q else beforeKap q
  else lastWithEnding q

def Resolved (q : Ask) :=
  ASu q.f ∧
    ((q.f.ending ≠ .kap ∧ EndCompound q) ∨
     (q.f.ending = .kap ∧ ¬ ShortEnd q.f ∧ EndMember q) ∨
     (q.f.ending = .kap ∧ ShortEnd q.f ∧ Retreat q))

theorem resolve_iff (q : Ask) : resolve q = true ↔ Resolved q := by
  by_cases k : q.f.ending = .kap
  · by_cases h : ShortEnd q.f <;>
      simp [resolve,k,short_iff,h,exactShort.iff_spec,exactKap.iff_spec,
        ShortKap,BeforeKap,Resolved]
  · simp [resolve,k,exactWithEnding.iff_spec,LastWithEnding,Resolved]

theorem kap_vowel (f : Form) (k : f.ending = .kap) : total f = stem f + 1 := by
  rw [total,k]
  rfl

/-- On every contour actually offered by 173, shortness is necessary
and sufficient for defeat, including the monosyllabic case. -/
theorem veto (q : Ask) (h : beforeKap q = true) :
    resolve q = false ↔ ShortEnd q.f := by
  obtain ⟨a,k,m,hp⟩ := (exactKap.iff_spec q).mp h
  have blocked : ¬ Retreat q := by
    rintro (⟨_,e⟩|⟨_,e⟩)
    · have ne := distinctSites q hp e
      unfold stem at ne
      omega
    · have ne := distinctSites q hp e
      have := kap_vowel q.f k
      omega
  rw [Bool.eq_false_iff,ne_eq,resolve_iff]
  simp [Resolved,k,a,blocked,EndMember,m,hp]

/-! ## Member-final grounds

One license can be supported by multiple analyses. Only the target
position is passed to the clearing step.
-/

def negativeOffer (q : Ask) :=
  inability q || abuse q || insultName q || negativeCaru q

def Negative (f : Form) :=
  (AcKa f ∧ (f.negation = .inability ∨ f.reproach = true)) ∨
  (Neg f ∧ f.reproach = true ∧ f.rightName = true) ∨
  (Neg f ∧ Charu f)

theorem negative_iff (q : Ask) :
    negativeOffer q = true ↔ Negative q.f ∧ EndMember q := by
  simp only [negativeOffer,Bool.or_eq_true,exactUnable.iff_spec,exactAbuse.iff_spec,
    exactName.iff_spec,exactCaru.iff_spec,Inability,Abuse,InsultName,NegativeCaru,
    Negative,and_or_left,or_and_right,and_assoc,or_assoc]

def compoundOffer (q : Ask) := namePair q || separator q || near q || irony q

def Nominal (f : Form) :=
  (f.kind = .bahu ∧
    ((f.right = "mitra" ∧ f.naming = .otherName) ∨
     (f.right = "ajina" ∧ (f.naming = .sage ∨ f.naming = .otherName)) ∨
     (f.barrier = true ∧ f.right = "antara"))) ∨
  (f.kind = .tat ∧
    ((f.left = "upa" ∧ UpHead f.right) ∨ (f.left = "su" ∧ f.censure = true)))

theorem compound_iff (q : Ask) :
    compoundOffer q = true ↔ Nominal q.f ∧ EndMember q := by
  simp only [compoundOffer,Bool.or_eq_true,exactNamePair.iff_spec,
    exactSeparator.iff_spec,exactNear.iff_spec,exactIrony.iff_spec,
    NamePair,Separator,Near,Irony,Nominal,and_or_left,or_and_right,and_assoc,or_assoc]

def particleOffer (a : AtiReading) (q : Ask) :=
  bilateral q || praName q || above q || following q || mentioned q || beyond ⟨a,q⟩

def Particle (a : AtiReading) (f : Form) :=
  (At "pari" f ∧ (f.bilateral = true ∨ f.right = "maRqala")) ∨
  (At "pra" f ∧ f.ownLimb = false ∧ (f.naming = .sage ∨ f.naming = .otherName)) ∨
  (At "aDi" f ∧ f.superposed = true) ∨
  (At "anu" f ∧
    (f.subordinate = true ∨ f.right = "kanIyas" ∨
     (f.right = "puruza" ∧ (f.mention = .subsidiary ∨ f.mention = .relatedAfter)))) ∨
  (At "ati" f ∧
    ((a = .wording ∧ (NonKrt f.formation ∨ f.right = "pada")) ∨
     (a = .dhatuLopa ∧ f.implicitVerb = true)))

theorem particle_iff (a : AtiReading) (q : Ask) :
    particleOffer a q = true ↔ Particle a q.f ∧ EndMember q := by
  simp only [particleOffer,Bool.or_eq_true,exactBilateral.iff_spec,exactPraName.iff_spec,
    exactAbove.iff_spec,exactFollowing.iff_spec,exactMention.iff_spec,exactBeyond.iff_spec,
    Bilateral,PraName,Above,Following,Mentioned,Beyond,Particle,and_or_left,or_and_right,
    and_assoc,or_assoc]

def alternate (q : Ask) := negativeChoice q || tailChoice q || twoThree q

def MemberChoice (f : Form) :=
  (Neg f ∧ (f.formation = .trn ∨ f.right = "anna" ∨ f.right = "tIkzRa" ∨
    f.right = "Suci")) ∨
  (f.kind = .tat ∧ f.left = "ud" ∧ f.right = "pucCa")

def WholeChoice (f : Form) :=
  f.kind = .bahu ∧ (f.left = "dvi" ∨ f.left = "tri") ∧
    (f.right = "pAd" ∨ f.right = "dat" ∨ f.right = "mUrDan")

theorem alternate_iff (q : Ask) : alternate q = true ↔
    (MemberChoice q.f ∧ (EndMember q ∨ LeftEdge q)) ∨
    (WholeChoice q.f ∧ (EndCompound q ∨ LeftEdge q)) := by
  simp only [alternate,Bool.or_eq_true,exactTrn.iff_spec,exactTail.iff_spec,
    exactTwoThree.iff_spec,NegativeChoice,TailChoice,TwoThree,MemberChoice,WholeChoice,
    or_and_right,and_assoc]

/-! ## Searching the actual vowel positions

The search runs the local contour tests. The specification is a
constraint on the number of vowels *before* the displaced peak.
We use zero-based indices in the search and one-based positions in
the grammatical comparisons.
-/

def probe (f : Form) (i : Nat) : Ask :=
  ⟨f,B132.acute i (total f - (i+1))⟩

def accept (a : AtiReading) (q : Ask) :=
  negativeOffer q || compoundOffer q || particleOffer a q || alternate q || resolve q

def indices (a : AtiReading) (f : Form) :=
  (List.range (tier f).length).filter fun i => accept a (probe f i)

def AfterSu (f : Form) (n : Nat) :=
  ASu f ∧
    ((f.ending ≠ .kap ∧ n = total f) ∨
     (f.ending = .kap ∧ ¬ ShortEnd f ∧ n = stem f) ∨
     (f.ending = .kap ∧ ShortEnd f ∧
       ((1 < middle f ∧ n + 1 = stem f) ∨
        (middle f = 1 ∧ n = total f))))

def Site (a : AtiReading) (f : Form) (i : Nat) :=
  ((Negative f ∨ Nominal f ∨ Particle a f) ∧ i+1 = stem f) ∨
  (MemberChoice f ∧ (i+1 = stem f ∨ i+1 = front f)) ∨
  (WholeChoice f ∧ (i+1 = total f ∨ i+1 = front f)) ∨
  AfterSu f (i+1)

private theorem high_iff (f : Form) (i n : Nat) (hi : i < total f) :
    High (probe f i) n ↔ i+1 = n := by
  have live : High (probe f i) (i+1) := ⟨by omega,hi,rfl⟩
  exact ⟨fun h => distinctSites _ live h,fun e => e ▸ live⟩

private theorem resolved_probe (f : Form) (i : Nat) (m : 0 < middle f) (hi : i < total f) :
    Resolved (probe f i) ↔ AfterSu f (i+1) := by
  have penult : i+1 = stem f - 1 ↔ i+1 + 1 = stem f := by omega
  have single : middle f ≤ 1 ↔ middle f = 1 := by omega
  simp only [Resolved,EndCompound,EndMember,Retreat,high_iff _ _ _ hi,
    show (probe f i).f = f from rfl,AfterSu,ne_eq,Nat.ne_of_gt m,not_false_eq_true,true_and,penult,single]

theorem sites (a : AtiReading) (f : Form) (m : 0 < middle f) (i : Nat) :
    i ∈ indices a f ↔ i < total f ∧ Site a f i := by
  rw [indices,List.mem_filter,List.mem_range,lengthTier]
  refine and_congr_right fun hi => ?_
  simp only [accept,Bool.or_eq_true,negative_iff,compound_iff,particle_iff,alternate_iff,
    resolve_iff,resolved_probe f i m hi,EndMember,EndCompound,LeftEdge,
    show (probe f i).f = f from rfl,high_iff _ _ _ hi,ne_eq,Nat.ne_of_gt m,not_false_eq_true,true_and,
    Site,or_and_right,or_assoc]

/-! ## Realization on a previously accented word -/

def vowels (f : Form) :=
  B131.nuclei f.first ++ B131.nuclei f.second ++ B131.nuclei f.ending.sound

def Aligned (f : Form) (old : List Seat) :=
  0 < front f ∧ 0 < middle f ∧ old.map Prod.fst = vowels f

def aligned (f : Form) (old : List Seat) :=
  !(seats f.first).isEmpty && !(seats f.second).isEmpty &&
    old.map Prod.fst == (tier f).map Prod.fst

theorem aligned_iff (f : Form) (old : List Seat) :
    aligned f old = true ↔ Aligned f old := by
  have chars : (tier f).map Prod.fst = vowels f := by
    simp [tier,seats,vowels,Function.comp_def]
  simp [aligned,Aligned,front,middle,chars,← lengthSeats,List.length_pos_iff,and_assoc]

theorem width {f : Form} {old : List Seat} (h : Aligned f old) :
    old.length = total f := by
  have e := congrArg List.length h.2.2
  simp only [List.length_map,vowels,List.length_append] at e
  exact e

def run (a : AtiReading) (f : Form) (old : List Seat) :=
  if aligned f old then (indices a f).map fun i => B130.place .acute i old else []

def Result (a : AtiReading) (f : Form) (old out : List Seat) :=
  Aligned f old ∧ ∃ l v r, old = l ++ v :: r ∧ Site a f l.length ∧
    out = l.map B130.lower ++ (v.1,.udatta) :: r.map B130.lower

private theorem clearing (old out : List Seat) (i : Nat) :
    i < old.length ∧ B130.place .acute i old = out ↔
    ∃ l v r, old = l ++ v :: r ∧ i = l.length ∧
      out = l.map B130.lower ++ (v.1,.udatta) :: r.map B130.lower := by
  have h := AccentBases.exactSingle.iff_spec ⟨old,i,.acute,out⟩
  simp only [AccentBases.clear,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [eq_comm (a := B130.place .acute i old)]
  exact h

-- connects: Panini.Certified.PitchExceptions | Panini.Certified.AccentBases | complete | Resolve the competing kap sites and other late choices on the realized members, then clear every nonwinning vowel on the aligned word.
theorem complete (a : AtiReading) (f : Form) (old out : List Seat) :
    out ∈ run a f old ↔ Result a f old out := by
  rw [run,List.mem_ite_nil_right,aligned_iff,Result,List.mem_map]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨i,p,e⟩
    obtain ⟨hi,s⟩ := (sites a f h.2.1 i).mp p
    rw [← width h] at hi
    obtain ⟨l,v,r,u,rfl,c⟩ := (clearing old out i).mp ⟨hi,e⟩
    exact ⟨l,v,r,u,s,c⟩
  · rintro ⟨l,v,r,u,s,c⟩
    obtain ⟨hi,e⟩ := (clearing old out l.length).mpr ⟨l,v,r,u,rfl,c⟩
    rw [width h] at hi
    exact ⟨_,(sites a f h.2.1 _).mpr ⟨hi,s⟩,e⟩

/-- Different licensing grounds can converge, but a surface tier
is never returned twice. The recovered acute index is unique. -/
theorem distinct (a : AtiReading) (f : Form) (old : List Seat) :
    (run a f old).Nodup := by
  rw [run]
  split
  · rename_i e
    have d := (aligned_iff _ _).mp e
    have ids : (indices a f).Nodup :=
      List.Nodup.sublist List.filter_sublist List.nodup_range
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ ids
    intro i j hi hj ne eq
    have bound (k) (h : k ∈ indices a f) : k < old.length := by
      rw [width d]
      exact ((sites a f d.2.1 k).mp h).1
    have same := congrArg (List.map tone) eq
    rw [project _ _ (bound i hi),project _ _ (bound j hj)] at same
    exact B132.different_sites ne same
  · exact List.nodup_nil

/-! ## A closed calculation for descriptive su

Exclude name and barrier uses here so no independent proposal can
restore a defeated accent. In a monosyllable the peak is on kap.
In a longer short-final member there are two lows after the peak.
In the remaining cases there is just one.
-/

structure SuKap (f : Form) : Prop where
  su : f.left = "su"
  possessive : f.kind = .bahu
  descriptive : f.naming = .descriptive
  ordinary : f.barrier = false
  kap : f.ending = .kap

def target (f : Form) :=
  if shortEnd f then
    if middle f = 1 then stem f else stem f - 2
  else stem f - 1

theorem su_index (a : AtiReading) (f : Form) (d : SuKap f) (m : 0 < middle f) (i : Nat) :
    i ∈ indices a f ↔ i = target f := by
  rw [sites a f m,kap_vowel f d.kap]
  simp [Site,Negative,AcKa,PitchExceptions.Neg,Nominal,Particle,At,MemberChoice,WholeChoice,AfterSu,
    ASu,d.su,d.possessive,d.descriptive,d.ordinary,d.kap,kap_vowel f d.kap]
  have h : middle f ≤ stem f := by unfold stem; omega
  by_cases sh : ShortEnd f
  · by_cases u : middle f = 1 <;> simp [target,short_iff,sh,u] <;> omega
  · simp [target,short_iff,sh]
    omega

theorem su_output (a : AtiReading) (f : Form) (d : SuKap f) (old out : List Seat)
    (h : Aligned f old) :
    out ∈ run a f old ↔ out = B130.place .acute (target f) old := by
  simp only [run,aligned_iff,h,if_true,List.mem_map,su_index a f d h.2.1,exists_eq_left]
  exact eq_comm

/-! ## Checks against the local contrasts in Certified.PitchExceptions

The prior pitches in the first check deliberately include several
independent marks. In the remaining checks we start from low seats.
-/

private def su (s : String) : Form :=
  {left := "su",right := s,kind := .bahu,ending := .kap}

example :
    let old : List Seat := [('u',.udatta),('a',.anudatta),('a',.svarita),('a',.udatta)]
    run .wording (su "yava") old =
      [[('u',.anudatta),('a',.udatta),('a',.anudatta),('a',.anudatta)]] ∧
    run .wording (su "yava") (('i',.udatta) :: old.tail) = [] := by decide

private def accents (f : Form) (a : AtiReading := .wording) :=
  (run a f (tier f)).map (List.map tone)

example : accents (su "kumArI") = [[.low,.low,.low,.udatta,.low]] ∧
    accents (su "jYa") = [[.low,.low,.udatta]] ∧
    accents {su "yava" with ending := .other "ka"} = [[.low,.low,.low,.udatta]] ∧
    accents {su "yava" with ending := .none} = [[.low,.low,.udatta]] := by decide

/-- Both the general and pre-kap proposals exist. The short-final
exception excludes both contours on yava. -/
example :
    let f := su "yava"
    lastWithEnding (probe f 3) = true ∧ beforeKap (probe f 2) = true ∧
    resolve (probe f 3) = false ∧ resolve (probe f 2) = false ∧
    resolve (probe f 1) = true := by decide

example :
    let f : Form := {left := "naY",first := "a",right := "paca",formation := .ac,
                     negation := .inability}
    accents f = [[.low,.low,.udatta]] ∧
    accents {f with reproach := true} = [[.low,.low,.udatta]] ∧
    accents {f with negation := .restraint} = [] ∧
    accents {f with negation := .restraint,reproach := true} = [[.low,.low,.udatta]] := by
  decide

example :
    accents {left := "naY",first := "a",right := "Suci"} =
      [[.udatta,.low,.low],[.low,.low,.udatta]] ∧
    accents {left := "ud",right := "pucCa",formation := .ac} =
      [[.udatta,.low,.low],[.low,.low,.udatta]] ∧
    accents {left := "tri",right := "mUrDan",kind := .bahu,second := "mUrD",
             ending := .other "a"} = [[.udatta,.low,.low],[.low,.low,.udatta]] ∧
    accents {left := "tri",right := "danta",kind := .bahu} = [] := by decide

example :
    let f : Form := {left := "anu",right := "puruza"}
    accents f = [] ∧
    accents {f with mention := .relatedAfter} = [[.low,.low,.low,.low,.udatta]] ∧
    accents {f with mention := .relatedAfter,subordinate := true} =
      [[.low,.low,.low,.low,.udatta]] := by decide

example :
    let agent : Form := {left := "ati",right := "kAraka",formation := .otherKrt,
                         implicitVerb := true}
    let praise : Form := {left := "ati",right := "gArgya"}
    accents agent .wording = [] ∧
    accents agent .dhatuLopa = [[.low,.low,.low,.low,.udatta]] ∧
    accents praise .wording = [[.low,.low,.low,.udatta]] ∧
    accents praise .dhatuLopa = [] := by decide

end Panini.Whole.LateAccentVeto
