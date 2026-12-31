import Panini.Certified.VedicSubstitutes
import Panini.Certified.LexicalChanges
import Panini.Certified.WordJoins
import Panini.Certified.Nonfinite
import Panini.Whole.BhujMain
import Panini.Whole.Pass

/-!
# From an earlier action to a choice between ktvā and lyap

Take the Kāśikā's final-compound interpretation of 7.1.37. A classified
indeclinable in NasalPositions.LeftMember excludes nañ by definition.
The classifier and the existence of the compound are upstream evidence.
At this interface there is no inference of compounding from a string.
The simple Vedic exception uses only the cited arcya. This is a closed
inventory of exceptional simple uses, with ordinary ktvā still available.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.38.htm

The right member is derived on three noncausative root readings, kṛ
'do', hṛ 'take' and arc 'praise'. The lexical stems are given, without
any independent grade change. Compare prakṛtya, prahṛtya, kṛtvā,
hṛtvā, akṛtvā, ahṛtvā and paramakṛtvā in the first source.
For tuk use the project's numbering. For arcitvā compare the gerund table.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.11.htm
* https://www.csu-jaipur.edu.in/uploads/SLM/Teachingofupsargas.pdf#page=24

The final pass limits the compound seam to a transparent subset, and the
main verb to Bhuj.Main's current motion. It prints two unaccented words
separated by a space. It does not reconstruct an attested Vedic sentence
or allow further Vedic variants of the ending. Every stage is total, with
at most two suffix candidates, a fixed number of lexical and marker steps
and at most one finite continuation. The only unbounded scans are of
supplied strings, lexical and clause records, using finite list operations.
-/

namespace Panini.Whole.Lyap
open Batch Certified Derivation
open B008 (Phone oral)
open NasalPositions (LeftMember Compound)

inductive Root where
  | make | take | praise
  deriving DecidableEq

def stem : Root → String
  | .make => "kṛ"
  | .take => "hṛ"
  | .praise => "arc"

inductive Suffix where
  | ktva | lyap
  deriving DecidableEq

def p : Phone := .c (.stop .labial .voiceless)
def teaching : Suffix → List Phone
  | .ktva => Bhuj.teaching .ktva
  | .lyap => [.c .l,.c .y,oral .a,p]

def log (s : Suffix) := Markers.parse (.affix false false) (teaching s)
def label (s : Suffix) := Markers.spell (teaching s)
def spoken (s : Suffix) := Markers.spell (Markers.audible (log s))
def tags (s : Suffix) := (Markers.spell (Markers.deleted (log s))).toList
def classOf (s : Suffix) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := tags s, out := [.ardhadhatuka]}

def spot (i : Nat) (ph : Phone) : ItMarkers.Site :=
  {domain := .affix false false, text := teaching .lyap, pos := i, span := [ph]}

def Marked : Suffix → Prop
  | .ktva => Bhuj.Affix .ktva
  | .lyap => ItMarkers.startSpec ItMarkers.lashakuSpec (spot 0 (.c .l)) ∧
    ItMarkers.finalSpec (spot 3 p) ∧
    ItMarkers.deletionSpec ⟨[.it (.c .l) [],.sound (.c .y),.sound (oral .a),.it p []],
      Markers.audible (log .lyap)⟩

def Read (s : Suffix) :=
  Marked s ∧ Markers.source (log s) = teaching s ∧
  Absolutives.RemainderSpec (classOf s) ∧
  (label s,tags s,spoken s) =
    (if s = .ktva then ("ktvā",['k'],"tvā") else ("lyap",['l','p'],"ya"))

theorem markers (s : Suffix) : Read s := by
  refine ⟨?_,(Markers.accounting _ _).1,(Absolutives.exactRemainder.iff_spec _).mp ?_,?_⟩
  · cases s
    · exact Bhuj.affix .ktva
    · exact ⟨(ItMarkers.exactLashaku.iff_spec _).mp rfl,
        (ItMarkers.exactFinal.iff_spec _).mp rfl,(ItMarkers.exactDeletion.iff_spec _).mp rfl⟩
  all_goals cases s <;> rfl

/-! Both proposals use the *same* site. The Vedic check is performed on
the marked name and actual residue of the proposed suffix. A failure
of 37 retains ktvā only when that is the suffix at this boundary. -/

structure Site where
  compound : Compound
  root : Root
  vedic : Bool

def left : LeftMember → VedicSubstitutes.Left
  | .none => .simple
  | .negative => .negative
  | .declined k => .declined k
  | .indeclinable k => .indeclinable k

def normal (x : Site) :=
  CompoundGender.check NasalPositions.absolutive
    ⟨x.compound,(label .lyap,[.listed .y,.listed .a])⟩

def trial (x : Site) (s : Suffix) : VedicSubstitutes.Gerund :=
  {vedic := x.vedic, left := left x.compound.member, final := x.compound.finalConstituent,
   root := stem x.root, host := stem x.root, affix := x.compound.suffix,
   out := (label s,(spoken s).toList)}

def extra (x : Site) (s : Suffix) :=
  VedicSubstitutes.applyApi (.suffix (trial x s))

def retain (x : Site) := x.compound.suffix == label .ktva && !normal x
def test (x : Site) : Suffix → Bool
  | .ktva => retain x || extra x .ktva
  | .lyap => normal x || extra x .lyap

def choices (x : Site) := [Suffix.ktva,.lyap].filter (test x)

def End (x : Site) := x.compound.finalConstituent = true ∧
  ∃ k, x.compound.member = .indeclinable k

def Cited (x : Site) := x.compound.member = .none ∧ x.root = .praise

/-- Independent prescription by environment. Outside the ordinary
replacement site only a cited simple use can add the ya alternative. -/
def Permitted (x : Site) (s : Suffix) :=
  x.compound.suffix = "ktvā" ∧
    match s with
    | .ktva => ¬ End x ∨ x.vedic = true
    | .lyap => End x ∨ (x.vedic = true ∧ Cited x)

theorem ordinary_iff (x : Site) :
    normal x = true ↔ x.compound.suffix = "ktvā" ∧ End x := by
  rw [normal,NasalPositions.exactLyap.iff_spec]
  simp only [NasalPositions.Lyap,End,show label .lyap = "lyap" from rfl,and_true]

theorem classic_site (x : Site) (s : Suffix) :
    VedicSubstitutes.Regular (trial x s) ↔ End x := by
  cases h : x.compound.member <;>
    simp [VedicSubstitutes.Regular,trial,End,h,left]

theorem special_site (x : Site) (s : Suffix) :
    (trial x s).left = .simple ∧ VedicSubstitutes.Atypical (trial x s) ↔ Cited x := by
  have a : VedicSubstitutes.Atypical (trial x s) ↔ x.root = .praise := by
    simp only [VedicSubstitutes.Atypical,trial,List.mem_singleton,exists_eq_left]
    cases x.root <;> decide
  rw [a]
  cases h : x.compound.member <;> simp [trial,h,Cited,left]

theorem extra_iff (x : Site) (s : Suffix) :
    extra x s = true ↔ x.vedic = true ∧ x.compound.suffix = "ktvā" ∧
      (End x ∨ (Cited x ∧ s = .lyap)) := by
  rw [extra,VedicSubstitutes.exactAlternatives.iff_spec]
  change VedicSubstitutes.Alternatives (trial x s) ↔ _
  unfold VedicSubstitutes.Alternatives
  rw [classic_site,← and_assoc (a := (trial x s).left = .simple),special_site]
  have y : (trial x s).out = ("lyap",['y','a']) ↔ s = .lyap := by
    change (label s,(spoken s).toList) = _ ↔ _
    cases s <;> decide
  have t : (trial x s).out = ("ktvā",['t','v','ā']) ↔ s = .ktva := by
    change (label s,(spoken s).toList) = _ ↔ _
    cases s <;> decide
  rw [y,t]
  cases s <;> simp [trial]

theorem test_iff (x : Site) (s : Suffix) : test x s = true ↔ Permitted x s := by
  cases s <;>
    simp only [test,retain,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,beq_iff_eq,show label .ktva = "ktvā" from rfl,
      ordinary_iff,extra_iff,Permitted] <;>
    by_cases m : x.compound.suffix = "ktvā" <;> by_cases e : End x <;> simp [m,e]

-- connects: Panini.Certified.NasalPositions | Panini.Certified.VedicSubstitutes | selection | Resolve obligatory replacement against Vedic retention and the simple citation.
theorem selection (x : Site) (s : Suffix) : s ∈ choices x ↔ Permitted x s := by
  rw [choices,List.mem_filter,test_iff]
  exact and_iff_right (by cases s <;> simp)

theorem availability (x : Site) :
    (∃ s, Permitted x s) ↔ x.compound.suffix = "ktvā" := by
  constructor
  · rintro ⟨_,h⟩
    exact h.1
  · intro h
    by_cases e : End x
    · exact ⟨.lyap,h,Or.inl e⟩
    · exact ⟨.ktva,h,Or.inl e⟩

theorem negative (x : Site) (n : x.compound.member = .negative) (s : Suffix) :
    s ∈ choices x ↔ x.compound.suffix = "ktvā" ∧ s = .ktva := by
  rw [selection]
  cases s <;> simp [Permitted,End,Cited,n]

theorem ordinary_site (x : Site) (e : End x) (s : Suffix) :
    s ∈ choices x ↔ x.compound.suffix = "ktvā" ∧ (s = .lyap ∨ x.vedic = true) := by
  rw [selection]
  cases s <;> simp [Permitted,e]

/-! The deleted p is a condition on the *root*, never part of the
audible suffix. Restrict the kit veto to the living ktvā proposal.
No k-transfer decision for lyap is needed: ya fails the val test. -/

def front : Root → B126.Form
  | .make => [.p .k]
  | .take => [.p .h]
  | .praise => [.p .a,.p .r]

def last : Root → B126.Phone
  | .make | .take => .p .«ṛ»
  | .praise => .p .c

def tag : Char → Option Sound
  | 'l' => some .l
  | 'p' => some .p
  | 'k' => some .k
  | _ => none

def affix (s : Suffix) : B126.Affix :=
  ⟨.krt,(tags s).filterMap tag,
    if s = .ktva then [.p .t,.p .v,.aa] else [.p .y,.p .a]⟩

def tukSite (r : Root) (s : Suffix) : LexicalChanges.TukSite :=
  ⟨front r,last r,.internal,true,affix s,front r ++ [last r,.p .t]⟩

def slp (s : Suffix) := (spoken s).toList.map (fun c => if c = 'ā' then 'A' else c)

def request (r : Root) (s : Suffix) : AugmentChoices.Query :=
  {root := match r with | .make => "kf" | .take => "hf" | .praise => "arc"
   onset := (slp s).headD ' ', tail := (slp s).tail, out := 'i' :: slp s,
   category := if Absolutives.assigns (classOf s) .ardhadhatuka then .ardha else .other,
   affix := if s = .ktva then .ktva else .other}

def citation : Root → AugmentBans.Citation
  | .make => ⟨[.c "k"],.rv,[],.unspecified⟩
  | .take => ⟨[.c "h"],.rv,[],.unspecified⟩
  | .praise => ⟨[],.a,["r","c"],.unspecified⟩

def ban (r : Root) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex (stem r),host := stem r,affix := .krt (label .ktva),
     suffix := spoken .ktva,kit := (tags .ktva).contains 'k',citation := some (citation r)}

def addI (r : Root) (s : Suffix) :=
  AugmentChoices.defaultRun (request r s) &&
    !(decide (s = .ktva) && AugmentBans.run AugmentBans.kit (ban r))

def right (r : Root) (s : Suffix) :=
  stem r ++ (if LexicalChanges.krtT (tukSite r s) then "t" else "") ++
    (if addI r s then "i" else "") ++ spoken s

/-- A statement in terms of the independently classified root and
the suffix, with distinct locations for the two possible augments. -/
def Shape (r : Root) (s : Suffix) (w : String) :=
  w = stem r ++ (if r ≠ .praise ∧ s = .lyap then "t" else "") ++
    (if r = .praise ∧ s = .ktva then "i" else "") ++ (if s = .lyap then "ya" else "tvā")

def Evidence (r : Root) (s : Suffix) :=
  Read s ∧ (LexicalChanges.Tuk (tukSite r s) ↔ r ≠ .praise ∧ s = .lyap) ∧
  (AugmentChoices.DefaultIt (request r s) ↔ s = .ktva) ∧
  (s = .ktva → (AugmentBans.Kit (ban r) ↔ r ≠ .praise)) ∧
  (addI r s = true ↔ r = .praise ∧ s = .ktva)

theorem boundary (r : Root) (s : Suffix) : Evidence r s := by
  refine ⟨markers s,?_,?_,?_,?_⟩
  · rw [← LexicalChanges.exactKrtT.iff_spec]
    cases r <;> cases s <;> decide
  · rw [← AugmentChoices.exactDefault.iff_spec]
    cases r <;> cases s <;> decide
  · intro _
    rw [← AugmentBans.exactKit.iff_spec]
    cases r <;> decide
  · cases r <;> cases s <;> decide

theorem realization (r : Root) (s : Suffix) (w : String) :
    right r s = w ↔ Evidence r s ∧ Shape r s w := by
  have b := boundary r s
  have eq : Shape r s (right r s) := by
    unfold Shape right
    simp only [LexicalChanges.exactKrtT.iff_spec,b.2.1,b.2.2.2.2]
    cases s <;> rfl
  exact ⟨by rintro rfl; exact ⟨b,eq⟩,fun h => Eq.trans eq (Eq.symm h.2)⟩

def members (x : Site) := (choices x).map (fun s => (s,right x.root s))

def Member (x : Site) (s : Suffix) (w : String) :=
  Permitted x s ∧ Evidence x.root s ∧ Shape x.root s w

-- connects: Panini.Certified.NasalPositions | Panini.Certified.LexicalChanges | member_iff | Feed the p marker of the licensed replacement to the short-root test.
-- connects: Panini.Certified.VedicSubstitutes | Panini.Certified.AugmentChoices | member_iff | Ordinary retention and Vedic alternatives reach the same onset-sensitive boundary.
theorem member_iff (x : Site) (s : Suffix) (w : String) :
    (s,w) ∈ members x ↔ Member x s w := by
  simp only [members,List.mem_map,Prod.mk.injEq,selection,Member,← realization]
  constructor
  · rintro ⟨_,h,rfl,e⟩
    exact ⟨h,e⟩
  · exact fun ⟨h,e⟩ => ⟨_,h,rfl,e⟩

def substitution : Pass Site Suffix String where
  accepts x := x.compound.suffix = "ktvā"
  allows := Member
  run := members
  checked := member_iff
  progress x := by
    rw [← availability]
    constructor
    · rintro ⟨s,h⟩
      exact ⟨s,_,h,(realization ..).mp rfl⟩
    · rintro ⟨s,_,h⟩
      exact ⟨s,h.1⟩

theorem member_bound (x : Site) : (members x).length ≤ 2 := by
  rw [members,List.length_map]
  exact List.length_filter_le _ _

/-! The full two-word pass considers a single completed, non-iterated
action. A temporal modifier with an explicit action-order companion
does not receive the proposal. The same proposal is put to the yad
veto. No participant-priority companion or deferred alternative occurs
in this domain. Root codes .other 1 and .other 2 are local keys only. -/

structure Scene where
  site : Site
  main : Bhuj.Main
  agent : Nat
  completed : Nat
  companions : List (String × Nonfinite.Scope) := []
  waiting : List Nat := []

def key : Root → Nonfinite.Root
  | .make => .krny
  | .take => .other 1
  | .praise => .other 2

def preverbs : LeftMember → List String
  | .indeclinable "pra" => ["pra"]
  | _ => []

def proposal (x : Scene) (denied : Bool) : Nonfinite.Sequence :=
  let i : Nonfinite.Input :=
    {root := key x.site.root,pre := preverbs x.site.compound.member,out := .defer}
  let t := Nonfinite.attach i .ktva
  {i := {i with out := if denied then .block t else .build t},
   agent := x.agent, mainAgent := x.main.party.id,
   time := x.completed, mainTime := x.main.whenHere.start,
   upapadas := x.companions, unfilled := x.waiting}

def Earlier (x : Scene) :=
  x.agent = x.main.party.id ∧ x.completed < x.main.whenHere.start ∧
    ∀ c ∈ x.companions, c.2 ≠ .actionOrder

def Initial (x : Scene) :=
  Earlier x ∧ (∀ c ∈ x.companions, c.2 ≠ .participantOrder) ∧
    ((∃ c ∈ x.companions, c.1 = "yad") → x.waiting ≠ [])

def grant (x : Scene) :=
  Nonfinite.earlier (proposal x false) &&
  !(x.companions.any (fun c => c.2 == .participantOrder)) &&
  !Nonfinite.veto (proposal x true)

theorem initial_iff (x : Scene) : grant x = true ↔ Initial x := by
  have a : Nonfinite.earlier (proposal x false) = true ↔ Earlier x := by
    rw [Nonfinite.exactEarlier.iff_spec]
    simp [Nonfinite.EarlierSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,
      Nonfinite.attach,proposal,Earlier,List.append_assoc,and_assoc]
  have b : Nonfinite.veto (proposal x true) = true ↔
      (∃ c ∈ x.companions, c.1 = "yad") ∧ x.waiting = [] ∧ Earlier x := by
    rw [Nonfinite.exactVeto.iff_spec]
    simp [Nonfinite.VetoSpec,Nonfinite.Prior,Nonfinite.Blocks,Nonfinite.Form,
      Nonfinite.attach,proposal,Earlier,List.append_assoc,and_assoc]
  simp only [grant,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,a,b,
    List.any_eq_true,beq_iff_eq,not_exists,not_and,Initial]
  constructor
  · rintro ⟨⟨h,g⟩,n⟩
    exact ⟨h,g,fun y w => n y w h⟩
  · rintro ⟨h,g,n⟩
    exact ⟨⟨h,g⟩,fun y w _ => n y w⟩

/-! Joining here is intentionally narrower than the right-member pass.
No sandhi is needed before k or h in these vowel-final left members.
For nañ the two-step analysis places any nuṭ on the right member.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
-/

def seam (x : Site) : Bool :=
  match x.compound.member with
  | .none => !x.compound.finalConstituent
  | .negative => x.compound.finalConstituent
  | .indeclinable k => x.compound.finalConstituent && k == "pra" && decide (x.root ≠ .praise)
  | .declined k => x.compound.finalConstituent && k == "parama" && decide (x.root = .make)

def Seam (x : Site) :=
  (x.compound.member = .none ∧ x.compound.finalConstituent = false) ∨
  (x.compound.finalConstituent = true ∧
    (x.compound.member = .negative ∨
      (x.compound.member = .indeclinable "pra" ∧ x.root ≠ .praise) ∨
      (x.compound.member = .declined "parama" ∧ x.root = .make)))

theorem seam_iff (x : Site) : seam x = true ↔ Seam x := by
  cases h : x.compound.member <;> simp [seam,Seam,h,and_assoc]

def loss (w : String) : WordJoins.Negative :=
  {next := w,result := ("a",w)}

def augment (w : String) : WordJoins.AfterNegative :=
  ⟨loss w,("a","n" ++ w)⟩

def attach (m : LeftMember) (w : String) : String × String :=
  match m with
  | .none => ("",w)
  | .indeclinable k | .declined k => (k,w)
  | .negative => if WordJoins.nut (augment w) then (augment w).result else (loss w).result

def Attached (m : LeftMember) (w : String) (out : String × String) :=
  match m with
  | .none => out = ("",w)
  | .indeclinable k | .declined k => out = (k,w)
  | .negative => WordJoins.DeletedN (loss w) ∧
      ((WordJoins.Nut (augment w) ∧ out = ("a","n" ++ w)) ∨
       (¬ WordJoins.Nut (augment w) ∧ out = ("a",w)))

theorem attached_iff (m : LeftMember) (w : String) (out : String × String) :
    attach m w = out ↔ Attached m w out := by
  cases m with
  | negative =>
    have d : WordJoins.DeletedN (loss w) := (WordJoins.exactNegative.iff_spec _).mp (by
      simp [WordJoins.deleteN,loss,WordJoins.inside])
    simp only [attach,Attached,← WordJoins.exactNut.iff_spec,d,true_and]
    cases WordJoins.nut (augment w) <;> simp <;> exact eq_comm
  | _ => exact eq_comm

def printPair (a : String × String) (v : String) := a.1 ++ a.2 ++ " " ++ v

def run (x : Scene) : List (Suffix × String) :=
  if grant x && seam x.site then
    (Bhuj.principal x.main).flatMap fun v =>
      (members x.site).map fun z =>
        (z.1,printPair (attach x.site.compound.member z.2) v)
  else []

def Accepts (x : Scene) :=
  Initial x ∧ Seam x.site ∧ x.site.compound.suffix = "ktvā" ∧ Bhuj.Going x.main

def Derives (x : Scene) (s : Suffix) (w : String) :=
  Initial x ∧ Seam x.site ∧ Bhuj.Going x.main ∧
    ∃ v u a, Bhuj.Finite v ∧ Member x.site s u ∧
      Attached x.site.compound.member u a ∧ w = printPair a v

-- connects: Panini.Certified.Nonfinite | Panini.Whole.BhujMain | derives_iff | One actor and time reference for suffix proposal and actual finite continuation.
-- connects: Panini.Certified.VedicSubstitutes | Panini.Certified.WordJoins | derives_iff | Feed the final right member to nañ deletion and the vowel-initial nuṭ test.
theorem derives_iff (x : Scene) (s : Suffix) (w : String) :
    (s,w) ∈ run x ↔ Derives x s w := by
  simp only [run,List.mem_ite_nil_right,Bool.and_eq_true,initial_iff,seam_iff,
    List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,Bhuj.principal_iff,member_iff]
  constructor
  · rintro ⟨⟨g,j⟩,v,⟨k,f⟩,_,u,m,rfl,rfl⟩
    exact ⟨g,j,k,v,u,_,f,m,(attached_iff ..).mp rfl,rfl⟩
  · rintro ⟨g,j,k,v,u,a,f,m,h,wf⟩
    obtain rfl := (attached_iff ..).mpr h
    exact ⟨⟨g,j⟩,v,⟨k,f⟩,s,u,m,rfl,wf.symm⟩

def grammar : Pass Scene Suffix String where
  accepts := Accepts
  allows := Derives
  run := run
  checked := derives_iff
  progress x := by
    constructor
    · rintro ⟨g,j,e,k⟩
      obtain ⟨s,u,m⟩ := (substitution.progress x.site).mp e
      exact ⟨s,_,g,j,k,_,u,_,Bhuj.finite.2,m,(attached_iff ..).mp rfl,rfl⟩
    · rintro ⟨_,_,g,j,k,_,_,_,_,m,_,_⟩
      exact ⟨g,j,m.1.1,k⟩

theorem outputs (x : Scene) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ s, Derives x s w := Pass.realizes ..

/-- The finite verb contributes at most one continuation. Even with
overlapping grounds for lyap there is a single test per marked suffix. -/
theorem bounded (x : Scene) : (run x).length ≤ 2 := by
  unfold run
  split
  · rw [Bhuj.principal,Bhuj.finite.1]
    split
    · simpa using member_bound x.site
    · simp
  · simp

theorem progress (x : Scene) : Accepts x ↔ 1 ≤ (run x).length ∧ (run x).length ≤ 2 := by
  have p : Accepts x ↔ run x ≠ [] := grammar.productive x
  rw [p,and_iff_left (bounded x)]
  cases run x <;> simp

theorem rejected (x : Scene) : run x = [] ↔ ¬ Accepts x := by
  rw [progress]
  have h := bounded x
  cases e : run x <;> simp [e] at h ⊢
  exact h

/-! Worked examples use a main action beginning at tick 3 and an
earlier one completed at tick 2. The test contexts are constructed.
Only the member forms cited above are philological examples. -/

def main : Bhuj.Main :=
  {book := ⟨[],[Bhuj.vraj]⟩,party := ⟨7,1⟩,whenHere := ⟨3,none⟩,now := 4}

def sample (r : Root) (m : LeftMember) (v : Bool) : Scene :=
  {site := ⟨⟨m,decide (m ≠ .none),"ktvā"⟩,r,v⟩,
   main,agent := 7,completed := 2}

def ordinary := sample .make (.indeclinable "pra") false

theorem examples :
    run ordinary = [(.lyap,"prakṛtya vrajati")] ∧
    run (sample .take (.indeclinable "pra") false) = [(.lyap,"prahṛtya vrajati")] ∧
    run (sample .make .none false) = [(.ktva,"kṛtvā vrajati")] ∧
    run (sample .take .negative true) = [(.ktva,"ahṛtvā vrajati")] ∧
    run (sample .make .negative false) = [(.ktva,"akṛtvā vrajati")] ∧
    run (sample .make (.declined "parama") false) = [(.ktva,"paramakṛtvā vrajati")] ∧
    run (sample .make (.indeclinable "pra") true) =
      [(.ktva,"prakṛtvā vrajati"),(.lyap,"prakṛtya vrajati")] ∧
    run (sample .praise .none false) = [(.ktva,"arcitvā vrajati")] ∧
    run (sample .praise .none true) =
      [(.ktva,"arcitvā vrajati"),(.lyap,"arcya vrajati")] ∧
    run (sample .praise .negative true) = [(.ktva,"anarcitvā vrajati")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    choices ⟨⟨.indeclinable "pra",false,"ktvā"⟩,.make,true⟩ = [.ktva] ∧
    choices ⟨⟨.indeclinable "pra",true,"ṇamul"⟩,.make,true⟩ = [] ∧
    choices ⟨⟨.none,false,"ktvā"⟩,.take,true⟩ = [.ktva] ∧
    run {ordinary with agent := 8} = [] ∧
    run {ordinary with completed := 3} = [] ∧
    run {ordinary with companions := [("yad",.other)]} = [] ∧
    run {ordinary with companions := [("yad",.other)],waiting := [1]} =
      [(.lyap,"prakṛtya vrajati")] ∧
    run {ordinary with main := {main with now := 1}} = [] ∧
    run (sample .take (.declined "parama") false) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Lyap
