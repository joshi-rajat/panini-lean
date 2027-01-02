import Panini.Certified.SibilantCases
import Panini.Certified.SibilantLimits

/-!
# Which proposal for ṣ was prohibited?

A single focus in an analysed word, with an optional governing
preverb. The same current sounds feed the lexical shapes of sah,
the left trigger, and the test for a following r. A supplied part
boundary separates the current root from any further suffixes.
For a preverb the left window ends with that preverb and the gap
records *its* intervening pieces in order, including the sounds
actually visible at this stage. A gap-free window needs no such
record. We assume the root identity, dependency, ownership of
the s, derivational suffix even if lost, substitution history,
pada position and interpretation. We do not produce these from
spelling. The root key stambh denotes the inherently nasal entry
called stanbh in Certified.SibilantCases.

Use the Kāśikā readings recorded in Certified.SibilantLimits and
Certified.SibilantCases. In particular, *paryasīṣivat* at 116
illustrates why excluding an upasarga as cause must leave a
separate proposal from the copy alone. A retention instruction
can protect an existing site without generating a new site.
The two shapes sāḍ and soḍh are tested on the root alone, whereas
stabdha must be the complete second stem. See
[the Kāśikā, 8.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
and [the aṭ option](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.71.htm).
Numbers follow the project, including the two intervening gaṇasūtras.

We resolve 56, 59–60 and the preverb routes of 65, 67 and 70–71
on sunoti, sedh (śap), stambh, siv and sah against 110–111 and
113–117. The 111 restriction here is specifically on 59. The
fragment excludes other preverb senses, the special desiderative
copy rules, Vedic options and any later ṣṭutva. Results are whole
windows at this step, with [] for no proposal in the fragment.
-/
namespace Panini.Whole.SibilantExceptions
open Certified SibilantLimits
open Retroflexion (Letter lit Site Gap Preverb Governs)
open SibilantCases (Component Verbal)

structure Focus where
  root : String
  part : Owner := .radical
  affix : String := ""
  left : List Letter := []
  gap : List (Gap × List Letter) := []
  inside : List Letter := []
  target : Letter := lit .s
  remainder : List Letter := []
  ending : List Letter := []
  substituted : Bool := false
  prep : Preverb := .other
  upasarga : Bool := false
  governor : Nat := 0
  verb : Nat := 0
  motion : Bool := false
  repeated : Option (String × String) := none
  padaIndex : Nat := 1
  joined : Bool := true
  final : Bool := false

def path (x : Focus) := x.gap.map Prod.fst
def before (x : Focus) := x.left ++ x.gap.flatMap Prod.snd ++ x.inside
def after (x : Focus) := x.remainder ++ x.ending
def word (x : Focus) (z : Sound) := before x ++ lit z :: after x

def site (x : Focus) (z : Sound) : Site :=
  {focus := x.target,before := before x,after := after x,inSamhita := x.joined,
   padaFinal := x.final,out := word x z}

def OpenSite (x : Focus) :=
  x.joined = true ∧ x.final = false ∧ x.target = lit .s

private theorem input (x : Focus) (z : Sound) :
    Retroflexion.Input (site x z) .s ↔ OpenSite x := Iff.rfl

private theorem written (x : Focus) (z : Sound) : Retroflexion.Result (site x z) z := rfl

def current (x : Focus) := x.inside ++ x.target :: x.remainder

def radical (x : Focus) (z : Sound) : RootForm :=
  ⟨site x z,x.root,current x,x.inside.length⟩

def origin (x : Focus) : Source :=
  {site := site x .«ṣ»,substituted := x.substituted,inAffix := x.part == .affix,
   root := x.root,inRoot := x.part == .radical}

def attempt (x : Focus) (cause : Origin := .other) : Attempt :=
  {site := site x .s,part := x.part,root := x.root,suffix := x.affix,padaIndex := x.padaIndex,
   repeated := x.repeated,motion := x.motion,origin := cause,verbId := x.verb}

def lexical (x : Focus) := x.part == .radical && sah (radical x .«ṣ») || otherRoot (origin x)

def Local (x : Focus) :=
  OpenSite x ∧ x.part = .radical ∧
    ((x.root = "sah" ∧ x.inside = [] ∧ x.remainder = [.simple .aa,lit .«ḍ»]) ∨
     (Governs (before x).reverse ∧ (x.root = "śās" ∨ x.root = "vas" ∨ x.root = "ghas")))

def Ordinary (x : Focus) :=
  OpenSite x ∧ Governs (before x).reverse ∧ (x.substituted = true ∨ x.part = .affix)

def Initial (x : Focus) :=
  OpenSite x ∧ ((x.part = .affix ∧ x.affix = "sāt") ∨ x.padaIndex = 0)

private theorem shape_iff (x : Focus) (ys : List Letter) (h : OpenSite x) :
    x.inside.length = 0 ∧ current x = lit .s :: ys ↔
      x.inside = [] ∧ x.remainder = ys := by
  simp only [List.length_eq_zero_iff]
  exact and_congr_right fun k => by simp [current,k,h.2.2]

theorem lexical_iff (x : Focus) : lexical x = true ↔ Local x := by
  simp only [lexical,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,exactSah.iff_spec,
    exactOtherRoot.iff_spec,SahSpec,OtherRootSpec,radical,origin,input,written,Triggered]
  by_cases h : OpenSite x
  · simp only [h,true_and,and_true,shape_iff x _ h,Local]
    change _ ∨ Governs (before x).reverse ∧ _ ↔ _
    simp [and_or_left,and_left_comm,and_assoc]
  · simp [h,Local]

theorem ordinary_iff (x : Focus) : suffixS (origin x) = true ↔ Ordinary x := by
  simp [exactSuffixS.iff_spec,SuffixSSpec,origin,input,written,Ordinary,Triggered]
  intro _ _
  rfl

theorem initial_iff (x : Focus) : initialS (attempt x) = true ↔ Initial x := by
  simp [exactInitialS.iff_spec,InitialSSpec,Initial,attempt,input,written]

/-! Reconstruct the relevant entries and extents of 65, 67, 70 and 71
from one preverb link. In particular no such path can land inside
the root or on the suffix. -/

def component (r : String) : Component :=
  if r == "sunoti" then .sunoti else if r == "sedh" then .sedh else
  if r == "stambh" then .stanbh else if r == "siv" then .siv else
  if r == "sah" then .sah else .other

def verbal (x : Focus) : Verbal :=
  {site := site x .«ṣ»,prep := x.prep,edge := x.left,upasarga := x.upasarga,
   owner := x.governor,host := x.verb,item := component x.root,gap := path x,
   atCopy := x.part == .copy,index := x.inside.length}

def RootS (x : Focus) := x.part = .radical ∨ x.part = .copy

def Linked (x : Focus) :=
  OpenSite x ∧ x.upasarga = true ∧ x.governor = x.verb ∧ x.inside = [] ∧ RootS x

def Direct (x : Focus) := x.part ≠ .copy ∧ (path x = [] ∨ path x = [.augmentA])

def ViaCopy (x : Focus) :=
  (x.part = .copy ∧ (path x = [] ∨ path x = [.augmentA])) ∨
  (x.part ≠ .copy ∧ (path x = [.copy] ∨ path x = [.augmentA,.copy]))

def Three (x : Focus) := x.prep = .pari ∨ x.prep = .ni ∨ x.prep = .vi

def Narrow (x : Focus) := Three x ∧ (x.root = "siv" ∨ x.root = "sah") ∧ x.part ≠ .copy

def Regular (x : Focus) :=
  Linked x ∧
  ((Governs x.left.reverse ∧ (x.root = "sunoti" ∨ x.root = "sedh") ∧
      (Direct x ∨ x.root = "sedh" ∧ ViaCopy x)) ∨
   (Governs x.left.reverse ∧ x.root = "stambh" ∧ (Direct x ∨ ViaCopy x)) ∨
   (Narrow x ∧ path x = []))

def Optional (x : Focus) := Linked x ∧ Narrow x ∧ path x = [.augmentA]

def regular (x : Focus) :=
  let q := verbal x
  radicalS (attempt x) &&
    (SibilantCases.eleven q || SibilantCases.expanded SibilantCases.propUp q ||
      SibilantCases.onThree q)

def optional (x : Focus) :=
  radicalS (attempt x) && SibilantCases.optionalA (verbal x)

section Grants
open SibilantCases (Earlier Later LastFive)

private theorem lookup (r : String) :
    (Earlier (component r) ↔ r = "sunoti") ∧
    (Later (component r) ↔ r = "sedh") ∧
    (component r = .stanbh ↔ r = "stambh") ∧
    component r ≠ .sev ∧ component r ≠ .sita ∧ component r ≠ .saya ∧
    (LastFive (component r) ↔ r = "siv" ∨ r = "sah") := by
  by_cases h : r = "sunoti"
  · subst r; unfold Earlier Later LastFive; decide
  by_cases k : r = "sedh"
  · subst r; unfold Earlier Later LastFive; decide
  by_cases a : r = "stambh"
  · subst r; unfold Earlier Later LastFive; decide
  by_cases b : r = "siv"
  · subst r; unfold Earlier Later LastFive; decide
  by_cases c : r = "sah"
  · subst r; unfold Earlier Later LastFive; decide
  simp [component,h,k,a,b,c,Earlier,Later,LastFive]

private theorem basic_iff (x : Focus) : SibilantCases.Basic (verbal x) ↔ Direct x := by
  simp [SibilantCases.Basic,verbal,Direct]

private theorem repeated_iff (x : Focus) :
    SibilantCases.Repeated (verbal x) ↔ ViaCopy x := by
  simp [SibilantCases.Repeated,verbal,ViaCopy]

private theorem linked_iff (x : Focus) :
    SibilantCases.Linked (verbal x) ↔
      x.upasarga = true ∧ x.governor = x.verb ∧ x.inside = [] := by
  simp [SibilantCases.Linked,verbal]

private theorem sameRoot (x : Focus) : radicalS (attempt x) = true ↔ RootS x :=
  (radicalS_iff _).trans Iff.rfl

theorem regular_iff (x : Focus) : regular x = true ↔ Regular x := by
  obtain ⟨first,second,prop,sev,sita,saya,last⟩ := lookup x.root
  simp only [regular,Bool.and_eq_true,Bool.or_eq_true,sameRoot,
    SibilantCases.exactEleven.iff_spec,SibilantCases.exactProp.iff_spec,
    SibilantCases.exactThree.iff_spec,SibilantCases.ElevenSpec,SibilantCases.Expanded,
    SibilantCases.OnThreeSpec,SibilantCases.InitialGroup,SibilantCases.FromPrefix,
    SibilantCases.PropUpSpec,SibilantCases.Full,SibilantCases.Three,
    basic_iff,repeated_iff,linked_iff]
  simp only [verbal,input,written,first,second,prop,sev,sita,saya,last]
  simp [Regular,Narrow,Three,Linked,← and_or_left,and_assoc]
  simp only [@and_or_left (Governs x.left.reverse),or_assoc,and_left_comm,and_comm,and_assoc]

theorem optional_iff (x : Focus) : optional x = true ↔ Optional x := by
  have last := (lookup x.root).2.2.2.2.2.2
  simp only [optional,Bool.and_eq_true,sameRoot,SibilantCases.exactFive.iff_spec,
    SibilantCases.OptionalASpec,SibilantCases.Three,linked_iff]
  simp only [verbal,input,
    Retroflexion.Both,written,last]
  simp [Optional,Linked,Narrow,Three,and_assoc,and_left_comm,and_comm]

end Grants

/-! Evaluate prohibitions at the *dental* output of the same focus.
Only 116 uses the governor of a particular proposed change. -/

def afterStab : List Letter := [lit .t,lit .a,lit .b,lit .dh,lit .a]

def stiff (x : Focus) : Stiff :=
  {site := site x .s,indexInMember := x.inside.length,
   preverb := if x.prep == .ni then "ni" else if x.prep == .prati then "prati" else "",
   member := if x.target :: after x == lit .s :: afterStab then "stabdha" else ""}

def fixedStem (x : Focus) :=
  x.upasarga && x.governor == x.verb && x.gap.isEmpty &&
  x.part == .radical && x.root == "stambh" && still (stiff x)

def FixedStem (x : Focus) :=
  x.upasarga = true ∧ x.governor = x.verb ∧ x.gap = [] ∧
  x.part = .radical ∧ x.root = "stambh" ∧ x.inside = [] ∧ after x = afterStab ∧
  (x.prep = .prati ∨ x.prep = .ni)

theorem fixed_iff (x : Focus) : fixedStem x = true ↔ OpenSite x ∧ FixedStem x := by
  simp only [fixedStem,Bool.and_eq_true,beq_iff_eq,exactStill.iff_spec,StillSpec,stiff,
    input,written]
  by_cases h : OpenSite x
  · by_cases p : x.prep = .ni <;> by_cases q : x.prep = .prati <;>
      by_cases l : after x = afterStab <;> simp [h,FixedStem,h.2.2,p,q,l,and_assoc]
  · simp [h]

def shapeBar (x : Focus) := x.part == .radical && bear (radical x .s)

def ShapeBar (x : Focus) :=
  x.part = .radical ∧ x.root = "sah" ∧ x.inside = [] ∧ x.remainder = [lit .o,lit .«ḍh»]

theorem shape_bar_iff (x : Focus) : shapeBar x = true ↔ OpenSite x ∧ ShapeBar x := by
  simp only [shapeBar,Bool.and_eq_true,beq_iff_eq,exactBear.iff_spec,BearSpec,
    radical,input,written,and_true]
  by_cases h : OpenSite x
  · simp only [h,true_and,shape_iff x _ h,ShapeBar]
  · simp [h]

def RBlock (x : Focus) :=
  (∃ ys, after x = lit .r :: ys) ∨
  (RootS x ∧ (x.root = "sṛp" ∨ x.root = "sṛj" ∨ x.root = "spṛś" ∨ x.root = "spṛh")) ∨
  ∃ key ∈ savanaKeys, x.repeated = some (key,key)

def rootBlock (x : Focus) :=
  barR (attempt x) || movement (attempt x) || press (attempt x)

def RootBlock (x : Focus) :=
  RBlock x ∨ (RootS x ∧ x.root = "sedh" ∧ x.motion = true) ∨
  (RootS x ∧ x.root = "sunoti" ∧ (x.affix = "sya" ∨ x.affix = "san"))

theorem root_iff (x : Focus) : rootBlock x = true ↔ OpenSite x ∧ RootBlock x := by
  simp only [rootBlock,Bool.or_eq_true,exactBarR.iff_spec,exactMovement.iff_spec,
    exactPress.iff_spec,BarRSpec,MovementSpec,PressSpec,RadicalS,RepeatedS,attempt,
    input,written,and_true]
  simp [RootBlock,RBlock,RootS,and_or_left,or_assoc,site]

def barred (x : Focus) := rootBlock x || fixedStem x || shapeBar x

def Barred (x : Focus) := RootBlock x ∨ FixedStem x ∨ ShapeBar x

theorem barred_iff (x : Focus) : barred x = true ↔ OpenSite x ∧ Barred x := by
  simp [barred,root_iff,fixed_iff,shape_bar_iff,Barred,and_or_left,or_assoc]

def exempt (x : Focus) :=
  x.upasarga && aorist (attempt x (.preverb x.prep x.governor (path x)))

def Cang (x : Focus) :=
  x.upasarga = true ∧ x.governor = x.verb ∧ RootS x ∧
  (x.root = "stambh" ∨ x.root = "siv" ∨ x.root = "sah") ∧ x.affix = "caṅ"

theorem exempt_iff (x : Focus) : exempt x = true ↔ OpenSite x ∧ Cang x := by
  simp [exempt,exactAorist.iff_spec,AoristSpec,ByPreverb,RadicalS,attempt,input,written,
    Cang,RootS,and_assoc,and_left_comm,and_comm]

/-! A veto of the last live obligation permits retention. If another
obligation survives it still has to be met. An optional source by
itself offers both readings. -/
def found (x : Focus) := lexical x || suffixS (origin x) || regular x || optional x

def obliged (x : Focus) :=
  lexical x || (suffixS (origin x) && !initialS (attempt x)) || (regular x && !exempt x)

def run (x : Focus) : List (List Letter) :=
  if found x then
    if barred x then [word x .s]
    else if obliged x then [word x .«ṣ»]
    else if optional x && !exempt x then [word x .«ṣ»,word x .s]
    else [word x .s]
  else []

def Offered (x : Focus) := Local x ∨ Ordinary x ∨ Regular x ∨ Optional x

def Required (x : Focus) :=
  Local x ∨ (Ordinary x ∧ ¬Initial x) ∨ (Regular x ∧ ¬Cang x)

def Sharp (x : Focus) :=
  ¬Barred x ∧ (Required x ∨ (Optional x ∧ ¬Cang x))

def Reading (x : Focus) (w : List Letter) :=
  Offered x ∧
    ((Sharp x ∧ w = word x .«ṣ») ∨ ((Barred x ∨ ¬Required x) ∧ w = word x .s))

theorem found_iff (x : Focus) : found x = true ↔ Offered x := by
  simp [found,lexical_iff,ordinary_iff,regular_iff,optional_iff,Offered,or_assoc]

theorem live (x : Focus) (h : Offered x) : OpenSite x := by
  rcases h with h|h|h|h
  · exact h.1
  · exact h.1
  · exact h.1.1
  · exact h.1.1

theorem obligatory (x : Focus) (h : OpenSite x) : obliged x = true ↔ Required x := by
  simp only [obliged,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    lexical_iff,ordinary_iff,initial_iff,regular_iff,exempt_iff,h,true_and,Required,or_assoc]

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.SibilantCases | readings_iff | Preserve independent local and preverb proposals until the owner, root shape and origin of each veto are known.
theorem readings_iff (x : Focus) (w : List Letter) : w ∈ run x ↔ Reading x w := by
  by_cases f : Offered x
  · have o := live x f
    by_cases b : Barred x <;> by_cases r : Required x <;>
      by_cases a : Optional x ∧ ¬Cang x <;>
      simp [run,Reading,found_iff,barred_iff,obligatory x o,optional_iff,exempt_iff,
        ← Bool.not_eq_true,Sharp,f,o,b,r,a]
  · simp [run,Reading,found_iff,f]

/-- No prohibition licenses an output without a grant, and every
grant has at least one spelling after arbitration. -/
theorem progress (x : Focus) : (∃ w, w ∈ run x) ↔ Offered x := by
  constructor
  · rintro ⟨w,h⟩
    exact ((readings_iff x w).mp h).1
  · intro h
    by_cases can : Barred x ∨ ¬Required x
    · exact ⟨_,(readings_iff x _).mpr ⟨h,.inr ⟨can,rfl⟩⟩⟩
    · have b : ¬Barred x := fun m => can (.inl m)
      have r : Required x := Classical.byContradiction fun m => can (.inr m)
      exact ⟨_,(readings_iff x _).mpr ⟨h,.inl ⟨⟨b,.inl r⟩,rfl⟩⟩⟩

/-- Invert an actually emitted ṣ in the scope of caṅ. No information
about the number of preverb paths is needed. There must be an
independent surviving source. -/
theorem cang_iff (x : Focus) (c : Cang x) :
    word x .«ṣ» ∈ run x ↔
      ¬Barred x ∧ (Local x ∨ (Ordinary x ∧ ¬Initial x)) := by
  rw [readings_iff]
  have diff : word x .«ṣ» ≠ word x .s := by simp [word,lit]
  simp only [Reading,Sharp,Required,c,diff,not_true_eq_false,and_false,or_false,and_true]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact h.2.elim Or.inl fun k => .inr (.inl k.1)

/-- A dental alternative accompanies a retroflex one exactly when
a live optional preverb proposal faces no independent obligation. -/
theorem two_readings (x : Focus) :
    word x .«ṣ» ∈ run x ∧ word x .s ∈ run x ↔
      Optional x ∧ ¬Cang x ∧ ¬Barred x ∧ ¬Required x := by
  have diff : word x .«ṣ» ≠ word x .s := by simp [word,lit]
  simp only [readings_iff,Reading,diff,Ne.symm diff,and_false,or_false,false_or,and_true]
  constructor
  · rintro ⟨⟨_,no,e⟩,_,b|r⟩
    · exact False.elim (no b)
    obtain ⟨opt,c⟩ := e.resolve_left r
    exact ⟨opt,c,no,r⟩
  · rintro ⟨opt,c,no,r⟩
    have f : Offered x := .inr (.inr (.inr opt))
    exact ⟨⟨f,no,.inr ⟨opt,c⟩⟩,f,.inr r⟩

/-! The examples specify the one focused change before any later
assimilation. Contrasts varying a dependency, lexical key or feature
are tests on analyses, without asserting attestation of each window. -/

private def usita : Focus :=
  {root := "vas",inside := [lit .u],ending := [lit .i,lit .t,lit .a]}

private def sad : Focus := {root := "sah",remainder := [.simple .aa,lit .«ḍ»]}

private def sodh : Focus :=
  {root := "sah",upasarga := true,prep := .pari,left := [lit .p,lit .a,lit .r,lit .i],
   remainder := [lit .o,lit .«ḍh»],ending := [lit .a]}

theorem root_shapes :
    run sad = [[lit .«ṣ»,.simple .aa,lit .«ḍ»]] ∧
    run {sad with root := "other"} = [] ∧
    run {sad with remainder := [.simple .aa,lit .h]} = [] ∧
    run usita = [[lit .u,lit .«ṣ»,lit .i,lit .t,lit .a]] ∧
    run {usita with part := .copy} = [] ∧
    run {usita with inside := [lit .a]} = [] ∧
    regular sodh = true ∧ run sodh = [word sodh .s] ∧
    run {sodh with upasarga := false} = [] ∧
    run {sodh with remainder := [lit .a,lit .h]} =
      [[lit .p,lit .a,lit .r,lit .i,lit .«ṣ»,lit .a,lit .h,lit .a]] := by decide

private def sedh : Focus :=
  {root := "sedh",left := [lit .n,lit .i],upasarga := true,prep := .ni,
   remainder := [lit .e,lit .dh],ending := [lit .a,lit .t,lit .i]}

private def stabdha : Focus :=
  {sedh with root := "stambh",remainder := [lit .t,lit .a,lit .b],ending := [lit .dh,lit .a]}

theorem lexical_contrasts :
    run sedh = [word sedh .«ṣ»] ∧ run {sedh with motion := true} = [word sedh .s] ∧
    run {sedh with motion := true,governor := 1} = [] ∧
    run {sedh with joined := false} = [] ∧ run {sedh with final := true} = [] ∧
    run {sedh with target := lit .«ṣ»} = [] ∧
    run stabdha = [[lit .n,lit .i,lit .s,lit .t,lit .a,lit .b,lit .dh,lit .a]] ∧
    run {stabdha with left := [lit .v,lit .i],prep := .vi} =
      [[lit .v,lit .i,lit .«ṣ»,lit .t,lit .a,lit .b,lit .dh,lit .a]] := by decide

private def pressRoot : Focus :=
  {root := "sunoti",prep := .abhi,left := [lit .a,lit .bh,lit .i],upasarga := true,
   affix := "sya",remainder := [lit .o],ending := [lit .s,lit .y,lit .a,lit .t,lit .i]}

private def pressEnding : Focus :=
  {pressRoot with
   part := .affix,left := [lit .a,lit .bh,lit .i,lit .s,lit .o],
   remainder := [lit .y,lit .a],ending := [lit .t,lit .i]}

theorem owner_contrasts :
    run pressRoot = [word pressRoot .s] ∧ run pressEnding = [word pressEnding .«ṣ»] ∧
    run {pressEnding with affix := "sāt"} = [word pressEnding .s] ∧
    run {pressRoot with affix := "san"} = [word pressRoot .s] ∧
    run {pressRoot with affix := "other"} = [word pressRoot .«ṣ»] ∧
    run {pressRoot with part := .copy} = [] := by decide

private def augmented : Focus :=
  {root := "siv",prep := .pari,left := [lit .p,lit .a,lit .r,lit .y],upasarga := true,
   gap := [(.augmentA,[lit .a])],remainder := [lit .i,lit .v],ending := [lit .a,lit .t]}

private def paryasisivat : Focus :=
  {augmented with
    gap := [(.augmentA,[lit .a]),(.copy,[lit .s,.simple .ii])],
    affix := "caṅ",substituted := true}

theorem competing_sources :
    run augmented = [word augmented .«ṣ»,word augmented .s] ∧
    run {augmented with affix := "caṅ"} = [word augmented .s] ∧
    run {augmented with governor := 2} = [] ∧
    run paryasisivat =
      [[lit .p,lit .a,lit .r,lit .y,lit .a,lit .s,.simple .ii,lit .«ṣ»,
        lit .i,lit .v,lit .a,lit .t]] ∧
    run {paryasisivat with substituted := false} = [] := by decide

/-- Structural overlap test at one and the same site. Both grants
are live. Only the preverb is defeated in caṅ. -/
theorem collision :
    let x : Focus := {paryasisivat with
      root := "stambh",left := [lit .i],
      remainder := [lit .t,lit .a,lit .bh]}
    regular x = true ∧ suffixS (origin x) = true ∧ exempt x = true ∧
    run x = [word x .«ṣ»] ∧ run {x with substituted := false} = [word x .s] := by decide

theorem r_blocks :
    let x : Focus := {usita with ending := [lit .r,lit .a]}
    let y : Focus :=
      {root := "sṛp",left := [.simple .ii],substituted := true,
       remainder := [lit .«ṛ»,lit .p]}
    run x = [word x .s] ∧ run y = [word y .s] ∧
    run {y with part := .copy} = [word y .s] ∧
    run {y with substituted := false} = [] := by decide

end Panini.Whole.SibilantExceptions
