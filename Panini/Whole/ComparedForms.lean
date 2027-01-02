import Panini.Certified.ComparisonSense
import Panini.Certified.Comparisons
import Panini.Certified.WordJoins
import Panini.Certified.EndingChanges
import Panini.Certified.Bases
import Panini.Certified.Adverbs
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges
import Panini.Whole.BirthPlace
import Panini.Whole.Occasion

/-!
# The ground of a designation and the form of its derivative

A nominal has a particular ground of use (pravṛttinimitta). The same
index controls censure, assessment and retrieval of a corresponding
masculine. Earlier properties and earlier genitive relations are stored
separately. Several intended descriptions of a bearer can be recorded
together. The inventory is for the derivative branch, before inflection.

For 5.3 we use the ordinary nominal construction and the enumerated
affix reading of 6.3.35. Resolve name and ordinal inhibition, then
the explicit reassertion before deśīyar. Bahuc precedes the host.
Strings for this computation are prepared SLP1, with technical keys in
IAST. We assume no independent short-vowel operation, other puṃvat
inhibitors, supplements or lexical overrides of praise. Absence of
a corresponding masculine in the analysed lexicon leaves the input
intact. No account of junction, accent or finite words is intended.

For 5.1 see the scope of the special grants below. Readings, lexical
examples and exclusions follow Certified.Comparisons, ComparisonSense
and WordJoins, especially the contrast of 5.3.53 and 54, the shared
ground in 5.3.47 and 6.3.35, and the extension by ca in 5.1.120.
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
-/

namespace Panini.Whole.ComparedForms
open Certified
open Batch.B112 (Piece)

structure Use where
  stem : String
  ground : Nat
  feminine : Bool := false
  ung : Bool := false
  name : Bool := false
  ordinal : Bool := false
  males : List (Nat × String) := []
  censured : List Nat := []
  assessments : List (Nat × Batch.B112.Reading) := []
  formerly : List Nat := []
  now : List Nat := []
  sourceCase : Batch.B084.Case := .nom
  priorOwners : List Nat := []
  owners : List Nat := []

inductive Mark where
  | pashap | carat | rupya | rupap | kalpap | deshya | deshiyar | bahuc
  deriving DecidableEq

def Mark.site : Mark → WordJoins.Site
  | .pashap => .affix "pāśap"
  | .carat => .affix "caraṭ"
  | .rupya => .affix "rūpya"
  | .rupap => .affix "rūpap"
  | .kalpap => .affix "kalpap"
  | .deshya => .affix "deśya"
  | .deshiyar => .affix "deśīyar"
  | .bahuc => .outside

def query (x : Use) (a : Mark) (s : String) : WordJoins.FQuery :=
  ⟨{form := x.stem, feminine := x.feminine, ung := x.ung, basis := x.ground,
    masculine := x.males, site := a.site},s⟩

def record (x : Use) (a : Mark) (s : String) : WordJoins.History :=
  {proposal := query x a s, name := x.name, ordinal := x.ordinal, out := x.stem}

def replace (x : Use) (a : Mark) (s : String) :=
  let q := query x a s
  WordJoins.masculine WordJoins.reaffirm q ||
    (WordJoins.masculine WordJoins.tas q &&
      !WordJoins.veto WordJoins.fixedUse (record x a s))

def Counterpart (x : Use) (a : Mark) (s : String) :=
  x.feminine ∧ x.ung = false ∧ (x.ground,s) ∈ x.males ∧
    (a = .deshiyar ∨ (a ≠ .rupya ∧ a ≠ .bahuc ∧ x.name = false ∧ x.ordinal = false))

private theorem listed (a : Mark) :
    (∃ k ∈ WordJoins.enumerated, a.site = .affix k) ↔ a ≠ .rupya ∧ a ≠ .bahuc := by
  cases a <;> simp [Mark.site,WordJoins.enumerated]

private theorem again (a : Mark) :
    (a.site = .member .karmadharaya ∨ a.site = .affix "jātīyar" ∨
      a.site = .affix "deśīyar") ↔ a = .deshiyar := by
  cases a <;> decide

theorem replace_iff (x : Use) (a : Mark) (s : String) :
    replace x a s ↔ Counterpart x a s := by
  have stop (h : WordJoins.Tas (query x a s)) :
      WordJoins.veto WordJoins.fixedUse (record x a s) = true ↔ x.name ∨ x.ordinal := by
    rw [WordJoins.exactFixedUse.iff_spec]
    exact and_iff_right ⟨.inr ⟨rfl,.inr (.inl h)⟩,rfl⟩
  have ordinary :
      (WordJoins.masculine WordJoins.tas (query x a s) &&
        !WordJoins.veto WordJoins.fixedUse (record x a s)) = true ↔
      WordJoins.Tas (query x a s) ∧ x.name = false ∧ x.ordinal = false := by
    rw [Bool.and_eq_true,WordJoins.exactTas.iff_spec]
    apply and_congr_right
    intro h
    rw [Bool.not_eq_true',← Bool.not_eq_true,stop h]
    simp [not_or]
  rw [replace,Bool.or_eq_true,ordinary,WordJoins.exactReaffirm.iff_spec]
  simp only [WordJoins.Reaffirm,WordJoins.Tas,WordJoins.Equivalent,query,again,listed,
    Counterpart,and_assoc,← and_or_left]

def stems (x : Use) (a : Mark) :=
  let ys := (x.males.map Prod.snd).filter (replace x a)
  if ys.isEmpty then [x.stem] else ys

def Prepared (x : Use) (a : Mark) (s : String) :=
  Counterpart x a s ∨ ((¬ ∃ t, Counterpart x a t) ∧ s = x.stem)

theorem stems_iff (x : Use) (a : Mark) (s : String) :
    s ∈ stems x a ↔ Prepared x a s := by
  let ys := (x.males.map Prod.snd).filter (replace x a)
  have k (t : String) : t ∈ ys ↔ Counterpart x a t := by
    rw [List.mem_filter,replace_iff]
    exact and_iff_right_of_imp fun c => List.mem_map.mpr ⟨_,c.2.2.1,rfl⟩
  change s ∈ (if ys.isEmpty then [x.stem] else ys) ↔ _
  simp only [Prepared,← k]
  cases ys with
  | nil => simp
  | cons t ts =>
    have yes : ∃ u, u ∈ t :: ts := ⟨_,List.mem_cons_self⟩
    simp [yes]

def past (x : Use) : Comparisons.History := ⟨.property,x.ground,x.formerly,x.now⟩

def ownership (x : Use) : Comparisons.History :=
  ⟨.relation x.sourceCase,x.ground,x.priorOwners,x.owners⟩

def Former (x : Use) := x.ground ∈ x.formerly ∧ x.ground ∉ x.now
def PreviousOwner (x : Use) :=
  x.sourceCase = .gen ∧ x.ground ∈ x.priorOwners ∧ x.ground ∉ x.owners

def assessment (x : Use) (s : String) (r : Batch.B112.Reading) : Comparisons.Description :=
  ⟨some .sup,if x.assessments.contains (x.ground,r) then some r else none,s⟩

/-- Query the postposed options under 67. Only the additional
preposed option is taken from the extended set under 68. -/
def permits (x : Use) (s : String) (a : Mark) : Bool :=
  let approx := assessment x s .slightShortfall
  let post (p : Piece) := Comparisons.test (Comparisons.describe .approximate)
    ⟨approx,(p,p.attach s)⟩
  match a with
  | .pashap => Comparisons.test Comparisons.poorExample
      ⟨⟨some x.ground,x.censured⟩,.pashap⟩
  | .carat =>
    Comparisons.test (Comparisons.former false) ⟨past x,(x.ground,.carat)⟩ ||
    Comparisons.test (Comparisons.former true) ⟨ownership x,(x.ground,.carat)⟩
  | .rupya => Comparisons.test (Comparisons.former true) ⟨ownership x,(x.ground,.rupya)⟩
  | .rupap => Comparisons.test Comparisons.praise
      ⟨assessment x s .praise,((.rupap,Piece.rupap.attach s),.regular)⟩
  | .kalpap => post .kalpap
  | .deshya => post .deshya
  | .deshiyar => post .deshiyar
  | .bahuc => Comparisons.test (Comparisons.describe .prefixal)
      ⟨approx,(.bahuc,Piece.bahuc.attach s)⟩

def Licence (x : Use) : Mark → Prop
  | .pashap => x.ground ∈ x.censured
  | .carat => Former x ∨ PreviousOwner x
  | .rupya => PreviousOwner x
  | .rupap => (x.ground,.praise) ∈ x.assessments
  | .kalpap | .deshya | .deshiyar | .bahuc => (x.ground,.slightShortfall) ∈ x.assessments

theorem permits_iff (x : Use) (s : String) (a : Mark) :
    permits x s a ↔ Licence x a := by
  cases a <;> simp only [permits,Bool.or_eq_true,Comparisons.exactPashap.iff_spec,
    Comparisons.exactFormerProperty.iff_spec,Comparisons.exactFormerRelation.iff_spec,
    Comparisons.exactRupap.iff_spec,Comparisons.exactApproximation.iff_spec,
    Comparisons.exactBahuc.iff_spec] <;>
    simp [Licence,Comparisons.yapya,Comparisons.previous,Former,PreviousOwner,past,
      ownership,Comparisons.excellence,Comparisons.reading,Comparisons.ordinaryHost,
      Comparisons.approximation,assessment,Piece.attach]

def marks : List Mark := [.pashap,.carat,.rupya,.rupap,.kalpap,.deshya,.deshiyar,.bahuc]

def describe (x : Use) := marks.flatMap fun a =>
  ((stems x a).filter fun s => permits x s a).map (a,·)

-- connects: Panini.Certified.Comparisons | Panini.Certified.WordJoins | describe_iff | A former genitive gives two affixes with different masculine treatment, while deśīyar can reverse the inhibition on a name.
theorem describe_iff (x : Use) (a : Mark) (s : String) :
    (a,s) ∈ describe x ↔ Licence x a ∧ Prepared x a s := by
  have has : a ∈ marks := by cases a <;> decide
  simp only [describe,List.mem_flatMap,List.mem_map,List.mem_filter,permits_iff,
    stems_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨k,h⟩,rfl,rfl⟩
    exact ⟨h,k⟩
  · exact fun ⟨h,k⟩ => ⟨a,has,s,⟨k,h⟩,rfl,rfl⟩

def sharp : Use :=
  {stem := "pawvI", ground := 2, feminine := true, males := [(1,"anya"),(2,"pawu")],
   censured := [1,2], assessments := [(2,.slightShortfall)]}

example : describe sharp = [(.pashap,"pawu"),(.kalpap,"pawu"),(.deshya,"pawu"),
    (.deshiyar,"pawu"),(.bahuc,"pawvI")] := by decide

example : describe {sharp with censured := [1],assessments := [(1,.praise)]} = [] := by decide

example : describe {sharp with
    stem := "dattA", name := true, males := [(2,"datta")],
    censured := []} = [(.kalpap,"dattA"),(.deshya,"dattA"),
      (.deshiyar,"datta"),(.bahuc,"dattA")] := by decide

example : describe {sharp with
      censured := [], assessments := [(2,.praise)],
      formerly := [2], now := [2], sourceCase := .gen, priorOwners := [2]} =
    [(.carat,"pawu"),(.rupya,"pawvI"),(.rupap,"pawu")] := by decide

/-!
## State, associated activity and comparison of actions

Here use a single IAST key and case for the source. The model and
the target in an instrumental comparison must both be activities.
Genitive activity instead describes the source's practice. Its special
grant can accompany the ordinary pair. Only yat receives the shortened
stena base. Keep independent lexical, prosodic and social grounds for
vuñ, offering the affix once even on overlap.

This is a projection to 5.1.115, ordinary tva and tal and the special
proposals of 125–127, 129–130 and 132–134. As in B101, compare local
grants before competition among distinct specials. In uses with a
single special this also computes its coexistence with the ordinary
pair. Exclude priestly offices and the grants of 4.1.87. Input rivals
are discarded. The negative compound test and the withdrawals of
the pair are independent. The next step computes the *exposed suffix*
in SLP1 and the proposal of bha, before changing the adjoining vowel.
Marker analysis, including the nasal glide of vuñ, is given.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
-/

open ComparisonSense
open Batch.B101 (Affix)

structure Source where
  noun : Abstract
  model : Node := .entity 0
  target : Node := .entity 1
  links : List (Edge × Node × Node) := []

def Source.scene (x : Source) : Reading :=
  {word := x.noun.word, support := .nominal x.noun.role, model := x.model,
   target := x.target, relations := x.links}

def ActionComparison (x : Source) :=
  x.noun.role = .instr ∧ (.tulya,x.target,x.model) ∈ x.links ∧
    Action x.model ∧ Action x.target

def Vun (x : Abstract) :=
  (x.soundsRev[1]? = some "y" ∧
    ∃ u v l, x.syllablesRev = u :: .heavy :: v :: l) ∨
  (x.formation = .dvandva ∨ x.word ∈ attractive) ∨
  ((x.social = .gotra ∨ x.social = .carana) ∧
    (x.occasion = .boast ∨ x.occasion = .disparage ∨
     x.occasion = .attain ∨ x.occasion = .understand))

def Special (x : Abstract) (a : Affix) :=
  Scope x ∧
   ((x.word = "stena" ∧ a = .yat) ∨
    (x.word = "sakhi" ∧ a = .ya) ∨
    ((x.word = "kapi" ∨ x.word = "jñāti") ∧ a = .dhak) ∨
    ((x.livingKind ∨ x.age ∨ x.word ∈ songList ∨
       (x.word = "subhaga" ∧ x.mantra)) ∧ a = .anj) ∨
    ((x.ending = some "hāyana" ∨ (.yuvadi ∈ x.lists ∧
      ((x.word ≠ "puruṣa" ∧ x.word ≠ "hṛdaya") ∨ x.inCompound = false))) ∧ a = .an) ∨
    (Vun x ∧ a = .vun))

def rivals (x : Abstract) :=
  give (run theft ⟨x,(x.word.dropRight 2,.yat)⟩) [Affix.yat] ++
  give (run (assign (fun t => t.word == "sakhi") .ya) ⟨x,.ya⟩) [.ya] ++
  give (run kin ⟨x,.dhak⟩) [.dhak] ++ give (run species ⟨x,.anj⟩) [.anj] ++
  give (run years ⟨x,.an⟩) [.an] ++
  give (run yHeavy ⟨x,.vun⟩ || run joint ⟨x,.vun⟩ || run social ⟨x,.vun⟩) [.vun]

theorem rivals_iff (x : Abstract) (a : Affix) :
    a ∈ rivals x ↔ Special x a := by
  have theftCut : run theft ⟨x,(x.word.dropRight 2,.yat)⟩ ↔
      Scope x ∧ x.word = "stena" := by
    rw [exactStena.iff_spec]
    by_cases h : x.word = "stena" <;> simp [theftSpec,h,
      show "stena".dropRight 2 = "ste" by decide]
  have vu : (run yHeavy ⟨x,.vun⟩ || run joint ⟨x,.vun⟩ || run social ⟨x,.vun⟩) ↔
      Scope x ∧ Vun x := by
    simp only [Bool.or_eq_true,exactHeavy.iff_spec,exactJoint.iff_spec,exactSocial.iff_spec,
      yHeavySpec,jointSpec,socialSpec,Vun,and_true,← and_or_left,or_assoc]
  simp only [rivals,List.mem_append,give_iff,List.mem_singleton,vu,theftCut,
    exactFriend.iff_spec,exactKin.iff_spec,exactSpecies.iff_spec,exactYears.iff_spec,
    friendSpec,kinSpec,speciesSpec,yearsSpec,and_true,and_assoc,← and_or_left,or_assoc,
    Special]

def grants (x : Source) (a : Affix) : Bool :=
  run tulya ⟨x.scene,(x.noun.word,a)⟩ ||
    (!x.noun.priestlyOffice &&
      run coexist ⟨{x.noun with rivals := rivals x.noun},.ordinary a⟩)

def Grant (x : Source) (a : Affix) :=
  (ActionComparison x ∧ a = .vati) ∨
    (x.noun.priestlyOffice = false ∧ Both x.noun ∧
      ((OpenPair x.noun ∧ (a = .tva ∨ a = .tal)) ∨ Special x.noun a))

private theorem distinctive (x : Abstract) (a : Affix) (h : Special x a) :
    a ≠ .tva ∧ a ≠ .tal := by
  rcases h.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem grants_iff (x : Source) (a : Affix) : grants x a ↔ Grant x a := by
  rw [grants,Bool.or_eq_true,exactAction.iff_spec,Bool.and_eq_true,
    exactCoexist.iff_spec,Bool.not_eq_true']
  apply or_congr
  · simp [tulyaSpec,Source.scene,ActionComparison,Linked,and_assoc]
  apply and_congr_right
  intro h
  simp only [coexistSpec,h,true_or,true_and,Concurrent.ordinary.injEq,
    reduceCtorEq,and_false,or_false,rivals_iff]
  change Both x.noun ∧ _ ↔ _
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨b,k,_,_,rfl⟩
    exact k
  · intro k
    exact ⟨a,k,(distinctive _ _ k).1,(distinctive _ _ k).2,rfl⟩

/-- Markerless bodies. Only the retained ḍha or a nasal glide can
trigger the two expansions in this inventory. -/
def raw : Affix → List Char
  | .vati => ['v','a','t']
  | .tva => ['t','v','a']
  | .tal => ['t','a']
  | .yat | .ya => ['y','a']
  | .dhak => ['Q','a']
  | .anj | .an => ['a']
  | .vun => ['v','u']
  | _ => []

def expose (a : Affix) :=
  let b := raw a
  let ey := 'e' :: 'y' :: b.tail
  if EndingChanges.glideRun ⟨.otherAffix,b,if a == .vun then [0] else [],['a','k','a']⟩
    then ['a','k','a']
  else if EndingChanges.initialRun ⟨.otherAffix,b,[],ey⟩ then ey
  else b

def Exposed : Affix → List Char
  | .dhak => ['e','y','a']
  | .vun => ['a','k','a']
  | a => raw a

theorem expose_eq (a : Affix) : expose a = Exposed a := by
  cases a <;>
    simp [expose,raw,Exposed,EndingChanges.exactYuVu.iff_spec,EndingChanges.YuVu,
      EndingChanges.exactInitial.iff_spec,EndingChanges.InitialChange,exists_or]

def contact (b : List Char) : Bool :=
  let onset : Sound := match b.head? with
    | some 'a' => .a
    | some 'e' => .e
    | some 'y' => .y
    | some 'v' => .v
    | _ => .t
  Bases.classify Bases.bha ⟨[],some {
    family := .afterSupThroughKap (String.mk b), onset := onset},.bha⟩

def HasBha (a : Affix) :=
  a = .yat ∨ a = .ya ∨ a = .dhak ∨ a = .anj ∨ a = .an ∨ a = .vun

theorem contact_iff (a : Affix) : contact (expose a) ↔ HasBha a := by
  rw [expose_eq,contact,Bases.exactBha.iff_spec]
  simp only [Bases.bhaSpec,Option.some.injEq,exists_eq_left']
  cases a <;> simp [Exposed,raw,Bases.normal,HasBha] <;> decide

def inventory : List Affix := [.vati,.tva,.tal,.yat,.ya,.dhak,.anj,.an,.vun]

def realization (x : Source) (a : Affix) :=
  let body := expose a
  (if a == .yat then x.noun.word.dropRight 2 else x.noun.word,body,contact body)

def results (x : Source) :=
  (inventory.filter (grants x)).map fun a => (a,realization x a)

def Realizes (x : Source) (a : Affix) (s : String) (b : List Char) (bha : Bool) :=
  Grant x a ∧ s = (if a = .yat then "ste" else x.noun.word) ∧ b = Exposed a ∧
    (bha = true ↔ HasBha a)

private theorem available (x : Source) (a : Affix) (h : Grant x a) :
    a ∈ inventory ∧ (a = .yat → x.noun.word = "stena") := by
  rcases h with ⟨_,rfl⟩|⟨_,_,⟨_,rfl|rfl⟩|⟨_,k⟩⟩
  all_goals try simp [inventory]
  rcases k with ⟨e,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;>
    simp_all [inventory]

-- connects: Panini.Certified.ComparisonSense | Panini.Certified.EndingChanges | results_iff | The three grounds of vuñ feed nasal vu to aka, while kinship gives ḍha to eya and only the stena grant changes its base.
-- connects: Panini.Certified.EndingChanges | Panini.Certified.Bases | results_iff | A surviving v of vati and a substituted vu produce different eligibility for bha.
theorem results_iff (x : Source) (a : Affix) (s : String) (b : List Char) (bha : Bool) :
    (a,s,b,bha) ∈ results x ↔ Realizes x a s b bha := by
  simp only [results,List.mem_map,List.mem_filter,Prod.mk.injEq,grants_iff,Realizes]
  have eq (h : Grant x a) :
      realization x a = (s,b,bha) ↔
      s = (if a = .yat then "ste" else x.noun.word) ∧ b = Exposed a ∧
        (bha = true ↔ HasBha a) := by
    have cut : (if a == .yat then x.noun.word.dropRight 2 else x.noun.word) =
        (if a = .yat then "ste" else x.noun.word) := by
      by_cases k : a = .yat
      · simp [k,(available _ _ h).2 k,show "stena".dropRight 2 = "ste" by decide]
      · simp [k]
    simp only [realization,cut,Prod.mk.injEq,← contact_iff,← expose_eq]
    rw [eq_comm (a := s),eq_comm (a := b)]
    cases contact (expose a) <;> cases bha <;> simp
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,e⟩
    exact ⟨h,(eq h).mp e⟩
  · exact fun ⟨h,e⟩ => ⟨a,⟨(available _ _ h).1,h⟩,rfl,(eq h).mpr e⟩

/-- The only changed support goes with yat, even alongside both defaults. -/
theorem changed_support (x : Source) (a : Affix) (s : String) (b : List Char)
    (bha : Bool) (different : s ≠ x.noun.word) :
    (a,s,b,bha) ∈ results x ↔
      x.noun.priestlyOffice = false ∧ Scope x.noun ∧ x.noun.word = "stena" ∧
      a = .yat ∧ s = "ste" ∧ b = ['y','a'] ∧ bha = true := by
  rw [results_iff]
  constructor
  · rintro ⟨g,rfl,rfl,t⟩
    by_cases h : a = .yat
    · have e := (available _ _ g).2 h
      subst a
      rcases g with ⟨_,bad⟩|⟨f,_,⟨_,bad⟩|k⟩
      · cases bad
      · simp at bad
      · exact ⟨f,k.1,e,rfl,rfl,rfl,t.mpr (.inl rfl)⟩
    · simp [h] at different
  · rintro ⟨f,k,e,rfl,rfl,rfl,rfl⟩
    exact ⟨.inr ⟨f,k.1,.inr ⟨k,.inl ⟨e,rfl⟩⟩⟩,rfl,rfl,iff_of_true rfl (.inl rfl)⟩

def names (a : Abstract) : Source := ⟨a,.entity 0,.entity 1,[]⟩

example : results (names {word := "stena", reading := .activity}) =
    [(.tva,"stena",['t','v','a'],false),(.tal,"stena",['t','a'],false),
     (.yat,"ste",['y','a'],true)] := by decide

example : results (names {word := "kapi"}) =
    [(.tva,"kapi",['t','v','a'],false),(.tal,"kapi",['t','a'],false),
     (.dhak,"kapi",['e','y','a'],true)] := by decide

example : results (names lovely) =
    [(.tva,"ramaṇīya",['t','v','a'],false),(.tal,"ramaṇīya",['t','a'],false),
     (.vun,"ramaṇīya",['a','k','a'],true)] := by decide

example : results (names {word := "kamaṇḍalu", lists := [.yuvadi]}) =
    [(.an,"kamaṇḍalu",['a'],true)] := by decide

def study : Source :=
  ⟨{word := "brāhmaṇa", role := .instr, reading := .activity},.act 1,.act 2,
    [(.tulya,.act 2,.act 1)]⟩

example : results study = [(.vati,"brāhmaṇa",['v','a','t'],false)] ∧
    results {study with target := .quality 2, links := [(.tulya,.quality 2,.act 1)]} = [] ∧
    results {study with links := [(.tulya,.act 1,.act 2)]} = [] := by exact ⟨rfl,rfl,rfl⟩

/-!
## Where the ika body came from

Use the earlier resolved time proposals of BirthPlace on independent
tatra-bhava analyses, in its ordinary temporal inventory. Keep just the
marked affix in 5.1.96. This admits the night alternatives as well as
the displacement of seasonal aṇ by eṇya. The target can be a numeral
compound, and its *own* terminal luk prevents borrowing via the last
member. Ritual name and endpoint analyses are supplied independently.
For 5.1.114 the endpoints concern this very bearer. They need not
be present for the sacrifice readings. As in Whole.Occasion, show
only the local exposed body, excluding affixal is/us triggers of 7.3.51.
The two origins of ika must remain distinguishable by their support.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.114.htm
-/

inductive TimeAffix where
  | than | an | enya | ikat
  deriving DecidableEq

def priorOptions : List (OriginSense.Mark × String) :=
  [(.«ṭhañ»,"ṭhañ"),(.«aṇ»,"aṇ"),(.«eṇya»,"eṇya")]

def precedents (f : OriginSense.Frame) :=
  give (OriginSense.clock f && f.relation == .remaining .loc)
    ((priorOptions.filter fun p => (BirthPlace.inherited f).contains p.1).map
      fun p => (f.stem,p.2))

def Precedent (f : OriginSense.Frame) (w a : String) :=
  OriginSense.TimeSource f ∧ f.relation = .remaining .loc ∧ w = f.stem ∧
    ((a = "ṭhañ" ∧ BirthPlace.Prior f .«ṭhañ») ∨ (a = "aṇ" ∧ BirthPlace.Prior f .«aṇ») ∨
      (a = "eṇya" ∧ BirthPlace.Prior f .«eṇya»))

theorem precedents_iff (f : OriginSense.Frame) (w a : String) :
    (w,a) ∈ precedents f ↔ Precedent f w a := by
  simp only [precedents,give_iff,Bool.and_eq_true,OriginSense.clock_iff,beq_iff_eq,
    List.mem_map,List.mem_filter,List.contains_iff_mem,BirthPlace.inherited_iff,
    priorOptions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,Precedent]
  constructor
  · rintro ⟨⟨t,h⟩,_,⟨rfl|rfl|rfl,k⟩,rfl,rfl⟩
    · exact ⟨t,h,rfl,.inl ⟨rfl,k⟩⟩
    · exact ⟨t,h,rfl,.inr (.inl ⟨rfl,k⟩)⟩
    · exact ⟨t,h,rfl,.inr (.inr ⟨rfl,k⟩)⟩
  · rintro ⟨t,h,rfl,⟨rfl,k⟩|⟨rfl,k⟩|⟨rfl,k⟩⟩
    · exact ⟨⟨t,h⟩,_,⟨.inl rfl,k⟩,rfl,rfl⟩
    · exact ⟨⟨t,h⟩,_,⟨.inr (.inl rfl),k⟩,rfl,rfl⟩
    · exact ⟨⟨t,h⟩,_,⟨.inr (.inr rfl),k⟩,rfl,rfl⟩

structure TimeUse where
  word : String
  role : Batch.B101.Case
  sense : Sense := .other
  ritual : Bool := false
  time : Bool := false
  finalMember : Option String := none
  baseLuk : Bool := false
  frames : List OriginSense.Frame := []
  life : Option (Nat × Nat) := none

def payment (x : TimeUse) : Clause :=
  {word := x.word, role := match x.role with
      | .gen => .genitive
      | .loc => .locative
      | _ => .other
   meaning := x.sense, ritualName := x.ritual, temporal := x.time,
   numeralFinalTime := x.finalMember, baseEndsInLuk := x.baseLuk,
   bhava := x.frames.flatMap precedents}

def Direct (x : TimeUse) (a : String) :=
  x.role = .gen ∧ x.sense = .fee ∧ x.ritual ∧ a = "ṭhañ"

def Borrowed (x : TimeUse) (a : String) :=
  x.role = .loc ∧
    (((x.sense = .given ∨ x.sense = .obligation) ∧
      ∃ w, (∃ f ∈ x.frames, Precedent f w a) ∧
        ((x.time ∧ w = x.word) ∨ (x.baseLuk = false ∧ x.finalMember = some w))) ∨
      (x.ritual ∧ x.sense = .given ∧ a = "ṭhañ"))

def payments (x : TimeUse) (a : String) :=
  run bill ⟨payment x,a⟩ || run transfer ⟨payment x,a⟩

theorem payments_iff (x : TimeUse) (a : String) :
    payments x a ↔ Direct x a ∨ Borrowed x a := by
  rw [payments,Bool.or_eq_true,exactFee.iff_spec,exactTransfer.iff_spec]
  cases e : x.role <;>
    simp [Direct,Borrowed,billSpec,transferSpec,payment,Event,e,List.mem_flatMap,precedents_iff]

def moment (x : TimeUse) :=
  x.life.any fun t =>
    run instant ⟨⟨x.word,x.role,t.1,t.2⟩,.replaceAndAttach "ākāla" .ikat⟩

def EntireLife (x : TimeUse) :=
  ∃ i j, x.life = some (i,j) ∧ x.word = "samānakāla" ∧ x.role = .gen ∧
    i < j ∧ ¬∃ k, i < k ∧ k < j

theorem moment_iff (x : TimeUse) : moment x ↔ EntireLife x := by
  cases h : x.life with
  | none => simp [moment,h,EntireLife]
  | some p =>
    rcases p with ⟨i,j⟩
    simp only [moment,h,Option.any,exactInstant.iff_spec]
    simp [instantSpec,EntireLife,h,and_assoc]

def availableTime (x : TimeUse) : TimeAffix → Bool
  | .ikat => moment x
  | .than => payments x "ṭhañ"
  | .an => payments x "aṇ"
  | .enya => payments x "eṇya"

def AllowedTime (x : TimeUse) : TimeAffix → Prop
  | .ikat => EntireLife x
  | .than => Direct x "ṭhañ" ∨ Borrowed x "ṭhañ"
  | .an => Borrowed x "aṇ"
  | .enya => Borrowed x "eṇya"

def timeBody (x : TimeUse) : TimeAffix → List Char
  | .ikat => Occasion.expose (Occasion.finalKey "ākāla") .ikat
  | .than => Occasion.expose (Occasion.finalKey x.word) .than
  | .an => ['a']
  | .enya => ['e','R','y','a']

def TimeBody (x : TimeUse) (b : List Char) : TimeAffix → Prop
  | .ikat => b = ['i','k','a']
  | .than => (Occasion.Short (Occasion.finalKey x.word) ∧ b = ['k','a']) ∨
      (¬ Occasion.Short (Occasion.finalKey x.word) ∧ b = ['i','k','a'])
  | .an => b = ['a']
  | .enya => b = ['e','R','y','a']

def timeForms (x : TimeUse) :=
  ([TimeAffix.than,.an,.enya,.ikat].filter (availableTime x)).map fun a =>
    (a,if a == .ikat then "ākāla" else x.word,timeBody x a)

-- connects: Panini.Certified.OriginSense | Panini.Certified.ComparisonSense | timeForms_iff | A connected temporal precedent transfers its surviving suffix alone, with the prior luk veto confined to final-member borrowing.
theorem timeForms_iff (x : TimeUse) (a : TimeAffix) (w : String) (b : List Char) :
    (a,w,b) ∈ timeForms x ↔ AllowedTime x a ∧
      w = (if a = .ikat then "ākāla" else x.word) ∧ TimeBody x b a := by
  have valid : availableTime x a ↔ AllowedTime x a := by
    cases a <;> simp [availableTime,AllowedTime,payments_iff,moment_iff,Direct]
  have body : b = timeBody x a ↔ TimeBody x b a := by
    cases a <;> simp [timeBody,TimeBody,Occasion.expose_iff,Occasion.Body]
  have has : a ∈ [TimeAffix.than,.an,.enya,.ikat] := by cases a <;> decide
  simp only [timeForms,List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,rfl,rfl⟩
    exact ⟨valid.mp h,rfl,body.mp rfl⟩
  · exact fun ⟨h,e,k⟩ => ⟨a,⟨has,valid.mpr h⟩,rfl,e.symm,(body.mpr k).symm⟩

def duty (w : String) (k : OriginSense.TimeKind) : TimeUse :=
  {word := w, role := .loc, sense := .obligation, time := true,
   frames := [{stem := w, time := k, relation := .remaining .loc}]}

example : timeForms (duty "prāvṛṣ" .season) = [(.enya,"prāvṛṣ",['e','R','y','a'])] ∧
    timeForms (duty "niśā" .direct) =
      [(.than,"niśā",['i','k','a']),(.an,"niśā",['a'])] := by decide

def compound : TimeUse :=
  {duty "māsa" .direct with word := "dvimāsa", time := false, finalMember := some "māsa"}

example : timeForms compound = [(.than,"dvimāsa",['i','k','a'])] ∧
    timeForms {compound with baseLuk := true} = [] ∧
    timeForms {compound with frames := [{
      stem := "māsa", time := .direct, relation := .remaining .loc, links := []}]} = [] :=
  by decide

example : timeForms {word := "agniṣṭoma",role := .gen,sense := .fee,ritual := true} =
    [(.than,"agniṣṭoma",['i','k','a'])] ∧
    timeForms {word := "samānakāla",role := .gen,life := some (5,6)} =
      [(.ikat,"ākāla",['i','k','a'])] ∧
    timeForms {word := "samānakāla",role := .gen,life := some (5,7)} = [] := by decide

/-!
## Which alternative can remove the next sup?

At the upper boundary of the adverbial series compare directional
avara with descriptive readings on the same nominal. Generate both
5.3.29 choices, then use 5.3.41 on just the surviving astāti. Asi has
only the short base. Also distinguish the two lost extensions of
unassisted eka from loss of a *following* sup. As in Whole.Shares the
status test inspects the issuer, even when the affix is now invisible.

The directional branches retain the local IAST words (underlying s,
t). On the nominal branches the string remains the prepared SLP1
support, and the trace gives the instruction for its affix. Only
2.4.82 is considered at this external boundary.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.52.htm
-/

abbrev Sup := RootChanges.GrCase × RootChanges.Number

structure Boundary where
  use : Use
  primary : Bool := false
  sense : Batch.B110.Sense := .other
  group : Batch.B111.EkaUse := .numeral
  prior : List Certified.Interpretation.Layer := []
  nextSup : Sup := (.first,.sg)

inductive Path where
  | atasuc | asi | astati
  | eka (p : Batch.B111.Plan)
  | description (a : Mark)
  deriving DecidableEq

def orientation (x : Boundary) : Comparisons.Orientation :=
  ⟨some .avara,x.use.sourceCase,x.sense⟩

def situation (x : Boundary) : Adverbs.Bearing :=
  ⟨.avara,x.use.sourceCase,x.sense,none,.ordinary⟩

def directions (x : Boundary) : List (Path × String) :=
  let offers := Adverbs.changeEnding true (situation x)
  give (x.primary && x.use.stem == "avara") (
    give (offers.contains .atasuc) [(.atasuc,"avaratas")] ++
    give (offers.contains .astaati)
      ((Comparisons.inAstati true (orientation x,.astaati)).map (.astati,·)) ++
    ((Comparisons.asi (orientation x)).map fun p => (.asi,p.2)))

def Direction (x : Boundary) (p : Path) (w : String) :=
  (x.primary ∧ x.use.stem = "avara") ∧
  Comparisons.context (orientation x) ∧
    ((p = .atasuc ∧ w = "avaratas") ∨
     (p = .astati ∧ (w = "avastāt" ∨ w = "avarastāt")) ∨
     (p = .asi ∧ w = "avas"))

theorem directions_iff (x : Boundary) (p : Path) (w : String) :
    (p,w) ∈ directions x ↔ Direction x p w := by
  have opts (a : Batch.B110.Ending) :
      a ∈ Adverbs.changeEnding true (situation x) ↔
      Comparisons.context (orientation x) ∧ (a = .atasuc ∨ a = .astaati) := by
    rw [← Adverbs.test_iff _ ⟨situation x,a⟩,Adverbs.exactParaAvara.iff_spec]
    simp [Adverbs.optionalAtasuc,Adverbs.field,situation,Comparisons.context,orientation]
  have forms (s : String) :
      s ∈ Comparisons.inAstati true (orientation x,.astaati) ↔
        Comparisons.context (orientation x) ∧ (s = "avastāt" ∨ s = "avarastāt") := by
    rw [← Comparisons.test_iff (Comparisons.inAstati true) ⟨(orientation x,.astaati),s⟩,
      Comparisons.exactAvara.iff_spec]
    simp [Comparisons.avaraReading,orientation]
  have short (y : Batch.B110.Ending × String) :
      y ∈ Comparisons.asi (orientation x) ↔
        Comparisons.context (orientation x) ∧ y = (.asi,"avas") := by
    rw [← Comparisons.test_iff _ ⟨orientation x,y⟩,Comparisons.exactAsi.iff_spec]
    simp [Comparisons.asiReading,orientation]
  simp only [directions,give_iff,List.mem_append,List.mem_map,List.contains_iff_mem,
    opts,forms,short]
  by_cases h : Comparisons.context (orientation x) <;>
    simp [h,Direction,or_assoc,and_assoc,eq_comm (a := p),eq_comm (a := w)]
  simp [and_or_left,or_assoc]

def party (x : Boundary) : List (Path × String) :=
  (Comparisons.alone (if x.use.stem == "eka" then .eka else .nonNumeral,x.group)).map
    fun plan => (.eka plan,x.use.stem)

def Party (x : Boundary) (p : Path) (w : String) :=
  x.use.stem = "eka" ∧ Comparisons.unassisted x.group ∧ w = x.use.stem ∧
    (p = .eka (.attach .akinic) ∨ p = .eka (.attach .kan) ∨
     p = .eka (.luk .akinic) ∨ p = .eka (.luk .kan))

theorem party_iff (x : Boundary) (p : Path) (w : String) :
    (p,w) ∈ party x ↔ Party x p w := by
  have rule (k : Comparisons.CountWord) (e : Batch.B111.Plan) :
      e ∈ Comparisons.alone (k,x.group) ↔ Comparisons.aloneReading ⟨(k,x.group),e⟩ :=
    (Comparisons.test_iff _ ⟨(k,x.group),e⟩).symm.trans (Comparisons.exactAlone.iff_spec _)
  by_cases h : x.use.stem = "eka" <;>
    simp [party,h,rule,Comparisons.aloneReading,Party,exists_and_left,
      or_and_right,exists_or,and_assoc,eq_comm (a := p),eq_comm (a := w)]
  intro _
  by_cases z : "eka" = w <;> simp [z]

def paths (x : Boundary) := directions x ++ party x ++
  (describe x.use).map fun d => (Path.description d.1,d.2)

def issuer : Path → Nat
  | .atasuc => 29
  | .asi => 39
  | .astati => 27
  | .eka (.attach .kan) | .eka (.luk .kan) => 51
  | .eka _ => 52
  | .description .pashap => 47
  | .description .carat => 53
  | .description .rupya => 54
  | .description .rupap => 66
  | .description .bahuc => 68
  | .description _ => 67

def ending (x : Boundary) (p : Path) : Option Sup :=
  let history := x.prior ++ [.taddhita ⟨5,3,issuer p⟩]
  let h := if Certified.Interpretation.classify history then
    RootChanges.Host.otherAvyaya else .other
  if RootChanges.avyayaBase ⟨h,false,.sup x.nextSup.1 x.nextSup.2,.luk⟩ then none
  else some x.nextSup

def Declines : Path → Bool
  | .description _ | .eka _ => true
  | _ => false

theorem ending_eq (x : Boundary) (p : Path) :
    ending x p = if Declines p then some x.nextSup else none := by
  have flag : Certified.Interpretation.classify (x.prior ++ [.taddhita ⟨5,3,issuer p⟩])
      = true ↔ Declines p = false := by
    rw [Certified.Interpretation.exactIndeclinable.iff_spec]
    have prior (r : Catalog.Ref) :
        Certified.Interpretation.adverb (x.prior ++ [.taddhita r]) ↔
          Certified.Interpretation.listed r := by
      constructor
      · rintro ⟨_,s,e,k⟩
        have eq : r = s := by simpa using congrArg List.getLast? e
        exact eq.symm ▸ k
      · exact fun h => ⟨x.prior,r,rfl,h⟩
    rw [prior]
    cases p with
    | eka e => cases e with
      | attach a | luk a => cases a <;> simp [Certified.Interpretation.listed,issuer,Declines]
    | description a => cases a <;> simp [Certified.Interpretation.listed,issuer,Declines]
    | _ => simp [Certified.Interpretation.listed,issuer,Declines]
  let history := x.prior ++ [Certified.Interpretation.Layer.taddhita ⟨5,3,issuer p⟩]
  let host := if Certified.Interpretation.classify history then
    RootChanges.Host.otherAvyaya else .other
  let loses := RootChanges.avyayaBase ⟨host,false,.sup x.nextSup.1 x.nextSup.2,.luk⟩
  have loss : loses = true ↔ Declines p = false := by
    simp only [loses,RootChanges.exactAvyaya.iff_spec,RootChanges.avyayaSpec,host,history,flag]
    cases Declines p <;> simp
  change (if loses then none else some x.nextSup) = _
  cases h : loses <;> cases e : Declines p <;> simp [h,e] at loss ⊢

def conclude (x : Boundary) := (paths x).map fun d => (d.1,d.2,ending x d.1)

-- connects: Panini.Certified.Adverbs | Panini.Certified.Comparisons | conclude_iff | Only astāti retained on primary avara can have both bases and only directional derivatives lose the external sup here.
theorem conclude_iff (x : Boundary) (p : Path) (w : String) (u : Option Sup) :
    (p,w,u) ∈ conclude x ↔
      (Direction x p w ∧ u = none) ∨
      ((Party x p w ∨ ∃ a, p = .description a ∧ Licence x.use a ∧ Prepared x.use a w) ∧
        u = some x.nextSup) := by
  have lifted :
      (p,w) ∈ paths x ↔ Direction x p w ∨ Party x p w ∨
        ∃ a, p = .description a ∧ Licence x.use a ∧ Prepared x.use a w := by
    simp [paths,directions_iff,party_iff,List.mem_map,Prod.exists,describe_iff,
      or_assoc,eq_comm (a := p),and_assoc,and_left_comm,and_comm]
  have clause :
      (p,w,u) ∈ conclude x ↔ (p,w) ∈ paths x ∧ u = ending x p := by
    simp only [conclude,List.mem_map,Prod.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,h,rfl,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · exact fun ⟨h,e⟩ => ⟨_,_,h,rfl,rfl,e.symm⟩
  rw [clause,lifted,ending_eq]
  have d (h : Direction x p w) : Declines p = false := by
    rcases h.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have k (h : Party x p w ∨ ∃ a, p = .description a ∧ Licence x.use a ∧ Prepared x.use a w) :
      Declines p = true := by
    rcases h with h|⟨_,rfl,_⟩
    · rcases h.2.2.2 with rfl|rfl|rfl|rfl <;> rfl
    · rfl
  constructor
  · rintro ⟨h|h,e⟩
    · exact .inl ⟨h,by simpa [d h] using e⟩
    · exact .inr ⟨h,by simpa [k h] using e⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨.inl h,by simp [d h]⟩
    · exact ⟨.inr h,by simp [k h]⟩

def lower : Boundary :=
  {use := {stem := "avara",ground := 4,sourceCase := .abl,censured := [4]},
   primary := true, sense := .place, nextSup := (.third,.pl)}

example : conclude lower =
    [(.atasuc,"avaratas",none),(.astati,"avastāt",none),(.astati,"avarastāt",none),
     (.asi,"avas",none),(.description .pashap,"avara",some (.third,.pl))] ∧
    conclude {lower with primary := false} =
      [(.description .pashap,"avara",some (.third,.pl))] := by decide

def singleGroup : Boundary :=
  {use := {stem := "eka",ground := 1}, group := .party [1,2] [2],
   prior := [.taddhita ⟨5,3,7⟩], nextSup := (.first,.du)}

example : conclude singleGroup =
    [(.eka (.attach .akinic),"eka",some (.first,.du)),
     (.eka (.attach .kan),"eka",some (.first,.du)),
     (.eka (.luk .akinic),"eka",some (.first,.du)),
     (.eka (.luk .kan),"eka",some (.first,.du))] ∧
    conclude {singleGroup with group := .party [1,2] [2,3]} = [] ∧
    conclude {singleGroup with group := .numeral} = [] := by exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.ComparedForms
