import Panini.Certified.FeminineDerivations
import Panini.Certified.RegionalDerivation
import Panini.Whole.Pass

/-!
# Choosing a śaiṣika suffix at a single connected occurrence

The input describes one normalized nominal, its dependency and the intended
sense. The lexical analysis supplies the body, gaṇa, compound, vowel accent,
topic and lineage facts used by the certified rules. The scope is the
derivation branch of 4.1.82, with aṇ as the general baseline and, for the
two attested causal bases, the gahādi cha. Other grants *before* 4.3.53,
homonym resolution, independent vārttikas, marker loss, accent assignment
and inflection lie outside this comparison. In particular the locative
here is tatra bhava 4.3.53. The distinct nominative of current residence
begins at 4.3.89, beyond this ticket.

The Kāśikā on 4.3.53–88 supplies the examples and priority edges.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
See the named exceptions at 56–57, 62, 65, 71, 73 and 76, the
ṛ-final specialization at 78, both options at 79 and the inherited
possibility alongside rūpya and mayaṭ at 81–82. For 84 and 88 we
keep the mountain reading and the dvandva prohibition of the local
certificates. See also the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.84.htm
and on the ṭhañ and ṭhak exceptions and nyāya at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.73.htm

The priority comparison is deliberately local. A mixed analysis with
different winning affixes from incomparable prescriptions is outside
the domain. Distinct alternatives of one prescription are preserved.
The program tests that boundary itself, including on arbitrary input.
-/

namespace Panini.Whole.Residence

open Certified.RegionalSense
open Certified.RegionalDerivation (Entry Fresh prior fresh_iff Gaha gaha gahaSpec
  exactGaha direction directionSpec exactDirections composition composedSpec exactComposition)
open Certified.FeminineDerivations.Domain (Formation basic basicSpec exactDefault)

structure Input where
  site : Site
  intended : Nat := 0
  entries : List Entry := []
  designation : Bool := false
  ending : Option Descent := none
  dvandva : Bool := false
  otherTopics : List String := []
  otherBans : List String := []

def title (x : Input) (q : Ask) : Certified.RegionalDerivation.Topic :=
  ⟨q,x.dvandva,x.otherTopics,x.otherBans⟩

/-- 4.2.92 tests the relation number, separately from the stem. -/
def enter (x : Input) : Bool :=
  let s := x.site
  !prior x.intended x.entries && (located s || subject s || arrival s ||
    manifestation s || destination s || gateway s || composed s)

def InDomain (x : Input) :=
  Fresh x.intended x.entries ∧ (Here x.site ∨ Subject x.site ∨ Arrival x.site ∨
    Manifestation x.site ∨ Destination x.site ∨ Gateway x.site ∨ Composed x.site)

theorem enter_iff (x : Input) : enter x = true ↔ InDomain x := by
  simp only [enter, Bool.and_eq_true, Bool.or_eq_true, fresh_iff, exactPresence.iff_spec,
    exactSubject.iff_spec, exactArrival.iff_spec, exactManifestation.iff_spec,
    exactDestination.iff_spec, exactGateway.iff_spec, exactTheme.iff_spec,
    InDomain, or_assoc]

private theorem separate (x : Input) (h : InDomain x) : x.site.source ≠ x.site.head := by
  have split : ∀ {c m}, InSense c m x.site → x.site.source ≠ x.site.head :=
    fun p => p.1.2.1
  rcases h.2 with p | ⟨_,p | p⟩ | ⟨p,_⟩ | p | ⟨p,_⟩ | ⟨p,_⟩ | ⟨p,_⟩
  all_goals exact split p

def heading : Meaning → Nat
  | .commentary => 43066
  | .coming => 43074
  | .firstAppearance => 43083
  | .goes => 43085
  | .issuesTowards => 43086
  | .madeOn => 43087
  | _ => 43053

/-- Project the two connected roles for the default trial. The higher
priority classes are computed from this very occurrence below. The
projection erases the spelling of the head, retaining its token and link. -/
def defaultTrial (x : Input) : Formation :=
  let s := x.site
  ⟨⟨heading s.sense,⟨s.source,s.stem,.stem,x.intended⟩,
    [⟨s.head,"",.stem,x.intended⟩]⟩,[],s.source,s.stem,"aṇ"⟩

private theorem baseline (x : Input) (h : InDomain x) : basicSpec (defaultTrial x) := by
  have ne := separate x h
  have bounds : 41083 < heading x.site.sense ∧ heading x.site.sense < 44002 := by
    cases x.site.sense <;> decide
  simp [defaultTrial, basicSpec, bounds.1, bounds.2,
    Certified.FeminineDerivations.Domain.Related, Certified.Feminines.Nominal, Ne.symm ne]

def sourceCha (x : Input) : Gaha :=
  {frame := frame x.site .abl, denotation := .noGeographicalSense,
   result := (x.site.stem,"cha")}

def basisCha (x : Input) :=
  arrival x.site && x.site.cause && ["sama","viṣama"].contains x.site.stem &&
    gaha (sourceCha x)

def CauseCha (x : Input) :=
  Arrival x.site ∧ x.site.cause = true ∧ (x.site.stem = "sama" ∨ x.site.stem = "viṣama") ∧
    gahaSpec (sourceCha x)

theorem basis_iff (x : Input) : basisCha x = true ↔ CauseCha x := by
  simp [basisCha, CauseCha, exactArrival.iff_spec, exactGaha.iff_spec, and_assoc]

/-! For each rule the local relation below ranges over **arbitrary** marks.
The executable search only tries the small list that could possibly win. -/

inductive Rule where
  | ordinary | causeCha | directions | anatomy | six | vessels
  | depth | pari | inside | grama | finger | varga
  | nonSound | jewelry | high | rite | sage | cake
  | metreName | shapeRule | textList | income | sourceList | relation
  | finalR | fatherName | descent | mountain | work
  deriving DecidableEq

def rules : List Rule :=
  [.ordinary,.causeCha,.directions,.anatomy,.six,.vessels,
   .depth,.pari,.inside,.grama,.finger,.varga,
   .nonSound,.jewelry,.high,.rite,.sage,.cake,
   .metreName,.shapeRule,.textList,.income,.sourceList,.relation,
   .finalR,.fatherName,.descent,.mountain,.work]

theorem all_rules (r : Rule) : r ∈ rules := by cases r <;> decide

def menu : Rule → List Mark
  | .ordinary => [.«aṇ»]
  | .causeCha => [.«cha»]
  | .directions => [.«yat»]
  | .anatomy => [.«yat»]
  | .six => [.«ḍhañ»]
  | .vessels => [.«aṇ»,.«ḍhañ»]
  | .depth => [.«ñya»]
  | .pari => [.«ñya»]
  | .inside => [.«ṭhañ»]
  | .grama => [.«ṭhañ»]
  | .finger => [.«cha»]
  | .varga => [.«cha»]
  | .nonSound => [.«yat»,.«kha»,.«cha»]
  | .jewelry => [.«kan»]
  | .high => [.«ṭhañ»]
  | .rite => [.«ṭhañ»]
  | .sage => [.«ṭhañ»]
  | .cake => [.«ṣṭhan»]
  | .metreName => [.«yat»,.«aṇ»]
  | .shapeRule => [.«ṭhak»]
  | .textList => [.«aṇ»]
  | .income => [.«ṭhak»]
  | .sourceList => [.«aṇ»]
  | .relation => [.«vuñ»]
  | .finalR => [.«ṭhañ»]
  | .fatherName => [.«yat»,.«ṭhañ»]
  | .descent => [.«aṇ»,.«vuñ»]
  | .mountain => [.«ñya»]
  | .work => [.«cha»]

def test (x : Input) (r : Rule) (m : Mark) : Bool :=
  let q := attempt x.site m
  match r with
  | .ordinary => m == .«aṇ» && basic (defaultTrial x)
  | .causeCha => basisCha x && m == .cha
  | .directions => !x.site.topicName && direction ⟨q,x.designation⟩
  | .anatomy => part q
  | .six => leatherBag q
  | .vessels => neck q
  | .depth => deep q
  | .pari => pariGroup q
  | .inside => interior q
  | .grama => village q
  | .finger => tongueFinger q
  | .varga => group q
  | .nonSound => alternatives q
  | .jewelry => ornament q
  | .high => many q
  | .rite => sacrifices q
  | .sage => chapters q
  | .cake => offering q
  | .metreName => metre q
  | .shapeRule => ordinaryText q
  | .textList => specialText q
  | .income => revenue q
  | .sourceList => namedSource q
  | .relation => bond q
  | .finalR => bondR q
  | .fatherName => father q
  | .descent => fromLineage ⟨q,x.ending⟩
  | .mountain => gemSource q
  | .work => composition (title x q)

def Grant (x : Input) (r : Rule) (m : Mark) : Prop :=
  let q := attempt x.site m
  match r with
  | .ordinary => m = .«aṇ» ∧ basicSpec (defaultTrial x)
  | .causeCha => CauseCha x ∧ m = .cha
  | .directions => x.site.topicName = false ∧ directionSpec ⟨q,x.designation⟩
  | .anatomy => PartSense q
  | .six => Six q
  | .vessels => NeckSense q
  | .depth => DeepSense q
  | .pari => PariSense q
  | .inside => InteriorSense q
  | .grama => VillageSense q
  | .finger => TongueFinger q
  | .varga => GroupSense q
  | .nonSound => Alternatives q
  | .jewelry => OrnamentSense q
  | .high => Many q
  | .rite => Sacrifices q
  | .sage => Chapters q
  | .cake => Offering q
  | .metreName => Metre q
  | .shapeRule => OrdinaryText q
  | .textList => SpecialText q
  | .income => Revenue q
  | .sourceList => NamedSource q
  | .relation => Bond q
  | .finalR => BondR q
  | .fatherName => Father q
  | .descent => FromLineage ⟨q,x.ending⟩
  | .mountain => GemSource q
  | .work => composedSpec (title x q)

theorem test_iff (x : Input) (r : Rule) (m : Mark) :
    test x r m = true ↔ Grant x r m := by
  cases r with
  | ordinary => simp [test, Grant, exactDefault.iff_spec]
  | causeCha => simp [test, Grant, basis_iff]
  | directions => simp [test,Grant,exactDirections.iff_spec]
  | anatomy => exact exactAnatomy.iff_spec _
  | six => exact exactSix.iff_spec _
  | vessels => exact exactNeck.iff_spec _
  | depth => exact exactDeep.iff_spec _
  | pari => exact exactPari.iff_spec _
  | inside => exact exactInterior.iff_spec _
  | grama => exact exactVillage.iff_spec _
  | finger => exact exactTongueFinger.iff_spec _
  | varga => exact exactGroup.iff_spec _
  | nonSound => exact exactAlternatives.iff_spec _
  | jewelry => exact exactOrnament.iff_spec _
  | high => exact exactMany.iff_spec _
  | rite => exact exactRites.iff_spec _
  | sage => exact exactChapters.iff_spec _
  | cake => exact exactOffering.iff_spec _
  | metreName => exact exactMetre.iff_spec _
  | shapeRule => exact exactTextShape.iff_spec _
  | textList => exact exactRgayanas.iff_spec _
  | income => exact exactRevenue.iff_spec _
  | sourceList => exact exactSundika.iff_spec _
  | relation => exact exactBond.iff_spec _
  | finalR => exact exactBondR.iff_spec _
  | fatherName => exact exactFather.iff_spec _
  | descent => exact exactLineage.iff_spec _
  | mountain => exact exactVidura.iff_spec _
  | work => exact exactComposition.iff_spec _

theorem exhaustive (x : Input) (r : Rule) (m : Mark) (h : Grant x r m) :
    m ∈ menu r := by
  cases r <;>
    simp [menu, Grant, directionSpec, PartSense, Six, NeckSense, DeepSense, PariSense,
      InteriorSense, VillageSense, TongueFinger, GroupSense, Alternatives, OrnamentSense,
      Many, Sacrifices, Chapters, Offering, Metre, OrdinaryText, SpecialText,
      Revenue, NamedSource, Bond, BondR, Father, FromLineage, GemSource, composedSpec,
      title, Pair, Offer, Retain, attempt, attach, or_assoc] at h ⊢
  case descent =>
    rcases h.2 with ⟨_,e⟩ | ⟨_,e⟩
    · exact Or.inl e
    · exact Or.inr e
  all_goals first | exact h.1 | exact h.2 | exact h.2.2 | exact h.2.2.2 | exact h.2.2.2.2

abbrev Choice := Rule × Mark

def trials := rules.flatMap fun r => (menu r).map fun m => (r,m)

theorem trials_iff (r : Rule) (m : Mark) :
    (r,m) ∈ trials ↔ m ∈ menu r := by
  simp [trials, List.mem_flatMap, all_rules]

def candidates (x : Input) : List Choice :=
  trials.filter fun c => test x c.1 c.2

theorem candidate_iff (x : Input) (c : Choice) :
    c ∈ candidates x ↔ Grant x c.1 c.2 := by
  rcases c with ⟨r,m⟩
  simp only [candidates, List.mem_filter, trials_iff, test_iff]
  exact ⟨And.right,fun h => ⟨exhaustive _ _ _ h,h⟩⟩


/-! The priority graph only compares a general proposal with its explicit
exceptions. In particular a higher verse number alone never wins. The
lexical pairs in 57, 71, 79 and the three-way 64 compete as whole rules.
The 54 digādi lexemes here are ordinary uses. A use of nyāya as an
exposition title belongs to the distinct 66–73 subject-name lexicon. -/

def exceptions : Rule → List Rule
  | .anatomy => [.six,.vessels,.finger,.jewelry]
  | .varga => [.nonSound]
  | .high => [.textList]
  | .shapeRule => [.metreName,.textList]
  | .income => [.sourceList]
  | .relation => [.finalR,.fatherName]
  | .finalR => [.fatherName]
  | _ => []

def Defeats (a b : Rule) :=
  (b = .ordinary ∧ a ≠ .ordinary) ∨ a ∈ exceptions b

def beats (a b : Rule) :=
  (b == .ordinary && a != .ordinary) || (exceptions b).contains a

theorem beats_iff (a b : Rule) : beats a b = true ↔ Defeats a b := by
  simp [beats,Defeats]

/-- A ranking for the proof of progress only. It does not decide priority. -/
def level : Rule → Nat
  | .ordinary => 0
  | .six | .vessels | .finger | .jewelry | .nonSound | .textList
  | .metreName | .sourceList | .finalR => 2
  | .fatherName => 3
  | _ => 1

theorem increases {a b : Rule} : Defeats a b → level b < level a := by
  rintro (⟨rfl,h⟩ | h)
  · cases a <;> first | decide | exact (h rfl).elim
  · cases b <;> simp [exceptions] at h
    all_goals first | subst a | (rcases h with rfl | rfl) | (rcases h with rfl | rfl | rfl | rfl)
    all_goals decide

def survivors (x : Input) : List Choice :=
  let all := candidates x
  all.filter fun p => !(all.any fun q => beats q.1 p.1)

def Unbeaten (x : Input) (p : Choice) :=
  Grant x p.1 p.2 ∧ ¬ ∃ q : Choice, Grant x q.1 q.2 ∧ Defeats q.1 p.1

theorem survivor_iff (x : Input) (p : Choice) :
    p ∈ survivors x ↔ Unbeaten x p := by
  simp only [survivors, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, candidate_iff, beats_iff, Unbeaten]

private theorem peak (xs : List Choice) (h : xs ≠ []) :
    ∃ p ∈ xs, ∀ q ∈ xs, level q.1 ≤ level p.1 := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons a xs ih =>
    by_cases hx : xs = []
    · subst xs
      exact ⟨a,by simp,by simp⟩
    obtain ⟨p,hp,maxp⟩ := ih hx
    by_cases ha : level a.1 ≤ level p.1
    · exact ⟨p,List.mem_cons_of_mem a hp,by
        intro q hq
        rcases List.mem_cons.mp hq with e | m
        · exact e ▸ ha
        · exact maxp q m⟩
    · refine ⟨a,by simp,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans (maxp q m) (Nat.le_of_not_le ha)

/-- An application cannot lose all candidates in a cycle of vetoes. -/
theorem survives (x : Input) (h : InDomain x) : ∃ c, Unbeaten x c := by
  have seed : (Rule.ordinary,Mark.«aṇ») ∈ candidates x :=
    (candidate_iff _ _).mpr ⟨rfl,baseline x h⟩
  obtain ⟨p,hp,hmax⟩ := peak (candidates x) (List.ne_nil_of_mem seed)
  refine ⟨p,(candidate_iff _ _).mp hp,?_⟩
  rintro ⟨q,hq,higher⟩
  exact Nat.not_lt_of_ge (hmax q ((candidate_iff _ _).mpr hq)) (increases higher)

def agree (xs : List Choice) :=
  xs.all fun p => xs.all fun q => p.1 == q.1 || p.2 == q.2

def Compatible (x : Input) :=
  ∀ p : Choice, Unbeaten x p → ∀ q : Choice, Unbeaten x q → p.1 = q.1 ∨ p.2 = q.2

theorem agree_iff (x : Input) : agree (survivors x) = true ↔ Compatible x := by
  simp [agree,List.all_eq_true,survivor_iff,Compatible]

def Admitted (x : Input) := InDomain x ∧ Compatible x

abbrev Middle := Site × Mark

def resolve (x : Input) : List (Rule × Middle) :=
  if enter x then
    let xs := survivors x
    if agree xs then xs.map fun p => (p.1,x.site,p.2) else []
  else []

def Chosen (x : Input) (r : Rule) (b : Middle) :=
  Admitted x ∧ b.1 = x.site ∧ Unbeaten x (r,b.2)

theorem resolve_iff (x : Input) (r : Rule) (b : Middle) :
    (r,b) ∈ resolve x ↔ Chosen x r b := by
  rcases b with ⟨s,m⟩
  by_cases g : InDomain x <;> by_cases a : Compatible x <;>
    simp [resolve,enter_iff,agree_iff,g,a,Chosen,Admitted,List.mem_map,
      Prod.exists,survivor_iff]
  constructor
  · rintro ⟨_,_,p,rfl,rfl,rfl⟩
    exact ⟨rfl,p⟩
  · rintro ⟨e,p⟩
    exact ⟨r,m,p,rfl,e.symm,rfl⟩

def choose : Pass Input Rule Middle where
  accepts := Admitted
  allows := Chosen
  run := resolve
  checked := resolve_iff
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨⟨r,m⟩,p⟩ := survives x h.1
      exact ⟨r,(x.site,m),h,rfl,p⟩
    · rintro ⟨r,b,h⟩
      exact h.1

/-! Carry the selected affix, source and occurrence into the two optional
extensions. Multiple histories can have the same final action. -/

open Certified.OriginSense (Supported connected connected_iff)
open Certified.RegionalDerivation (branch branch_iff)

inductive Step where
  | keep | form | material
  deriving DecidableEq

def Ready (s : Site) := s.nominal = true ∧ Supported (frame s s.role)

def ready (s : Site) := s.nominal && connected (frame s s.role)

theorem ready_iff (s : Site) : ready s = true ↔ Ready s := by
  simp [ready,Ready,connected_iff]

theorem carries (x : Input) (h : InDomain x) : Ready x.site := by
  have ok : ∀ {c m}, InSense c m x.site → Ready x.site := fun p => ⟨p.2.1,p.1⟩
  rcases h.2 with p | ⟨_,p | p⟩ | ⟨p,_⟩ | p | ⟨p,_⟩ | ⟨p,_⟩ | ⟨p,_⟩
  all_goals exact ok p

def query (b : Middle) (m : Mark) : Prior := ⟨attempt b.1 m,b.2⟩

theorem form_iff (b : Middle) :
    rupya (query b .«rūpya») = true ↔ Additional b.1 := by
  simp [exactRupya.iff_spec,Rupya,query,attempt,Pair,attach]

theorem material_iff (b : Middle) :
    mayat (query b .«mayaṭ») = true ↔ Additional b.1 := by
  simp [exactMayat.iff_spec,Mayat,Rupya,query,attempt,Pair,attach,and_or_left]
  exact fun h _ => h

def extend (b : Middle) : List (Step × Action) :=
  if ready b.1 then
    [(.keep,attach b.1 b.2)] ++
      branch (rupya (query b .«rūpya»)) (.form,attach b.1 .«rūpya») ++
      branch (mayat (query b .«mayaṭ»)) (.material,attach b.1 .«mayaṭ»)
  else []

def Continues (b : Middle) (k : Step) (a : Action) : Prop :=
  Ready b.1 ∧ match k with
    | .keep => a = attach b.1 b.2
    | .form => Additional b.1 ∧ a = attach b.1 .«rūpya»
    | .material => Additional b.1 ∧ a = attach b.1 .«mayaṭ»

theorem extend_iff (b : Middle) (k : Step) (a : Action) :
    (k,a) ∈ extend b ↔ Continues b k a := by
  by_cases h : Ready b.1 <;> cases k <;>
    simp [extend,Continues,ready_iff,h,branch_iff,form_iff,material_iff]

def expand : Pass Middle Step Action where
  accepts b := Ready b.1
  allows := Continues
  run := extend
  checked := extend_iff
  progress := by
    intro b
    exact ⟨fun h => ⟨.keep,attach b.1 b.2,h,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem feeds : choose.Feeds expand := by
  intro x r b h
  change Chosen x r b at h
  change Ready b.1
  rw [h.2.1]
  exact carries x h.1.1

def grammar := choose.chain expand feeds

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Admitted x :=
  (grammar.productive x).symm

theorem history (x : Input) (r : Rule) (b : Middle) (k : Step) (a : Action) :
    ((r,b,k),a) ∈ grammar.run x ↔ Chosen x r b ∧ Continues b k a :=
  grammar.checked _ _ _

/-- This judgment uses the semantic and lexical predicates, and excludes
each dominating ground regardless of which affix it would grant. The
two optional outputs depend only on the admitted causal or human source. -/
def Licensed (x : Input) (a : Action) :=
  Admitted x ∧
    ((∃ p : Choice, Unbeaten x p ∧ a = attach x.site p.2) ∨
     (Additional x.site ∧ (a = attach x.site .«rūpya» ∨ a = attach x.site .«mayaṭ»)))

-- connects: Panini.Certified.RegionalSense | Panini.Certified.RegionalDerivation | complete | Resolve competing affixes on the first related nominal and preserve each winner alongside both optional arrival extensions.
theorem complete (x : Input) (a : Action) : a ∈ grammar.outputs x ↔ Licensed x a := by
  rw [Pass.realizes]
  change (∃ t : Rule × Middle × Step, Chosen x t.1 t.2.1 ∧ Continues t.2.1 t.2.2 a) ↔ _
  constructor
  · rintro ⟨⟨r,⟨s,m⟩,k⟩,h,j⟩
    change Chosen x r (s,m) at h
    change Continues (s,m) k a at j
    obtain ⟨ok,e,hp⟩ := h
    change s = x.site at e
    subst s
    refine ⟨ok,?_⟩
    cases k with
    | keep => exact .inl ⟨(r,m),hp,j.2⟩
    | form => exact .inr ⟨j.2.1,.inl j.2.2⟩
    | material => exact .inr ⟨j.2.1,.inr j.2.2⟩
  · rintro ⟨ok,⟨⟨r,m⟩,hp,e⟩ | ⟨add,e⟩⟩
    · exact ⟨(r,(x.site,m),.keep),⟨ok,rfl,hp⟩,carries x ok.1,e⟩
    · obtain ⟨⟨r,m⟩,hp⟩ := survives x ok.1
      rcases e with e | e
      · exact ⟨(r,(x.site,m),.form),⟨ok,rfl,hp⟩,carries x ok.1,add,e⟩
      · exact ⟨(r,(x.site,m),.material),⟨ok,rfl,hp⟩,carries x ok.1,add,e⟩

/-- Each pre-extension alternative continues independently, even where
the last two rules are both applicable. -/
theorem preserved (x : Input) (r : Rule) (m : Mark) :
    ((r,(x.site,m),.keep),attach x.site m) ∈ grammar.run x ↔
      Admitted x ∧ Unbeaten x (r,m) := by
  rw [history]
  constructor
  · rintro ⟨⟨ok,_,hp⟩,_⟩
    exact ⟨ok,hp⟩
  · rintro ⟨ok,hp⟩
    exact ⟨⟨ok,rfl,hp⟩,carries x ok.1,rfl⟩

/-- Both options have precisely the same domain. This inversion includes
the possibility of a principal arrival that has no human source. -/
theorem optional_iff (x : Input) (m : Mark) (hm : m = .«rūpya» ∨ m = .«mayaṭ») :
    attach x.site m ∈ grammar.outputs x ↔ Admitted x ∧ Additional x.site := by
  have absent : ∀ r, m ∉ menu r := by
    intro r
    rcases hm with rfl | rfl <;> cases r <;> decide
  rw [complete]
  constructor
  · rintro ⟨ok,⟨p,hp,e⟩ | ⟨add,_⟩⟩
    · have eq : m = p.2 := (Action.attach.inj e).2.2
      exact (absent p.1 (eq.symm ▸ exhaustive _ _ _ hp.1)).elim
    · exact ⟨ok,add⟩
  · rintro ⟨ok,add⟩
    refine ⟨ok,.inr ⟨add,?_⟩⟩
    rcases hm with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- Exactly when the 77 route (distinct from the possible lineage
route to vuñ) survives the 78–79 overrides for an arbitrary stem. -/
theorem ordinaryBond (x : Input) :
    ((.relation,(x.site,.«vuñ»),.keep),attach x.site .«vuñ») ∈ grammar.run x ↔
      Admitted x ∧ Arrival x.site ∧ Related x.site ∧
        ¬ ∃ xs, x.site.stem.toList = xs ++ ['ṛ'] := by
  have rel : Grant x .relation .«vuñ» ↔ Arrival x.site ∧ Related x.site := by
    simp [Grant,Bond,Offer,attempt,attach]
  have fin (m : Mark) : Grant x .finalR m ↔ Arrival x.site ∧ Related x.site ∧
      (∃ xs, x.site.stem.toList = xs ++ ['ṛ']) ∧ m = .«ṭhañ» := by
    simp [Grant,BondR,Offer,Retain,attempt,attach]
  rw [preserved]
  constructor
  · rintro ⟨ok,hg,free⟩
    obtain ⟨a,b⟩ := rel.mp hg
    refine ⟨ok,a,b,fun e => free ⟨(.finalR,.«ṭhañ»),?_,?_⟩⟩
    · exact (fin _).mpr ⟨a,b,e,rfl⟩
    · simp [Defeats,exceptions]
  · rintro ⟨ok,a,b,e⟩
    refine ⟨ok,rel.mpr ⟨a,b⟩,?_⟩
    rintro ⟨⟨r,m⟩,h,k⟩
    change Grant x r m at h
    simp [Defeats,exceptions] at k
    rcases k with rfl | rfl
    · exact e ((fin m).mp h).2.2.1
    · have eq : x.site.stem = "pitṛ" := h.2.1
      exact e ⟨['p','i','t'],by rw [eq]; rfl⟩

/-! The local computations traverse finite lexical data. There are 35
rule-mark tests, two shrinking filters and a continuation of length at
most three per surviving history. No recursion on derived stems occurs. -/

theorem first_bound (x : Input) : (resolve x).length ≤ 35 := by
  have hc : (candidates x).length ≤ 35 :=
    Nat.le_trans (List.length_filter_le _ trials) (by decide)
  have hs : (survivors x).length ≤ 35 := Nat.le_trans (List.length_filter_le _ _) hc
  unfold resolve
  split
  · dsimp only
    split
    · simpa only [List.length_map] using hs
    · simp
  · simp

theorem extension_bound (b : Middle) : (extend b).length ≤ 3 := by
  cases e : ready b.1 <;> cases f : rupya (query b .«rūpya») <;>
    cases g : mayat (query b .«mayaṭ») <;> simp [extend,branch,e,f,g]

theorem bound (x : Input) : (grammar.run x).length ≤ 105 := by
  let visit := fun h : Rule × Middle =>
    (extend h.2).map fun t => ((h.1,h.2,t.1),t.2)
  have cap (xs : List (Rule × Middle)) : (xs.flatMap visit).length ≤ 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons h xs ih =>
      have k : (visit h).length ≤ 3 := by simpa [visit] using extension_bound h.2
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
        Nat.add_comm (3 * xs.length)]
      exact Nat.add_le_add k ih
  exact Nat.le_trans (cap (resolve x)) (Nat.mul_le_mul_left 3 (first_bound x))

/-! Examples compare entire output lists, including source identifiers.
The two occurrences of each optional result for pitṛ have different
preceding suffixes. -/

private def kin (word : String) : Input :=
  {site := {fromPlace word with tie := .kin, kind := .person}}

theorem father_options :
    grammar.outputs (kin "pitṛ") =
      [.attach 1 "pitṛ" .yat, .attach 1 "pitṛ" .«rūpya», .attach 1 "pitṛ" .«mayaṭ»,
       .attach 1 "pitṛ" .«ṭhañ», .attach 1 "pitṛ" .«rūpya», .attach 1 "pitṛ" .«mayaṭ»] := by
  rfl

theorem mother_options :
    grammar.outputs (kin "mātṛ") =
      [.attach 1 "mātṛ" .«ṭhañ», .attach 1 "mātṛ" .«rūpya», .attach 1 "mātṛ" .«mayaṭ»] := by
  rfl

theorem causal_options :
    grammar.outputs {site := {fromPlace "sama" with cause := true}} =
      [.attach 1 "sama" .cha, .attach 1 "sama" .«rūpya», .attach 1 "sama" .«mayaṭ»] := by
  rfl

theorem human_options :
    grammar.outputs {site := {fromPlace "devadatta" with kind := .person}} =
      [.attach 1 "devadatta" .«aṇ», .attach 1 "devadatta" .«rūpya»,
       .attach 1 "devadatta" .«mayaṭ»] := by
  rfl

private def income (word : String) : Input :=
  {site := {fromPlace word with source := 9,head := 4,order := [9,4],links := [(9,4)],revenue := true}}

theorem named_priority :
    grammar.outputs (income "udapāna") = [.attach 9 "udapāna" .«aṇ»] ∧
    grammar.outputs (income "śulkaśālā") = [.attach 9 "śulkaśālā" .«ṭhak»] := by
  constructor <;> rfl

private def ear (t : Referent) : Input :=
  {site := {stem := "karṇa",body := .part,target := t}}

theorem ornament_priority :
    grammar.outputs (ear .ornament) = [.attach 1 "karṇa" .kan] ∧
    grammar.outputs (ear .other) = [.attach 1 "karṇa" .yat] := by
  constructor <;> rfl

theorem varga_options :
    grammar.outputs {site := {stem := "vāsudevavarga",compound := some .ordinary,first := "vāsudeva",last := "varga",target := .person}} =
      [.attach 1 "vāsudevavarga" .yat, .attach 1 "vāsudevavarga" .kha,
       .attach 1 "vāsudevavarga" .cha] ∧
    grammar.outputs {site := {stem := "kavarga",compound := some .ordinary,first := "ka",last := "varga",target := .sound}} = [.attach 1 "kavarga" .cha] := by
  constructor <;> rfl

private def subjectName (stem : String) (inText : Bool) : Input :=
  {site := {onText stem with sounds := [.vowel true,.vowel false],sense := if inText then .presence else .commentary, role := if inText then .loc else .gen}}

theorem metre_priority :
    grammar.outputs (subjectName "chandas" false) =
      [.attach 1 "chandas" .yat, .attach 1 "chandas" .«aṇ»] ∧
    grammar.outputs (subjectName "chandas" true) =
      [.attach 1 "chandas" .yat, .attach 1 "chandas" .«aṇ»] ∧
    grammar.outputs (subjectName "nyāya" false) = [.attach 1 "nyāya" .«aṇ»] := by
  exact ⟨rfl,rfl,rfl⟩

private def book (word : String) : Input :=
  {site := {stem := word,role := .acc,sense := .madeOn,target := .book},dvandva := true}

theorem theme_exception :
    grammar.outputs (book "śyenakapota") = [.attach 1 "śyenakapota" .cha] ∧
    grammar.outputs (book "devāsura") = [.attach 1 "devāsura" .«aṇ»] ∧
    grammar.outputs {book "śyenakapota" with otherBans := ["śyenakapota"]} =
      [.attach 1 "śyenakapota" .«aṇ»] := by
  exact ⟨rfl,rfl,rfl⟩

private def mountain : Site :=
  {stem := "vidūra",role := .abl,sense := .firstAppearance,kind := .mountain}

theorem first_appearance :
    grammar.outputs {site := mountain} = [.attach 1 "vidūra" .«ñya»] ∧
    grammar.outputs {site := {mountain with sense := .coming}} = [.attach 1 "vidūra" .«aṇ»] := by
  constructor <;> rfl

theorem excludes_bad_sources :
    grammar.outputs {site := {fromPlace "udapāna" with principal := false}} = [] ∧
    grammar.outputs {site := {fromPlace "pitṛ" with role := .gen,tie := .kin}} = [] ∧
    grammar.outputs {site := {fromPlace "pitṛ" with links := [],tie := .kin}} = [] ∧
    grammar.outputs {site := {fromPlace "pitṛ" with order := [2,1],tie := .kin}} = [] ∧
    grammar.outputs {kin "pitṛ" with entries := [(0,⟨1,92⟩)]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem excludes_wrong_products :
    grammar.outputs {site := {stem := "subhadrā",role := .acc,sense := .madeOn,target := .building}} = [] ∧
    grammar.outputs {site := {stem := "srughna",role := .acc,sense := .goes,target := .caravan}} = [] ∧
    grammar.outputs {site := {stem := "srughna",role := .acc,sense := .issuesTowards,target := .person}} = [] := by
  exact ⟨rfl,rfl,rfl⟩

/-- A deliberately inconsistent combination of semantic tags. -/
theorem outside_comparison :
    grammar.outputs {site := {fromPlace "upādhyāya" with tie := .teaching,revenue := true}} = [] := by
  rfl

end Panini.Whole.Residence
