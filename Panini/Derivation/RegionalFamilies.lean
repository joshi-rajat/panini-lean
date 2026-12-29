import Panini.Derivation.Patronymic
import Panini.Derivation.AffixDisappearances
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B197

/-!
# Regional alternatives and the interpretation of a family name

Ordinary masculine stems in the selected descent construction. Genitive
compatibility and an intention to form a taddhita are assumed. The cited
regional views label alternative derivations. They do not classify an
individual or restrict what a speaker from a region can say. In particular
4.1.160's reference to the eastern teachers is independent of 2.4.60's
eastern gotra condition. See the Kāśikā and Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.160.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.60.htm

Scope and witness forms follow Kāśikā 4.1.90–91, 101 and 152–167
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः
For Kosala use the dental s in the sūtra text and the variant example
at the end of the commentary, as in B071.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.155.htm
For the two separate senses of vṛddha see 157 and 166. The latter
concerns gotra designation, independent of initial vowel grade.

No accent, further affixing or inflection. For example ī and i are
distinct, and the final i remains i before adding any nominative ending.
We use SLP1 internally and normalized IAST at the output.
-/

namespace Panini.Derivation.RegionalFamilies

open Panini.Batch
open B071 (Affix Step Family Tone Designation)

abbrev Segments := List Char

def iast (xs : Segments) : String :=
  String.join (xs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'J' => "jh" | 'Y' => "ñ" | 'R' => "ṇ" | 'z' => "ṣ" | 'S' => "ś"
    | 'B' => "bh" | 'D' => "dh" | 'T' => "th" | 'K' => "kh"
    | c => String.singleton c)

/-- The initial marker on ṇya and the final markers on the other
affixes are already classified. In particular dental n in phin does
not trigger the grade licensed by ñ in phiñ. -/
def mark : Affix → B170.Marker
  | .«ṇya» | .«aṇ» => .nit
  | .«iñ» | .«phiñ» | .«añ» | .«yañ» => .nyit
  | .phak => .kit
  | _ => .plain

def inserted : B071.Augment → Segments
  | .bare => []
  | .kuk => ['k']
  | .«ṣuk» => ['z']

/-- Only the āyani and āyana tails require the nasal scan in this
domain. The input to that scan includes any surviving k. -/
def join (base ending : Segments) : Segments :=
  match ending with
  | ['A','y','a','n',v] =>
    let left := base ++ ['A','y','a']
    left ++ [B197.inPada left,v]
  | _ => base ++ ending

/-- Marker-free residues. The expansion of ph is shared across the
two short-i endings and phak. Other families are left outside. -/
def residue : Affix → Option Segments
  | .«ṇya» | .yat => some ['y','a']
  | .«aṇ» | .«añ» => some ['a']
  | .«iñ» => some ['i']
  | .«phiñ» | .phin => some (B159.expandInitial ['P','i'])
  | .phak => some (B159.expandInitial ['P','a'])
  | _ => none

/-- The augment goes on the base before deciding which vowel is final.
Only the u of Manu and Upagu before a needs the o → av seam. -/
def prepare (x : Step) : Segments :=
  let start := x.base.toList ++ inserted x.augment
  let edited := B158.aiEdit (.tad .other) (B158.uEdit (.tad .other) start)
  B170.strengthen (.taddhita (mark x.affix) false) edited

def build (x : Step) : Option Segments := do
  let ending ← residue x.affix
  let base := prepare x
  if base.getLast? = some 'o' ∧ ending = ['a'] then
    return B175.joinO base { kind := .other, first := 'a' }
  return join base ending

def render (x : Step) : Option String := (build x).map iast

/- The second attachment to Glucuka tests what swapping the marker
would do. The selector below excludes that proposal. -/
-- coverage: 7.1.2 | same_exponent | Phiñ and phin have identical post-expansion material, yet only the former strengthens the initial vowel of glucuka.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | same_exponent | The expanded affix alone cannot specify the correct grade of the base.
theorem same_exponent :
    residue .«phiñ» = residue .phin ∧
    render (B071.add "glucuka" .phin) = some "glucukāyani" ∧
    render (B071.add "glucuka" .«phiñ») = some "glaucukāyani" := by
  decide

-- coverage: 4.1.161 | manu | Ṣuk gives two species names. The unaugmented descent reading with aṇ alone gives mānava here.
-- connects: Panini.Batch.B071 | Panini.Batch.B158 | manu | The surviving ṣ removes the environment for the final u edit on both species paths.
-- connects: Panini.Batch.B071 | Panini.Batch.B175 | manu | Only the unaugmented branch requires the o to av seam to match the independent Manu calculation.
theorem manu (s : B071.Sense) :
    (B071.manu s).filterMap render =
      (B071.manu s).map (fun x => iast (B071.manuStem x).toList) ∧
    (B071.manu s).filterMap render =
      if s = .species then ["mānuṣa","manuṣya"] else ["mānava"] := by
  cases s <;> decide

/-! ## Affix provenance before adding a generational reading

The ordinary option can also be special, as in tika. A label records
which formulation supplies an option. For
the two occupational words we supply the artisan sense. We do not
apply these personal-name rules to an existing gotra expression.
-/

inductive Founder where
  | potter | barber | laksana | tika | kitava | kosala | karmara
  | amragupta | gramaraksa | vakina | garedha | gargiputra | vatsiputra
  | glucuka | ahicumbaka | daksa | plaksa | yajnadatta
  deriving DecidableEq, Repr

def Founder.base : Founder → String
  | .potter => "kumBakAra"
  | .barber => "nApita"
  | .laksana => "lakzaRa"
  | .tika => "tika"
  | .kitava => "kitava"
  | .kosala => "kosala"
  | .karmara => "karmAra"
  | .amragupta => "Amragupta"
  | .gramaraksa => "grAmarakza"
  | .vakina => "vAkina"
  | .garedha => "gAreDa"
  | .gargiputra => "gArgIputra"
  | .vatsiputra => "vAtsIputra"
  | .glucuka => "glucuka"
  | .ahicumbaka => "ahicumbaka"
  | .daksa => "dakza"
  | .plaksa => "plakza"
  | .yajnadatta => "yajYadatta"

def Founder.sense : Founder → B071.Use
  | .potter | .barber => .artisan
  | _ => .ordinary

inductive Rule where
  | unqualified | northern | eastern
  deriving DecidableEq, Repr

def proposals (x : Founder) : List Step := B071.personal x.base x.sense

def origin (x : Founder) (s : Step) : Rule :=
  if (B071.eastern x.base).contains s then .eastern
  else if (B071.northern x.base false).contains s ||
      (s.affix == .«iñ» && B071.extended x.base x.sense) then .northern
  else .unqualified

def alternatives (x : Founder) : List (Rule × String) :=
  (proposals x).filterMap fun s => (render s).map (origin x s, ·)

def founders : List Founder :=
  [.potter,.barber,.laksana,.tika,.kitava,.kosala,.karmara,.amragupta,.gramaraksa,
   .vakina,.garedha,.gargiputra,.vatsiputra,.glucuka,.ahicumbaka,.daksa,.plaksa,.yajnadatta]

theorem total (x : Founder) :
    (alternatives x).length = (proposals x).length ∧ (alternatives x).length ≥ 1 := by
  cases x <;> decide

/-- Independent check spellings. The inverse below searches only the
generated data, never this comparison table. -/
def examples : Founder → List (Rule × String)
  | .potter => [(.unqualified,"kaumbhakārya"),(.northern,"kaumbhakāri")]
  | .barber => [(.unqualified,"nāpitya"),(.northern,"nāpitāyani")]
  | .laksana => [(.unqualified,"lākṣaṇya"),(.northern,"lākṣaṇi")]
  | .tika => [(.unqualified,"taikāyani")]
  | .kitava => [(.unqualified,"kaitavāyani")]
  | .kosala => [(.unqualified,"kausalyāyani")]
  | .karmara => [(.unqualified,"kārmāryāyaṇi")]
  | .amragupta => [(.northern,"āmraguptāyani"),(.unqualified,"āmragupti")]
  | .gramaraksa => [(.northern,"grāmarakṣāyaṇi"),(.unqualified,"grāmarakṣi")]
  | .vakina => [(.northern,"vākinakāyani"),(.unqualified,"vākini")]
  | .garedha => [(.northern,"gāredhakāyani"),(.unqualified,"gāredhi")]
  | .gargiputra => [(.northern,"gārgīputrakāyaṇi"),(.northern,"gārgīputrāyaṇi"),
      (.unqualified,"gārgīputri")]
  | .vatsiputra => [(.northern,"vātsīputrakāyaṇi"),(.northern,"vātsīputrāyaṇi"),
      (.unqualified,"vātsīputri")]
  | .glucuka => [(.eastern,"glucukāyani"),(.unqualified,"glaucuki")]
  | .ahicumbaka => [(.eastern,"ahicumbakāyani"),(.unqualified,"āhicumbaki")]
  | .daksa => [(.unqualified,"dākṣi")]
  | .plaksa => [(.unqualified,"plākṣi")]
  | .yajnadatta => [(.unqualified,"yājñadatti")]

-- coverage: 4.1.153 | spellings | The artisan kumbhakāra and the stem lakṣaṇa retain ṇya alongside northern iñ. The vṛddha barber has phiñ instead of iñ.
-- coverage: 4.1.154 | spellings | Tika and Kitava show the marked phiñ grade and neither admits a second regular iñ in this sample.
-- coverage: 4.1.155 | spellings | Primary Kosala and Karmāra use the stipulated -ya bases before phiñ.
-- coverage: 4.1.157 | spellings | Āmragupta and Grāmarakṣa show phiñ alongside iñ, in contrast to non-vṛddha Yajñadatta.
-- coverage: 4.1.158 | spellings | Vākina and Gāredha show k and a retained preceding a on their only phiñ path.
-- coverage: 4.1.159 | spellings | Gārgīputra and Vātsīputra show two northern forms with and without k, besides bare iñ.
-- coverage: 4.1.160 | spellings | Glucuka and Ahicumbaka allow non-raising phin and regular raising iñ. Dakṣa and Plakṣa lack the first path.
-- connects: Panini.Batch.B071 | Panini.Batch.B158 | spellings | The k augment keeps final a away from the taddhita boundary on just the augmented branches.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | spellings | The dental n in the expanded phin and phiñ exponent is tested with its full left context, even with intervening k.
theorem spellings (x : Founder) : alternatives x = examples x := by
  cases x <;> rfl

private def entries (xs : Founder → List (Rule × String)) :=
  founders.flatMap fun x => (xs x).map fun p => (p.2, x, p.1)

def identify (w : String) : Option (Founder × Rule) := (entries alternatives).lookup w

theorem distinct : ((entries alternatives).map Prod.fst).Nodup := by
  rw [funext spellings]
  decide

private theorem lookup (xs : List (String × Founder × Rule)) (h : (xs.map Prod.fst).Nodup)
    (w : String) (p : Founder × Rule) :
    xs.lookup w = some p ↔ (w,p) ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨w',p'⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hw : w = w'
    · subst w'
      have hn : (w,p) ∉ xs := fun hm => h.1 (List.mem_map.mpr ⟨(w,p),hm,rfl⟩)
      simp [hn, eq_comm]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hw, hw, ih h.2]

theorem identify_iff (x : Founder) (r : Rule) (w : String) :
    identify w = some (x,r) ↔ (r,w) ∈ alternatives x := by
  rw [identify, lookup _ distinct]
  simp only [entries, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,h,rfl,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨x,by cases x <;> decide,r,w,h,rfl,rfl,rfl⟩

/-! ## Continuing three family lines

The examples at 4.1.90–91 supply the phin → aṇ route for Glucuka
and the aṇ → phiñ route for Yaska. Compare the iñ alternative for
Glucuka at 4.1.160, now in a gotra reading, with phak by 4.1.101.
Upagu supplies the contrasting longer aṇ base of 4.1.156.
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.163.htm

The lineage flag on iñ is input to a conditional comparison. We
make no historical claim that the bearers of a name actually belonged
to different regions. Assume ordinary, non-ṛṣi and non-kṣatriya gotras
for the loss test, outside exceptional lists. In particular the phin
of 160 is not ñit. The supplied families follow B071's coherent data
convention, including its restricted senior collateral condition.
-/

inductive Line where
  | glucuka | yaska | upagu
  deriving DecidableEq, Repr

def anOnly (base : String) : List Step :=
  (B068.gotra base {}).filterMap fun e =>
    if e = .«aṇ» then some (B071.add base .«aṇ») else none

def start : Line → List Step
  | .glucuka => proposals .glucuka
  | .yaska => anOnly "yaska"
  | .upagu => anOnly "upagu"

/-- On an i-final *phin* stem use the residual aṇ. On the other two
types dispatch to the tested gotra source and vowel-count selector. -/
def next (base : Segments) : Affix → Option Step
  | .phin =>
    if B068.regular (iast base) = .«aṇ» then some (B071.add (String.mk base) .«aṇ»)
    else none
  | .«aṇ» => some (B071.younger (String.mk base) .«aṇ»)
  | .«iñ» => some (B071.younger (String.mk base) .«iñ»)
  | _ => none

/-- Only iñ with outer phak can meet the loss condition in these
examples. B030 has no phin constructor and its ñit test would differ
for phiñ. Hence phin is deliberately kept outside that inventory. -/
def lost (o : B030.Origin) (w : String) (inner outer : Affix) : Bool :=
  match inner, outer with
  | .«iñ», .phak => decide (B030.afterGotra ⟨w,.iJ,.other,o⟩ .young .phak [] = [.iJ])
  | .«aṇ», .«phiñ» => decide (B030.afterGotra ⟨w,.aN,.other,o⟩ .young .phiJ [] = [.aN])
  | .«aṇ», .«iñ» => decide (B030.afterGotra ⟨w,.aN,.other,o⟩ .young .iJ [] = [.aN])
  | _, _ => false

structure Reading where
  first : Affix
  grade : Designation
  second : Option Affix
  elided : Bool
  word : String
  deriving DecidableEq, Repr

def continueLine (o : B030.Origin) (d : Designation) (x : Step) : Option Reading := do
  let base ← build x
  let w := iast base
  if d = .gotra then return ⟨x.affix,d,none,false,w⟩
  let y ← next base x.affix
  let remove := lost o w x.affix y.affix
  let result ← if remove then some w else render y
  return ⟨x.affix,d,some y.affix,remove,result⟩

def readings (l : Line) (o : B030.Origin) (d : Designation) : List Reading :=
  (start l).filterMap (continueLine o d)

def derive (l : Line) (o : B030.Origin) (f : Family) (t : Tone) : List Reading :=
  (B071.address f t).flatMap (readings l o)

def reference : Line → B030.Origin → Designation → List Reading
  | .glucuka, _, .gotra =>
    [⟨.phin,.gotra,none,false,"glucukāyani"⟩,⟨.«iñ»,.gotra,none,false,"glaucuki"⟩]
  | .glucuka, o, .yuvan =>
    [⟨.phin,.yuvan,some .«aṇ»,false,"glaucukāyana"⟩,
     ⟨.«iñ»,.yuvan,some .phak,decide (o = .east),
      if o = .east then "glaucuki" else "glaucukāyana"⟩]
  | .yaska, _, .gotra => [⟨.«aṇ»,.gotra,none,false,"yāska"⟩]
  | .yaska, _, .yuvan => [⟨.«aṇ»,.yuvan,some .«phiñ»,false,"yāskāyani"⟩]
  | .upagu, _, .gotra => [⟨.«aṇ»,.gotra,none,false,"aupagava"⟩]
  | .upagu, _, .yuvan => [⟨.«aṇ»,.yuvan,some .«iñ»,false,"aupagavi"⟩]

-- coverage: 4.1.101 | history | On the iñ gotra glaucuki the outer phak is proposed even for the line in which it will disappear.
-- coverage: 4.1.156 | history | The aṇ bases Yāska and Aupagava differ in vowel count, selecting phiñ versus iñ on a yuvan reading.
-- coverage: 4.1.160 | history | The eastern phin grade is deferred until addition of aṇ, whereas ordinary iñ raises the initial u at the first step.
-- connects: Panini.Batch.B068 | Panini.Batch.B071 | history | The actual source on Yaska and Upagu feeds the vowel-count selector after first-stage realization.
-- connects: Panini.Batch.B071 | Panini.Batch.B030 | history | The iñ alternative outside the eastern phin option supplies the only stem on which the eastern lineage test can hide the second suffix.
theorem history (l : Line) (o : B030.Origin) (d : Designation) :
    readings l o d = reference l o d := by
  cases l <;> cases o <;> cases d <;> rfl

def parallel : Bool → Line
  | true => .yaska
  | false => .upagu

def ancestor : Bool → Patronymic.Founder
  | true => .yaska
  | false => .upagu

-- connects: Panini.Batch.B170 | Panini.Derivation.Patronymic | agreement | A second computation with explicit affix markers reproduces every older and younger stem of two common lines, preserving address options.
theorem agreement (b : Bool) (o : B030.Origin) (f : Family) (t : Tone) :
    (derive (parallel b) o f t).map Reading.word =
      (Patronymic.derive (ancestor b) f t true).map Patronymic.Reading.stem := by
  rw [derive, Patronymic.derive_eq, if_pos rfl, List.map_map, List.map_flatMap]
  induction B071.address f t with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons, List.map_cons, history, ih]
    cases b <;> cases d <;> rfl

/-! ## Which assumptions does an observed Glucuka form recover? -/

theorem eligible (f : Family) (t : Tone) (d : Designation) :
    d ∈ B071.address f t ↔ Patronymic.eligible f t d := by
  have h := Patronymic.spelling_iff .yaska .yaska f t true d
  rw [Patronymic.derive_eq, if_pos rfl, List.map_map, List.mem_map] at h
  simpa only [Function.comp_apply, Patronymic.spelling_injective, true_and, exists_eq_right]
    using h

def parse (o : B030.Origin) (f : Family) (t : Tone) (w : String) :
    List (Affix × Designation) :=
  ((derive .glucuka o f t).filter (fun r => r.word == w)).map fun r => (r.first,r.grade)

def compatible (o : B030.Origin) (w : String) (s : Affix) : Designation → Prop
  | .gotra =>
    (s = .phin ∧ w = "glucukāyani") ∨ (s = .«iñ» ∧ w = "glaucuki")
  | .yuvan =>
    (s = .phin ∧ w = "glaucukāyana") ∨
    (s = .«iñ» ∧ w = if o = .east then "glaucuki" else "glaucukāyana")

private theorem in_row (o : B030.Origin) (w : String) (s : Affix) (d e : Designation) :
    (∃ r ∈ readings .glucuka o e, r.word = w ∧ r.first = s ∧ r.grade = d) ↔
      e = d ∧ compatible o w s d := by
  rw [history]
  cases d <;> cases e <;>
    simp [reference, compatible, or_and_right, exists_or] <;> simp [eq_comm, and_comm]

-- coverage: 4.1.162 | parse_iff | Neither Glucuka analysis is available under two links in the gotra and yuvan query.
-- coverage: 4.1.163 | parse_iff | A living ancestor at depth three or beyond precludes the gotra analysis except in censure.
-- coverage: 4.1.164 | parse_iff | A living elder brother independently permits the yuvan derivation at the same depths.
-- coverage: 4.1.165 | parse_iff | A living older collateral of an earlier generation can add a younger reading for a living subject.
-- coverage: 4.1.166 | parse_iff | Respect can introduce the yuvan derivation even at the grandson threshold.
-- coverage: 4.1.167 | parse_iff | Censure permits a gotra reading of one otherwise restricted to the yuvan options.
-- connects: Panini.Derivation.Patronymic | Panini.Batch.B030 | parse_iff | Kin and tone conditions recover the underlying generation even where the iñ lineage test has removed the second affix.
theorem parse_iff (o : B030.Origin) (f : Family) (t : Tone) (w : String)
    (s : Affix) (d : Designation) :
    (s,d) ∈ parse o f t w ↔ Patronymic.eligible f t d ∧ compatible o w s d := by
  rw [← eligible]
  simp only [parse, derive, List.mem_map, List.mem_filter, List.mem_flatMap,
    beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨r,⟨⟨e,he,hr⟩,hw⟩,hs,hd⟩
    obtain ⟨rfl,hc⟩ := (in_row o w s d e).mp ⟨r,hr,hw,hs,hd⟩
    exact ⟨he,hc⟩
  · rintro ⟨hd,hc⟩
    obtain ⟨r,hr,hw,hs,hg⟩ := (in_row o w s d d).mpr ⟨rfl,hc⟩
    exact ⟨r,⟨⟨d,hd,hr⟩,hw⟩,hs,hg⟩

/-- Two histories with a single designation. The eastern teachers'
analysis is available in the very case where the *lineage* test
would instead remove phak on the iñ path. -/
theorem shared_yuvan (o : B030.Origin) (f : Family) (t : Tone) (w : String) :
    (.phin,.yuvan) ∈ parse o f t w ∧ (.«iñ»,.yuvan) ∈ parse o f t w ↔
      w = "glaucukāyana" ∧ o ≠ .east ∧ Patronymic.eligible f t .yuvan := by
  rw [parse_iff, parse_iff]
  simp only [compatible, reduceCtorEq, true_and, false_and, or_false, false_or]
  constructor
  · rintro ⟨⟨h,rfl⟩,_,hw⟩
    exact ⟨rfl, by intro he; rw [if_pos he] at hw; contradiction, h⟩
  · rintro ⟨rfl,ho,h⟩
    exact ⟨⟨h,rfl⟩,h,(if_neg ho).symm⟩

def forced (f : Family) : Prop :=
  3 ≤ f.depth ∧ (f.livingAncestor = true ∨ f.elderBrother = true)

def bothPossible (f : Family) (t : Tone) : Prop :=
  2 ≤ f.depth ∧
  ((forced f ∧ t = .censure) ∨
   (¬ forced f ∧ (t = .respect ∨ (3 ≤ f.depth ∧ f.seniorKin = true))))

theorem both_designations (f : Family) (t : Tone) :
    Patronymic.eligible f t .gotra ∧ Patronymic.eligible f t .yuvan ↔ bothPossible f t := by
  by_cases h : 3 ≤ f.depth
  · have h₂ : 2 ≤ f.depth := by omega
    have hn : f.depth ≠ 2 := by omega
    simp only [Patronymic.eligible, bothPossible, forced, h, h₂, hn]
    cases f.livingAncestor <;> cases f.elderBrother <;> cases f.seniorKin <;> cases t <;> decide
  · by_cases h₂ : f.depth = 2
    · simp [Patronymic.eligible, bothPossible, forced, h₂]
    · have hn : ¬ 2 ≤ f.depth := by omega
      simp [Patronymic.eligible,bothPossible,hn]

-- coverage: 2.4.60 | hidden_generation | Eastern iñ alone hides the distinction of generations in glaucuki, when both designations are available.
-- connects: Panini.Batch.B030 | Panini.Batch.B071 | hidden_generation | A common spelling with a single inner suffix requires an independent family or address option as well as outer loss.
theorem hidden_generation (o : B030.Origin) (f : Family) (t : Tone) (w : String)
    (s : Affix) :
    (s,.gotra) ∈ parse o f t w ∧ (s,.yuvan) ∈ parse o f t w ↔
      s = .«iñ» ∧ o = .east ∧ w = "glaucuki" ∧ bothPossible f t := by
  rw [parse_iff, parse_iff, ← both_designations]
  constructor
  · rintro ⟨⟨hg,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩,hy,hm⟩
    · simp [compatible] at hm
    · cases o <;> simp [compatible] at hm <;> exact ⟨rfl,rfl,rfl,hg,hy⟩
  · rintro ⟨rfl,rfl,rfl,hg,hy⟩
    exact ⟨⟨hg,.inr ⟨rfl,rfl⟩⟩,hy,.inr ⟨rfl,rfl⟩⟩

/-! ## Putra beyond the two cited names

Assume ordinary eligible personal names with initial nucleus ā, followed
by arbitrary material and final putra. We prove the calculation for any
such supplied name without trying to license the inner compound itself.
-/

private theorem stable (xs ys : Segments) (h : B170.Onset xs) (z : Char)
    (hz : z = 'k' ∨ z = 'r') :
    B170.strengthen (.taddhita .nyit false) (xs ++ 'A' :: (ys ++ [z])) =
      xs ++ 'A' :: (ys ++ [z]) := by
  have avoid (w : String) (hw : w.toList.getLast? = some 'a' ∨ w.toList.getLast? = some 'u') :
      String.mk (xs ++ 'A' :: (ys ++ [z])) ≠ w := by
    rintro rfl
    have hl : (xs ++ 'A' :: (ys ++ [z])).getLast? = some z := by
      rw [show xs ++ 'A' :: (ys ++ [z]) = (xs ++ 'A' :: ys) ++ [z] by simp]
      exact List.getLast?_concat
    change (xs ++ 'A' :: (ys ++ [z])).getLast? = some 'a' ∨
      (xs ++ 'A' :: (ys ++ [z])).getLast? = some 'u' at hw
    rcases hz with rfl | rfl <;> simp [hl] at hw
  have hi : B170.takesIya (xs ++ 'A' :: (ys ++ [z])) = false := by
    simp [B170.takesIya]
    exact ⟨avoid _ (by decide),avoid _ (by decide),avoid _ (by decide)⟩
  change B170.secondary false _ = _
  simp only [B170.secondary, hi, Bool.false_eq_true, if_false]
  split <;>
    rw [B170.atLeft_spec xs 'A' _ _ h (by rfl)] <;> simp [B170.grade]

def putraBase (xs ys : Segments) := String.mk (xs ++ 'A' :: ys) ++ "putra"

private theorem prepared (xs ys : Segments) (h : B170.Onset xs) :
    prepare (B071.withK (putraBase xs ys)) =
      (xs ++ 'A' :: ys) ++ "putrak".toList ∧
    prepare (B071.add (putraBase xs ys) .«phiñ») =
      (xs ++ 'A' :: ys) ++ "putr".toList := by
  let p := xs ++ 'A' :: ys
  have he : (putraBase xs ys).toList = p ++ "putra".toList := rfl
  have u (v : Char) (hv : v = 'a' ∨ v = 'k') (cs : Segments) :
      B158.uEdit (.tad .other) (cs ++ [v]) = cs ++ [v] := by
    rcases hv with rfl | rfl <;> simp [B158.uEdit]
  have b : (putraBase xs ys).toList = (p ++ "putr".toList) ++ ['a'] := by
    rw [he, List.append_assoc p "putr".toList ['a']]
    rfl
  constructor
  · change B170.strengthen (.taddhita .nyit false) (B158.aiEdit (.tad .other)
      (B158.uEdit (.tad .other) ((putraBase xs ys).toList ++ ['k']))) = _
    rw [u 'k' (.inr rfl)]
    have hk (cs : Segments) : B158.aiEdit (.tad .other) (cs ++ ['k']) = cs ++ ['k'] := by
      simp [B158.aiEdit]
    rw [hk,he]
    simpa [p, List.append_assoc] using stable xs (ys ++ "putra".toList) h 'k' (.inl rfl)
  · change B170.strengthen (.taddhita .nyit false) (B158.aiEdit (.tad .other)
      (B158.uEdit (.tad .other) ((putraBase xs ys).toList ++ []))) = _
    rw [List.append_nil,b,u 'a' (.inl rfl),(B158.ai_loss _ 'a' (by rfl) .other).1]
    simpa [p, List.append_assoc] using stable xs (ys ++ "put".toList) h 'r' (.inr rfl)

private theorem putra_join (p : Segments) (gap : Segments)
    (hg : gap.all (B197.transparent false) = true) :
    join ((p ++ ['p','u','t']) ++ 'r' :: gap) ['A','y','a','n','i'] =
      ((p ++ ['p','u','t']) ++ 'r' :: gap) ++ ['A','y','a','R','i'] := by
  let s := (p ++ ['p','u','t']) ++ 'r' :: gap
  have hn : B197.inPada (s ++ ['A','y','a']) = 'R' := by
    unfold s
    rw [List.append_assoc, List.cons_append]
    exact B197.interveners _ _ 'r' (by decide) (by rw [List.all_append, hg]; rfl)
  change (s ++ ['A','y','a']) ++ [B197.inPada (s ++ ['A','y','a']), 'i'] =
    s ++ ['A','y','a','R','i']
  rw [hn, List.append_assoc]
  rfl

-- coverage: 4.1.159 | putra_pair | Every supplied eligible vṛddha putra name with first nucleus ā gives both northern stems and no northern addition on the gotra reading.
-- coverage: 8.4.2 | putra_pair | The r of putra triggers retroflexion through both the bare and extended intervals before n.
-- connects: Panini.Batch.B071 | Panini.Batch.B197 | putra_pair | Optional kuk changes stem length without blocking ṇatva of the phiñ exponent.
theorem putra_pair (xs ys : Segments) (h : B170.Onset xs)
    (hv : B071.vrddha (putraBase xs ys) = true) :
    let p := xs ++ 'A' :: ys
    ((B071.northern (putraBase xs ys) false).filterMap build =
      [p ++ "putrakAyaRi".toList,p ++ "putrAyaRi".toList]) ∧
    B071.northern (putraBase xs ys) true = [] := by
  let w := putraBase xs ys
  let p := xs ++ 'A' :: ys
  have hp : B071.ends w "putra" = true := B071.endsAppended _ _
  have forward (x : Step) (hx : x.affix = .«phiñ») :
      build x = some (join (prepare x) ['A','y','a','n','i']) := by
    have hr : residue x.affix = some ['A','y','a','n','i'] := by rw [hx]; rfl
    simp [build,hr]
  have member : ["vAkina","gAreDa"].contains w = false := by
    simp
    constructor <;> intro e <;> rw [e] at hp <;> revert hp <;> decide
  dsimp only
  constructor
  · rw [(B071.putraOptions w hv hp).1]
    simp only [List.filterMap_cons, List.filterMap_nil, forward (B071.withK w) rfl,
      forward (B071.add w .«phiñ») rfl]
    obtain ⟨hk,hr⟩ := prepared xs ys h
    rw [hk,hr]
    have h₁ := putra_join p ['a','k'] (by decide)
    have h₂ := putra_join p [] (by decide)
    simp only [List.append_assoc] at h₁ h₂
    rw [List.cons.injEq]
    exact ⟨h₁,congrArg (· :: []) h₂⟩
  · change B071.northern w true = []
    unfold B071.northern
    rw [member]
    simp

/-! ## Controls on the inverse -/

private def household : Family :=
  { subject := ⟨90,true⟩, ancestors := [⟨61,false⟩,⟨35,false⟩,⟨4,false⟩] }

theorem examples_checked :
    identify "vākināyani" = none ∧
    identify "gārgīputrakāyaṇi" = some (.gargiputra,.northern) ∧
    identify "vātsīputrāyani" = none ∧
    identify "glaucukāyani" = none ∧
    identify "glucukāyani" = some (.glucuka,.eastern) ∧
    identify "dākṣāyaṇi" = none ∧
    parse .other household .neutral "glaucukāyana" = [] ∧
    parse .other household .respect "glaucukāyana" =
      [(.phin,.yuvan),(.«iñ»,.yuvan)] ∧
    parse .east household .respect "glaucuki" =
      [(.«iñ»,.gotra),(.«iñ»,.yuvan)] ∧
    parse .east {household with brothers := [⟨89,true⟩]} .neutral "glaucuki" =
      [(.«iñ»,.yuvan)] ∧
    parse .east {household with brothers := [⟨89,true⟩]} .censure "glaucuki" =
      [(.«iñ»,.gotra),(.«iñ»,.yuvan)] ∧
    parse .east {household with others := [⟨⟨74,true⟩,2⟩]} .neutral "glaucuki" =
      [(.«iñ»,.gotra),(.«iñ»,.yuvan)] := by
  simp only [identify, funext spellings]
  decide

end Panini.Derivation.RegionalFamilies
