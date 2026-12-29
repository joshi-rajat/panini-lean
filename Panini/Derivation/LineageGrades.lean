import Panini.Derivation.Patronymic
import Panini.Derivation.SoundReference
import Panini.Derivation.Feminine
import Panini.Batch.B067
import Panini.Batch.B159
import Panini.Batch.B170

/-!
# A lineage query before and after strengthening, 4.1.105–116

The same inputs go through affix selection, an SLP1 stem computation
and inverse search. Keep the sources of the branches even when their
exponents disappear. We are asking for the descent derivative after
choosing the taddhita construction. Distance counts parent-child edges.
The first nine lexical keys ask specifically for gotra, from two edges
onward. We leave out figurative extension of gotra to a child and
further yuvan suffixes. Bharga and the general classes can also be
queried at one edge. Lineage, brāhmaṇa status and name status are
analyses from the caller, never guessed from names.

The initial output is a stem before any additional feminine operation.
A separate query below follows the feminine branches of the yañ
inventory and the competing aṇ of Vataṇḍa. The optional branches here
are analyses, not an assertion of unrestricted interchangeability.

Kāśikā 4.1.105–116 and 154. In particular, 108 and 112 explicitly give
several analyses. The tikādi membership of Gaṅgā is added locally to
the two routes of B069. Lexical keys are precomposed IAST, compared
with the independently supplied SLP1 spellings below.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.115.htm
-/

namespace Panini.Derivation.LineageGrades

open Batch Grammar
open B068 (Affix)

inductive House where
  | garga | vatsa | madhu | babhru | kapi | bodha | vatanda | asva | asman
  deriving DecidableEq, Repr

inductive Name where
  | siva | ganga | vasistha | svaphalka | vasudeva | nakula | atri
  deriving DecidableEq, Repr

inductive Female where
  | yamuna | iravati | siksita | vasavadatta | datta | kanya
  deriving DecidableEq, Repr

inductive Key where
  | gotra (h : House)
  | bharga
  | name (n : Name)
  | female (f : Female)
  | maternal (m : B069.FirstMember)
  deriving DecidableEq

def spelling : Key → String × String
  | .gotra .garga => ("garga","garga")
  | .gotra .vatsa => ("vatsa","vatsa")
  | .gotra .madhu => ("madhu","maDu")
  | .gotra .babhru => ("babhru","baBru")
  | .gotra .kapi => ("kapi","kapi")
  | .gotra .bodha => ("bodha","boDa")
  | .gotra .vatanda => ("vataṇḍa","vataRqa")
  | .gotra .asva => ("aśva","aSva")
  | .gotra .asman => ("aśman","aSman")
  | .bharga => ("bharga","Barga")
  | .name .siva => ("śiva","Siva")
  | .name .ganga => ("gaṅgā","gaNgA")
  | .name .vasistha => ("vasiṣṭha","vasizWa")
  | .name .svaphalka => ("śvaphalka","SvaPalka")
  | .name .vasudeva => ("vasudeva","vasudeva")
  | .name .nakula => ("nakula","nakula")
  | .name .atri => ("atri","atri")
  | .female .yamuna => ("yamunā","yamunA")
  | .female .iravati => ("irāvatī","irAvatI")
  | .female .siksita => ("śikṣitā","SikzitA")
  | .female .vasavadatta => ("vāsavadattā","vAsavadattA")
  | .female .datta => ("dattā","dattA")
  | .female .kanya => ("kanyā","kanyA")
  | .maternal m =>
    let first := match m with
      | .two => "dvi" | .six => "zaR" | .sam => "sam" | .bhadra => "Badra" | .su => "su"
    (B069.firstPart m ++ "mātṛ", first ++ "mAtf")

def Key.text (k : Key) := (spelling k).1
def Key.raw (k : Key) := (spelling k).2.toList

theorem spelling_sound (k : Key) :
    Phonemes.slpToIAST? (String.mk k.raw) = some k.text := by
  cases k with
  | bharga => rfl
  | gotra h => cases h <;> rfl
  | name n => cases n <;> rfl
  | female f => cases f <;> rfl
  | maternal m => cases m <;> rfl

inductive Line where
  | other | kausika | angirasa | traigarta
  deriving DecidableEq, Repr

structure Query where
  genitive : Bool := true
  distance : Nat := 2
  line : Line := .other
  brahmin : Bool := false
  named : Bool := true
  deriving DecidableEq, Repr

def Query.earlier (q : Query) (feminine : Bool := false) : B068.Context :=
  let l : B068.Lineage := match q.line with
    | .kausika => .«kauśika» | .angirasa => .«āṅgirasa» | _ => .other
  ⟨l,q.brahmin,feminine⟩

def Query.later (q : Query) : B069.Lineage :=
  if q.line = .traigarta then .traigarta else .other

def Female.role : Female → B069.Referent
  | .yamuna | .iravati => .river
  | _ => .woman

structure Plan where
  affix : Affix
  edit : B069.Edit := .ordinary
  deriving DecidableEq

def plain (a : Affix) : Plan := {affix := a}

def convert (p : B069.Plan) : Option Plan :=
  match p.affix with
  | .aN => some ⟨.«aṇ»,p.edit⟩
  | .iNj => some ⟨.«iñ»,p.edit⟩
  | .phaNj => some ⟨.«phañ»,p.edit⟩
  | .dhak => some ⟨.«ḍhak»,p.edit⟩
  | _ => none

def inputPlans (q : Query) (k : Key) : List B069.Plan :=
  match k with
  | .gotra _ => []
  | .bharga => [B069.plain (B069.byLineage .bharga q.later (decide (2 ≤ q.distance)))]
  | .name _ => B069.namePlans k.text false
  | .female f => B069.femininePlans k.text f.role q.named
  | .maternal m => [⟨.aN, if m = .su then .simpleR else .ut⟩]

def alternatives (q : Query) (k : Key) : List Plan :=
  match k with
  | .gotra _ => (B068.gotra k.text (q.earlier false)).map plain
  | .name .ganga => (inputPlans q k).filterMap convert ++ [plain .«phiñ»]
  | _ => (inputPlans q k).filterMap convert

def eligible (q : Query) (k : Key) : Bool :=
  q.genitive && match k with
    | .gotra _ => decide (2 ≤ q.distance)
    | _ => decide (0 < q.distance)

def plans (q : Query) (k : Key) :=
  if eligible q k then alternatives q k else []

theorem eligible_iff (q : Query) (k : Key) (p : Plan) :
    p ∈ plans q k ↔ q.genitive = true ∧
      (match k with | .gotra _ => 2 ≤ q.distance | _ => 0 < q.distance) ∧
      p ∈ alternatives q k := by
  cases k <;> simp [plans,eligible,and_assoc]

/-- Check that the original descent selector really reaches these paths
at every gotra distance, even if the eventual referent is feminine. -/
theorem paths_agree (q : Query) (h : House) (fem : Bool) (d : Nat) :
    let k := Key.gotra h
    (plans {q with distance := d + 2} k).map (fun p => [p.affix]) =
      B068.derive k.text (q.earlier fem) q.genitive (.descent (d+2)) false := by
  dsimp only
  cases hg : q.genitive <;> cases d <;>
    simp [plans,eligible,alternatives,B068.derive,B068.paths,hg,List.map_map,plain,
      Function.comp_def, Query.earlier] <;> cases h <;> rfl

/-! ## One stem computation

The incoming stems are ordinary bha bases with the relevant class
edits exposed. The compound members in 115 are already joined. Use
the mother sense only, with r after the u replacement, and the mm
spelling in the Nyāsa. The śivādi and other name examples are
treated as whole stems without an intervening pada boundary.

Use SLP1 throughout these operations. The guṇa of final u yields o,
then av before affixal y as well as before the vowel of aṇ. Before
taddhita phañ the final an of aśman is reached by ṭi deletion.
The expansion of initial ph is shared. The spelling of n is computed
on the actual preceding sounds, not taken from the name of the affix.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
-/

abbrev Sounds := List Char

def mark : Affix → B170.Marker
  | .«aṇ» => .nit
  | .«yañ» | .«iñ» | .«phañ» | .«phiñ» => .nyit
  | .«ḍhak» => .kit
  | _ => .plain

def residue : Affix → Sounds
  | .«yañ» => ['y','a']
  | .«aṇ» => ['a']
  | .«iñ» => ['i']
  | .«phañ» => ['P','a']
  | .«phiñ» => ['P','i']
  | .«ḍhak» => ['Q','a']
  | _ => []

def adjust (xs : Sounds) : B069.Edit → Sounds
  | .kanina => "kanIna".toList
  | .ut => xs.dropLast ++ ['u','r']
  | .simpleR => xs.dropLast ++ ['r']
  | _ => xs

def bha (xs : Sounds) : Sounds :=
  match xs.getLast? with
  | some 'n' => B158.nEdit (.tad .other) xs
  | some 'u' => B158.uEdit (.tad .other) xs
  | _ => B158.aiEdit (.tad .other) xs

def front (k : Key) (p : Plan) :=
  B170.strengthen (.taddhita (mark p.affix) false) (bha (adjust k.raw p.edit))

def contact (xs ending : Sounds) : Sounds :=
  match xs.reverse, ending with
  | 'o' :: rest, 'y' :: _ =>
    let av := B126.beforeY ⟨.internal,.nominal,some 1⟩ (.p .o)
    rest.reverse ++ av.map (fun p => B175.code p.radical) ++ ending
  | 'o' :: rest, 'a' :: _ =>
    rest.reverse ++ (B126.beforeVowel (.p .o)).map (fun p => B175.code p.radical) ++ ending
  | _,_ => xs ++ ending

def nasal (xs : Sounds) : Sounds :=
  match xs.reverse with
  | last :: 'n' :: rest => rest.reverse ++ [B197.inPada rest.reverse,last]
  | _ => xs

def stem (k : Key) (p : Plan) :=
  nasal (contact (front k p) (B159.expandInitial (residue p.affix)))

def read? (xs : Sounds) := Phonemes.slpToIAST? (String.mk xs)

def onPlan (k : Key) (p : Plan) : Option (Affix × String) :=
  (read? (stem k p)).map (p.affix, ·)

def outputs (q : Query) (k : Key) := (plans q k).filterMap (onPlan k)

def project (q : Query) (k : Key) :=
  ((inputPlans q k).filterMap convert).filterMap (fun p => read? (stem k p))

/-- The projection excludes only our extra phiñ for Gaṅgā. For the
house keys the B069 list is empty by construction and we compare
with B068 and the examples instead. -/
-- connects: Panini.Batch.B069 | Panini.Batch.B170 | agrees | The independent IAST render and the segment-by-segment marked taddhita strengthening agree on all represented B069 plans.
-- connects: Panini.Batch.B069 | Panini.Batch.B159 | agrees | The ph and ḍh expansions agree with the prepared exponents of B069 on the selected inputs.
theorem agrees (q : Query) (k : Key) :
    project q k = B069.forms k.text (inputPlans q k) := by
  unfold project
  cases k with
  | gotra _ => rfl
  | name n => cases n <;> rfl
  | maternal m => cases m <;> rfl
  | female f =>
    simp only [inputPlans]
    cases q.named <;> cases f <;> rfl
  | bharga =>
    simp only [inputPlans]
    cases q.later <;> cases (decide (2 ≤ q.distance)) <;> rfl

theorem results_iff (q : Query) (k : Key) (a : Affix) (w : String) :
    (a,w) ∈ outputs q k ↔
      ∃ p ∈ plans q k, p.affix = a ∧ read? (stem k p) = some w := by
  simp [outputs,onPlan,List.mem_filterMap,and_comm,and_left_comm,and_assoc]

def houseForms (q : Query) (h : House) := outputs q (.gotra h)

theorem atDepth (q : Query) (h : House) :
    houseForms q h =
      if q.genitive ∧ 2 ≤ q.distance then
        (B068.gotra (Key.gotra h).text (q.earlier false)).filterMap
          (fun a => onPlan (.gotra h) (plain a))
      else [] := by
  simp [houseForms,outputs,plans,eligible,alternatives]
  split <;> simp [List.filterMap_map,Function.comp_def]

/-- Independent reference pairs, with the alternatives deliberately
retained for Vataṇḍa. -/
def reference (q : Query) : House → List (Affix × String)
  | .garga => [(.«yañ»,"gārgya")]
  | .vatsa => [(.«yañ»,"vātsya")]
  | .madhu => if q.brahmin then [(.«yañ»,"mādhavya")] else [(.«aṇ»,"mādhava")]
  | .babhru => if q.line = .kausika then [(.«yañ»,"bābhravya")] else [(.«aṇ»,"bābhrava")]
  | .kapi => if q.line = .angirasa then [(.«yañ»,"kāpya")] else [(.«ḍhak»,"kāpeya")]
  | .bodha => if q.line = .angirasa then [(.«yañ»,"baudhya")] else [(.«iñ»,"baudhi")]
  | .vatanda => if q.line = .angirasa then [(.«yañ»,"vātaṇḍya")]
    else [(.«yañ»,"vātaṇḍya"),(.«aṇ»,"vātaṇḍa")]
  | .asva => [(.«phañ»,"āśvāyana")]
  | .asman => [(.«phañ»,"āśmāyana")]

-- coverage: 4.1.105 | gotra_exact | Gotra Garga and Vatsa reach gārgya and vātsya with yañ at every admitted depth.
-- coverage: 4.1.106 | gotra_exact | The two separate conditions on Madhu and Babhru yield the avya versus ava stems independently.
-- coverage: 4.1.107 | gotra_exact | Kapi and Bodha take yañ in Āṅgirasa descent, otherwise ḍhak and iñ respectively.
-- coverage: 4.1.108 | gotra_exact | Outside Āṅgirasa the two affiliations of Vataṇḍa yield distinct stems. Inside it only the yañ path survives.
-- coverage: 4.1.110 | gotra_exact | Phañ after Aśva and Aśman has no dependence on any of the three specific lineages.
-- coverage: 6.4.144 | gotra_exact | Ṭi loss removes an in the phañ example āśmāyana.
-- coverage: 6.4.146 | gotra_exact | Guṇa of the final u of madhu and babhru feeds av.
-- coverage: 6.1.79 | gotra_exact | The o intermediate before the affixal y of yañ yields av in mādhavya and bābhravya.
-- connects: Panini.Batch.B068 | Panini.Batch.B158 | gotra_exact | The selected suffix routes feed different edits on u, n and a/i stems.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | gotra_exact | Final u gives o, then av before either the affixal y of yañ or the vowel of aṇ.
theorem gotra_exact (q : Query) (h : House) :
    houseForms q h =
      if q.genitive ∧ 2 ≤ q.distance then reference q h else [] := by
  rw [atDepth]
  split
  · rcases q with ⟨g,d,l,b,n⟩
    cases h <;> first | rfl | (cases b <;> rfl) | (cases l <;> rfl)
  · rfl

-- coverage: 4.1.111 | bharga_exact | Unlike the two preceding phañ examples, Bharga has bhārgāyaṇa exactly at gotra depth with the Traigarta reading.
-- connects: Panini.Batch.B069 | Panini.Batch.B197 | bharga_exact | The Traigarta branch creates the n site after r across g and the intervening vowels and y.
theorem bharga_exact (q : Query) :
    outputs q .bharga =
      if q.genitive ∧ 0 < q.distance then
        if q.line = .traigarta ∧ 2 ≤ q.distance then [(.«phañ»,"bhārgāyaṇa")]
        else [(.«iñ»,"bhārgi")]
      else [] := by
  simp only [outputs,plans,eligible, Bool.and_eq_true,decide_eq_true_eq]
  split
  · simp only [alternatives,inputPlans,Query.later]
    by_cases hl : q.line = .traigarta <;> by_cases hd : 2 ≤ q.distance <;>
      simp only [hl,hd, if_true,if_false,decide_true,decide_false, and_true,and_false,
        true_and,false_and] <;> rfl
  · rfl

-- coverage: 4.1.112 | ganga_three | Śivādi aṇ, concurrent śubhrādi ḍhak and the tikādi phiñ addition are available already at one edge.
-- coverage: 4.1.154 | ganga_three | Include the Gaṅgā membership explicitly recorded under 4.1.112 alongside the two B069 analyses.
-- connects: Panini.Batch.B069 | Panini.Batch.B070 | ganga_three | Extend the two base forms with a third, independently checked against the phiñ renderer.
theorem ganga_three :
    let q : Query := {distance := 1}
    outputs q (.name .siva) = [(.«aṇ»,"śaiva")] ∧
    outputs q (.name .ganga) =
      [(.«aṇ»,"gāṅga"),(.«ḍhak»,"gāṅgeya"),(.«phiñ»,"gāṅgāyani")] ∧
    (outputs q (.name .ganga)).map Prod.snd =
      B069.nameForms "gaṅgā" ++ [B070.render "gaṅgā" .phinj] := ⟨rfl,rfl,rfl⟩

-- coverage: 4.1.114 | sage_clan | A male descendant stem for one ṛṣi, Andhaka, Vṛṣṇi and Kuru source, with Atri taking the later exception.
-- coverage: 4.1.122 | sage_clan | Atri's two vowels and short final i lead to ḍhak instead of the class aṇ proposal.
theorem sage_clan :
    let query (n : Name) := outputs {distance := 1} (.name n)
    [Name.vasistha,.svaphalka,.vasudeva,.nakula,.atri].flatMap query =
      [(.«aṇ»,"vāsiṣṭha"),(.«aṇ»,"śvāphalka"),(.«aṇ»,"vāsudeva"),
       (.«aṇ»,"nākula"),(.«ḍhak»,"ātreya")] ∧
    B069.lexicalChoices "atri" = [B069.plain .aN] :=
  ⟨rfl,rfl⟩

-- coverage: 4.1.115 | mother | Both numerals, sam and bhadra yield ur in the mother sense. Su is a control retaining the simple r path.
-- coverage: 4.1.116 | mother | Kanyā's coupled substitution and aṇ give kānīna, overriding the two-vowel default.
theorem mother :
    let q : Query := {distance := 1}
    ([B069.FirstMember.two,.six,.sam,.bhadra,.su].flatMap fun m => outputs q (.maternal m)) =
      [(.«aṇ»,"dvaimātura"),(.«aṇ»,"ṣāṇmātura"),(.«aṇ»,"sāmmātura"),
       (.«aṇ»,"bhādramātura"),(.«aṇ»,"saumātra")] ∧
    B069.feminineDefault "kanyā" .woman false true = [B069.plain .dhak] ∧
    plans {q with named := false} (.female .kanya) = [⟨.«aṇ»,.kanina⟩] ∧
    outputs {q with named := false} (.female .kanya) = [(.«aṇ»,"kānīna")] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- No selected plan is silently dropped by the SLP1-to-IAST conversion.
The order and multiplicities of the affix proposals are preserved. -/
theorem no_loss (q : Query) (k : Key) :
    (outputs q k).map Prod.fst = (plans q k).map Plan.affix := by
  unfold outputs plans
  split
  · cases k with
    | gotra h =>
      rcases q with ⟨g,d,l,b,n⟩
      cases h <;> first | rfl | (cases b <;> rfl) | (cases l <;> rfl)
    | name n => cases n <;> rfl
    | maternal m => cases m <;> rfl
    | female f =>
      simp only [alternatives,inputPlans]
      cases q.named <;> cases f <;> rfl
    | bharga =>
      simp only [alternatives,inputPlans]
      cases q.later <;> cases (decide (2 ≤ q.distance)) <;> rfl
  · rfl

/-! ## Reading a feminine source name

The first-vowel test is independent of the eligibility calculation.
For these names only, compare the change-or-no-change definition
of B069 with the explicit first-vowel identification of SoundReference,
and compare counts by reading the SLP1 segments separately.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.113.htm
-/

def soundGrade (k : Key) :=
  (Phonemes.readSLP? (String.mk k.raw)).any fun xs =>
    (SoundReference.firstVowel xs).any SoundReference.grade

def syllables (k : Key) := (k.raw.filter B004.vowel).length

-- coverage: 1.1.73 | name_shape | The ā of the first syllable in Vāsavadattā matters. A later long vowel in the other names is insufficient.
-- connects: Panini.Derivation.SoundReference | Panini.Batch.B069 | name_shape | In all six feminine source names the direct vowel test agrees with invariance under initial vṛddhi.
theorem name_shape (f : Female) :
    let k := Key.female f
    B069.vrddha k.text = soundGrade k ∧
    B069.vowels k.text.toList = syllables k ∧
    (soundGrade k = true ↔ f = .vasavadatta) := by
  cases f <;> exact ⟨rfl,rfl,by decide⟩

-- coverage: 4.1.113 | name_gate | On this river and woman inventory, naming, absence of initial vṛddhi and a non-disyllabic base jointly govern aṇ, with the separate Kanyā rule.
-- coverage: 4.1.121 | name_gate | Dattā takes ḍhak despite its non-vṛddha initial and name status.
-- connects: Panini.Derivation.SoundReference | Panini.Batch.B069 | name_gate | Test the actual realized aṇ tag against an independent phonological condition on the original input.
theorem name_gate (q : Query) (f : Female) :
    let k := Key.female f
    Affix.«aṇ» ∈ (outputs q k).map Prod.fst ↔
      q.genitive = true ∧ 0 < q.distance ∧
      (f = .kanya ∨ (q.named = true ∧ soundGrade k = false ∧ syllables k ≠ 2)) := by
  dsimp only
  rw [no_loss, ← (name_shape f).1, ← (name_shape f).2.1]
  simp only [plans,eligible,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i hg
    rw [and_iff_right hg.1, and_iff_right hg.2]
    simp only [alternatives,inputPlans]
    cases q.named <;> cases f <;> decide
  · rename_i hg
    simp [← and_assoc,hg]

-- coverage: 7.2.118 | source_forms | Ḍhak gives initial vṛddhi in dātteya. Ā of vāsavadattā is already at that grade.
-- connects: Panini.Batch.B170 | Panini.Batch.B159 | source_forms | The initial vowel operation and the independent expansion ḍh to ey together yield the ḍhak stems.
theorem source_forms :
    let sources := [Female.yamuna,.iravati,.siksita,.vasavadatta,.datta]
    (sources.flatMap fun f => outputs {} (.female f)) =
      [(.«aṇ»,"yāmuna"),(.«aṇ»,"airāvata"),(.«aṇ»,"śaikṣita"),
       (.«ḍhak»,"vāsavadatteya"),(.«ḍhak»,"dātteya")] ∧
    outputs {named := false} (.female .siksita) = [(.«ḍhak»,"śaikṣiteya")] :=
  ⟨rfl,rfl⟩

/-! ## When the descendant is female

This second question projects the yañ and aṇ routes of house names.
It does not decide feminine endings for other patronymic suffixes.
Preserve the distinction between the unpronounced yañ with ṅīn,
the aṇ route with ṅīp, and retained yañ feeding ṣpha then ṅīṣ.

B064's small 4.1.18 sample includes only endpoints. Supply Babhru
and Kapi from the explicit notes at 106–107, and Vataṇḍa from the
109 counterexample. Likewise the lexical śārṅgaravādi membership
of Vataṇḍa in 109 extends B067's three examples. Use the ordinary
short-a → ī operation of B067 with the ṅīn label in that branch.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.150.htm
-/

inductive Ending where
  | ngip | nginAfterLuk | sphaNgis
  deriving DecidableEq, Repr

def yaRoute (school : B064.School) (h : House) :=
  if h ∈ [House.babhru,.kapi,.vatanda] then B064.Route.sphaNgis
  else B064.yanChoice school (Key.gotra h).text .offspring

def woman (q : Query) (school : B064.School) (h : House) (p : Plan) :
    Option (Affix × Ending × String) := do
  let k := Key.gotra h
  let (name,path) := B068.realize k.text (q.earlier true) [p.affix]
  match path with
  | [] =>
    let r := B067.changeLast name "ī" 41073 .ngIn
    return (p.affix,.nginAfterLuk,r.stem)
  | [.«yañ»] =>
    let inner := stem k p
    match yaRoute school h with
    | .ngip =>
      let body := B158.yaEdit .patronymic .feminineI inner
      return (p.affix,.ngip,← read? (body ++ ['I']))
    | .sphaNgis =>
      let body := B158.yaEdit .patronymic (.tad .longA) inner
      let joined := nasal (body ++ B159.expandInitial ['P','a'])
      return (p.affix,.sphaNgis,← read? (B158.aiEdit .feminineI joined ++ ['I']))
    | _ => none
  | [.«aṇ»] =>
    guard (B064.fromSuffix "aṇ" false = .ngip)
    return (p.affix,.ngip,← read? (B158.aiEdit .feminineI (stem k p) ++ ['I']))
  | _ => none

def women (q : Query) (school : B064.School) (h : House) :=
  (plans q (.gotra h)).filterMap (woman q school h)

-- coverage: 4.1.109 | vatanda | Only the Āṅgirasa feminine has luk and ungraded vataṇḍī. Both outside analyses remain distinct.
-- coverage: 4.1.73 | vatanda | Apply the explicitly supplied śārṅgaravādi membership of Vataṇḍa after luk to get ṅīn.
-- connects: Panini.Batch.B068 | Panini.Batch.B067 | vatanda | The actually elided path supplies the ungraded base to the feminine operation.
theorem vatanda (q : Query) (school : B064.School) :
    women q school .vatanda =
      if q.genitive ∧ 2 ≤ q.distance then
        if q.line = .angirasa then [(.«yañ»,.nginAfterLuk,"vataṇḍī")]
        else [(.«yañ»,.sphaNgis,"vātaṇḍyāyanī"),(.«aṇ»,.ngip,"vātaṇḍī")]
      else [] := by
  simp only [women,plans,eligible,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rcases q with ⟨g,d,l,b,n⟩
    cases l <;> rfl
  · rfl

-- coverage: 4.1.16 | two_schools | Ordinary yañ from Garga and Vatsa gives gārgī and vātsī with ṅīp.
-- coverage: 4.1.17 | two_schools | Eastern ṣpha then ṅīṣ gives two different nasal outcomes after the same exponents.
-- coverage: 4.1.18 | two_schools | On the supplied Babhru and Kapi readings ṣpha is not school-dependent.
-- coverage: 6.4.150 | two_schools | Before simple feminine ī, final ya disappears in the two ordinary branches.
-- connects: Panini.Batch.B064 | Panini.Batch.B158 | two_schools | The selected feminine route controls loss or retention of patronymic y.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | two_schools | The new site from expansion of ph has ṇ after gārgy- and n after vātsy-.
theorem two_schools (school : B064.School) :
    women {} .general .garga = [(.«yañ»,.ngip,"gārgī")] ∧
    women {} .general .vatsa = [(.«yañ»,.ngip,"vātsī")] ∧
    women {} .eastern .garga = [(.«yañ»,.sphaNgis,"gārgyāyaṇī")] ∧
    women {} .eastern .vatsa = [(.«yañ»,.sphaNgis,"vātsyāyanī")] ∧
    women {line := .kausika} school .babhru = [(.«yañ»,.sphaNgis,"bābhravyāyaṇī")] ∧
    women {line := .angirasa} school .kapi = [(.«yañ»,.sphaNgis,"kāpyāyanī")] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Recovery

A stem query can be asked with lineage and brāhmaṇa status unknown.
Search all eight combinations. Neither a single printed word nor an
affix identity is assumed to determine these features. For daughters
we also offer a case-number query. At this point the three ṅī histories
have merged in long ī. Reuse only the direct long-ī inflectional cells
of the ṅīp branch in Feminine, while retaining the actual historical label.
-/

open B160 (Direct Count)

def daughters (school : B064.School) (h : House) (d : Direct) (n : Count) (q : Query) :=
  (women q school h).flatMap fun x =>
    if x.2.2.toList.getLast? = some 'ī' then
      (Feminine.inflect (x.2.2.dropRight 1) .ngip d n).map ((x.1,x.2.1), ·)
    else []

theorem daughters_iff (school : B064.School) (h : House) (d : Direct) (n : Count)
    (q : Query) (a : Affix) (e : Ending) (w : String) :
    ((a,e),w) ∈ daughters school h d n q ↔
      ∃ s, (a,e,s) ∈ women q school h ∧ s.toList.getLast? = some 'ī' ∧
      s.dropRight 1 ++ Feminine.tail .ngip d n = w := by
  simp only [daughters,List.mem_flatMap,Prod.exists,Feminine.inflect_eq]
  constructor
  · rintro ⟨a',e',s,hs,hout⟩
    split at hout
    · simp only [List.map_cons,List.map_nil,List.mem_singleton,Prod.mk.injEq] at hout
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hout
      exact ⟨s,hs,by assumption,rfl⟩
    · contradiction
  · rintro ⟨s,hs,hv,rfl⟩
    exact ⟨a,e,s,hs,by rw [if_pos hv]; simp⟩

abbrev Traits := Line × Bool

def traits : List Traits :=
  [Line.other,.kausika,.angirasa,.traigarta].flatMap fun l => [(l,false),(l,true)]

def setting (q : Query) (t : Traits) := {q with line := t.1, brahmin := t.2}

def recover {α : Type} (q : Query) (emit : Query → List (α × String)) (w : String) :=
  traits.flatMap fun t =>
    ((emit (setting q t)).filter (fun x => x.2 == w)).map (fun x => (t,x.1))

theorem recover_iff {α : Type} (q : Query) (emit : Query → List (α × String))
    (w : String) (t : Traits) (a : α) :
    (t,a) ∈ recover q emit w ↔ (a,w) ∈ emit (setting q t) := by
  have h : t ∈ traits := by
    rcases t with ⟨l,b⟩
    cases l <;> cases b <;> decide
  unfold recover
  rw [List.mem_flatMap]
  simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨_,_,⟨_,_⟩,⟨hw,rfl⟩,rfl,rfl⟩
    exact hw
  · exact fun hw => ⟨_,h,(a,w),⟨hw,rfl⟩,rfl,rfl⟩

theorem kapi_inverse (q : Query) (l : Line) (b : Bool) :
    ((l,b),Affix.«yañ») ∈ recover q (fun c => outputs c (.gotra .kapi)) "kāpya" ↔
      q.genitive = true ∧ 2 ≤ q.distance ∧ l = .angirasa := by
  rw [recover_iff]
  change _ ∈ houseForms _ _ ↔ _
  rw [gotra_exact]
  cases l <;> simp [setting,reference,and_assoc]

-- connects: Panini.Batch.B068 | Panini.Derivation.Feminine | vatanda_inverse | Recover the exact lineage and elision label from the dual of ungraded vataṇḍī, even with brāhmaṇa status unknown.
theorem vatanda_inverse :
    recover {} (daughters .general .vatanda .nom .du) "vataṇḍyau" =
      [((.angirasa,false),(.«yañ»,.nginAfterLuk)),
       ((.angirasa,true),(.«yañ»,.nginAfterLuk))] ∧
    recover {} (daughters .general .vatanda .nom .sg) "vātaṇḍī" =
      [((.other,false),(.«aṇ»,.ngip)),((.other,true),(.«aṇ»,.ngip)),
       ((.kausika,false),(.«aṇ»,.ngip)),((.kausika,true),(.«aṇ»,.ngip)),
       ((.traigarta,false),(.«aṇ»,.ngip)),((.traigarta,true),(.«aṇ»,.ngip))] :=
  ⟨rfl,rfl⟩

/-- A prediction under the ordinary yañ rule and the aṇ rule of
this fragment. The same feminine form conceals the source contrast. -/
theorem madhu_merger (l : Line) :
    let x : Query := {line := l, brahmin := true}
    let y : Query := {line := l, brahmin := false}
    houseForms x .madhu ≠ houseForms y .madhu ∧
    women x .general .madhu = [(.«yañ»,.ngip,"mādhavī")] ∧
    women y .general .madhu = [(.«aṇ»,.ngip,"mādhavī")] := by
  dsimp only
  rw [gotra_exact,gotra_exact]
  exact ⟨by simp [reference],rfl,rfl⟩

/-- An affix proposal alone does not settle actual usage in an
extended family. For Garga one can recover precisely the extra
condition from the other model's address analysis. -/
-- connects: Panini.Batch.B068 | Panini.Derivation.Patronymic | senior_gate | On the very same depth and genitive status, characterize when later yuvan competition still permits the gotra result.
theorem senior_gate (f : B071.Family) (t : B071.Tone) (g : Bool) :
    "gārgya" ∈ (Patronymic.derive .garga f t g).map Patronymic.Reading.stem ↔
    (.«yañ»,"gārgya") ∈ houseForms {genitive := g,distance := f.depth} .garga ∧
      (f.depth = 2 ∨ (f.livingAncestor || f.elderBrother) = false ∨ t = .censure) := by
  rw [show "gārgya" = (Patronymic.reference .garga .gotra).stem from rfl,
    Patronymic.spelling_iff,gotra_exact]
  simp [Patronymic.eligible,reference,Patronymic.reference,and_assoc]

end Panini.Derivation.LineageGrades
