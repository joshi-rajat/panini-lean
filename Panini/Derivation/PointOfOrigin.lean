import Panini.Batch.B030
import Panini.Batch.B064
import Panini.Batch.B067
import Panini.Batch.B068
import Panini.Batch.B070
import Panini.Batch.B083
import Panini.Batch.B084
import Panini.Batch.B085
import Panini.Batch.B158
import Panini.Batch.B173
import Panini.Batch.B178
import Panini.Derivation.Feminine
import Panini.Derivation.Patronymic
import Panini.Derivation.Provenance
import Panini.Grammar.Paradigm

/-!
# Identifying an origin, destination, or subject from a derivative

Kāśikā on 4.3.74–89, the Nyāsa on 79, and the Bālamanoramā on 80.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.88.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm

Input cases belong to the expanded paraphrase. Outputs are ordinary
unaccented nominatives at pause. The supplied analyses distinguish
principal and incidental sources, the first display of a thing from a
later sighting, and a topic from the work about it. We choose the
taddhita construction throughout and omit the independent phrase option,
unlisted gaṇa members and competing senses of the same noun unless
explicitly included. In particular B083's bare-human-name option is
extended only at the separately documented Garga example below.
-/

namespace Panini.Derivation.PointOfOrigin
open Panini.Batch Panini.Grammar
open B083 (Affix PersonTerm Patronymic SourceRole Referent)
open B084 (Case)

def support : Case → B083.CaseRole
  | .acc => .accusative | .abl => .ablative | .gen => .genitive
  | .loc => .locative | _ => .other

def front (s : String) := String.mk s.toList.dropLast

def nom (g : Paradigm.Gender) (s : String) : List String :=
  if s.toList.getLast? = some 'a' then Paradigm.forms (front s) g .nom .sg else []

def longI (s : String) := Feminine.inflect (front s) .ngip .nom .sg

/-! ## Sources phrased with a person or cause

In the ṛ-final branch, use the full ungraded first member as input
to the ṭh allomorph test. Only final ṛ needs recoding for that test.
The yat option instead has rī before the final-vowel loss step.
-/

def shortK (s : String) : String :=
  let roman := front s ++ "f"
  String.mk (B070.raiseFirst s.toList) ++ String.mk (B173.thaSuffix roman "" ['W','a'])

def yat (s : String) : String :=
  let endR := B178.rFinal [] (.other ⟨true, false, false, false⟩)
  let ending := endR.toList.map (fun c => if c = 'ī' then 'I' else c)
  front s ++ String.mk (B158.aiEdit (.tad .other) ending) ++ "ya"

/-- The Savitṛ control has ordinary aṇ. Treat ṛ before the vowel
separately, without the affixal y condition of pitṛ. -/
def savitr (s : String) :=
  let middle := B126.beforeVowel (.p .«ṛ»)
  String.mk (B070.raiseFirst (front s).toList) ++
    String.mk (middle.map (fun p => B175.code p.radical)) ++ "a"

def ordinary (x : String) (a : B084.Affix) := B084.simpleStem (B084.attach x a)

def build (x : String) : Affix → Option String
  | .«ṭhañ» => if B083.finalR x then some (shortK x) else none
  | .yat => if x = "pitṛ" then some (yat x) else none
  | .«aṇ» => if x = "savitṛ" then some (savitr x) else ordinary x .«aṇ»
  | .«vuñ» => ordinary x .«vuñ»
  | .cha => ordinary x .cha
  | .«rūpya» => some (x ++ "rūpya")
  | .«mayaṭ» => some (x ++ "maya")
  | _ => none

inductive From where
  | person (p : PersonTerm)
  | cause (k : B083.Cause)
  deriving DecidableEq, Repr

def From.stem : From → String
  | .person p => p.stem
  | .cause .sama => "sama"
  | .cause .visama => "viṣama"

def From.source : From → B083.Source
  | .person p => .person p
  | .cause k => .cause k

def sourceTags (c : Case) (r : SourceRole) (x : From) :=
  B083.fromSource (support c) r x.source

def fromWords (c : Case) (r : SourceRole) (x : From) :=
  (sourceTags c r x).flatMap fun a => (build x.stem a).toList.flatMap (nom .neuter)

def reference : From → List String
  | .person .upadhyaya => ["aupādhyāyakam"]
  | .person .sisya => ["śaiṣyakam"]
  | .person .pitamaha => ["paitāmahakam"]
  | .person .matula => ["mātulakam"]
  | .person .hotr => ["hautṛkam"]
  | .person .bhratr => ["bhrātṛkam"]
  | .person .matr => ["mātṛkam"]
  | .person .pitr => ["pitryam", "paitṛkam"]
  | .person .savitr => ["sāvitram"]
  | .person .devadatta => ["daivadattam", "devadattarūpyam", "devadattamayam"]
  | .person .yajnadatta => ["yājñadattam", "yajñadattarūpyam", "yajñadattamayam"]
  | .cause .sama => ["samīyam", "samarūpyam", "samamayam"]
  | .cause .visama => ["viṣamīyam", "viṣamarūpyam", "viṣamamayam"]

-- coverage: 4.3.77 | source_eq | Retain vuñ on the sampled non-ṛ teaching and kinship terms.
-- coverage: 4.3.78 | source_eq | Ṭhañ reaches the short k allomorph on the ṛ-final terms in the two relations, contrasting with Savitṛ.
-- coverage: 4.3.79 | source_eq | Pitṛ alone also produces pitryam by the y-initial route.
-- coverage: 4.3.81 | source_eq | Two cause words and two human names yield rūpya as well as their ordinary options.
-- coverage: 4.3.82 | source_eq | Every such set contains mayaṭ too, irrespective of the ordinary cha versus aṇ outcome.
-- connects: Panini.Batch.B083 | Panini.Batch.B173 | source_eq | The kinship or teaching selection precedes the ṭh allomorph test on the final vowel.
-- connects: Panini.Batch.B178 | Panini.Batch.B158 | source_eq | The rī before affixal y feeds the deletion of its long ī before the residual ya.
theorem source_eq (c : Case) (r : SourceRole) (x : From) :
    fromWords c r x = if c = .abl ∧ r = .principal then reference x else [] := by
  have gate : support c = .ablative ↔ c = .abl := by cases c <;> decide
  by_cases h : c = .abl ∧ r = .principal
  · obtain ⟨rfl, rfl⟩ := h
    cases x with
    | person p => cases p <;> decide
    | cause k => cases k <;> decide
  · by_cases hr : r = .principal
    · have hc : support c ≠ .ablative := fun e => h ⟨gate.mp e, hr⟩
      have hn : c ≠ .abl := fun e => h ⟨e, hr⟩
      simp [fromWords, sourceTags, B083.fromSource, B083.governed, hc, hn, hr]
    · simp [fromWords, sourceTags, B083.fromSource, hr]

/-- Isolate the mayaṭ output when a feminine adjective is requested.
The ṭ marker triggers the ī paradigm independently of the source. -/
def material (c : Case) (r : SourceRole) (x : From) :=
  (sourceTags c r x).flatMap fun a =>
    if a = .«mayaṭ» ∧ B064.fromSuffix "mayaṭ" true = .ngip then
      (build x.stem a).toList.flatMap longI else []

local instance (s : B083.Source) : Decidable (B083.specialSource s) := by
  cases s <;> unfold B083.specialSource <;> infer_instance

-- connects: Panini.Batch.B083 | Panini.Batch.B064 | material_eq | Both causes and both bare names admit a mayaṭ derivative and its technical marker survives to feminine selection.
theorem material_eq (c : Case) (r : SourceRole) (x : From) :
    material c r x =
      if c = .abl ∧ r = .principal ∧ B083.specialSource x.source then
        [x.stem ++ "mayī"] else [] := by
  by_cases hc : c = .abl
  · subst c
    cases r <;> cases x with
    | person p => cases p <;> decide
    | cause k => cases k <;> decide
  · have hn : support c ≠ .ablative := by cases c <;> simp_all [support]
    simp [material, sourceTags, B083.fromSource, B083.governed, hc, hn]

/-! ## Transferring the mark-of-ownership pattern to the ablative

Use the actual marked affix of a lineage. Compare, without identifying the
two case frames, the ablative arrival selection and the genitive brand
selection. The full derivation conditions here concern ordinary gotra
plurals with no eastern/Bharata or additional family exceptions.
-/

def prior : B083.Patronymic → B085.Prior
  | .«añ» => .«añ» | .«yañ» => .«yañ» | .«iñ» => .«iñ» | .«aṇ» => .«aṇ»

def brand (e : B083.Patronymic) :=
  (B085.select .genitive (.belonging (.gotra (prior e)) (.corporate .externalBrand))).filterMap fun
    | .«aṇ» => some Affix.«aṇ»
    | .«vuñ» => some Affix.«vuñ»
    | _ => none

-- coverage: 4.3.80 | transfer | Exactly the four prior suffixes in the sample transfer the genitive brand pattern to a principal ablative origin.
-- connects: Panini.Batch.B083 | Panini.Batch.B085 | transfer | Actual corporate selection reproduces both the aṇ and the vuñ branch of aṅkavat.
theorem transfer (e : B083.Patronymic) (c : Case) (r : SourceRole) :
    B083.fromSource (support c) r (.gotra e) =
      if c = .abl ∧ r = .principal then brand e else [] := by
  cases e <;> cases c <;> cases r <;> decide

inductive Line where
  | bida | garga | daksa | upagu
  deriving DecidableEq, Repr

def Line.name : Line → String
  | .bida => "bida" | .garga => "garga" | .daksa => "dakṣa" | .upagu => "upagu"

def Line.inner (l : Line) (a : B068.Affix) : Option (B083.Patronymic × String) :=
  match l, a with
  | .bida, .«añ» => some (.«añ», B070.render l.name .anj)
  | .garga, .«yañ» => (Patronymic.base .garga a).map (fun b => (.«yañ», b.stem))
  | .daksa, .«iñ» => (Patronymic.base .daksa a).map (fun b => (.«iñ», b.stem))
  | .upagu, .«aṇ» => (Patronymic.base .upagu a).map (fun b => (.«aṇ», b.stem))
  | _, _ => none

def priorMarks : B083.Patronymic → B030.Taddhita × B067.Affix
  | .«añ» => (.aJ, .aNj) | .«yañ» => (.yaJ, .yaNj)
  | .«iñ» => (.iJ, .iNj) | .«aṇ» => (.aN, .aN)

def dropped (l : Line) (e : B083.Patronymic) (count : Nat) : Bool :=
  (B030.plural l.name .other .gotra (priorMarks e).1 ⟨count, .stem, .masculine⟩ []).isEmpty

/-- Initial sounds after local substitution, including the a of aka.
Only these four outer suffixes are passed by the selector. -/
def retained (l : Line) (e : B083.Patronymic) (count : Nat) (a : Affix) :=
  let marker := (priorMarks e).2
  let (rule, first) : Nat × Panini.Sound := match a with
    | .«rūpya» => (43081, .r)
    | .«mayaṭ» => (43082, .m)
    | _ => (43080, .a)
  B067.visible rule first (.gotra marker (dropped l e count)) []

-- coverage: 4.1.89 | restores | The two vowel-initial exponents recover a lost lineage marker. Neither human-source extension recovers it.
-- connects: Panini.Batch.B030 | Panini.Batch.B067 | restores | In the ordinary gotra domain test the actual plural loss before each of the four further affixes.
theorem restores (l : Line) (e : B083.Patronymic) (count : Nat) :
    retained l e count .«aṇ» = [(priorMarks e).2] ∧
    retained l e count .«vuñ» = [(priorMarks e).2] ∧
    retained l e count .«rūpya» =
      (if dropped l e count then [] else [(priorMarks e).2]) ∧
    retained l e count .«mayaṭ» = retained l e count .«rūpya» := by
  unfold retained
  cases dropped l e count <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- With only the ordinary option use exactly B083. Under the additional
human reading of the Garga plural include the two forms in the Kāśikā
at 4.1.89. The same head and case govern both branches. -/
def outer (l : Line) (e : B083.Patronymic) (human : Bool) (count : Nat)
    (c : Case) (r : SourceRole) : List Affix :=
  B083.fromSource (support c) r (.gotra e) ++
    if l = .garga ∧ human ∧ 3 ≤ count ∧ c = .abl ∧ r = .principal then
      [.«rūpya», .«mayaṭ»] else []

def lineage (l : Line) (human : Bool) (count : Nat) (c : Case) (r : SourceRole) :=
  ((B068.gotra l.name {}).filterMap l.inner).flatMap fun (e, derived) =>
    (outer l e human count c r).flatMap fun a =>
      let base := if (retained l e count a).isEmpty then l.name else derived
      let before :=
        if a = .«aṇ» then String.mk (B158.yEdit .patronymic (.tad .other) base.toList)
        else base
      (build before a).toList.flatMap (nom .neuter)

def Line.word : Line → String
  | .bida => "baidam" | .garga => "gārgam" | .daksa => "dākṣam" | .upagu => "aupagavakam"

-- connects: Panini.Batch.B068 | Panini.Batch.B083 | markWords | The prior gotra selector supplies each of the four inputs to the arrival rule.
-- connects: Panini.Derivation.Patronymic | Panini.Batch.B158 | markWords | Postconsonantal y loss turns the restored Gārgya into the base for gārgam.
theorem markWords (l : Line) (count : Nat) :
    lineage l false count .abl .principal = [l.word] := by
  have same (e : B083.Patronymic) (derived : String) :
      (outer l e false count .abl .principal).flatMap (fun a =>
        let base := if (retained l e count a).isEmpty then l.name else derived
        let before := if a = .«aṇ» then
          String.mk (B158.yEdit .patronymic (.tad .other) base.toList) else base
        (build before a).toList.flatMap (nom .neuter)) =
      (build (if B083.markSuffix e = .«aṇ» then
        String.mk (B158.yEdit .patronymic (.tad .other) derived.toList) else derived)
          (B083.markSuffix e)).toList.flatMap (nom .neuter) := by
    cases e <;> simp [outer, B083.fromSource, support, B083.governed, B083.Source.ordinary,
      B083.Source.alternatives, B083.markSuffix, (restores l _ count).1, (restores l _ count).2.1]
  unfold lineage
  simp only [same]
  cases l <;> decide


/-- The very same plural input with a consonant-initial option does
not recover yañ. In the former contrast lineages are presented as
sources, here the source can also be the humans themselves. -/
theorem gargaChoices (k : Nat) (many : 3 ≤ k) :
    lineage .garga true k .abl .principal =
      ["gārgam", "gargarūpyam", "gargamayam"] := by
  have loss : dropped .garga .«yañ» k = true := by
    simp [dropped, B030.plural, B030.luk, B030.pluralClass, priorMarks, many]
  have eq : lineage .garga true k .abl .principal =
      lineage .garga true 3 .abl .principal := by
    have key : B068.gotra Line.garga.name {} = [.«yañ»] := by decide
    have pre : Line.garga.inner .«yañ» = some (.«yañ», "gārgya") := by decide
    simp only [lineage, key, List.filterMap_cons, pre, List.filterMap_nil, List.flatMap_cons,
      List.flatMap_nil, outer, many, Nat.le_refl, retained, loss,
      show dropped .garga .«yañ» 3 = true by decide]
  rw [eq]
  decide

/-- Limit the dvigu experiment to the two suffixes for which the
commentary explicitly considers survival under 4.1.88. Five ungraded
Gargas supply the numeral compound. -/
def fiveGargas (c : Case) (r : SourceRole) :=
  (outer .garga .«yañ» true 5 c r).flatMap fun a =>
    let plan : Option (Nat × B067.Affix) := match a with
      | .«rūpya» => some (43081, .rUpya)
      | .«mayaṭ» => some (43082, .mayaT)
      | _ => none
    plan.toList.flatMap fun (rule, affix) =>
      if (retained .garga .«yañ» 5 a).isEmpty ∧
          B067.attachNew (.forming 5 "garga") rule affix [] = [affix] then
        (build ("pañca" ++ Line.garga.name) a).toList.flatMap (nom .neuter)
      else []

-- coverage: 4.1.88 | five_eq | Both human-source suffixes survive in the forming dvigu while the inner plural yañ stays absent.
-- connects: Panini.Batch.B067 | Panini.Batch.B083 | five_eq | Shared ablative orientation gates the two special outer options and their dvigu persistence.
theorem five_eq (c : Case) (r : SourceRole) :
    fiveGargas c r = if c = .abl ∧ r = .principal then
      ["pañcagargarūpyam", "pañcagargamayam"] else [] := by
  cases c <;> cases r <;> decide

/-! ## First manifestation

Himavat and Darada refer to the two river examples with a feminine
adjective. Vidūra refers to a masculine gemstone. The latter example
presupposes the source attribution in the commentary and says nothing
about the location of extraction. -/

def manifest (o : B083.Origin) (a : Affix) : List String :=
  match o, a with
  | .himavat, .«aṇ» =>
    if B064.fromSuffix "aṇ" false = .ngip then
      longI (String.mk (B070.raiseFirst "himavat".toList) ++ "a") else []
  | .darada, .«aṇ» =>
    if B064.fromSuffix "aṇ" false = .ngip then
      (ordinary "darada" .«aṇ»).toList.flatMap longI else []
  | .vidura, .«ñya» => (ordinary "vidūra" .«ñya»).toList.flatMap (nom .masc)
  | _, _ => []

def appears (c : Case) (t : B083.Appearance) (o : B083.Origin) :=
  (B083.emerges (support c) t o).flatMap (manifest o)

def adjective : B083.Origin → String
  | .himavat => "haimavatī"
  | .darada => "dāradī"
  | .vidura => "vaidūryaḥ"

-- coverage: 4.3.83 | appears_eq | First manifestation with ablative support yields the agreed adjective in each of three citation contexts.
-- coverage: 4.3.84 | appears_eq | At Vidūra only the selected ñya survives as the gemstone adjective.
-- connects: Panini.Batch.B083 | Panini.Batch.B084 | appears_eq | The differing affixes selected on Darada and Vidūra reach graded stems with distinct endings.
theorem appears_eq (c : Case) (t : B083.Appearance) (o : B083.Origin) :
    appears c t o = if c = .abl ∧ t = .first then [adjective o] else [] := by
  cases c <;> cases t <;> cases o <;> decide

theorem recover_origin (c : Case) (t : B083.Appearance) (o p : B083.Origin) :
    adjective p ∈ appears c t o ↔ c = .abl ∧ t = .first ∧ p = o := by
  have uniq : adjective p = adjective o ↔ p = o := by cases p <;> cases o <;> decide
  rw [appears_eq]
  split <;> simp_all [and_assoc]


/-! ## A single place in three case frames

A person arriving from Srughna, the road or messenger going to it,
and a resident can all give sraughnaḥ. A gate leading out toward it
shares the adjective stem but here agrees in the neuter. The case of
the possessor is a second input in the residence construction.
-/

inductive Reading where
  | arrived (r : SourceRole)
  | goes (ref : Referent)
  | leads (ref : Referent)
  | lives (possessor : Case)
  deriving DecidableEq, Repr

def placeAffixes (c : Case) : Reading → List Affix
  | .arrived r => B083.fromSource (support c) r (.place .srughna)
  | .goes x => B083.directed (support c) .goesTo x
  | .leads x => B083.directed (support c) .leadsOutTo x
  | .lives _ => []

def plans (u : B084.Profile) (c : Case) (q : Reading) : List B084.Plan :=
  match q with
  | .lives p => (B084.residence u c p "srughna" .«aṇ»).toList
  | _ => (placeAffixes c q).filterMap fun
    | .«aṇ» => some (B084.attach "srughna" .«aṇ»)
    | _ => none

def placeForms (u : B084.Profile) (c : Case) (q : Reading) :=
  let g := match q with
    | .leads _ => Paradigm.Gender.neuter
    | _ => .masc
  (plans u c q).flatMap fun p => (B084.simpleStem p).toList.flatMap (nom g)

def Compatible (u : B084.Profile) (c : Case) : Reading → Prop
  | .arrived r => c = .abl ∧ r = .principal
  | .goes x => c = .acc ∧ (x = .road ∨ x = .messenger)
  | .leads x => c = .acc ∧ x = .gate
  | .lives p => c = .nom ∧ p = .gen ∧ "srughna" ∈ u.current

local instance (u : B084.Profile) (c : Case) (q : Reading) :
    Decidable (Compatible u c q) := by cases q <;> unfold Compatible <;> infer_instance

-- coverage: 4.3.74 | plans_eq | Only a principal ablative departure qualifies on the incoming reading.
-- coverage: 4.3.85 | plans_eq | In the same place-name paradigm the destination instead requires accusative and a road or messenger.
-- coverage: 4.3.86 | plans_eq | For the outward orientation a gate alone supports this accusative target.
-- coverage: 4.3.89 | plans_eq | Residence needs a current fact and a nominative with genitive possessor despite the same surface stem.
-- connects: Panini.Batch.B083 | Panini.Batch.B084 | plans_eq | Characterize all three support cases at Srughna and the common selected plan.
theorem plans_eq (u : B084.Profile) (c : Case) (q : Reading) :
    plans u c q =
      if Compatible u c q then [B084.attach "srughna" .«aṇ»] else [] := by
  cases q with
  | lives p =>
    simp [plans, B084.residence, B084.asya, Compatible, Bool.and_eq_true, and_assoc]
    split <;> rfl
  | arrived r => cases c <;> cases r <;> rfl
  | goes x | leads x => cases c <;> cases x <;> rfl

def recover (u : B084.Profile) (hypotheses : List (Case × Reading)) (word : String) :=
  hypotheses.filter fun q => word ∈ placeForms u q.1 q.2

theorem recover_iff (u : B084.Profile) (hs : List (Case × Reading)) (c : Case)
    (q : Reading) (w : String) :
    (c, q) ∈ recover u hs w ↔
      (c, q) ∈ hs ∧ Compatible u c q ∧
      w = (if q = .leads .gate then "sraughnam" else "sraughnaḥ") := by
  have hm : (ordinary "srughna" .«aṇ»).toList.flatMap (nom .masc) = ["sraughnaḥ"] := by decide
  have hn : (ordinary "srughna" .«aṇ»).toList.flatMap (nom .neuter) = ["sraughnam"] := by decide
  unfold ordinary at hm hn
  simp only [recover, List.mem_filter, decide_eq_true_eq, placeForms, plans_eq]
  by_cases h : Compatible u c q
  · rw [if_pos h]
    cases q with
    | leads x =>
      have he : x = .gate := h.2
      subst x
      simp [hm, hn, h]
    | _ => simp [hm, hn, h]
  · simp [h]

def trials : List (Case × Reading) :=
  [(.abl, .arrived .principal), (.acc, .arrived .principal), (.abl, .arrived .incidental),
   (.acc, .goes .road), (.acc, .goes .messenger), (.acc, .goes .caravan),
   (.acc, .leads .gate), (.acc, .leads .person), (.nom, .lives .gen)]

theorem placeAmbiguity :
    recover {current := ["srughna"]} trials "sraughnaḥ" =
      [(.abl, .arrived .principal), (.acc, .goes .road), (.acc, .goes .messenger),
       (.nom, .lives .gen)] ∧
    recover {ancestral := ["srughna"]} trials "sraughnaḥ" =
      [(.abl, .arrived .principal), (.acc, .goes .road), (.acc, .goes .messenger)] ∧
    recover {} trials "sraughnam" = [(.acc, .leads .gate)] := by decide


/-! ## Accusative subjects of books

Retain the inherited cha on the vṛddha subject Śārīraka. B084's
sample of the additional 4.3.88 prescription is tested on its four
names and the explicitly excluded devāsura. Its default aṇ is not
a general resolver of the earlier suffixes. Narratives with lup and
general dvandva membership are outside these two samples.
-/

inductive Subject where
  | prior (t : B083.Topic)
  | sisukranda | yamasabha | indrajanana | pradyumnagamana | devasura
  deriving DecidableEq, Repr

def Subject.base : Subject → String
  | .prior t => Provenance.topicStem t
  | .sisukranda => "śiśukranda"
  | .yamasabha => "yamasabha"
  | .indrajanana => "indrajanana"
  | .pradyumnagamana => "pradyumnāgamana"
  | .devasura => "devāsura"

def restricted (c : Case) (r : Referent) (s : Subject) :=
  (B084.workOn s.base c (decide (r = .book))).bind B084.simpleStem

def work (c : Case) (r : Referent) (s : Subject) :=
  match s with
  | .prior t => Provenance.written c t r
  | _ => restricted c r s

/-- Exactly where replacing the inherited scheme with the later
selector on its own would lose a licensed form. -/
-- connects: Panini.Derivation.Provenance | Panini.Batch.B084 | competing | Compare the supplied vṛddha, ordinary and listed book readings across all cases and referents.
theorem competing (c : Case) (r : Referent) (s : Subject) :
    work c r s ≠ restricted c r s ↔ c = .acc ∧ r = .book ∧ s = .prior .sariraka := by
  cases s with
  | prior t =>
    simp only [work, Provenance.title_eq, restricted, B084.workOn, Subject.base]
    by_cases h : c = .acc <;> by_cases b : r = .book <;>
      simp [h, b] <;> cases t <;> decide
  | _ => simp [work]

def bookForms (c : Case) (r : Referent) (s : Subject) :=
  let g := match s with
    | .indrajanana | .pradyumnagamana | .devasura => Paradigm.Gender.neuter
    | _ => .masc
  (work c r s).toList.flatMap (nom g)

def title : Subject → String
  | .prior .subhadra => "saubhadraḥ"
  | .prior .yayati => "yāyātaḥ"
  | .prior .sariraka => "śārīrakīyaḥ"
  | .sisukranda => "śiśukrandīyaḥ"
  | .yamasabha => "yamasabhīyaḥ"
  | .indrajanana => "indrajananīyam"
  | .pradyumnagamana => "pradyumnāgamanīyam"
  | .devasura => "daivāsuram"

-- coverage: 4.3.87 | books_eq | Accusative topic and a book are jointly required across the inherited and special samples, excluding a palace.
-- coverage: 4.3.88 | books_eq | All four named cha outcomes and the excluded devāsura receive their direct-case spellings.
-- connects: Panini.Batch.B084 | Panini.Grammar.Paradigm | books_eq | Feed the topic-conditioned alternatives to masculine or neuter nominative realization.
theorem books_eq (c : Case) (r : Referent) (s : Subject) :
    bookForms c r s = if c = .acc ∧ r = .book then [title s] else [] := by
  by_cases h : c = .acc ∧ r = .book
  · obtain ⟨rfl, rfl⟩ := h
    cases s with
    | prior t => cases t <;> decide
    | _ => decide
  · have no : restricted c r s = none := by
      simp [restricted, B084.workOn, h]
    have blocked : work c r s = none := by
      cases s with
      | prior t => simp [work, Provenance.title_eq, h]
      | _ => exact no
    simp [bookForms, blocked, h]

theorem recoverTitle (c : Case) (r : Referent) (s t : Subject) :
    title t ∈ bookForms c r s ↔ c = .acc ∧ r = .book ∧ t = s := by
  have unique : title t = title s ↔ t = s := by
    cases t with
    | prior x =>
      cases s with
      | prior y => cases x <;> cases y <;> decide
      | _ => cases x <;> decide
    | _ =>
      cases s with
      | prior y => cases y <;> decide
      | _ => decide
  rw [books_eq]
  split <;> simp_all [and_assoc]


end Panini.Derivation.PointOfOrigin
