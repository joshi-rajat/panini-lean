import Panini.Batch.B074
import Panini.Batch.B075
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Grammar.Paradigm

/-!
# Collectives and territories from a shared genitive source

The genitive in a paraphrase names the members or the holders of a domain.
Supply the related base, source case, sense and (for viṣaya) the judgment
that the domain is a country. The output has its own case and number.
A failure means no entry in this sample. In particular, the lists of
peoples are samples, and other ways of forming collectives remain open.

Use the Kāśikā's neuter collective examples and masculine country examples
as two inflectional frames. This is a choice of readings, with no attempt
to deduce the gender of place names. In particular, the Bālamanoramā on
4.2.54 also gives neuter examples. The formation is unaccented.

Kāśikā, with the numbering of the project's sūtrapāṭha
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.40.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.41.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.54.htm
-/

namespace Panini.Derivation.Collective

open Batch Grammar Integration

/-- The closed stock fixes the lexical and accent classes assumed in B074.
The name of a people is supplied in the reading intended by B075. -/
inductive Base where
  | ukshan | ushtra | urabhra | rajan | rajanya | rajaputra | vatsa | manushya | aja
  | kedara | kavacin | apupa | dhenu
  | shibi | devayana | malava | bhauriki | vaipeya | aishukari | sarasyayana
  deriving DecidableEq, Repr

def slp : Base → String
  | .ukshan => "ukzan" | .ushtra => "uzwra" | .urabhra => "uraBra"
  | .rajan => "rAjan" | .rajanya => "rAjanya" | .rajaputra => "rAjaputra"
  | .vatsa => "vatsa" | .manushya => "manuzya" | .aja => "aja"
  | .kedara => "kedAra" | .kavacin => "kavacin" | .apupa => "apUpa"
  | .dhenu => "Denu" | .shibi => "Sibi" | .devayana => "devayAna"
  | .malava => "mAlava" | .bhauriki => "BOriki" | .vaipeya => "vEpeya"
  | .aishukari => "EzukAri" | .sarasyayana => "sArasyAyana"

/-- SLP1 to IAST on the letters used below. -/
def printSounds (xs : List Char) : String :=
  String.join (xs.map fun x => match x with
    | 'A' => "ā" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'D' => "dh" | 'B' => "bh" | 'w' => "ṭ" | 'z' => "ṣ" | 'S' => "ś"
    | _ => String.singleton x)

def name (b : Base) := printSounds (slp b).toList

inductive Sense where
  | group | domain (land : Bool)
  deriving DecidableEq, Repr

/-- As in B074, N, J and Th encode ṇ, ñ and ṭh in the name of an affix. -/
inductive Suffix where
  | aN | vuJ | yaJ | ThaJ | Thak | vidhal | bhaktal
  deriving DecidableEq, Repr

def ofEarly : B074.Affix → Option Suffix
  | .aN => some .aN | .vuJ => some .vuJ | .yaJ => some .yaJ
  | .ThaJ => some .ThaJ | .Thak => some .Thak | _ => none

def ofLate : B075.Affix → Option Suffix
  | .vuY => some .vuJ | .viDal => some .vidhal | .Baktal => some .bhaktal
  | _ => none

def source : B075.Vibhakti → B074.SourceCase
  | .gen => .gen | .nom => .nom | _ => .other

def early : Sense → B074.Sense
  | .group => .collection | .domain land => .domain land

def special (b : Base) (v : B075.Vibhakti) : Sense → Option Suffix
  | .group => none
  | .domain land => (B075.territory v land (name b)).bind ofLate

/-- The 4.2.53–54 country provisions have priority over the inherited aṇ.
B074 already limits that default to two witnesses in this lexicon. -/
def choose (b : Base) (v : B075.Vibhakti) (r : Sense) : List Suffix :=
  match special b v r with
  | some a => [a]
  | none => (B074.license (source v) (early r) (name b)).filterMap ofEarly

-- coverage: 4.2.37 | genitive | A collective retains the genitive throughout the selected exceptions.
-- coverage: 4.2.52 | genitive | The genitive survives the change of heading, which also requires the territorial sense of viṣaya.
-- connects: Panini.Batch.B074 | Panini.Batch.B075 | genitive | The source restriction applies through both the ordinary and the special country branches.
theorem genitive (b : Base) (v : B075.Vibhakti) (r : Sense) :
    choose b v r ≠ [] → v = .gen ∧ r ≠ .domain false := by
  cases r with
  | group =>
    cases v <;> intro h <;> first | exact ⟨rfl, by decide⟩ | exact False.elim (h rfl)
  | domain land =>
    cases land <;> cases v <;> intro h <;>
      first | exact ⟨rfl, by decide⟩ | exact False.elim (h rfl)

/-- An explicit classification independent of the order of string tests. -/
def country : Base → List Suffix
  | .ushtra | .shibi => [.aN]
  | .rajanya | .devayana | .malava => [.vuJ]
  | .bhauriki | .vaipeya => [.vidhal]
  | .aishukari | .sarasyayana => [.bhaktal]
  | _ => []

-- coverage: 4.2.53 | country_exact | Rājanya, devayāna and mālava get vuñ in place of aṇ in a genitive territorial frame.
-- coverage: 4.2.54 | country_exact | Two names per list select vidhal and bhaktal respectively, excluding both aṇ and the reversed assignment.
-- connects: Panini.Batch.B074 | Panini.Batch.B075 | country_exact | All nine sampled territories are classified, including B074's two ordinary aṇ cases.
theorem country_exact (b : Base) (v : B075.Vibhakti) (land : Bool) :
    choose b v (.domain land) =
      if v = .gen ∧ land = true then country b else [] := by
  split
  · next h => obtain ⟨rfl, rfl⟩ := h; cases b <;> decide
  · next h =>
      apply Decidable.byContradiction
      intro bad
      obtain ⟨hv, hr⟩ := genitive b v _ bad
      cases land <;> simp_all

-- connects: Panini.Batch.B074 | Panini.Batch.B075 | both_senses | Exact overlap of collective and territorial support inside the chosen lexicon.
theorem both_senses (b : Base) :
    (choose b .gen .group ≠ [] ∧ choose b .gen (.domain true) ≠ []) ↔
      b = .rajanya ∨ b = .ushtra := by
  cases b <;> decide

/-!
## From a marked suffix to a stem

Use the visible exponents after it removal. The marker still controls
initial strengthening, and the nasal specification of vu is retained.
The ṭha substitution sees the original environment. Only vowel- and
y-initial exponents in this inventory induce the bha operations used
here. Retention of y for rājanya and manuṣya before aka follows the
Kāśikā on 4.2.39. The diagnostic without that local exception is shown
below. We assume these bases, with no independent word boundary or
other competing changes of the first vowel.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
-/

def marker : Suffix → B170.Marker
  | .aN => .nit
  | .vuJ | .yaJ | .ThaJ => .nyit
  | .Thak => .kit
  | .vidhal | .bhaktal => .plain

def exponent (b : Base) : Suffix → List Char
  | .aN => ['a']
  | .vuJ => B159.glideAffix true ['v', 'u']
  | .yaJ => ['y', 'a']
  | .ThaJ | .Thak => B173.thaSuffix (slp b) "" ['W', 'a']
  | .vidhal => "viDa".toList
  | .bhaktal => "Bakta".toList

def graded (b : Base) (a : Suffix) :=
  B170.strengthen (.taddhita (marker a) false) (slp b).toList

def body (b : Base) (a : Suffix) : List Char :=
  let x := graded b a
  match (exponent b a).head? with
  | some 'a' | some 'i' | some 'y' =>
    B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) x)
  | _ => x

def stem (b : Base) (a : Suffix) : String :=
  printSounds (body b a ++ exponent b a)

def derive (b : Base) (v : B075.Vibhakti) (r : Sense) : List (Suffix × String) :=
  (choose b v r).map (fun a => (a, stem b a))

theorem derive_iff (b : Base) (v : B075.Vibhakti) (r : Sense) (a : Suffix) (w : String) :
    (a, w) ∈ derive b v r ↔ a ∈ choose b v r ∧ stem b a = w := by
  simp [derive, and_left_comm, and_assoc]

/-- Both sides retain the marker and the spelling, so a dropped suffix
or conflation of ṭhañ and ṭhak would falsify this test. -/
-- connects: Panini.Batch.B074 | Panini.Batch.B158 | group_agreement | The SLP1 bha edits reproduce all selected collective outputs in the IAST model, including the three n-stems.
-- connects: Panini.Batch.B074 | Panini.Batch.B159 | group_agreement | The independently expanded vu agrees with B074's collective spelling for every licensed vuñ.
-- connects: Panini.Batch.B074 | Panini.Batch.B170 | group_agreement | The marker-driven first-vowel operation agrees with the IAST collective model on the complete sample.
-- connects: Panini.Batch.B074 | Panini.Batch.B173 | group_agreement | Substitution of ik or k feeds the ṭhañ and ṭhak spellings of the collective model.
theorem group_agreement (b : Base) :
    (derive b .gen .group).map (fun p => (some p.1, p.2)) =
    (B074.group (name b)).map (fun p => (ofEarly p.1, p.2)) := by
  cases b <;> decide

-- coverage: 4.2.39 | named_series | The nine explicitly named bases select vuñ and reach their collective stems.
-- coverage: 7.1.1 | named_series | Expansion of nasal vu into aka after each named collective base.
-- coverage: 6.4.144 | named_series | Loss of final an before the expanded vowel-initial suffix on ukṣan and rājan.
-- coverage: 7.2.117 | named_series | Initial strengthening before vuñ on the nine named collective bases.
theorem named_series :
    let names : List Base := [.ukshan, .ushtra, .urabhra, .rajan, .rajanya,
      .rajaputra, .vatsa, .manushya, .aja]
    names.map name = B074.names39 ∧
    names.map (fun b => derive b .gen .group) =
      ["aukṣaka", "auṣṭraka", "aurabhraka", "rājaka", "rājanyaka",
       "rājaputraka", "vātsaka", "mānuṣyaka", "ājaka"].map (fun w => [(.vuJ, w)]) := by
  decide +kernel

/-- The regular postconsonantal patronymic y deletion would predict
different stems. The two lexical exceptions preserve y while losing a. -/
-- coverage: 6.4.148 | keep_y | Final a disappears before aka even where y survives in rājanya and manuṣya.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | keep_y | Applying the nonexceptional patronymic edit to the expanded vu environment would lose the preserved glide.
theorem keep_y :
    let regular := fun b =>
      printSounds (B158.yaEdit .patronymic (.tad .other) (graded b .vuJ) ++ exponent b .vuJ)
    regular .rajanya = "rājanaka" ∧ regular .manushya = "mānuṣaka" ∧
    stem .rajanya .vuJ = "rājanyaka" ∧ stem .manushya .vuJ = "mānuṣyaka" := by
  decide

-- coverage: 4.2.40 | field_choices | Kedāra keeps both yañ and vuñ but rejects inanimate ṭhak despite a homographic output.
-- coverage: 4.2.41 | field_choices | Ṭhañ reaches both kavacin and kedāra, with neither of the two earlier options on kavacin.
-- coverage: 7.3.50 | field_choices | The ordinary ik exponent occurs on kedāra and kavacin in their selected ṭhañ derivations.
theorem field_choices :
    derive .kedara .gen .group =
      [(.yaJ, "kaidārya"), (.vuJ, "kaidāraka"), (.ThaJ, "kaidārika")] ∧
    derive .kavacin .gen .group = [(.ThaJ, "kāvacika")] ∧
    B074.baseline (name .kedara) = [.Thak] ∧
    stem .kedara .Thak = stem .kedara .ThaJ ∧
    .Thak ∉ choose .kedara .gen .group := by decide +kernel

-- coverage: 4.2.47 | ordinary_thak | Ṭhak on the inanimate apūpa and on the separately named dhenu.
-- coverage: 7.2.118 | ordinary_thak | Both selected ṭhak collectives take first-vowel strengthening.
-- coverage: 7.3.51 | ordinary_thak | Dhenu takes k, preserving final u, in contrast to ik after apūpa.
theorem ordinary_thak :
    derive .apupa .gen .group = [(.Thak, "āpūpika")] ∧
    derive .dhenu .gen .group = [(.Thak, "dhainuka")] ∧
    exponent .apupa .Thak = "ika".toList ∧ exponent .dhenu .Thak = "ka".toList := by
  decide

-- connects: Panini.Batch.B075 | Panini.Batch.B170 | land_outputs | The vuñ territories take initial strengthening and the two ordered lists retain the full base with plain affixes.
theorem land_outputs :
    let places := fun b => derive b .gen (.domain true)
    places .shibi = [(.aN, "śaiba")] ∧ places .ushtra = [(.aN, "auṣṭra")] ∧
    places .rajanya = [(.vuJ, "rājanyaka")] ∧
    places .devayana = [(.vuJ, "daivayānaka")] ∧ places .malava = [(.vuJ, "mālavaka")] ∧
    places .bhauriki = [(.vidhal, "bhaurikividha")] ∧
    places .vaipeya = [(.vidhal, "vaipeyavidha")] ∧
    places .aishukari = [(.bhaktal, "aiṣukāribhakta")] ∧
    places .sarasyayana = [(.bhaktal, "sārasyāyanabhakta")] := by
  decide +kernel

/-! ## Inflection and recovery of a reading from a word at pause -/

def gender : Sense → Paradigm.Gender
  | .group => .neuter
  | .domain _ => .masc

def spellings (s : String) (r : Sense) (c : B063.Case) (n : B063.Count) : List String :=
  match Retroflex.base? s with
  | none => []
  | some x => Paradigm.forms x (gender r) c n

def words (b : Base) (v : B075.Vibhakti) (r : Sense) (c : B063.Case)
    (n : B063.Count) : List String :=
  (choose b v r).flatMap fun a => spellings (stem b a) r c n

/-- Hold the source and its syntactic case fixed. Infer the relation,
technical suffix, case and number of the output. -/
def analyze (b : Base) (v : B075.Vibhakti) (w : String) :
    List (Sense × Suffix × B063.Case × B063.Count) :=
  [Sense.group, .domain true].flatMap fun r =>
    (choose b v r).flatMap fun a =>
      (Paradigm.analyze (stem b a) (gender r) w).map fun cn => (r, a, cn)

private theorem inverse_cell (s w : String) (r : Sense) (c : B063.Case) (n : B063.Count) :
    (c, n) ∈ Paradigm.analyze s (gender r) w ↔ w ∈ spellings s r c n := by
  cases h : Retroflex.base? s <;> simp [Paradigm.analyze, spellings, h, Paradigm.mem_search_iff]

-- connects: Panini.Batch.B075 | Panini.Grammar.Paradigm | analysis_exact | Recover precisely the licensed suffixes and cells, including the inherited country conditions.
theorem analysis_exact (b : Base) (v : B075.Vibhakti) (r : Sense) (a : Suffix)
    (c : B063.Case) (n : B063.Count) (w : String) :
    (r, a, c, n) ∈ analyze b v w ↔
      a ∈ choose b v r ∧ w ∈ spellings (stem b a) r c n := by
  simp only [analyze, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, ha, _, hw, rfl, rfl, rfl⟩
    exact ⟨ha, (inverse_cell _ _ _ _ _).mp hw⟩
  · rintro ⟨ha, hw⟩
    have hr : r ∈ [Sense.group, .domain true] := by
      have hv := (genitive b v r (List.ne_nil_of_mem ha)).2
      cases r with
      | group => simp
      | domain land => cases land <;> simp_all
    exact ⟨r, hr, a, ha, (c, n), (inverse_cell _ _ _ _ _).mpr hw, rfl, rfl, rfl⟩

-- connects: Panini.Batch.B074 | Panini.Grammar.Paradigm | generate_iff | Output generation and suffix-preserving recovery agree for every source, target slot and spelling.
theorem generate_iff (b : Base) (v : B075.Vibhakti) (r : Sense)
    (c : B063.Case) (n : B063.Count) (w : String) :
    w ∈ words b v r c n ↔ ∃ a, (r, a, c, n) ∈ analyze b v w := by
  simp only [words, List.mem_flatMap, analysis_exact]

/-- Each selected suffix really does give a supported a-stem.
Testing with List.all avoids quantification over arbitrary strings. -/
-- connects: Panini.Batch.B075 | Panini.Integration.Retroflex | parsed | Every selected collective and territory stem enters the a-stem paradigm parser.
theorem parsed {b : Base} {v : B075.Vibhakti} {r : Sense} {a : Suffix}
    (ha : a ∈ choose b v r) : (Retroflex.base? (stem b a)).isSome = true := by
  obtain ⟨rfl, hr⟩ := genitive b v r (List.ne_nil_of_mem ha)
  have all : (choose b .gen r).all (fun t => (Retroflex.base? (stem b t)).isSome) = true := by
    cases r with
    | group => cases b <;> decide +kernel
    | domain land =>
      cases land
      · contradiction
      · cases b <;> decide +kernel
  exact List.all_eq_true.mp all a ha

theorem productive (b : Base) (v : B075.Vibhakti) (r : Sense)
    (c : B063.Case) (n : B063.Count) :
    words b v r c n ≠ [] ↔ choose b v r ≠ [] := by
  constructor
  · intro hw h
    exact hw (by simp [words, h])
  · intro h
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨base, hb⟩ := Option.isSome_iff_exists.mp (parsed ha)
    apply List.ne_nil_of_mem (a := Paradigm.form base (gender r) c n)
    apply List.mem_flatMap.mpr
    exact ⟨a, ha, by simpa [spellings, hb] using Paradigm.form_mem base (gender r) c n⟩

/-! ## When can an inflected spelling hide the change of relation? -/

private theorem rajanya_forms (c : B063.Case) (n : B063.Count) :
    words .rajanya .gen .group c n = Paradigm.forms "rājanyak" .neuter c n ∧
    words .rajanya .gen (.domain true) c n = Paradigm.forms "rājanyak" .masc c n := by
  have hg : choose .rajanya .gen .group = [.vuJ] := by decide
  have hd : choose .rajanya .gen (.domain true) = [.vuJ] := by decide
  have hb : Retroflex.base? (stem .rajanya .vuJ) = some "rājanyak" := by decide
  simp [words, hg, hd, spellings, hb, gender]

private theorem ushtra_disjoint (c : B063.Case) (n : B063.Count) :
    ∀ w ∈ words .ushtra .gen .group c n, w ∉ words .ushtra .gen (.domain true) c n := by
  have hg : choose .ushtra .gen .group = [.vuJ] := by decide
  have hd : choose .ushtra .gen (.domain true) = [.aN] := by decide
  have bg : Retroflex.base? (stem .ushtra .vuJ) = some "auṣṭrak" := by decide
  have bd : Retroflex.base? (stem .ushtra .aN) = some "auṣṭr" := by decide
  simp only [words, hg, hd, spellings, bg, bd, gender, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  cases c <;> cases n <;> decide +kernel

private theorem distinct_direct (c : B063.Case) (n : B063.Count)
    (h : ¬ ((c ≠ .nom ∧ c ≠ .acc) ∨ (c = .acc ∧ n = .sg))) :
    ∀ w ∈ Paradigm.forms "rājanyak" .neuter c n, w ∉ Paradigm.forms "rājanyak" .masc c n := by
  cases c <;> cases n <;> first | exact False.elim (h (by decide)) | decide +kernel

/-- With the source name and output slot fixed, the two relations can
give the very same word precisely on rājanya, in all oblique cells and
the accusative singular. Both pause variants count in the ablative.
This uses the two gender frames stated above. -/
-- connects: Panini.Batch.B074 | Panini.Batch.B075 | shared_word_iff | Going from samūha to viṣaya preserves the inflected spelling only for the shared vuñ stem, in specified cells.
-- connects: Panini.Batch.B075 | Panini.Grammar.Paradigm | shared_word_iff | The masculine country and neuter collective readings coincide in exactly the obliques and accusative singular of rājanyaka.
theorem shared_word_iff (b : Base) (v : B075.Vibhakti) (c : B063.Case) (n : B063.Count)
    (w : String) :
    (w ∈ words b v .group c n ∧ w ∈ words b v (.domain true) c n) ↔
      b = .rajanya ∧ v = .gen ∧
      ((c ≠ .nom ∧ c ≠ .acc) ∨ (c = .acc ∧ n = .sg)) ∧
      w ∈ Paradigm.forms "rājanyak" .masc c n := by
  obtain ⟨hg, hd⟩ := rajanya_forms c n
  constructor
  · rintro ⟨wg, wd⟩
    have ng := (productive _ _ _ _ _).mp (List.ne_nil_of_mem wg)
    have nd := (productive _ _ _ _ _).mp (List.ne_nil_of_mem wd)
    obtain ⟨rfl, _⟩ := genitive _ _ _ ng
    rcases (both_senses b).mp ⟨ng, nd⟩ with rfl | rfl
    · rw [hg] at wg
      rw [hd] at wd
      exact ⟨rfl, rfl, Decidable.byContradiction (fun h => distinct_direct c n h w wg wd), wd⟩
    · exact False.elim (ushtra_disjoint c n w wg wd)
  · rintro ⟨rfl, rfl, h, hw⟩
    rw [hg, hd, ← (Paradigm.gender_agreement_iff _ c n).mpr h]
    exact ⟨hw, hw⟩

theorem controls :
    words .rajanya .gen .group .nom .sg = ["rājanyakam"] ∧
    words .rajanya .gen (.domain true) .nom .sg = ["rājanyakaḥ"] ∧
    words .ushtra .gen .group .nom .sg = ["auṣṭrakam"] ∧
    words .ushtra .gen (.domain true) .nom .sg = ["auṣṭraḥ"] ∧
    words .kedara .gen .group .nom .sg = ["kaidāryam", "kaidārakam", "kaidārikam"] ∧
    words .bhauriki .gen (.domain true) .nom .sg = ["bhaurikividhaḥ"] ∧
    words .aishukari .gen (.domain true) .nom .sg = ["aiṣukāribhaktaḥ"] ∧
    words .rajanya .acc .group .nom .sg = [] ∧
    words .rajanya .gen (.domain false) .nom .sg = [] := by
  decide +kernel

theorem readings :
    analyze .rajanya .gen "rājanyakam" =
      [(.group, .vuJ, .nom, .sg), (.group, .vuJ, .acc, .sg),
       (.domain true, .vuJ, .acc, .sg)] ∧
    analyze .kedara .gen "kaidārikam" =
      [(.group, .ThaJ, .nom, .sg), (.group, .ThaJ, .acc, .sg)] ∧
    analyze .rajanya .instr "rājanyakam" = [] := by
  decide +kernel

end Panini.Derivation.Collective
