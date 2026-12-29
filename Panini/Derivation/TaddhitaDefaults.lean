import Panini.Batch.B067
import Panini.Batch.B077
import Panini.Batch.B078
import Panini.Batch.B158
import Panini.Derivation.Patronymic
import Panini.Grammar.Paradigm

/-!
# Competing taddhitas and the evidence left in the word

Kāśikā ad 4.1.82–92, especially the series under 92 and the contrasting
derivations under 88–91. Rule codes elsewhere in the program use the
numbering of the project text (iñ-aṇ and vṛddha-cha at 4.2.112 and 114).
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.92.htm

Inputs are disambiguated lexical stems, dependency links and the relevant
sense. All output is unaccented. In particular aṇ and añ cannot be
distinguished by their exponents here. No claim about other analyses of
the names, gaṇa completeness, Vedic variants or productive parsing.
-/

namespace Panini.Derivation.TaddhitaDefaults

open Panini.Batch Panini.Grammar

/-- SLP1 projection of just the IAST inputs below, which contain no ai or au. -/
private def project (w : String) : String :=
  String.mk (w.toList.map fun
    | 'ā' => 'A' | 'ī' => 'I' | 'ś' => 'S' | 'ṣ' => 'z' | 'ṃ' => 'M'
    | 'ṇ' => 'R' | 'ṭ' => 'w' | 'ṛ' => 'f' | c => c)

/-- Also read the new diphthongs and the aspirated ph in the pupil examples. -/
private def spell (w : String) : String :=
  String.join (w.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'S' => "ś" | 'z' => "ṣ" | 'M' => "ṃ"
    | 'R' => "ṇ" | 'w' => "ṭ" | 'f' => "ṛ" | 'P' => "ph" | 'B' => "bh"
    | 'E' => "ai" | 'O' => "au" | c => String.singleton c)

inductive Parent where
  | upagu | daksa | asva | sata | gana | praja | sena
  | diti | aditi | utsa | udapana | stri | pums
  deriving DecidableEq, Repr

def parents : List Parent :=
  [.upagu, .daksa, .asva, .sata, .gana, .praja, .sena, .diti, .aditi,
   .utsa, .udapana, .stri, .pums]

def Parent.base : Parent → B067.Base
  | .upagu => .simple "upagu"
  | .daksa => .simple "dakṣa"
  | .asva => .compound "aśva" "pati"
  | .sata => .compound "śata" "pati"
  | .gana => .compound "gaṇa" "pati"
  | .praja => .compound "prajā" "pati"
  | .sena => .compound "senā" "pati"
  | .diti => .simple "diti"
  | .aditi => .simple "aditi"
  | .utsa => .simple "utsa"
  | .udapana => .simple "udapāna"
  | .stri => .simple "strī"
  | .pums => .simple "puṃs"

def Parent.name (p : Parent) : String :=
  match p.base with
  | .simple s => s
  | .compound x y => x ++ y

/-- Immediate descent. Test the a-final default only if no specific
proposal intervenes. Diti has the bare lexical reading here, excluding
the alternative expansion with ṅīṣ followed by ḍhak discussed ad 85. -/
def select (p : Parent) : B067.Introduction :=
  let i := B067.candidate p.base
  if i.rule = 41083 ∧ B068.regular p.name = .«iñ» then ⟨41095, .iNj⟩ else i

/-- Applying the short-a default last on the utsādi words would
change both the suffix and word. -/
-- coverage: 4.1.86 | block_inj | Two a-final utsādi entries block iñ even though the regular short-a test succeeds.
-- coverage: 4.1.95 | block_inj | Dakṣa takes the immediate descent iñ while the two lexical exceptions take añ.
-- connects: Panini.Batch.B067 | Panini.Batch.B068 | block_inj | Compare lexical selection to the regular descent test on the same name.
theorem block_inj (p : Parent) :
    (B068.regular p.name = .«iñ» ↔ p = .daksa ∨ p = .utsa ∨ p = .udapana) ∧
    (select p = ⟨41095, .iNj⟩ ↔ p = .daksa) ∧
    (select p = ⟨41086, .aNj⟩ ↔ p = .utsa ∨ p = .udapana) := by
  cases p <;> decide

/-- The ṇya exponent shares ya and initial strengthening with B077's
yañ in these examples. For snañ take the reduced base puṃ- and for
nañ test the dental nasal after grading. The two outputs are thus
pauṃsna and straiṇa. No general s-cluster simplification is assumed. -/
def attach (name : String) : B067.Affix → Option String
  | .aN => some (B077.attach name .aN)
  | .aNj => some (B077.attach name .aY)
  | .iNj => some (B077.attach name .iY)
  | .Nya => some (B077.attach name .yaY)
  | .Thak => some (B077.attach name .thak)
  | .naNj =>
    let left := B077.strengthen name.toList
    some (String.mk (left ++ [B197.inPada left, 'a']))
  | .snaNj => some (String.mk (B077.strengthen name.toList.dropLast) ++ "sna")
  | _ => none

/-- Masculine nominative singular at pause. Both the short a and the
short i stems in this sample take -s without a further junction edit. -/
def word (p : Parent) : List String :=
  ((attach (project p.name) (select p).suffix).toList).flatMap fun w =>
    Paradigm.pause (spell w ++ "s")

def citation : Parent → String
  | .upagu => "aupagavaḥ" | .daksa => "dākṣiḥ"
  | .asva => "āśvapataḥ" | .sata => "śātapataḥ" | .gana => "gāṇapataḥ"
  | .praja => "prājāpatyaḥ" | .sena => "saināpatyaḥ"
  | .diti => "daityaḥ" | .aditi => "ādityaḥ"
  | .utsa => "autsaḥ" | .udapana => "audapānaḥ"
  | .stri => "straiṇaḥ" | .pums => "pauṃsnaḥ"

-- coverage: 4.1.83 | words | Upagu takes aṇ with u to av at the suffix boundary.
-- coverage: 4.1.84 | words | Three listed pati compounds retain aṇ and end in -pataḥ.
-- coverage: 4.1.85 | words | Diti, Aditi and two unlisted pati compounds take ṇya.
-- coverage: 4.1.92 | words | Immediate descent gives the six Kāśikā contrasts and seven related masculine nominatives.
-- connects: Panini.Batch.B067 | Panini.Batch.B077 | words | Realize the winning lexical proposal with the relevant graded exponent and stem junction.
-- connects: Panini.Batch.B197 | Panini.Grammar.Paradigm | words | Initial strengthening, nasal retroflexion and the common pause operation in straiṇaḥ.
theorem words (p : Parent) :
    word p = [citation p] ∧
    ((select p).suffix = .aN ↔ p = .upagu ∨ p = .asva ∨ p = .sata ∨ p = .gana) ∧
    ((select p).suffix = .Nya ↔ p = .diti ∨ p = .aditi ∨ p = .praja ∨ p = .sena) := by
  cases p <;> decide

/-- Only one parent in this lexicon can give the direct word. -/
def recover (s : String) : Option Parent :=
  parents.find? (fun p => s ∈ word p)

theorem recover_iff (s : String) (p : Parent) :
    recover s = some p ↔ s ∈ word p := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun q => decide (s ∈ word q)) h)
  · rw [(words p).1, List.mem_singleton]
    rintro rfl
    cases p <;> decide

def sourceArg (head : Nat) (p : Parent) : B067.Argument :=
  ⟨p.base, .genitive, head⟩

/-- In a descent question none means keep the phrase. Include one
derivative per licensed lexical analysis, irrespective of repeated
occurrences of its source. Dependency parsing is supplied. -/
def options (head : Nat) (args : List B067.Argument) : List (Option String) :=
  let choices := B067.descentPlans head args
  none :: parents.flatMap fun p =>
    if B067.Plan.derivative (sourceArg head p) (B067.candidate p.base) ∈ choices
    then (word p).map some else []

-- coverage: 4.1.82 | options_iff | The phrase is available while a derivative identifies a genitive dependent of this particular head.
-- connects: Panini.Batch.B067 | Panini.Batch.B068 | options_iff | Dependency-sensitive plans produce exactly the words recovered after the immediate descent override.
theorem options_iff (head : Nat) (args : List B067.Argument) (s : String) :
    none ∈ options head args ∧ (some s ∈ options head args ↔
      ∃ p, recover s = some p ∧ sourceArg head p ∈ args) := by
  have key (p : Parent) :
      B067.Plan.derivative (sourceArg head p) (B067.candidate p.base) ∈
        B067.descentPlans head args ↔ sourceArg head p ∈ args := by
    rw [(B067.descent_plans_iff ..).2, B067.apatya_in_scope]
    simp [sourceArg]
  have all (p : Parent) : p ∈ parents := by cases p <;> decide
  simp [options, List.mem_flatMap, key, all, recover_iff, and_comm]

example :
    options 7 [sourceArg 8 .upagu, sourceArg 7 .utsa,
        {sourceArg 7 .daksa with role := .other}] = [none, some "autsaḥ"] ∧
    recover "autsiḥ" = none ∧ recover "āśvapatyaḥ" = none ∧
    recover "prājāpataḥ" = none := by decide

/-! A four-way neutralization of sense, using the neuter singular
examples ad 87. The respective inputs are already interpreted as
genitive, locative, ablative or dative. -/

inductive Relation where
  | collection | present | origin | benefit
  deriving DecidableEq, Repr

def Relation.code : Relation → Nat
  | .collection => 42037 | .present => 43053 | .origin => 43074 | .benefit => 51005

def paired (female : Bool) (r : Relation) : Option (List String) := do
  let p := if female then Parent.stri else Parent.pums
  let i ← B067.propose r.code p.base
  let stem ← attach (project p.name) i.suffix
  Paradigm.derive? (spell stem) .neuter .nom 1

-- coverage: 4.1.87 | paired_iff | In four illustrated senses, even in 5.1, the neuter distinguishes the two bases and cannot identify the relation.
-- connects: Panini.Batch.B067 | Panini.Grammar.Paradigm | paired_iff | The scope decision feeds the suffix pair and then neuter nominative singular realization.
theorem paired_iff (f g : Bool) (r s : Relation) :
    paired f r = some [if f then "straiṇam" else "pauṃsnam"] ∧
    (paired f r = paired g s ↔ f = g) := by
  have h (a : Bool) (b : Relation) :
      paired a b = some [if a then "straiṇam" else "pauṃsnam"] := by
    cases a <;> cases b <;> decide
  rw [h, h]
  cases f <;> cases g <;> decide

/-! For a forming dvigu, decide whether to elide the *new* affix
before strengthening. Compare the same five pots construed as an existing
compound with tasya idam. Outputs here are stems. The sense and the
proposed affix before luk are inputs in this experiment.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.63.htm
-/
inductive NumeralUse where
  | twoVedas | threeVedas | twoFathers | threeFathers | twoRecitations
  | prepared | belonging
  deriving DecidableEq, Repr

structure Compound where
  first : String
  number : Nat
  noun : String
  forming : Bool
  reading : Nat
  suffix : B067.Affix

def NumeralUse.input : NumeralUse → Compound
  | .twoVedas => ⟨"dvi", 2, "veda", true, 42059, .aN⟩
  | .threeVedas => ⟨"tri", 3, "veda", true, 42059, .aN⟩
  | .twoFathers => ⟨"dvi", 2, "devadatta", true, 41092, .iNj⟩
  | .threeFathers => ⟨"tri", 3, "devadatta", true, 41092, .iNj⟩
  | .twoRecitations => ⟨"dvi", 2, "pārāyaṇa", true, 44063, .Thak⟩
  | .prepared => ⟨"pañca", 5, "kapāla", true, 42016, .aN⟩
  | .belonging => ⟨"pañca", 5, "kapāla", false, 43120, .aN⟩

def Compound.raw (c : Compound) : String := c.first ++ c.noun

def Compound.layers (c : Compound) : List B067.Affix :=
  let x := if c.forming then B067.CompoundInput.forming c.number c.noun
    else .established c.number c.noun
  B067.attachNew x c.reading c.suffix []

def dvigu (u : NumeralUse) : Option String :=
  match u.input.layers with
  | [] => some u.input.raw
  | [s] => (attach (project u.input.raw) s).map spell
  | _ => none

def NumeralUse.stem : NumeralUse → String
  | .twoVedas => "dviveda" | .threeVedas => "triveda"
  | .twoFathers => "dvaidevadatti" | .threeFathers => "traidevadatti"
  | .twoRecitations => "dvaipārāyaṇika"
  | .prepared => "pañcakapāla" | .belonging => "pāñcakapāla"

-- coverage: 4.1.88 | dvigu_effect | The ungraded string identifies new-suffix luk on the sampled numeral uses, excluding descent, later ṭhak and the established compound.
-- connects: Panini.Batch.B067 | Panini.Batch.B077 | dvigu_effect | Suppressing the conditioning suffix prevents grading, even when the overt ending would still be a.
theorem dvigu_effect (u : NumeralUse) :
    dvigu u = some u.stem ∧
    (dvigu u = some u.input.raw ↔ u.input.layers = []) ∧
    (u.input.layers = [] ↔ u.input.forming = true ∧ u.input.reading ≠ 41092 ∧
      u.input.reading < 44002) := by
  cases u <;> decide

theorem same_compound :
    NumeralUse.prepared.input.raw = NumeralUse.belonging.input.raw ∧
    dvigu .prepared ≠ dvigu .belonging := by decide

/-! ## Pupils

Here it is the *previous* layer that is at issue. The plural gotra
comparison takes the earlier luk proposal as supplied. For a single
teacher we can also ask whether the yuvan reading survives.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
-/

open B071 (Family Tone Designation)

inductive Line where
  | garga | vatsa | yaska
  deriving DecidableEq, Repr

def Line.ancestor : Line → Patronymic.Founder
  | .garga => .garga | .vatsa => .vatsa | .yaska => .yaska

def Line.short : Line → String
  | .garga => "gārgīyāḥ" | .vatsa => "vātsīyāḥ" | .yaska => "yāskīyāḥ"

def Line.long : Line → String
  | .garga => "gārgyāyaṇīyāḥ" | .vatsa => "vātsyāyanīyāḥ" | .yaska => "yāskāyanīyāḥ"

/-- Give cha only when the surviving base satisfies the vṛddha test.
Before cha remove postconsonantal patronymic y in a final ya. -/
def chaPlural (base : String) : List String :=
  if .cha ∈ B078.basic base.toList .nonPlace then
    let residue := B158.yaEdit .patronymic (.tad .cha) base.toList
    let stem := spell (B077.attach (String.mk residue) .cha)
    (Paradigm.derive? stem .masc .nom 3).getD []
  else []

def teacher (l : Line) (d : Designation) : Patronymic.Reading :=
  Patronymic.reference l.ancestor d

def onPath (l : Line) (p : B068.Path) : List String :=
  if p = (teacher l .gotra).path then chaPlural (project (teacher l .gotra).stem)
  else if p = (teacher l .yuvan).path then chaPlural (project (teacher l .yuvan).stem)
  else []

-- coverage: 6.4.151 | render_paths | Before cha delete final postconsonantal patronymic y in gārgya and vātsya, preserving internal y of their longer forms.
-- coverage: 4.2.114 | render_paths | Vṛddha stems surviving on these six paths continue with cha and then masculine plural endings.
-- connects: Panini.Batch.B158 | Panini.Batch.B077 | render_paths | Y loss on the shorter yañ base precedes the īya realization of cha.
-- connects: Panini.Derivation.Patronymic | Panini.Batch.B078 | render_paths | The stems on the gotra and yuvan paths supply the first vowel for the cha test.
theorem render_paths (l : Line) (d : Designation) :
    onPath l (teacher l d).path = [if d = .gotra then l.short else l.long] := by
  cases l <;> cases d <;> decide

/-- Check the stem made available to further morphology by the
contact test on two plural yañ families. -/
def protectedBase (l : B007.Family) (r : Nat) (x : Sound) : String :=
  let stage := B067.visible r x (.gotra .yaNj true) []
  B007.patronymic l (if stage = [] then .founder else .gotra)

-- coverage: 4.1.89 | protect_iff | The earlier plural yañ loss of Garga or Vatsa is prevented precisely on vowel contact in the relevant scope.
-- connects: Panini.Batch.B067 | Panini.Batch.B007 | protect_iff | The surviving gotra layer determines whether the family base can continue by vṛddha-cha.
theorem protect_iff (l : B007.Family) (r : Nat) (x : Sound) :
    let n := if l = .garga then Line.garga else .vatsa
    chaPlural (project (protectedBase l r x)) = [n.short] ↔
      (41083 < r ∧ r < 44002) ∧ x ∈ decode .a 4 := by
  rw [← B067.contact_iff]
  cases h : B067.vowelContact r x <;>
    simp only [protectedBase, B067.visible, h] <;> cases l <;> decide

/-- The pupil suffix is supplied as the contemplated continuation.
If its onset or domain failed, we would keep the full younger path. -/
def pupils (l : Line) (f : Family) (t : Tone) : List String :=
  (Patronymic.beforeFurther l.ancestor f t (B067.beforeDiv 42114)
    (decide (Sound.i ∈ decode .a 4))).flatMap (onPath l)

private theorem onPath_iff (l : Line) (p : B068.Path) (s : String) :
    s ∈ onPath l p ↔
      (p = (teacher l .gotra).path ∧ s = l.short) ∨
      (p = (teacher l .yuvan).path ∧ s = l.long) := by
  have ne : (teacher l .gotra).path ≠ (teacher l .yuvan).path := by cases l <;> decide
  by_cases h : p = (teacher l .gotra).path
  · simp [h, ne, render_paths]
  by_cases k : p = (teacher l .yuvan).path
  · simp [k, Ne.symm ne, render_paths]
  simp [h, k, onPath]

/-- Every surviving long form identifies the yuvan option. For a short
form either the gotra or the yuvan reading suffices, even if the former
is independently excluded by a living ancestor. -/
-- coverage: 4.1.91 | pupils_iff | Optional phak or phiñ loss gives exactly the short and long pupil spellings allowed by these kinship and address conditions.
-- connects: Panini.Derivation.Patronymic | Panini.Batch.B068 | pupils_iff | Interpret every surviving path as an inflected pupil form, recovering both sources of the short form.
theorem pupils_iff (l : Line) (f : Family) (t : Tone) (s : String) :
    s ∈ pupils l f t ↔
      (s = l.short ∧ (Patronymic.eligible f t .gotra ∨ Patronymic.eligible f t .yuvan)) ∨
      (s = l.long ∧ Patronymic.eligible f t .yuvan) := by
  have ne : l.ancestor ≠ .upagu := by cases l <;> decide
  change s ∈ (Patronymic.beforeFurther l.ancestor f t true true).flatMap (onPath l) ↔ _
  simp only [List.mem_flatMap, onPath_iff, and_or_left, exists_or, teacher]
  simp only [← and_assoc, exists_and_right, exists_eq_right]
  simp [Patronymic.bare_path_iff, Patronymic.full_path_iff, ne, and_comm, or_and_right]

def readings (l : Line) (s : String) : List Designation :=
  [.gotra, .yuvan].filter (fun d =>
    s ∈ (B068.beforeFurther true true (teacher l d).path).flatMap (onPath l))

theorem readings_iff (l : Line) (d : Designation) (s : String) :
    d ∈ readings l s ↔ s = l.short ∨ (d = .yuvan ∧ s = l.long) := by
  have eq (k : Designation) :
      (B068.beforeFurther true true (teacher l k).path).flatMap (onPath l) =
        if k = .gotra then [l.short] else [l.short, l.long] := by
    cases l <;> cases k <;> decide
  cases d <;> simp [readings, eq]

theorem recover_teacher (l : Line) (f : Family) (t : Tone) (s : String) :
    s ∈ pupils l f t ↔ ∃ d ∈ readings l s, Patronymic.eligible f t d := by
  rw [pupils_iff]
  constructor
  · rintro (⟨hs, hg | hy⟩ | ⟨hs, hy⟩)
    · exact ⟨.gotra, (readings_iff ..).mpr (.inl hs), hg⟩
    · exact ⟨.yuvan, (readings_iff ..).mpr (.inl hs), hy⟩
    · exact ⟨.yuvan, (readings_iff ..).mpr (.inr ⟨rfl, hs⟩), hy⟩
  · rintro ⟨d, h, e⟩
    rcases (readings_iff ..).mp h with hs | ⟨rfl, hs⟩
    · exact .inl ⟨hs, by cases d <;> simp [e]⟩
    · exact .inr ⟨hs, e⟩

private def thirdGeneration : Family :=
  { subject := ⟨84, true⟩, ancestors := [⟨56, true⟩, ⟨28, false⟩, ⟨0, false⟩] }

example :
    pupils .garga thirdGeneration .neutral = ["gārgīyāḥ", "gārgyāyaṇīyāḥ"] ∧
    pupils .yaska thirdGeneration .neutral = ["yāskīyāḥ", "yāskāyanīyāḥ"] ∧
    readings .vatsa "vātsīyāḥ" = [.gotra, .yuvan] ∧
    readings .vatsa "vātsyāyanīyāḥ" = [.yuvan] ∧
    readings .vatsa "vātsyīyāḥ" = [] := by decide

/-! Contrast the mandatory loss branches cited ad 90. The query
specifically asks for the ṇa or ṭhak analysis of the teacher. A missing
analysis leaves other possibilities such as phak and phiñ open. The
Sauvīra and contempt tests follow the B070 interpretation of 148–150. -/

inductive Local where
  | phanta | bhagavitta
  deriving DecidableEq, Repr

def Local.history (k : Local) : B077.History :=
  ⟨if k = .phanta then "PARwAhfta" else "BAgavitta", .inAffix, .gotra⟩

def Local.teacher (k : Local) : String := spell (B077.priorStem k.history)

def Local.plural : Local → String
  | .phanta => "phāṇṭāhṛtāḥ" | .bhagavitta => "bhāgavittāḥ"

/-- Restrict to two branches with compulsory luk. -/
def mandatory : B070.Affix → Option B067.Youth
  | .na => some .Na
  | .thak => some .Thak
  | _ => none

/-- Compare to committing to cha on the younger layer without
looking ahead. Witness aṇ independently via the history selector. -/
def onYouth (k : Local) (y : B067.Youth) : List String :=
  let actual := B067.extend 42114 .i (.youth y) [.iNj] B067.pupil
  if actual = [.aN, .iNj] ∧ B077.secondary k.history = .aN then
    (Paradigm.derive? (spell (B077.secondaryStem k.history)) .masc .nom 3).getD []
  else []

def localPupils (k : Local) (s c : Bool) (p : B070.Pairing) : List String :=
  let proposals := B070.choices k.teacher
    {sauvira := s, contempt := c, pairing := p} .bare
  (proposals.filterMap mandatory).flatMap (onYouth k)

-- coverage: 4.1.90 | mandatory_iff | The ṇa and ṭhak teacher readings lose their outer suffix and reopen the underlying iñ before pupil selection.
-- coverage: 4.2.112 | mandatory_iff | Gotra iñ exposed by luk selects aṇ over cha for these two polysyllabic bases.
-- connects: Panini.Batch.B070 | Panini.Batch.B067 | mandatory_iff | Carry licensed Sauvīra branches to obligatory luk, distinguishing them from the phak and phiñ options.
-- connects: Panini.Batch.B067 | Panini.Batch.B077 | mandatory_iff | The choice after luk agrees with aṇ on the prior iñ history and gives the cited plurals.
theorem mandatory_iff (k : Local) (s c : Bool) (p : B070.Pairing) :
    localPupils k s c p =
      (if s ∧ (k = .phanta ∨ c) then [k.plural] else []) := by
  cases k <;> cases s <;> cases c <;> cases p <;> decide

theorem reselect (y : B067.Youth) :
    B067.pupil [y.suffix, .iNj] = .cha ∧
    B067.extend 42114 .i (.youth y) [.iNj] B067.pupil = [.aN, .iNj] ∧
    B067.extend 42112 .a (.youth y) [.iNj] B067.pupil = [.aN, .iNj] := by
  cases y <;> decide

end Panini.Derivation.TaddhitaDefaults
