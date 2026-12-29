import Std

/-!
# Compound accent at the boundary, Aṣṭādhyāyī 6.2.98–117

The input is a **parsed** compound. Strings are isolated IAST stems before
external sandhi, with "nañ" and "su" for the two grammatical particles.
Each classifier issues a local accent instruction. Passing means leaving
other rules in control. No general priority algorithm or claim about the
surface form of a merged vowel is intended. Each family can be used on
its own, with unrelated competing rules out of scope.

Text and numbering follow rows 2761–2780 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
For the readings and examples see the Kāśikā-vṛtti and Nyāsa under the
individual sūtras at Sanskrit Documents, cited by section below. Their
running numbers can differ from the pinned numbers. In particular the
later rules on mitra/ajina, nañ/su and kap are 6.2.165, 172 and 173 in
the pinned text. Their conflicts mentioned below are excluded locally.
-/

namespace Panini.Batch.B139

inductive Site where
  | leftFinal | rightInitial
  deriving DecidableEq, Repr

inductive Instruction where
  | pass
  | require (site : Site)
  | allow (site : Site)
  deriving DecidableEq, Repr

/-- Each member has at least one vowel. We distinguish only the udātta
    position, with false meaning unmarked in this operation. -/
structure Junction (α : Type) where
  before : List α
  left : α
  right : α
  after : List α

variable {α : Type}

def low (vs : List α) : List (α × Bool) := vs.map fun v => (v, false)

def accent (s : Site) (j : Junction α) : List (α × Bool) :=
  low j.before ++ [(j.left, decide (s = .leftFinal)), (j.right, decide (s = .rightInitial))]
    ++ low j.after

def high (xs : List (α × Bool)) : List α :=
  xs.filterMap (fun p => if p.2 then some p.1 else none)

theorem low_unmarked (xs : List α) : high (low xs) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [low, high] at ih ⊢

theorem vowel_order (s : Site) (j : Junction α) :
    (accent s j).map Prod.fst = j.before ++ [j.left, j.right] ++ j.after := by
  simp [accent, low, Function.comp_def]

theorem one_high (s : Site) (j : Junction α) :
    high (accent s j) = [if s = .leftFinal then j.left else j.right] := by
  have h₁ := low_unmarked j.before
  have h₂ := low_unmarked j.after
  unfold high at *
  cases s <;> simp [accent, h₁, h₂]

/-- An optional rule adds its realization and keeps every supplied
    alternative, which can depend on grammatical rules outside this batch. -/
def realize (i : Instruction) (j : Junction α) (prior : List (List (α × Bool))) :=
  match i with
  | .pass => prior
  | .require s => [accent s j]
  | .allow s => accent s j :: prior

def firstIf (b : Bool) : Instruction :=
  if b then .require .leftFinal else .pass

@[simp] theorem firstIf_iff (b : Bool) :
    firstIf b = .require .leftFinal ↔ b = true := by cases b <;> decide

/-!
## 6.2.98–102

The neuter of sabhā must be prescribed for the compound, not merely
agreement with a neuter referent. For pura the *beginning* of the
first member matters, even in ariṣṭa-śrita-pura and gauḍa-bhṛtya-pura.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.99.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.102.htm
-/

inductive GenderSource where
  | prescribedNeuter | agreementNeuter | other
  deriving DecidableEq, Repr

def assembly (right : String) (g : GenderSource) :=
  firstIf (decide (right = "sabhā" ∧ g = .prescribedNeuter))

-- coverage: 6.2.98 | prescribed_sabha | Final accent on the first member with explicitly prescribed neuter sabhā only
theorem prescribed_sabha (right : String) (g : GenderSource) :
    assembly right g = .require .leftFinal ↔
    right = "sabhā" ∧ g = .prescribedNeuter := by
  simp [assembly]

theorem sabha_controls :
    assembly "sabhā" .agreementNeuter = .pass ∧
    assembly "sabhā" .other = .pass ∧ assembly "senā" .prescribedNeuter = .pass := by
  decide

/-- The left member is nonempty, represented by its first stem and the rest. -/
def city (start : String) (rest : List String) (right : String) (east : Bool) :=
  firstIf (decide (right = "pura" ∧
    (east = true ∨ start ∈ ["ariṣṭa", "gauḍa"]) ∧
    ¬ (rest = [] ∧ start ∈ ["hāstina", "phalaka", "mārdeya"])))

-- coverage: 6.2.99 | eastern_city | Eastern pura with a simple first member receives left-final accent except the three exclusions
theorem eastern_city (x : String) :
    city x [] "pura" true = .require .leftFinal ↔
    x ≠ "hāstina" ∧ x ≠ "phalaka" ∧ x ≠ "mārdeya" := by
  simp [city]

-- coverage: 6.2.100 | extended_city | Ariṣṭa and gauḍa at the start of a possibly complex first member suffice outside the east
theorem extended_city (rest : List String) (east : Bool) :
    city "ariṣṭa" rest "pura" east = .require .leftFinal ∧
    city "gauḍa" rest "pura" east = .require .leftFinal := by
  simp [city, firstIf]

-- coverage: 6.2.101 | city_veto | Block hāstina, phalaka and mārdeya before pura even in eastern names
theorem city_veto (east : Bool) :
    city "hāstina" [] "pura" east = .pass ∧
    city "phalaka" [] "pura" east = .pass ∧
    city "mārdeya" [] "pura" east = .pass := by
  cases east <;> decide

theorem city_limits :
    city "lalāṭa" [] "pura" true = .require .leftFinal ∧
    city "śiva" [] "pura" false = .pass ∧
    city "ariṣṭa" ["śrita"] "pura" false = .require .leftFinal ∧
    city "gauḍa" ["bhṛtya"] "pura" false = .require .leftFinal ∧
    city "gauḍa" [] "nagara" true = .pass := by decide

def opening (left right : String) :=
  firstIf (decide (left ∈ ["kusūla", "kūpa", "kumbha", "śālā"] ∧ right = "bila"))

-- coverage: 6.2.102 | bila_iff | Joint test of four lexical first members and the second member bila
theorem bila_iff (x y : String) :
    opening x y = .require .leftFinal ↔
    (x = "kusūla" ∨ x = "kūpa" ∨ x = "kumbha" ∨ x = "śālā") ∧ y = "bila" := by
  simp [opening]

theorem bila_limits :
    opening "kusūla" "bila" = .require .leftFinal ∧
    opening "sarpa" "bila" = .pass ∧ opening "kusūla" "svāmin" = .pass := by decide

/-!
## 6.2.103–105

Three sample directional stems, including temporal use of pūrva/apara.
The village, district and narrative tests are semantic, cānarāṭa is
lexical. The teacher may qualify either a pupil or a treatise. Grade
records the **origin** of vṛddhi and is supplied by prior derivation.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.103.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.104.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.105.htm
-/

inductive Denotation where
  | village | country | story | pupil | treatise | other
  deriving DecidableEq, Repr

inductive Grade where
  | unchanged | under7310 | elsewhere
  deriving DecidableEq, Repr

def directional (left right : String) (sense : Denotation)
    (teacher : Option String) (grade : Grade) :=
  let dir := left ∈ ["pūrva", "apara", "uttara"]
  firstIf (decide ((dir ∧ (sense ∈ [.village, .country, .story] ∨ right = "cānarāṭa" ∨
    (sense = .pupil ∧ teacher ≠ none))) ∨
    ((dir ∨ left = "sarva") ∧ grade = .under7310)))

-- coverage: 6.2.103 | direction_context | Three directional stems before village, country, story expressions or lexical cānarāṭa
theorem direction_context (x y : String) (d : Denotation) :
    directional x y d none .unchanged = .require .leftFinal ↔
    (x = "pūrva" ∨ x = "apara" ∨ x = "uttara") ∧
    (d = .village ∨ d = .country ∨ d = .story ∨ y = "cānarāṭa") := by
  simp [directional, or_assoc]

-- coverage: 6.2.104 | pupil_context | Direction before a teacher-qualified pupil term contrasted with generic pupil and treatise
theorem pupil_context (teacher : Option String) :
    (directional "pūrva" "pāṇinīya" .pupil teacher .unchanged = .require .leftFinal ↔
      teacher ≠ none) ∧
    directional "pūrva" "pāṇinīya" .treatise teacher .unchanged = .pass ∧
    directional "pūrva" "śiṣya" .pupil none .unchanged = .pass := by
  cases teacher <;> simp [directional, firstIf]

-- coverage: 6.2.105 | grade_origin | Directional stems and sarva with second-member vṛddhi under 7.3.10 only in the isolated grade branch
theorem grade_origin (x : String) (g : Grade) :
    directional x "pāñcālaka" .other none g = .require .leftFinal ↔
    (x = "pūrva" ∨ x = "apara" ∨ x = "uttara" ∨ x = "sarva") ∧ g = .under7310 := by
  simp [directional, or_assoc]

theorem directional_controls :
    directional "pūrva" "yāyāta" .story none .unchanged = .require .leftFinal ∧
    directional "apara" "cānarāṭa" .other none .unchanged = .require .leftFinal ∧
    directional "pūrva" "pāṇinīya" .pupil (some "pāṇini") .unchanged = .require .leftFinal ∧
    directional "sarva" "pāñcālaka" .other none .under7310 = .require .leftFinal ∧
    directional "sarva" "kāraka" .other none .elsewhere = .pass := by decide

/-!
## 6.2.106–110

In this part the heading bahuvrīhi is enforced on both sides of 6.2.111.
A single salient reading is supplied. For 6.2.107–108 I follow the
Kāśikā examples and Siddhāntakaumudī 3841–42, taking a name and reproach
as separate environments for the same three nouns. This is a choice of
reading, since the transmitted gloss on 108 also mentions saṃjñā.
The nadī sample consists of the two cited feminine stems. Preverb and
affix describe the first member, with niṣṭhā as in 1.1.26.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.106.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.107.htm
https://ashtadhyayi.com/sutraani/sk3842
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.110.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
-/

inductive Construction where
  | bahuvrihi | tatpurusa
  deriving DecidableEq, Repr

inductive Reading where
  | ordinary | name | reproach | comparison | hornGrowth
  deriving DecidableEq, Repr

inductive Affix where
  | kta | ktavatu | other
  deriving DecidableEq, Repr

def bahuEnd (x y : String) (u : Reading)
    (k : Construction := .bahuvrihi) (preverb : Option String := none)
    (affix : Affix := .other) : Instruction :=
  if k = .bahuvrihi then
    if (x = "viśva" ∧ u = .name ∧ y ∉ ["mitra", "ajina"]) ∨
       (y ∈ ["udara", "aśva", "iṣu"] ∧ (u = .name ∨ u = .reproach) ∧
          x ∉ ["nañ", "su"]) ∨
       (x ∈ ["gārgī", "vātsī"] ∧ y = "bandhu") then .require .leftFinal
    else if preverb ≠ none ∧ affix ∈ [.kta, .ktavatu] then .allow .leftFinal
    else .pass
  else .pass

-- coverage: 6.2.106 | visva_deva | For viśva plus deva both the bahuvrīhi parse and the name reading are necessary
theorem visva_deva (k : Construction) (u : Reading) :
    bahuEnd "viśva" "deva" u k = .require .leftFinal ↔
    k = .bahuvrihi ∧ u = .name := by
  cases k <;> cases u <;> decide

theorem visva_conflicts :
    bahuEnd "viśva" "yaśas" .name = .require .leftFinal ∧
    bahuEnd "viśva" "mitra" .name = .pass ∧
    bahuEnd "viśva" "ajina" .name = .pass := by decide

-- coverage: 6.2.107 | names_triple | In names any first stem other than nañ or su before udara, aśva or iṣu
theorem names_triple (x : String) (hn : x ≠ "nañ") (hs : x ≠ "su") :
    bahuEnd x "udara" .name = .require .leftFinal ∧
    bahuEnd x "aśva" .name = .require .leftFinal ∧
    bahuEnd x "iṣu" .name = .require .leftFinal := by
  simp [bahuEnd, hn, hs]

-- coverage: 6.2.108 | reproach_triple | The reproach reading independently licenses the same three second members in the ghaṭa frame
theorem reproach_triple (y : String) :
    bahuEnd "ghaṭa" y .reproach = .require .leftFinal ↔
      y = "udara" ∨ y = "aśva" ∨ y = "iṣu" := by
  simp [bahuEnd]
  simp only [Decidable.or_iff_not_imp_left]

theorem reading_controls :
    bahuEnd "vṛka" "udara" .ordinary = .pass ∧
    bahuEnd "vṛka" "udara" .name = .require .leftFinal ∧
    bahuEnd "kaṭuka" "aśva" .reproach = .require .leftFinal ∧
    bahuEnd "calācala" "iṣu" .reproach = .require .leftFinal ∧
    bahuEnd "nañ" "udara" .reproach = .pass ∧
    bahuEnd "su" "udara" .reproach = .pass := by decide

-- coverage: 6.2.109 | nadi_bandhu | Ordinary bahuvrīhi with bandhu in the gārgī and vātsī sample
theorem nadi_bandhu (x y : String) :
    bahuEnd x y .ordinary = .require .leftFinal ↔
    (x = "gārgī" ∨ x = "vātsī") ∧ y = "bandhu" := by
  simp [bahuEnd]

theorem bandhu_controls :
    bahuEnd "gārgī" "bandhu" .ordinary = .require .leftFinal ∧
    bahuEnd "gārgī" "priya" .ordinary = .pass ∧
    bahuEnd "brahma" "bandhu" .ordinary = .pass := by decide

-- coverage: 6.2.110 | optional_nistha | Optional left-final realization with prefixed kta or ktavatu before pāda preserves all alternatives
theorem optional_nistha (x : String) (p : Option String) (a : Affix)
    (j : Junction α) (prior : List (List (α × Bool))) :
    realize (bahuEnd x "pāda" .ordinary .bahuvrihi p a) j prior =
      if p ≠ none ∧ (a = .kta ∨ a = .ktavatu) then accent .leftFinal j :: prior
      else prior := by
  cases p <;> cases a <;> simp [bahuEnd, realize]

theorem participle_controls :
    bahuEnd "prakṣālita" "pāda" .ordinary .bahuvrihi (some "pra") .kta = .allow .leftFinal ∧
    bahuEnd "prasecaka" "mukha" .ordinary .bahuvrihi (some "pra") .other = .pass ∧
    bahuEnd "śuṣka" "mukha" .ordinary .bahuvrihi none .kta = .pass := by decide

/-!
## 6.2.111–117

The new heading moves the target to the **first vowel of the second
member**. A livestock identification mark counts as lakṣaṇa, an ordinary
quality such as thickness does not. The stage in 115 is age indicated
by growth of horns. In 117 the string test looks at stem endings, even
when -man or -as is not an independent suffix. Kap is tested separately.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.111.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.117.htm
-/

inductive Description where
  | colour | livestockMark | quality | other
  deriving DecidableEq, Repr

def anatomical (y : String) (u : Reading) (d : Description) : Bool :=
  decide ((y = "karṇa" ∧ (d = .colour ∨ d = .livestockMark)) ∨
    (y ∈ ["karṇa", "kaṇṭha", "pṛṣṭha", "grīvā", "jaṅghā", "śṛṅga"] ∧
       (u = .name ∨ u = .comparison)) ∨
    (y = "śṛṅga" ∧ u = .hornGrowth))

def manAs (cs : List Char) : Bool :=
  match cs.reverse with
  | 'n' :: 'a' :: 'm' :: _ | 's' :: 'a' :: _ => true
  | _ => false

theorem ending_extensions (pre : List Char) :
    manAs (pre ++ ['m','a','n']) = true ∧
    manAs (pre ++ ['a','s']) = true ∧
    manAs (pre ++ ['r','a','n']) = false := by
  simp [manAs, List.reverse_cons]

def particle (x y : String) (kap : Bool) : Bool :=
  decide ((x = "nañ" ∧ y ∈ ["jara", "mara", "mitra", "mṛta"]) ∨
    (x = "su" ∧ manAs y.toList = true ∧ y ∉ ["loman", "uṣas"] ∧ kap = false))

def bahuInitial (x y : String) (u : Reading := .ordinary) (d : Description := .other)
    (k : Construction := .bahuvrihi) (kap : Bool := false) : Instruction :=
  if k = .bahuvrihi ∧ (anatomical y u d = true ∨ particle x y kap = true)
    then .require .rightInitial
    else .pass

-- coverage: 6.2.111 | new_heading | Every operative instruction of 112–117 selects exactly the first right vowel for udātta
theorem new_heading (x y : String) (u : Reading) (d : Description)
    (k : Construction) (kap : Bool) (j : Junction α) (prior : List (List (α × Bool)))
    (h : bahuInitial x y u d k kap ≠ .pass) :
    k = .bahuvrihi ∧
    (realize (bahuInitial x y u d k kap) j prior).map high = [[j.right]] := by
  unfold bahuInitial at h ⊢
  split
  · rename_i hit
    exact ⟨hit.1, by simp [realize, one_high]⟩
  · rename_i miss
    exact False.elim (h (if_neg miss))

-- coverage: 6.2.112 | ear_description | In ordinary karṇa bahuvrīhis colour and a livestock mark suffice but a generic quality does not
theorem ear_description (x : String) (d : Description) :
    bahuInitial x "karṇa" .ordinary d = .require .rightInitial ↔
    d = .colour ∨ d = .livestockMark := by
  have hm : manAs ['k','a','r','ṇ','a'] = false := by decide
  simp [bahuInitial, anatomical, particle, hm]
  simp only [Decidable.or_iff_not_imp_left]

theorem mark_controls :
    bahuInitial "śukla" "karṇa" .ordinary .colour = .require .rightInitial ∧
    bahuInitial "dātra" "karṇa" .ordinary .livestockMark = .require .rightInitial ∧
    bahuInitial "sthūla" "karṇa" .ordinary .quality = .pass ∧
    bahuInitial "śveta" "pāda" .ordinary .colour = .pass := by decide

-- coverage: 6.2.113 | ear_reading | Without a colour or mark the name and comparison readings independently license karṇa
theorem ear_reading (u : Reading) :
    bahuInitial "go" "karṇa" u = .require .rightInitial ↔
    u = .name ∨ u = .comparison := by
  cases u <;> decide

-- coverage: 6.2.114 | shared_readings | Four additional body-part terms share name and comparison triggers
theorem shared_readings (u : Reading) :
    (bahuInitial "khara" "kaṇṭha" u = .require .rightInitial ↔
      u = .name ∨ u = .comparison) ∧
    (bahuInitial "go" "pṛṣṭha" u = .require .rightInitial ↔
      u = .name ∨ u = .comparison) ∧
    (bahuInitial "nīla" "grīvā" u = .require .rightInitial ↔
      u = .name ∨ u = .comparison) ∧
    (bahuInitial "tāla" "jaṅghā" u = .require .rightInitial ↔
      u = .name ∨ u = .comparison) := by
  cases u <;> decide

-- coverage: 6.2.115 | horn_stage | Horn growth as an age indicator adds a third environment for śṛṅga alone
theorem horn_stage (u : Reading) :
    bahuInitial "udgata" "śṛṅga" u = .require .rightInitial ↔
    u = .name ∨ u = .comparison ∨ u = .hornGrowth := by
  cases u <;> decide

theorem horn_stage_unique (y : String) :
    bahuInitial "udgata" y .hornGrowth = .require .rightInitial ↔
    y = "śṛṅga" := by
  simp [bahuInitial, anatomical, particle]

theorem anatomical_limits :
    bahuInitial "maṇi" "karṇa" .name = .require .rightInitial ∧
    bahuInitial "go" "karṇa" .comparison = .require .rightInitial ∧
    bahuInitial "nīla" "kaṇṭha" .ordinary .colour = .pass ∧
    bahuInitial "nīla" "kaṇṭha" .name .colour = .require .rightInitial ∧
    bahuInitial "go" "śṛṅga" .comparison = .require .rightInitial ∧
    bahuInitial "sthūla" "śṛṅga" .ordinary .quality = .pass ∧
    bahuInitial "go" "karṇa" .comparison .other .tatpurusa = .pass := by decide

-- coverage: 6.2.116 | negative_particle | In ordinary nañ bahuvrīhi the second member is jara, mara, mitra or mṛta
theorem negative_particle (y : String) :
    bahuInitial "nañ" y = .require .rightInitial ↔
    y = "jara" ∨ y = "mara" ∨ y = "mitra" ∨ y = "mṛta" := by
  simp [bahuInitial, anatomical, particle]
  simp only [Decidable.or_iff_not_imp_left]

-- coverage: 6.2.117 | su_endings | In ordinary su bahuvrīhi recognize man and as stem endings except loman, uṣas and the competing kap environment
theorem su_endings (y : String) (kap : Bool) :
    bahuInitial "su" y .ordinary .other .bahuvrihi kap = .require .rightInitial ↔
    manAs y.toList = true ∧ (y ≠ "loman" ∧ y ≠ "uṣas") ∧ kap = false := by
  simp [bahuInitial, anatomical, particle, and_assoc]

theorem particle_controls :
    bahuInitial "nañ" "mṛta" = .require .rightInitial ∧
    bahuInitial "nañ" "śatru" = .pass ∧
    bahuInitial "brāhmaṇa" "mitra" = .pass ∧
    bahuInitial "su" "karman" = .require .rightInitial ∧
    bahuInitial "su" "prathiman" = .require .rightInitial ∧
    bahuInitial "su" "yaśas" = .require .rightInitial ∧
    bahuInitial "su" "srotas" = .require .rightInitial ∧
    bahuInitial "su" "rājan" = .pass ∧
    bahuInitial "su" "loman" = .pass ∧
    bahuInitial "su" "uṣas" = .pass ∧
    bahuInitial "kṛta" "yaśas" = .pass ∧
    bahuInitial "su" "karman" .ordinary .other .bahuvrihi true = .pass := by decide

end Panini.Batch.B139
