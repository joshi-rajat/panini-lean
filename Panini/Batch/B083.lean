import Std

/-!
# Taddhita selection in Aṣṭādhyāyī 4.3.68–87

The sūtras are rows 1641–1660 of the pinned text
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
Readings and contrasting examples follow the Kāśikāvṛtti ad 4.3.66–87,
with Nyāsa and Bālamanoramā where indicated below. The links point to
the corresponding commentaries collected by Sanskrit Documents.

Inputs are already analysed meanings, case relations and uninflected bases.
Lists enumerate affixes at the point of selection, retaining distinct markers.
The empty list only excludes an analysis in this fragment. The independent
option of using the uncontracted phrase, accent, marker removal, stem changes,
gender and inflection are outside the model. Lexical selections are samples,
and homonyms and competing readings outside the examples are excluded.
-/

namespace Panini.Batch.B083

inductive Affix where
  | «aṇ» | «ṭhañ» | «ṣṭhan» | yat | «ṭhak» | «vuñ» | «rūpya» | «mayaṭ» | «ñya» | cha
  deriving DecidableEq, Repr

inductive CaseRole where
  | accusative | ablative | genitive | locative | other
  deriving DecidableEq, Repr

def governed (given required : CaseRole) (choices : List Affix) : List Affix :=
  if given = required then choices else []

@[simp] theorem mem_governed (given required : CaseRole) (xs : List Affix) (a : Affix) :
    a ∈ governed given required xs ↔ given = required ∧ a ∈ xs := by
  by_cases h : given = required <;> simp [governed, h]

/-!
## The two readings of 4.3.66 through 4.3.73

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.69.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.73.htm

Use normalized lower-case IAST, with ai and au as diphthongs. The open
shape test is for names outside all unrepresented exception classes.
The sample ṛgayanādi list includes the disyllables nyāya and śikṣā
singled out by the Nyāsa. For ṛṣi names the non-chapter control is an
ṛc. No general rule for the accent-sensitive remainder of 4.3.67 is assumed.
-/

inductive Reading where
  | commentary | occurringIn
  deriving DecidableEq, Repr

def Reading.required : Reading → CaseRole
  | .commentary => .genitive
  | .occurringIn => .locative

inductive TextUnit where
  | chapter | verse
  deriving DecidableEq, Repr

inductive Use where
  | nameOfText | literalObject
  deriving DecidableEq, Repr

def countVowels : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: rest | 'a' :: 'u' :: rest => 1 + countVowels rest
  | c :: rest => (if "aāiīuūṛṝḷeo".toList.contains c then 1 else 0) + countVowels rest

def vowels (s : String) := countVowels s.toList

def finalR (s : String) : Bool := s.toList.getLast? == some 'ṛ'

def rites := ["vājapeya", "rājasūya", "pākayajña", "navayajña"]
def sages := ["vasiṣṭha", "viśvāmitra"]
def offerings := ["pauroḍāśa", "puroḍāśa"]
def namedBases :=
  ["brāhmaṇa", "ṛc", "prathama", "adhvara", "puraścaraṇa", "nāman", "ākhyāta", "nāmākhyāta"]
def rgayanaGroup := ["ṛgayana", "padavyākhyāna", "vyākaraṇa", "vāstuvidyā", "nyāya", "śikṣā"]

def ordinaryThak (s : String) : Prop :=
  vowels s = 2 ∨ finalR s = true ∨ s ∈ namedBases

instance (s : String) : Decidable (ordinaryThak s) := by
  unfold ordinaryThak
  infer_instance

def textChoices (s : String) (u : TextUnit) : List Affix :=
  if s ∈ rgayanaGroup then [.«aṇ»]
  else if s = "chandas" then [.yat, .«aṇ»]
  else if s ∈ offerings then [.«ṣṭhan»]
  else if s ∈ rites then [.«ṭhañ»]
  else if s ∈ sages then (if u = .chapter then [.«ṭhañ»] else [.«aṇ»])
  else if ordinaryThak s then [.«ṭhak»] else []

def onText (c : CaseRole) (r : Reading) (use : Use) (s : String) (u : TextUnit) : List Affix :=
  if use = .nameOfText then governed c r.required (textChoices s u) else []

theorem text_scope (c : CaseRole) (r : Reading) (use : Use) (s : String)
    (u : TextUnit) (a : Affix) :
    a ∈ onText c r use s u ↔
      use = .nameOfText ∧ c = r.required ∧ a ∈ textChoices s u := by
  cases use <;> simp [onText]

theorem readings_agree (s : String) (u : TextUnit) :
    onText .genitive .commentary .nameOfText s u =
    onText .locative .occurringIn .nameOfText s u := by rfl

@[simp] theorem text_at_required (r : Reading) (s : String) (u : TextUnit) :
    onText r.required r .nameOfText s u = textChoices s u := by
  simp [onText, governed]

-- coverage: 4.3.68 | rite_names | Ṭhañ for two kratu and two yajña titles under both inherited readings
theorem rite_names (r : Reading) (u : TextUnit) (s : String) (h : s ∈ rites) :
    onText r.required r .nameOfText s u = [.«ṭhañ»] := by
  rw [text_at_required]
  simp [rites] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases u <;> decide

-- coverage: 4.3.69 | sage_chapters | Ṭhañ exactly for chapters of two sage-named works, with an ṛc as control
theorem sage_chapters (r : Reading) (u : TextUnit) (s : String) (h : s ∈ sages) :
    .«ṭhañ» ∈ onText r.required r .nameOfText s u ↔ u = .chapter := by
  rw [text_at_required]
  simp [sages] at h
  rcases h with rfl | rfl <;> cases u <;> decide

-- coverage: 4.3.70 | offering_texts | Ṣṭhan after the two offering-related text names, excluding literal objects
theorem offering_texts (r : Reading) (u : TextUnit) (s : String) (h : s ∈ offerings) :
    onText r.required r .nameOfText s u = [.«ṣṭhan»] ∧
    onText r.required r .literalObject s u = [] := by
  rw [text_at_required]
  refine ⟨?_, rfl⟩
  simp [offerings] at h
  rcases h with rfl | rfl <;> cases u <;> decide

-- coverage: 4.3.71 | chandas_priority | Both yat and aṇ displace disyllabic ṭhak in each reading
theorem chandas_priority (r : Reading) (u : TextUnit) :
    vowels "chandas" = 2 ∧
    onText r.required r .nameOfText "chandas" u = [.yat, .«aṇ»] := by
  rw [text_at_required]
  cases u <;> decide

private theorem mem_branch (p : Prop) [Decidable p] (x y : List Affix) (a : Affix) :
    a ∈ (if p then x else y) ↔ (p ∧ a ∈ x) ∨ (¬p ∧ a ∈ y) := by
  by_cases h : p <;> simp [h]

-- coverage: 4.3.72 | thak_characterization | Exact ṭhak test on disyllables, final ṛ and named terms outside the sampled exceptions
theorem thak_characterization (r : Reading) (u : TextUnit) (s : String) :
    .«ṭhak» ∈ onText r.required r .nameOfText s u ↔
      s ∉ rgayanaGroup ∧ s ≠ "chandas" ∧ s ∉ offerings ∧ s ∉ rites ∧ s ∉ sages ∧
      (vowels s = 2 ∨ finalR s = true ∨ s ∈ namedBases) := by
  simp [textChoices, mem_branch, ordinaryThak]

theorem thak_witnesses :
    textChoices "iṣṭi" .chapter = [.«ṭhak»] ∧
    textChoices "caturhotṛ" .chapter = [.«ṭhak»] ∧
    textChoices "ṛc" .chapter = [.«ṭhak»] ∧
    textChoices "nāmākhyāta" .chapter = [.«ṭhak»] := by decide

-- coverage: 4.3.73 | rgayana_priority | Aṇ for six ṛgayanādi titles including two that independently satisfy the ṭhak shape test
theorem rgayana_priority (r : Reading) (u : TextUnit) (s : String) (h : s ∈ rgayanaGroup) :
    onText r.required r .nameOfText s u = [.«aṇ»] ∧
    ordinaryThak "nyāya" ∧ ordinaryThak "śikṣā" := by
  rw [text_at_required, textChoices, if_pos h]
  decide

/-!
## Coming from a principal source, 4.3.74–82

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.82.htm

Separate an intended origin from a passing point such as the foot of a
tree. Restrict revenue terminology and śuṇḍikādi membership to four examples.
Person terms are read in their respective teaching, kinship or bare personal
name senses. Savitṛ is the unrelated control from 4.3.78. We leave competing
ways of referring to the same individual outside the model.
-/

inductive Place where
  | srughna | treeBase | sulkasala | akara | sundika | udapana
  deriving DecidableEq, Repr

def Place.revenue : Place → Bool
  | .sulkasala | .akara | .sundika | .udapana => true
  | _ => false

def Place.inSundika : Place → Bool
  | .sundika | .udapana => true
  | _ => false

def Place.suffix (p : Place) : Affix :=
  if p.inSundika then .«aṇ» else if p.revenue then .«ṭhak» else .«aṇ»

inductive PersonTerm where
  | upadhyaya | sisya | hotr | pitamaha | matula | matr | bhratr | pitr
  | savitr | devadatta | yajnadatta
  deriving DecidableEq, Repr

inductive Bond where
  | learning | blood | personalName | outside
  deriving DecidableEq, Repr

def PersonTerm.bond : PersonTerm → Bond
  | .upadhyaya | .sisya | .hotr => .learning
  | .pitamaha | .matula | .matr | .bhratr | .pitr => .blood
  | .devadatta | .yajnadatta => .personalName
  | .savitr => .outside

def PersonTerm.stem : PersonTerm → String
  | .upadhyaya => "upādhyāya"
  | .sisya => "śiṣya"
  | .hotr => "hotṛ"
  | .pitamaha => "pitāmaha"
  | .matula => "mātula"
  | .matr => "mātṛ"
  | .bhratr => "bhrātṛ"
  | .pitr => "pitṛ"
  | .savitr => "savitṛ"
  | .devadatta => "devadatta"
  | .yajnadatta => "yajñadatta"

def PersonTerm.related (p : PersonTerm) : Prop :=
  p.bond = .learning ∨ p.bond = .blood

instance (p : PersonTerm) : Decidable p.related := by
  unfold PersonTerm.related
  infer_instance

def PersonTerm.choices (p : PersonTerm) : List Affix :=
  if p.related then
    if finalR p.stem then
      (if p.stem = "pitṛ" then [.yat] else []) ++ [.«ṭhañ»]
    else [.«vuñ»]
  else [.«aṇ»]

/-- Input endings of the four gotra formations illustrated in Bālamanoramā
at 4.3.80, exemplified by Baida, Gārgya, Dākṣi and Aupagava. -/
inductive Patronymic where
  | «añ» | «yañ» | «iñ» | «aṇ»
  deriving DecidableEq, Repr

/-- The mark-of-ownership reading of 4.3.126–127, restricted to gotras. -/
def markSuffix (e : Patronymic) : Affix :=
  if e ∈ [.«añ», .«yañ», .«iñ»] then .«aṇ» else .«vuñ»

inductive Cause where
  | sama | visama
  deriving DecidableEq, Repr

inductive Source where
  | place (p : Place)
  | person (p : PersonTerm)
  | gotra (e : Patronymic)
  | cause (k : Cause)
  deriving DecidableEq, Repr

/-- Cha for sama and viṣama follows their gahādi reading in the Kāśikā. -/
def Source.ordinary : Source → List Affix
  | .place p => [p.suffix]
  | .person p => p.choices
  | .gotra e => [markSuffix e]
  | .cause _ => [.cha]

def Source.alternatives : Source → List Affix
  | .cause _ => [.«rūpya», .«mayaṭ»]
  | .person p => if p.bond = .personalName then [.«rūpya», .«mayaṭ»] else []
  | _ => []

inductive SourceRole where
  | principal | incidental
  deriving DecidableEq, Repr

def fromSource (c : CaseRole) (role : SourceRole) (s : Source) : List Affix :=
  if role = .principal then governed c .ablative (s.ordinary ++ s.alternatives) else []

def arrival (s : Source) := fromSource .ablative .principal s

-- coverage: 4.3.74 | principal_source | Every sampled arrival reading requires a principal ablative source, excluding incidental points
theorem principal_source (c : CaseRole) (role : SourceRole) (s : Source) :
    fromSource c role s ≠ [] ↔ c = .ablative ∧ role = .principal := by
  have h : s.ordinary ≠ [] := by
    cases s with
    | person p => cases p <;> decide
    | _ => simp [Source.ordinary]
  by_cases hr : role = .principal <;> by_cases hc : c = .ablative <;>
    simp [fromSource, governed, hr, hc, h]

theorem passing_tree :
    arrival (.place .srughna) = [.«aṇ»] ∧
    fromSource .ablative .incidental (.place .treeBase) = [] := by decide

-- coverage: 4.3.75 | revenue_thak | Ṭhak exactly for non-śuṇḍikādi revenue sites in the place sample
theorem revenue_thak (p : Place) :
    .«ṭhak» ∈ arrival (.place p) ↔ p.revenue = true ∧ p.inSundika = false := by
  cases p <;> decide

-- coverage: 4.3.76 | sundika_override | Śuṇḍika and udapāna select aṇ despite being revenue terms
theorem sundika_override (p : Place) (h : p.inSundika = true) :
    p.revenue = true ∧ arrival (.place p) = [.«aṇ»] := by
  cases p <;> first | exact absurd h (by decide) | decide

-- coverage: 4.3.77 | relational_vun | Vuñ is retained exactly on sampled non-ṛ-final terms of learning and kinship
theorem relational_vun (p : PersonTerm) :
    .«vuñ» ∈ arrival (.person p) ↔ p.related ∧ finalR p.stem = false := by
  cases p <;> decide

-- coverage: 4.3.78 | relational_r_final | Final ṛ selects ṭhañ only in a teaching or blood relation, with Savitṛ as a control
theorem relational_r_final (p : PersonTerm) :
    .«ṭhañ» ∈ arrival (.person p) ↔ p.related ∧ finalR p.stem = true := by
  cases p <;> decide

-- coverage: 4.3.79 | father_alternative | Pitṛ uniquely adds yat while retaining the ṭhañ of the ṛ-final relation
theorem father_alternative (p : PersonTerm) :
    (.yat ∈ arrival (.person p) ↔ p = .pitr) ∧
    arrival (.person .pitr) = [.yat, .«ṭhañ»] := by
  cases p <;> decide

-- coverage: 4.3.80 | gotra_transfer | Reuse the mark suffix with aṇ on three patronymic endings and vuñ on aṇ
theorem gotra_transfer (e : Patronymic) :
    arrival (.gotra e) = [markSuffix e] ∧
    (.«vuñ» ∈ arrival (.gotra e) ↔ e = .«aṇ») ∧
    (.«aṇ» ∈ arrival (.gotra e) ↔ e ≠ .«aṇ») := by
  cases e <;> decide

theorem ordinary_preserved (s : Source) (a : Affix) (h : a ∈ s.ordinary) :
    a ∈ arrival s := by
  change a ∈ s.ordinary ++ s.alternatives
  exact List.mem_append_left _ h

def specialSource : Source → Prop
  | .cause _ => True
  | .person p => p = .devadatta ∨ p = .yajnadatta
  | _ => False

-- coverage: 4.3.81 | rupya_option | Rūpya supplements the regular choice for two causes and two bare personal names
theorem rupya_option (s : Source) :
    (.«rūpya» ∈ arrival s ↔ specialSource s) ∧
    (∀ a ∈ s.ordinary, a ∈ arrival s) := by
  refine ⟨?_, ordinary_preserved s⟩
  cases s with
  | person p => cases p <;> simp [specialSource] <;> decide
  | place p => cases p <;> simp [specialSource] <;> decide
  | gotra e => cases e <;> simp [specialSource] <;> decide
  | cause k => cases k <;> simp [specialSource] <;> decide

-- coverage: 4.3.82 | mayat_with_rupya | Mayaṭ and rūpya have the same distribution across both classes, retaining cha or aṇ
theorem mayat_with_rupya (s : Source) (k : Cause) :
    (.«mayaṭ» ∈ arrival s ↔ .«rūpya» ∈ arrival s) ∧
    arrival (.cause k) = [.cha, .«rūpya», .«mayaṭ»] ∧
    arrival (.person .devadatta) = [.«aṇ», .«rūpya», .«mayaṭ»] := by
  refine ⟨?_, rfl, rfl⟩
  cases s with
  | person p => cases p <;> decide
  | place p => cases p <;> decide
  | gotra e => cases e <;> decide
  | cause k => cases k <;> decide

/-!
## First appearance, direction and composition

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.85.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.87.htm

Prabhavati is read as first manifestation. Vidūra is the lexical base of
the gemstone example, with no geographical claim about where it was mined.
The destination for the two motion readings is fixed to Srughna. For 4.3.87
the accusative belongs to the topic of adhikṛtya. We include the ordinary
book examples only, leaving aside the vārttika on elision for narratives.
-/

inductive Origin where
  | himavat | darada | vidura
  deriving DecidableEq, Repr

inductive Appearance where
  | first | later
  deriving DecidableEq, Repr

def emerges (c : CaseRole) (whenSeen : Appearance) (o : Origin) : List Affix :=
  if whenSeen = .first then
    governed c .ablative (if o = .vidura then [.«ñya»] else [.«aṇ»])
  else []

-- coverage: 4.3.83 | first_appearance | The three origin examples preserve the ablative and require first manifestation
theorem first_appearance (c : CaseRole) (t : Appearance) (o : Origin) :
    emerges c t o ≠ [] ↔ c = .ablative ∧ t = .first := by
  cases t <;> cases o <;> by_cases hc : c = .ablative <;> simp [emerges, governed, hc]

-- coverage: 4.3.84 | vidura_priority | Ñya displaces aṇ only at Vidūra among the selected origins
theorem vidura_priority (o : Origin) :
    (.«ñya» ∈ emerges .ablative .first o ↔ o = .vidura) ∧
    (.«aṇ» ∈ emerges .ablative .first o ↔ o ≠ .vidura) := by
  cases o <;> decide

inductive Referent where
  | road | messenger | caravan | gate | person | book | palace
  deriving DecidableEq, Repr

inductive Topic where
  | subhadra | yayati | sariraka
  deriving DecidableEq, Repr

/-- The vṛddha base śārīraka takes cha as explained by Bālamanoramā. -/
def Topic.suffix : Topic → Affix
  | .sariraka => .cha
  | _ => .«aṇ»

inductive Event where
  | goesTo | leadsOutTo | madeAbout (topic : Topic)
  deriving DecidableEq, Repr

def directed (c : CaseRole) (e : Event) (r : Referent) : List Affix :=
  governed c .accusative <| match e, r with
    | .goesTo, .road | .goesTo, .messenger => [.«aṇ»]
    | .leadsOutTo, .gate => [.«aṇ»]
    | .madeAbout t, .book => [t.suffix]
    | _, _ => []

-- coverage: 4.3.85 | goes_to | Srughna as accusative destination licenses a road or messenger, excluding a caravan
theorem goes_to (c : CaseRole) (r : Referent) (a : Affix) :
    a ∈ directed c .goesTo r ↔
      c = .accusative ∧ (r = .road ∨ r = .messenger) ∧ a = .«aṇ» := by
  cases r <;> simp [directed]

-- coverage: 4.3.86 | leads_out_to | Outward orientation to accusative Srughna licenses a gate, excluding a person
theorem leads_out_to (c : CaseRole) (r : Referent) (a : Affix) :
    a ∈ directed c .leadsOutTo r ↔
      c = .accusative ∧ r = .gate ∧ a = .«aṇ» := by
  cases r <;> simp [directed]

-- coverage: 4.3.87 | made_about | Accusative topic with a book, excluding a palace, retaining the topic's inherited affix
theorem made_about (c : CaseRole) (r : Referent) (t : Topic) (a : Affix) :
    a ∈ directed c (.madeAbout t) r ↔
      c = .accusative ∧ r = .book ∧ a = t.suffix := by
  cases r <;> simp [directed]

theorem book_contrasts :
    directed .accusative (.madeAbout .subhadra) .book = [.«aṇ»] ∧
    directed .accusative (.madeAbout .subhadra) .palace = [] ∧
    directed .accusative (.madeAbout .sariraka) .book = [.cha] := by decide

/-- A shared case and suffix cannot license both motion readings for one head. -/
theorem distinct_motion_heads (c : CaseRole) (r : Referent) (a b : Affix)
    (h : a ∈ directed c .goesTo r) : b ∉ directed c .leadsOutTo r := by
  rw [goes_to] at h
  intro hb
  rw [leads_out_to] at hb
  rcases h.2.1 with hr | hr <;> simp [hr] at hb

/-- An arrival and a destination require different underlying case relations,
even when the same stem and suffix are available (as in Srughna). -/
theorem arrival_excludes_directed (c : CaseRole) (role : SourceRole) (s : Source)
    (e : Event) (r : Referent) (h : fromSource c role s ≠ []) :
    directed c e r = [] := by
  have hc := ((principal_source c role s).mp h).1
  simp [directed, governed, hc]

end Panini.Batch.B083
