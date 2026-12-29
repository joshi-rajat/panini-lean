import Std

/-!
# Locative taddhita choices, Aṣṭādhyāyī 4.3.28–47

The sūtra text and inherited headings follow entries 43028–43047 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The examples and readings follow the Kāśikāvṛtti at 4.3.11, 14, 16, 24–47
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
For short final i in svāti and the spelling aṣāḍhā see also the Bālamanoramā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
For the conventional use of kauśeya compare the Nyāsa
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.42.htm

Input is an analysed IAST stem in its intended lexical sense, a supporting
case and an intended relation. We assume an eligible base, a meaningful
combination and the choice to derive a taddhita. The lists enumerate local
alternatives. An empty list means no analysis here. The lists omit later
rules, Vedic forms, extra vārttika options, accent, inflection and feminine
target forms. We follow 4.3.28 in carrying saṃjñā through that rule alone.
The meanings of 4.3.38–47 are illustrated on a limited vocabulary.
-/

namespace Panini.Batch.B081

inductive Suffix where
  | «aṇ» | «añ» | a | kan | vun | «vuñ» | «ṭhak» | «ṭhañ» | «ḍhañ» | «ṭyu» | «ṭyul»
  deriving DecidableEq, Repr

structure Plan where
  base : String
  suffix : Suffix
  luk : Bool
  deriving DecidableEq, Repr

def attach (w : String) (s : Suffix) : Plan := ⟨w, s, false⟩

def erase (p : Plan) : Plan := { p with luk := true }

def visible (p : Plan) : Option Suffix :=
  if p.luk then none else some p.suffix

theorem erase_effect (p : Plan) :
    visible (erase p) = none ∧ (erase p).base = p.base ∧
    (erase p).suffix = p.suffix ∧ erase (erase p) = erase p :=
  ⟨rfl, rfl, rfl, rfl⟩

inductive SupportingCase where
  | locative | other
  deriving DecidableEq, Repr

inductive Referent where
  | cloth | worm | other
  deriving DecidableEq, Repr

inductive Sense where
  | born (designation : Bool)
  | made | obtained | bought | skilled
  | prevalent
  | fits (what : Referent)
  | suitable | flowering | ripening | sown
  | payable (debt : Bool)
  deriving DecidableEq, Repr

/-! ## Birth

For the nakṣatras the input denotes a time associated with the star.
The unmarked suffix in the deletion examples is aṇ. We keep its identity
even when its exponent vanishes. A nonempty first member is required in
our spelling test for compounds in -sthāna. Input with that ending is
assumed to have the corresponding compound analysis.
-/

def stars : List String :=
  ["śraviṣṭhā", "phalgunī", "anurādhā", "svāti", "tiṣya",
   "punarvasu", "hasta", "viśākhā", "aṣāḍhā", "bahulā"]

def nameBases : List String :=
  ["pūrvāhṇa", "aparāhṇa", "ārdrā", "mūla", "pradoṣa", "avaskara"]

/-- Compare final characters, independently of the UTF-8 byte lengths. -/
def endsIn (w ending : String) : Bool :=
  w.toList.reverse.take ending.toList.length == ending.toList.reverse

/-- Suffixes displaced by 4.3.28, with the two ṭyu/ṭyul options retained
as distinct analyses before later augments and case retention. -/
def withoutNaming (w : String) : List Plan :=
  if w ∈ ["pūrvāhṇa", "aparāhṇa"] then
    [attach w .«ṭyu», attach w .«ṭyul», attach w .«ṭhañ»]
  else if w = "pradoṣa" then [attach w .«ṭhañ», attach w .«aṇ»]
  else [attach w .«aṇ»]

def birth (w : String) (named : Bool) : List Plan :=
  let ordinary := attach w .«aṇ»
  if w ∈ stars ∨ (endsIn w "sthāna" ∧ "sthāna".toList.length < w.toList.length) ∨
      w ∈ ["gośāla", "kharaśāla"] then
    [erase ordinary]
  else if w ∈ ["vatsaśālā", "abhijit", "aśvayuj", "śatabhiṣaj"] then
    [erase ordinary, ordinary]
  else if w ∈ ["rohiṇī", "mṛgaśiras"] then
    -- Only the two examples of bahulam given by the Kāśikā.
    [erase ordinary, ordinary]
  else if w ∈ nameBases then
    if named then [attach w .vun] else withoutNaming w
  else if w = "pathi" then [attach "pantha" .vun]
  else if w ∈ ["amāvāsyā", "amāvasyā"] then
    [ordinary, attach w .vun, attach w .a]
  else if w ∈ ["sindhu", "apakara"] then
    [attach w .kan, attach w (if w = "sindhu" then .«aṇ» else .«añ»)]
  else []

/-! ## New relations

Use the two town examples to illustrate yathāvihita selection. For
saṃbhūta we take the Kāśikā's reading of fitting or being possible
within limits. The cloth example is lexicalized. For 4.3.43–46 season
names select aṇ (4.3.16) and the remaining time words ṭhañ (4.3.11)
before any more specific rule applies. For 4.3.47 we keep the two
month expressions, avoiding the further exceptions in 4.3.48–50.
-/

def town (w : String) : List Plan :=
  if w ∈ ["srughna", "mathurā"] then [attach w .«aṇ»] else []

def months : List String := ["māsa", "ardhamāsa"]

def timePlans (w : String) : List Plan :=
  if w ∈ ["grīṣma", "vasanta", "śarad", "śiśira"] then [attach w .«aṇ»]
  else if w ∈ "āśvayujī" :: months then [attach w .«ṭhañ»]
  else []

def locative (m : Sense) (w : String) : List Plan :=
  match m with
  | .born named => birth w named
  | .made | .obtained | .bought | .skilled => town w
  | .prevalent =>
    if w ∈ ["upajānu", "upakarṇa", "upanīvi"] then [attach w .«ṭhak»] else town w
  | .fits what =>
    if w = "kośa" ∧ what = .cloth then [attach w .«ḍhañ»] else town w
  | .suitable | .flowering | .ripening => timePlans w
  | .sown =>
    if w = "āśvayujī" then [attach w .«vuñ»]
    else if w ∈ ["grīṣma", "vasanta"] then attach w .«vuñ» :: timePlans w
    else timePlans w
  | .payable debt =>
    if debt ∧ w ∈ months then [attach w .«ṭhañ»] else []

def derive (c : SupportingCase) (m : Sense) (w : String) : List Plan :=
  match c with
  | .locative => locative m w
  | .other => []

theorem needs_locative {c : SupportingCase} {m : Sense} {w : String} {p : Plan}
    (h : p ∈ derive c m w) : c = .locative := by
  cases c with
  | locative => rfl
  | other => simp [derive] at h

/-- Neither the new meanings nor any of their lexical exceptions inherit
the birth deletion rules, even if a spelling is shared. -/
theorem luk_requires_birth {c : SupportingCase} {m : Sense} {w : String} {p : Plan}
    (h : p ∈ derive c m w) (hl : p.luk = true) : ∃ d, m = .born d := by
  have hc := needs_locative h
  subst c
  have alts : (∃ d, m = .born d) ∨ (∀ q ∈ derive .locative m w, q.luk = false) := by
    cases m with
    | born d => exact Or.inl ⟨d, rfl⟩
    | _ =>
      right
      simp only [derive, locative, timePlans, town]
      repeat' split
      all_goals simp [attach]
  rcases alts with birthCase | noLuk
  · exact birthCase
  · exact False.elim (Bool.false_ne_true ((noLuk p h).symm.trans hl))

/-! ## Partial stem projection

For the examples we compute first-vowel strengthening, final-vowel
adjustment, and suffix exponents on lists of IAST characters. The inputs
are restricted to the vocabulary above. We project a masculine or neuter
stem without case endings. Luk suppresses grading and removes a feminine
ending on the ā/ī examples here (1.2.49). We leave the ṭyu/ṭyul paths
and the irregular mṛgaśiras formation at the plan level.
-/

def strengthen : List Char → List Char
  | [] => []
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | c :: cs => c :: strengthen cs

def joinVowel (base : List Char) (ending : String) : String :=
  let adjusted := match base.reverse with
    | 'a' :: cs | 'ā' :: cs | 'i' :: cs | 'ī' :: cs => cs.reverse
    | 'u' :: cs => cs.reverse ++ ['a', 'v']
    | _ => base
  String.mk adjusted ++ ending

def unmarked (base : List Char) : String :=
  match base.reverse with
  | 'ā' :: cs | 'ī' :: cs => String.mk cs.reverse ++ "a"
  | _ => String.mk base

def stem? (p : Plan) : Option String :=
  let b := p.base.toList
  let strong := strengthen b
  match visible p with
  | none => some (unmarked b)
  | some .«aṇ» | some .«añ» =>
    if p.base = "mṛgaśiras" then none else some (joinVowel strong "a")
  | some .kan => some (p.base ++ "ka")
  | some .a => some (joinVowel b "a")
  | some .vun => some (joinVowel b "aka")
  | some .«vuñ» => some (joinVowel strong "aka")
  | some .«ḍhañ» => some (joinVowel strong "eya")
  | some .«ṭhak» | some .«ṭhañ» =>
    if endsIn p.base "u" then some (String.mk strong ++ "ka")
    else some (joinVowel strong "ika")
  | some .«ṭyu» | some .«ṭyul» => none

/-- A missing projection stays visible in its original position. -/
def stems (m : Sense) (w : String) : List (Option String) :=
  (derive .locative m w).map stem?

theorem no_grade_after_luk (p : Plan) :
    stem? (erase p) = some (unmarked p.base.toList) := rfl

/-! ## Checked derivations and exclusions -/

-- coverage: 4.3.28 | named_birth | The six names select vun and displace the ordinary alternatives only in the designation reading.
theorem named_birth (w : String) (h : w ∈ nameBases) :
    derive .locative (.born true) w = [attach w .vun] ∧
    derive .locative (.born false) w = withoutNaming w ∧
    attach w .vun ∉ withoutNaming w := by
  simp [nameBases] at h
  rcases h with h | h | h | h | h | h <;> subst w <;> decide

-- coverage: 4.3.29 | pathi_substitution | The pathi base changes to pantha together with vun for either naming value.
theorem pathi_substitution (d : Bool) :
    derive .locative (.born d) "pathi" = [attach "pantha" .vun] ∧
    stems (.born d) "pathi" = [some "panthaka"] := by
  cases d <;> decide

-- coverage: 4.3.30 | new_moon_optional | Both new-moon spellings retain the inherited aṇ choice alongside optional vun.
theorem new_moon_optional (d : Bool) (w : String) (h : w ∈ ["amāvāsyā", "amāvasyā"]) :
    attach w .«aṇ» ∈ derive .locative (.born d) w ∧
    attach w .vun ∈ derive .locative (.born d) w := by
  simp at h
  rcases h with rfl | rfl <;> cases d <;> decide

-- coverage: 4.3.31 | new_moon_three | Plain a gives a distinct third stem alongside aṇ and vun for both spellings.
theorem new_moon_three :
    stems (.born false) "amāvāsyā" =
      [some "āmāvāsya", some "amāvāsyaka", some "amāvāsya"] ∧
    stems (.born false) "amāvasyā" =
      [some "āmāvasya", some "amāvasyaka", some "amāvasya"] := by decide

-- coverage: 4.3.32 | kan_both | The kan branch preserves both unstrengthened bases and appends ka.
theorem kan_both (w : String) (h : w ∈ ["sindhu", "apakara"]) :
    attach w .kan ∈ derive .locative (.born false) w ∧
    some (w ++ "ka") ∈ stems (.born false) w := by
  simp at h
  rcases h with rfl | rfl <;> decide

-- coverage: 4.3.33 | paired_extras | Pair sindhu with aṇ and apakara with añ in order, retaining kan without a cross-product.
theorem paired_extras :
    (derive .locative (.born false) "sindhu").map Plan.suffix = [.kan, .«aṇ»] ∧
    (derive .locative (.born false) "apakara").map Plan.suffix = [.kan, .«añ»] ∧
    stems (.born false) "sindhu" = [some "sindhuka", some "saindhava"] ∧
    stems (.born false) "apakara" = [some "apakaraka", some "āpakara"] := by decide

-- coverage: 4.3.34 | star_luk | The ten listed star times lose the birth suffix in the principal reading.
theorem star_luk (w : String) (d : Bool) (h : w ∈ stars) :
    derive .locative (.born d) w = [erase (attach w .«aṇ»)] ∧
    stems (.born d) w = [some (unmarked w.toList)] := by
  simp [derive, locative, birth, h, stems, no_grade_after_luk, attach]

theorem star_projection :
    stars.map (stems (.born false)) =
      [[some "śraviṣṭha"], [some "phalguna"], [some "anurādha"], [some "svāti"],
       [some "tiṣya"], [some "punarvasu"], [some "hasta"], [some "viśākha"],
       [some "aṣāḍha"], [some "bahula"]] := by decide

-- coverage: 4.3.35 | shelter_luk | Birth luk extends to analysed compounds ending in sthāna and the two named shelters.
theorem shelter_luk (w : String) (d : Bool)
    (h : (endsIn w "sthāna" ∧ "sthāna".toList.length < w.toList.length) ∨
      w ∈ ["gośāla", "kharaśāla"]) :
    derive .locative (.born d) w = [erase (attach w .«aṇ»)] := by
  unfold derive locative birth
  exact if_pos (Or.inr h)

/-- The character test succeeds for every nonempty left member. -/
theorem compound_luk (first : String) (d : Bool) (h : 0 < first.toList.length) :
    derive .locative (.born d) (first ++ "sthāna") =
      [erase (attach (first ++ "sthāna") .«aṇ»)] := by
  apply shelter_luk
  left
  constructor
  · change ((first.toList ++ "sthāna".toList).reverse.take "sthāna".toList.length ==
      "sthāna".toList.reverse) = true
    rw [beq_iff_eq, List.reverse_append]
    exact List.take_left' List.length_reverse
  · change "sthāna".toList.length < (first.toList ++ "sthāna".toList).length
    rw [List.length_append]
    omega

theorem shelter_contrast :
    stems (.born false) "gosthāna" = [some "gosthāna"] ∧
    stems (.born false) "aśvasthāna" = [some "aśvasthāna"] ∧
    stems (.born false) "gośāla" = [some "gośāla"] ∧
    stems (.born false) "kharaśāla" = [some "kharaśāla"] ∧
    stems (.born false) "sthāna" = [] := by decide

-- coverage: 4.3.36 | optional_luk | The calf shelter and three star times supply both erased and overt birth suffixes.
theorem optional_luk (w : String) (h : w ∈ ["vatsaśālā", "abhijit", "aśvayuj", "śatabhiṣaj"]) :
    derive .locative (.born false) w = [erase (attach w .«aṇ»), attach w .«aṇ»] ∧
    (derive .locative (.born false) w).map visible = [none, some .«aṇ»] := by
  simp at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.3.37 | bahulam_examples | Both analyses for rohiṇī and mṛgaśiras contrast with mandatory luk for hasta.
theorem bahulam_examples :
    stems (.born false) "rohiṇī" = [some "rohiṇa", some "rauhiṇa"] ∧
    (derive .locative (.born false) "mṛgaśiras").map visible = [none, some .«aṇ»] ∧
    (derive .locative (.born false) "hasta").map visible = [none] := by decide

-- coverage: 4.3.38 | local_relations | All four locative relations use the ordinary aṇ plan on the two town examples.
theorem local_relations (w : String) (h : w ∈ ["srughna", "mathurā"]) :
    [Sense.made, .obtained, .bought, .skilled].map (fun m => derive .locative m w) =
      List.replicate 4 [attach w .«aṇ»] := by
  simp [derive, locative, town, h]

-- coverage: 4.3.39 | prevalence_in_towns | Predominant occurrence gives the ordinary derivatives of the two towns.
theorem prevalence_in_towns :
    stems .prevalent "srughna" = [some "sraughna"] ∧
    stems .prevalent "mathurā" = [some "māthura"] := by decide

-- coverage: 4.3.40 | special_prevalence | In the predominant-occurrence sense ṭhak produces the three special stems.
theorem special_prevalence :
    ["upajānu", "upakarṇa", "upanīvi"].map (stems .prevalent) =
      [[some "aupajānuka"], [some "aupakarṇika"], [some "aupanīvika"]] ∧
    derive .locative .prevalent "upakarṇa" = [attach "upakarṇa" .«ṭhak»] ∧
    attach "upakarṇa" .«ṭhak» ∉ derive .locative .made "upakarṇa" := by decide

-- coverage: 4.3.41 | fitting_in_towns | The fitting-within sense gives ordinary aṇ on the two town examples.
theorem fitting_in_towns (r : Referent) :
    stems (.fits r) "srughna" = [some "sraughna"] ∧
    stems (.fits r) "mathurā" = [some "māthura"] := by
  cases r <;> decide

-- coverage: 4.3.42 | silk_only | Lexicalized kośa plus ḍhañ gives kauśeya for cloth, excluding a worm and a sword sheath.
theorem silk_only :
    derive .locative (.fits .cloth) "kośa" = [attach "kośa" .«ḍhañ»] ∧
    stems (.fits .cloth) "kośa" = [some "kauśeya"] ∧
    derive .locative (.fits .worm) "kośa" = [] ∧
    derive .locative (.fits .cloth) "khaḍgakośa" = [] := by decide

-- coverage: 4.3.43 | time_relations | Suitability, flowering and ripening select inherited time suffixes with no town reading.
theorem time_relations (m : Sense) (h : m ∈ [Sense.suitable, .flowering, .ripening]) :
    derive .locative m "vasanta" = [attach "vasanta" .«aṇ»] ∧
    derive .locative m "māsa" = [attach "māsa" .«ṭhañ»] ∧
    derive .locative m "mathurā" = [] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 4.3.44 | sowing_inherits | Sowing inherits the same temporal choices outside the three special bases.
theorem sowing_inherits (w : String) (h : w ∉ ["āśvayujī", "grīṣma", "vasanta"]) :
    derive .locative .sown w = derive .locative .ripening w := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [derive, locative, h.1, h.2.1, h.2.2]

-- coverage: 4.3.45 | full_moon_sowing | Sowing at āśvayujī replaces inherited ṭhañ with vuñ.
theorem full_moon_sowing :
    timePlans "āśvayujī" = [attach "āśvayujī" .«ṭhañ»] ∧
    derive .locative .sown "āśvayujī" = [attach "āśvayujī" .«vuñ»] ∧
    stems .sown "āśvayujī" = [some "āśvayujaka"] := by decide

-- coverage: 4.3.46 | two_seasons | Sowing in grīṣma or vasanta permits both vuñ and seasonal aṇ, without exporting vuñ to ripening.
theorem two_seasons :
    stems .sown "grīṣma" = [some "graiṣmaka", some "graiṣma"] ∧
    stems .sown "vasanta" = [some "vāsantaka", some "vāsanta"] ∧
    stems .ripening "grīṣma" = [some "graiṣma"] ∧
    stems .ripening "vasanta" = [some "vāsanta"] := by decide

-- coverage: 4.3.47 | payable_iff | In the month and half-month fragment a payable item licenses ṭhañ exactly for a debt under locative support.
theorem payable_iff (c : SupportingCase) (debt : Bool) (w : String) (p : Plan) :
    p ∈ derive c (.payable debt) w ↔
      c = .locative ∧ debt = true ∧ w ∈ months ∧ p = attach w .«ṭhañ» := by
  cases c <;> cases debt <;> by_cases h : w ∈ months <;>
    simp [derive, locative, h]

theorem debt_examples :
    stems (.payable true) "māsa" = [some "māsika"] ∧
    stems (.payable true) "ardhamāsa" = [some "ārdhamāsika"] ∧
    stems (.payable false) "māsa" = [] := by decide

end Panini.Batch.B081
