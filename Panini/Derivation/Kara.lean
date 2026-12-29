import Panini.Batch.B064
import Panini.Batch.B144
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B185
import Panini.Batch.B192
import Panini.Batch.B193
import Panini.Batch.B200
import Panini.Derivation.Feminine
import Panini.Derivation.Upapada
import Panini.Grammar.Paradigm

/-!
# Recovering the suffix in compounds ending in kara

Inputs are unprefixed, noncausative, agentive readings, with the upapada
and its role supplied. We keep B040's two restricted pairings in each of
3.2.13 and 24. The relevant feminine reading describes the agent directly.
Specifically excluded are a feminine by association with a man, a compound
in which this derivative is itself subordinate, and accent. We give
masculine nominative singular and direct feminine cells at pause. The
two specialized i stems are illustrated only in the masculine.

The scope is the local competition through 3.2.24. For the object of kṛ
the lexical examples avoid the later khac inputs of 3.2.43–44. The
syntactic relation and semantic plausibility are assumed, not inferred
from spelling. Negative tests mean silence of this construction.

Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.20.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.23.htm

Mahābhāṣya on 3.2.24, including the rice and calf restriction
* https://sa.wikisource.org/wiki/व्याकरणमहाभाष्यम्/अष्टाध्यायी-तृतीयोऽध्यायः

For 3.2.21 compare the Bālamanoramā and Tattvabodhinī at the same link.
B040 follows the Nyāsa, retaining ṭa under the three readings of 3.2.20.
The rival analysis gives the later ac prescription priority on all four
supplementary words. This is a difference between interpretations, not
free optionality within a single interpretation.
-/

namespace Panini.Derivation.Kara

open Batch Grammar
open B160 (Direct Count)

inductive View where
  | nyasa | laterAc
  deriving Repr, DecidableEq

inductive Root where
  | ram | jap | shi | car | sr | kr
  deriving Repr, DecidableEq

def Root.base : Root → B040.Root
  | .ram => .ram | .jap => .jap | .shi => .shi | .car => .car
  | .sr => .sr | .kr => .kr

def Root.slp : Root → List Char
  | .ram => ['r','a','m'] | .jap => ['j','a','p'] | .shi => ['S','I']
  | .car => ['c','a','r'] | .sr => ['s','f'] | .kr => ['k','f']

structure Input where
  root : Root
  word : String
  role : B040.Role := .object
  reading : Upapada.Reading := {}
  name : Bool := false
  deriving DecidableEq

def Input.context (x : Input) : B040.Context :=
  {x.reading.context with role := x.role, designation := x.name}

def object (w : String) (r : Upapada.Reading := {}) (name := false) : Input :=
  {root := .kr, word := w, reading := r, name := name}

def locus (root : Root) (w : String) (agent : B040.Agent := .other) : Input :=
  {root, word := w, role := .locus, reading := {agent}}

def choice (v : View) (x : Input) : Option B040.Affix :=
  let proposal := B040.select x.root.base x.word x.context
  if v = .laterAc ∧ x.root = .kr ∧ x.word ∈ B040.acObjects ∧ proposal = some .ta
    then some .ac else proposal

def project : B040.Affix → Option Upapada.Choice
  | .an => some .defaultAn | .ac => some .ac | .ta => some .ta
  | .inAff => some .inAff | .khas => none

-- connects: Panini.Batch.B040 | Panini.Derivation.Upapada | shared_analysis | On any object without a naming override the Nyāsa view selects the same technical suffix as the earlier object window.
theorem shared_analysis (w : String) (r : Upapada.Reading) :
    ((choice .nyasa (object w r)).bind project).toList =
      (Upapada.early r w).map Upapada.Offer.choice := by
  change ((B040.select .kr w r.context).bind project).toList = _
  unfold Upapada.early
  cases B040.select .kr w r.context with
  | none => rfl
  | some a => cases a <;> rfl

/-! ## Grades and inflection

Ac and ṭa have the same audible vowel. In kṛ and sṛ only the retroflex
nasal marker of aṇ causes vṛddhi. The remaining suffixes admit guṇa.
In śī the resulting e then meets a. The masculine nominative uses the
surviving s of su as input to the ordinary pause operation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
-/

def grade (r : Root) (a : B040.Affix) : List Char :=
  if a = .an then B170.strengthen (.ordinary .nit) r.slp
  else B175.regular r.slp .simple
      {kind := .ardha, first := if a = .inAff then 'i' else 'a'}

def roman (xs : List Char) : String :=
  String.mk <| xs.map fun
    | 'S' => 'ś' | 'A' => 'ā' | x => x

def head (r : Root) (a : B040.Affix) : String :=
  match (grade r a).reverse with
  | 'e' :: rev => (VowelJunction.surfaces (roman rev.reverse) .internal false .e .a "").headD ""
  | _ => roman (grade r a) ++ a.vowel

def stri (a : B040.Affix) : B063.Stri :=
  let suffix := match a with
    | .ta => "ṭa" | .an => "aṇ" | .ac => "ac" | .inAff => "in" | .khas => "khaś"
  match B064.fromSuffix suffix (a = .ta) with
  | .ngip => .ngip
  | _ => .tap

inductive Cell where
  | citation | fem (d : Direct) (n : Count)
  deriving DecidableEq

def endings (r : Root) (a : B040.Affix) (c : Cell) : List String :=
  let s := head r a
  match c with
  | .citation => Paradigm.pause (s ++ "s")
  | .fem d n => if a = .inAff ∨ a = .khas then [] else Feminine.inflect (s.dropRight 1) (stri a) d n

-- coverage: 7.2.115 | grade_results | Ṛ of kṛ and sṛ takes ār with the aṇ marker, contrasting ṭa in the same two roots.
-- coverage: 7.3.84 | grade_results | Unblocked kṛ before ac, ṭa and in gives kar, as against śī becoming śe before ac.
-- coverage: 6.1.78 | grade_results | The e obtained in śī becomes ay at contact with the residual a of ac.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | grade_results | Feed the same root to the grade appropriate for the chosen affix.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | grade_results | The final vowel after guṇa is available for the second transformation in śaya.
theorem grade_results :
    head .kr .an = "kāra" ∧ head .kr .ta = "kara" ∧ head .kr .ac = "kara" ∧
    head .kr .inAff = "kari" ∧ head .sr .an = "sāra" ∧ head .sr .ta = "sara" ∧
    grade .shi .ac = ['S','e'] ∧ head .shi .ac = "śaya" := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ### An inverse for a known first member

The three options here are precisely the short-a kṛ derivatives of
this window. The i ending of in lies outside that ambiguity. We retain
the whole direct form, including the supplied first-member variant.
-/

def names (left : String) (a : B040.Affix) (c : Cell) : List String :=
  (endings .kr a c).map (left ++ ·)

def shortA : List B040.Affix := [.ac,.ta,.an]

def inferSuffix (left : String) (c : Cell) (word : String) : List B040.Affix :=
  shortA.filter fun a => (names left a c).contains word

theorem infer_iff (left word : String) (c : Cell) (a : B040.Affix) :
    a ∈ inferSuffix left c word ↔
      a ∈ shortA ∧ ∃ right ∈ endings .kr a c, left ++ right = word := by
  simp [inferSuffix, names]

private theorem cancel (s t u : String) : s ++ t = s ++ u ↔ t = u := by
  constructor
  · intro h
    have H := congrArg String.data h
    simp only [String.data_append] at H
    exact congrArg String.mk (List.append_cancel_left H)
  · rintro rfl
    rfl

-- coverage: 4.1.4 | feminine_distinguishes | The ac branch gives the ordinary ā family in every direct feminine cell.
-- coverage: 4.1.15 | feminine_distinguishes | Ṭit and the named aṇ give the ī family, which the earlier grades keep distinct.
-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | feminine_distinguishes | Every fixed direct feminine case and number allows exact suffix recovery on these three inputs.
theorem feminine_distinguishes (left : String) (d : Direct) (n : Count)
    (a : B040.Affix) (ha : a ∈ shortA) :
    ∀ word ∈ names left a (.fem d n), inferSuffix left (.fem d n) word = [a] := by
  simp [shortA] at ha
  rcases ha with rfl | rfl | rfl
  all_goals
    simp only [inferSuffix, shortA, List.filter_cons, List.filter_nil, names, endings,
      reduceCtorEq, false_or, if_false, Feminine.inflect_eq, List.map_cons, List.map_nil,
      List.mem_singleton, forall_eq, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq, cancel]
  all_goals cases d <;> cases n <;> decide

-- connects: Panini.Batch.B040 | Panini.Grammar.Paradigm | masculine_merger | Masculine nominative at pause preserves the grade distinction but cannot reveal an inaudible ṭ versus c.
theorem masculine_merger (left : String) :
    names left .ta .citation = names left .ac .citation ∧
    inferSuffix left .citation (left ++ "karaḥ") = [.ac,.ta] ∧
    inferSuffix left .citation (left ++ "kāraḥ") = [.an] := by
  refine ⟨rfl, ?_⟩
  simp only [inferSuffix, shortA, List.filter_cons, List.filter_nil, names]
  simp [show endings .kr .ac .citation = ["karaḥ"] from rfl,
    show endings .kr .ta .citation = ["karaḥ"] from rfl,
    show endings .kr .an .citation = ["kāraḥ"] from rfl, cancel]

/-! ## The first member is also sensitive to the selected head

A locus feeds the computed kṛdanta to the locative retention model.
We stay within its attested bahulam examples. For divā the adverb is
supplied in its indeclinable form. Outside this branch the input already
accounts for loss of the first case suffix. For karman we apply the
ordinary stem-final n operation locally at this pada edge, excluding
special first-member exceptions. For bhās and ahar we supply the dental
s spellings of 3.2.21. Dhanus and arus have the simple us analysis.
We include the two pada-final nasal outcomes and visarga before s
without further recitational variants.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

def beforeK (w : String) (pre : B192.Sounds) : List String :=
  (B192.nasals B192.ordinary pre .labial (.stop .velar .tenuis) []).flatMap fun
    | .anusvara => (B200.parasavarna .anusvara .k true).filterMap fun
        | .anusvara => some (w ++ "ṃ")
        | .bare x => some (w ++ Visarga.iast x)
        | _ => none
    | _ => []

def work : String :=
  String.join ((B185.nLopa ⟨[.k,.a,.r,.m,.a],.n⟩ true true .other).map Visarga.iast)

def visargaForms (j : B193.Site) : List String :=
  (B193.readings j).map fun m => j.left ++ m.spelling

def firsts (x : Input) (a : B040.Affix) : List String :=
  let rhs := head x.root a
  if x.role = .locus then
    B144.firstForms .locative x.word rhs {krtTatpurusa := true}
  else match x.word with
    | "śam" => beforeK "śa" [.sib .palatal,.vowel .a]
    | "kim" => beforeK "ki" [.stop .velar .tenuis,.vowel .i]
    | "karman" => [work]
    | "yad" | "tad" => [x.word.dropRight 1 ++ Visarga.iast (B200.before .dental true false .k)]
    | "puras" | "agratas" => visargaForms {left := x.word.dropRight 1, right := rhs}
    | "dhanus" | "arus" => visargaForms (B193.isUsSite (x.word.dropRight 1) rhs .compound)
    | "ahar" => ["ahas"]
    | w => [w]

def objects : List String :=
  B040.prohibited ++ B040.extraObjects ++ B040.acObjects ++
    ["śam","karman","stamba","śakṛt","kumbha","nagara","śoka","artha","vacana"]

/-- Finite lexical domain of the renderer. Role and agent checks follow
in choice. A śam name here is tested only with kṛ. -/
def inScope (x : Input) : Bool :=
  match x.root with
  | .ram | .jap => x.word ∈ ["stamba","karṇa"]
  | .shi => x.word ∈ ["kha","madra","bhūmi","pūrvāhṇa"]
  | .car => x.word ∈ ["kuru","madra","bhikṣā","senā","ādāya"]
  | .sr => x.word ∈ ["puras","agratas","agre","pūrva"]
  | .kr => (x.word = "divā" ∧ x.role = .locus) ∨
      (x.role = .object ∧ x.word ∈ objects)

structure Result where
  affix : B040.Affix
  left : String
  right : String
  deriving DecidableEq

def Result.word (y : Result) : String := y.left ++ y.right

def derive (v : View) (x : Input) (c : Cell := .citation) : List Result :=
  if inScope x then
    (choice v x).toList.flatMap fun a =>
      (firsts x a).flatMap fun left =>
        (endings x.root a c).map fun right => ⟨a,left,right⟩
  else []

def forms (v : View) (x : Input) (c : Cell := .citation) : List String :=
  (derive v x c).map Result.word

theorem result_iff (v : View) (x : Input) (c : Cell) (a : B040.Affix) (l r : String) :
    (⟨a,l,r⟩ : Result) ∈ derive v x c ↔
      inScope x ∧ choice v x = some a ∧ l ∈ firsts x a ∧ r ∈ endings x.root a c := by
  by_cases h : inScope x
  · cases he : choice v x with
    | none => simp [derive,h,he]
    | some f =>
      by_cases hf : f = a
      · subst f
        simp [derive,h,he]
      · simp [derive,h,he,hf]
  · simp [derive,h]

theorem forms_iff (v : View) (x : Input) (c : Cell) (word : String) :
    word ∈ forms v x c ↔ inScope x ∧
      ∃ a, choice v x = some a ∧ ∃ l ∈ firsts x a,
        ∃ r ∈ endings x.root a c, l ++ r = word := by
  rw [forms, List.mem_map]
  constructor
  · rintro ⟨⟨a,l,r⟩,h,hw⟩
    obtain ⟨hs,hc,hl,hr⟩ := (result_iff ..).mp h
    exact ⟨hs,a,hc,l,hl,r,hr,hw⟩
  · rintro ⟨hs,a,hc,l,hl,r,hr,hw⟩
    exact ⟨⟨a,l,r⟩,(result_iff ..).mpr ⟨hs,hc,hl,hr⟩,hw⟩

-- connects: Panini.Batch.B040 | Panini.Derivation.Feminine | recover | Every produced feminine kṛ word with its actual first member identifies the affix independently of the supplied interpretation.
theorem recover (v : View) (x : Input) (d : Direct) (n : Count) (y : Result)
    (hr : x.root = .kr) (h : y ∈ derive v x (.fem d n)) :
    inferSuffix y.left (.fem d n) y.word = [y.affix] := by
  obtain ⟨a,l,r⟩ := y
  obtain ⟨_,_,_,he⟩ := (result_iff ..).mp h
  rw [hr] at he
  have ha : a ∈ shortA := by
    cases a
    · decide
    · decide
    · simp [endings] at he
    · simp [endings] at he
    · decide
  exact feminine_distinguishes l d n a ha _ (List.mem_map.mpr ⟨r,he,rfl⟩)

def render (x : Input) (c : Cell) (a : B040.Affix) : List String :=
  (firsts x a).flatMap fun left => (endings x.root a c).map (left ++ ·)

theorem selected (x : Input) (v : View) (c : Cell) (a : B040.Affix)
    (hs : inScope x) (ha : choice v x = some a) :
    forms v x c = render x c a := by
  simp [forms, derive, hs, ha, render, List.map_flatMap, List.map_map, Function.comp_def,
    Result.word]

/-! ## Locative and adverbial queries -/

-- coverage: 3.2.13 | ordered | The elephant and informer readings alone give these two compounds, and crossing their upapadas fails.
-- coverage: 6.3.14 | ordered | The selected ram and jap kṛdantas require the locative e in these two citations.
-- connects: Panini.Batch.B040 | Panini.Batch.B144 | ordered | The restricted meanings feed the actual selected second member to the aluk decision.
theorem ordered (a : B040.Agent) :
    forms .nyasa (locus .ram "stamba" a) = (if a = .elephant then ["stamberamaḥ"] else []) ∧
    forms .nyasa (locus .jap "karṇa" a) = (if a = .informer then ["karṇejapaḥ"] else []) ∧
    forms .nyasa (locus .ram "karṇa" a) = [] ∧
    forms .nyasa (locus .jap "stamba" a) = [] := by
  cases a <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.2.15 | rest_motion | Śī at madra admits two feminine forms with ā, but a nonlocative reading is rejected.
-- coverage: 3.2.16 | rest_motion | Car at the same locus gives only the bare first member with ī in the feminine.
-- coverage: 6.3.18 | rest_motion | Kha admits both first-member forms before śaya. Time and i-final loci do not.
-- connects: Panini.Batch.B144 | Panini.Batch.B064 | rest_motion | Changing the root at madra changes both locative retention and the feminine suffix.
theorem rest_motion :
    forms .nyasa (locus .shi "madra") (.fem .nom .sg) = ["madreśayā","madraśayā"] ∧
    forms .nyasa (locus .car "madra") (.fem .nom .sg) = ["madracarī"] ∧
    forms .nyasa (locus .car "kuru") (.fem .nom .sg) = ["kurucarī"] ∧
    forms .nyasa (locus .shi "kha") = ["kheśayaḥ","khaśayaḥ"] ∧
    forms .nyasa (locus .shi "pūrvāhṇa") = ["pūrvāhṇaśayaḥ"] ∧
    forms .nyasa (locus .shi "bhūmi") = ["bhūmiśayaḥ"] ∧
    forms .nyasa {root := .shi, word := "madra"} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def adjunct (r : Root) (w : String) : Input := {root := r, word := w, role := .adjunct}

-- coverage: 3.2.17 | motion | Bhikṣā and senā as objects, and ādāya as absolutive, yield cara. Ādāya as object fails.
-- coverage: 3.2.18 | motion | The three adverbial readings puras, agratas and agre each give sara.
-- coverage: 8.3.36 | motion | Before sara both ḥ and s occur on the underlying visarga branch in the two as-final examples.
-- connects: Panini.Batch.B040 | Panini.Batch.B193 | motion | Only the accepted sṛ adjuncts enter the visarga competition before sar-a.
theorem motion :
    forms .nyasa {root := .car,word := "bhikṣā"} = ["bhikṣācaraḥ"] ∧
    forms .nyasa {root := .car,word := "senā"} = ["senācaraḥ"] ∧
    forms .nyasa (adjunct .car "ādāya") = ["ādāyacaraḥ"] ∧
    forms .nyasa {root := .car,word := "ādāya"} = [] ∧
    forms .nyasa (adjunct .sr "puras") = ["puraḥsaraḥ","purassaraḥ"] ∧
    forms .nyasa (adjunct .sr "agratas") = ["agrataḥsaraḥ","agratassaraḥ"] ∧
    forms .nyasa (adjunct .sr "agre") = ["agresaraḥ"] ∧
    forms .nyasa (adjunct .sr "ādāya") = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 3.2.19 | purva | Pūrva as agent yields pūrvasaraḥ, as object pūrvasāraḥ. No other role passes.
-- connects: Panini.Batch.B040 | Panini.Batch.B170 | purva | Changing the upapada role changes whether sṛ receives a ṇit ending.
theorem purva (p : B040.Role) :
    forms .nyasa {root := .sr,word := "pūrva",role := p} =
      if p = .agent then ["pūrvasaraḥ"] else if p = .object then ["pūrvasāraḥ"] else [] := by
  cases p <;> rfl

/-! ## The two treatments of kim, yad, tad and bahu -/

def contested (x : Input) : Prop :=
  x.root = .kr ∧ x.word ∈ B040.acObjects ∧ x.role = .object ∧ x.reading.sense ≠ .ordinary

theorem contested_iff (x : Input) :
    contested x ↔ x.root = .kr ∧ x.word ∈ B040.acObjects ∧
      B040.select x.root.base x.word x.context = some .ta := by
  by_cases hk : x.root = .kr
  · by_cases ha : x.word ∈ B040.acObjects
    · have sep : ∀ w ∈ B040.acObjects, w ∉ B040.prohibited ∧ w ∉ B040.extraObjects ∧
          w ≠ "stamba" ∧ w ≠ "śakṛt" ∧ w ≠ "divā" ∧ w ≠ "śam" ∧ w ≠ "karman" :=
        by decide
      obtain ⟨hp,he,hr,ht,hd,hs,hw⟩ := sep x.word ha
      simp [contested, hk, ha, Root.base, B040.select, Input.context, Upapada.Reading.context,
        B040.simple, B040.make, B040.ordinaryMake, hp,he,hr,ht,hd,hs,hw]
    · simp [contested,ha]
  · simp [contested,hk]

theorem agreement (x : Input) (h : ¬ contested x) (c : Cell) :
    forms .nyasa x c = forms .laterAc x c := by
  rw [contested_iff] at h
  have eq : choice .nyasa x = choice .laterAc x := by
    simp only [choice, reduceCtorEq, false_and, if_false, true_and, if_neg h]
  simp only [forms, derive, eq]

private theorem ac_pair (w : String) (h : w ∈ B040.acObjects) (d : Direct) (n : Count) :
    render (object w) .citation .ta = render (object w) .citation .ac ∧
    render (object w) (.fem d n) .ta ≠ render (object w) (.fem d n) .ac := by
  simp [B040.acObjects] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals refine ⟨rfl, ?_⟩
  all_goals simp only [render, endings, false_or, reduceCtorEq, if_false, Feminine.inflect_eq]
  all_goals cases d <;> cases n <;> decide

-- coverage: 3.2.21 | view_difference | On the supplementary four objects the Nyāsa and the later-ac reading differ in the feminine precisely for the three senses of 3.2.20.
-- connects: Panini.Batch.B040 | Panini.Derivation.Feminine | view_difference | The difference is detectable in every direct feminine cell but in no masculine citation, over all model inputs.
theorem view_difference (x : Input) (d : Direct) (n : Count) :
    forms .nyasa x .citation = forms .laterAc x .citation ∧
    (forms .nyasa x (.fem d n) ≠ forms .laterAc x (.fem d n) ↔ contested x) := by
  by_cases h : contested x
  · have hk := h.1
    have ha := h.2.1
    have hp := h.2.2.1
    have hs : inScope x := by simp [inScope,hk,hp,objects,ha]
    have hny : choice .nyasa x = some .ta := (contested_iff x).mp h |>.2.2
    have hl : choice .laterAc x = some .ac := by
      simp [choice, hk, ha, show B040.select .kr x.word x.context = some .ta by
        simpa [hk,Root.base] using ((contested_iff x).mp h).2.2, Root.base]
    rw [selected x _ _ _ hs hny, selected x _ _ _ hs hl, selected x _ _ _ hs hny,
      selected x _ _ _ hs hl, iff_true_intro h, iff_true]
    simpa only [render, firsts, object, hk, hp] using ac_pair x.word ha d n
  · simp [agreement x h, h]

theorem kin_variants :
    forms .nyasa (object "kim" {sense := .habit}) (.fem .nom .sg) = ["kiṃkarī","kiṅkarī"] ∧
    forms .laterAc (object "kim" {sense := .habit}) (.fem .nom .sg) = ["kiṃkarā","kiṅkarā"] ∧
    forms .nyasa (object "kim") (.fem .nom .sg) = ["kiṃkarā","kiṅkarā"] ∧
    forms .nyasa (object "kim") = ["kiṃkaraḥ","kiṅkaraḥ"] := ⟨rfl,rfl,rfl,rfl⟩

/-! ## Priority across competing readings of kṛ -/

-- coverage: 3.2.14 | naming | In the habitual reading of śam, naming switches ṭa to ac and changes both feminine spellings.
-- coverage: 8.3.23 | naming | Final m of śam yields anusvāra at the compound boundary before k.
-- coverage: 8.4.59 | naming | Both nasal realizations survive the choice between ac and ṭa.
-- connects: Panini.Batch.B040 | Panini.Batch.B064 | naming | The priority of the name over the habitual reading is visible only when the feminine is formed.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | naming | A pada-final anusvāra before k allows both ṃ and ṅ.
theorem naming (name : Bool) :
    let x := object "śam" {sense := .habit} name
    choice .nyasa x = some (if name then .ac else .ta) ∧
    forms .nyasa x = ["śaṃkaraḥ","śaṅkaraḥ"] ∧
    forms .nyasa x (.fem .nom .sg) =
      (if name then ["śaṃkarā","śaṅkarā"] else ["śaṃkarī","śaṅkarī"]) := by
  cases name <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 3.2.20 | senses | Ordinary kumbha gives kāra while cause, habit and compliance give kara. The latter three keep the same ṅīp ending as aṇ.
-- connects: Panini.Batch.B040 | Panini.Derivation.Feminine | senses | Under these switches the grade alone distinguishes the feminine nominative singular.
theorem senses (s : B040.Reading) :
    forms .nyasa (object "kumbha" {sense := s}) =
      (if s = .ordinary then ["kumbhakāraḥ"] else ["kumbhakaraḥ"]) ∧
    forms .nyasa (object "kumbha" {sense := s}) (.fem .nom .sg) =
      (if s = .ordinary then ["kumbhakārī"] else ["kumbhakarī"]) := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem semantic_examples :
    forms .nyasa (object "śoka" {sense := .cause}) (.fem .nom .sg) = ["śokakarī"] ∧
    forms .nyasa (object "artha" {sense := .habit}) = ["arthakaraḥ"] ∧
    forms .nyasa (object "vacana" {sense := .compliance}) = ["vacanakaraḥ"] :=
  ⟨rfl,rfl,rfl⟩

-- coverage: 3.2.21 | listed | Ordinary divā requires the locus role, and the 24 object examples include only eka, dvi and tri as numerals.
-- coverage: 8.3.45 | listed | Dhanus and arus as simple first members give ṣ immediately before kara.
-- connects: Panini.Batch.B040 | Panini.Batch.B193 | listed | Realize the us-final members of the lexical ṭa list with mandatory retroflexion in the compound.
theorem listed :
    forms .nyasa (locus .kr "divā") = ["divākaraḥ"] ∧
    forms .nyasa (object "divā") = [] ∧
    (B040.extraObjects.flatMap fun w => forms .nyasa (object w)) =
      ["vibhākaraḥ","niśākaraḥ","prabhākaraḥ","bhāskaraḥ","kārakaraḥ","antakaraḥ",
       "anantakaraḥ","ādikaraḥ","nāndīkaraḥ","lipikaraḥ","libikaraḥ","balikaraḥ",
       "bhaktikaraḥ","kartṛkaraḥ","citrakaraḥ","kṣetrakaraḥ","ekakaraḥ","dvikaraḥ",
       "trikaraḥ","jaṅghākaraḥ","bāhukaraḥ","ahaskaraḥ","dhanuṣkaraḥ","aruṣkaraḥ"] :=
  ⟨rfl,rfl,rfl⟩

-- coverage: 8.2.7 | wages | At the karman boundary n is lost in both grades, giving the same first member as the earlier object model.
-- coverage: 3.2.22 | wages | Wages are sufficient for karmakara but are necessary only with the ordinary reading.
-- connects: Panini.Batch.B185 | Panini.Derivation.Upapada | wages | Compare the computed n deletion with the stipulated karman allomorph at the compound boundary.
-- connects: Panini.Batch.B040 | Panini.Batch.B170 | wages | Only the ordinary unpaid case keeps the marker responsible for ār.
theorem wages (s : B040.Reading) (paid : Bool) :
    work = Upapada.prior "karman" ∧
    forms .nyasa (object "karman" {sense := s,wages := paid}) =
      (if s = .ordinary ∧ paid = false then ["karmakāraḥ"] else ["karmakaraḥ"]) ∧
    forms .nyasa (object "kumbha" {sense := s,wages := paid}) =
      forms .nyasa (object "kumbha" {sense := s}) := by
  cases s <;> cases paid <;> exact ⟨rfl,rfl,rfl⟩

theorem wage_recovery (s : B040.Reading) :
    forms .nyasa (object "karman" {sense := s,wages := true}) ≠
      forms .nyasa (object "karman" {sense := s,wages := false}) ↔ s = .ordinary := by
  rw [(wages s true).2.1,(wages s false).2.1]
  cases s <;> decide

-- coverage: 3.2.23 | prohibited | Each of the nine prohibitions gives kāraḥ even under a competing semantic trigger.
-- connects: Panini.Batch.B040 | Panini.Batch.B170 | prohibited | Prohibiting ṭa restores the long grade for the entire supplied list.
theorem prohibited (w : String) (hw : w ∈ B040.prohibited) (s : B040.Reading) :
    forms .nyasa (object w {sense := s}) = [w ++ "kāraḥ"] := by
  have hs : inScope (object w {sense := s}) := by simp [inScope,objects,object,hw]
  have ha : choice .nyasa (object w {sense := s}) = some .an :=
    B040.blocked_make w hw s
  have hfirst : ∀ z ∈ B040.prohibited, firsts (object z) .an = [z] := by decide
  rw [selected _ _ _ _ hs ha]
  change (firsts (object w) .an).flatMap (fun left => ["kāraḥ"].map (left ++ ·)) = _
  rw [hfirst w hw]
  rfl

-- coverage: 3.2.24 | rice_calf | The two restricted object readings give kariḥ. Switching the agent restores ordinary kāraḥ.
-- connects: Panini.Batch.B040 | Panini.Grammar.Paradigm | rice_calf | The final i or a of the selected member receives the same masculine s at pause.
theorem rice_calf (a : B040.Agent) :
    forms .nyasa (object "stamba" {agent := a}) =
      (if a = .rice then ["stambakariḥ"] else ["stambakāraḥ"]) ∧
    forms .nyasa (object "śakṛt" {agent := a}) =
      (if a = .calf then ["śakṛtkariḥ"] else ["śakṛtkāraḥ"]) := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem restricted_priority (s : B040.Reading) :
    forms .nyasa (object "stamba" {agent := .rice,sense := s}) = ["stambakariḥ"] ∧
    forms .nyasa (object "śakṛt" {agent := .calf,sense := s}) = ["śakṛtkariḥ"] ∧
    forms .nyasa (locus .ram "stamba" .rice) = [] := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

end Panini.Derivation.Kara
