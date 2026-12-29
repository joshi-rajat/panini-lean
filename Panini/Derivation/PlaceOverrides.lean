import Panini.Derivation.PlaceName
import Panini.Derivation.Khac
import Panini.Batch.B064
import Panini.Batch.B068
import Panini.Batch.B077
import Panini.Batch.B132
import Panini.Batch.B150
import Panini.Batch.B159

/-!
# Accent, feminine stems and competing place-name affixes

This extension uses the dependency context of PlaceName. It separates
the four relations even if the source and place facts license several
simultaneously. The output is a derivative stem before case inflection.
At the ordinary aṇ/añ stage we also compute the independent accent
before feminine derivation. In particular the two short well names of
4.2.74 differ in pitch on the two banks of the Vipāś.

Inputs are the indicated SLP1 lexical readings, a geographically
possible sense and site, and independently supplied facts. No general
recognizer of the gaṇas, historical geography, parsing of compounds or
prediction of which possibilities became conventional names.
The marker calculation omits further lexical accent overrides and
recitation rules. Only the examples and explicitly restricted classes
below have been checked for morphology.

Kāśikā and Bālamanoramā ad loc., especially the scope of aṅga in 72,
the well examples, and the exception to river matup
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.74.htm
* https://sanskritvidya.com/panini/4/2/74
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.75.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.76.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.77.htm
* https://sanskritvidya.com/panini/4/2/77
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.80.htm
-/

namespace Panini.Derivation.PlaceOverrides

open Panini.Batch
open PlaceName (Context caseOf)

/-- Projection for the SLP1 words in this file, including the one-symbol
representation of a diphthong and of an aspirate. -/
private def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'E' => "ai" | 'O' => "au"
    | 'D' => "dh" | 'K' => "kh" | 'G' => "gh" | 'q' => "ḍ" | 'R' => "ṇ" | 'N' => "ṅ"
    | 'B' => "bh" | 'S' => "ś" | 'z' => "ṣ" | 'w' => "ṭ" | c => String.singleton c)

inductive Possessor where
  | sidhraka | ahi | mala
  deriving DecidableEq, Repr

def Possessor.anga : Possessor → String
  | .sidhraka => "siDraka" | .ahi => "ahi" | .mala => "mAlA"

/-- Use the sidhraka spelling of Bālamanoramā ad 72, with
sidhrakāvat as the prior named formation. The ahi and mālā cases
enter as ordinary possessive stems. The fact of naming the *new* place
does not turn the earlier ahi-mat into a named formation. Here the two
a-final stems take v under 8.2.9, whereas ahi keeps m.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.9.htm -/
def Possessor.prior (m : Possessor) : String :=
  let context := if m = .sidhraka then B150.named else ({} : B150.Context)
  let left := (B150.forms m.anga .matup context).headD m.anga
  let ending := if left.toList.getLast? ∈ [some 'a', some 'A'] then "vat" else "mat"
  left ++ ending

inductive Source where
  | simple (slp : String)
  | possessor (m : Possessor)
  deriving DecidableEq, Repr

def Source.base : Source → B075.Base
  | .simple s => .plain s.toList
  | .possessor m => .matup m.anga.toList

def Source.stem : Source → String
  | .simple s => iast s
  | .possessor m => iast m.prior

inductive Sense where
  | presence | cause | residence | proximity
  deriving DecidableEq, Repr

def Sense.rel : Sense → B076.Relation
  | .presence => .contains | .cause => .madeBy
  | .residence => .homeOf | .proximity => .near

def fact (b : Source) : Sense → B075.Fact
  | .presence => .present b.base | .cause => .madeBy b.base
  | .residence => .homeOf b.base | .proximity => .near b.base

abbrev Licensed (q : Context) (b : Source) (r : Sense) :=
  q.land = true ∧ q.naming = true ∧ q.source = B076.support r.rel ∧ fact b r ∈ q.facts

/-- Use a single selected fact from the database so the two genitive
readings do not serve as evidence for one another. -/
def initial (q : Context) (b : Source) (r : Sense) : Option B075.Affix :=
  if fact b r ∈ q.facts then
    B075.place q.land q.naming (caseOf q.source) b.base [fact b r]
  else none

-- coverage: 4.2.67 | initial_eq | Nominative presence is required for the contains reading on simple and possessive sources.
-- coverage: 4.2.68 | initial_eq | A geographical maker or cause must be supported by its own instrumental fact.
-- coverage: 4.2.69 | initial_eq | The genitive residence reading requires residence of the proposed base.
-- coverage: 4.2.70 | initial_eq | The other genitive reading needs proximity even with a separate valid residence fact.
-- connects: Panini.Derivation.PlaceName | Panini.Batch.B075 | initial_eq | Extend the place database to pre-matup evidence, preserving the original case and naming gates.
theorem initial_eq (q : Context) (b : Source) (r : Sense) :
    initial q b r = if Licensed q b r then some (B075.placeAffix b.base) else none := by
  have e : B075.evidence b.base [fact b r] (caseOf q.source) = true ↔
      q.source = B076.support r.rel := by
    cases h : q.source <;> cases r <;>
      simp [caseOf, fact, Sense.rel, B076.support, B075.evidence]
  by_cases h : fact b r ∈ q.facts <;> simp [initial, h, B075.place, B075.license, e, Licensed]

/-- B076 covers the plain bases. In its ordinary layer reuse the
incoming proposal, adding the remaining conditions. An independent
lexical alternative in B076.extra replaces that layer where applicable.
The possessor experiment is confined to ordinary unmarked sites. -/
def resolve (b : Source) (site : B076.Site) (a : B075.Affix) : List B076.Plan :=
  let candidate := if a = .aY then B076.Affix.aNj else .aN
  match b with
  | .possessor _ => if site = .other then [.add candidate] else []
  | .simple _ =>
    let s := b.stem
    if B076.plans s site ≠ [.add (B076.ordinary s site)] then B076.plans s site
    else if B076.restoreAN s then [.add .aN]
    else if s ∈ ["saṅkala", "puṣkala", "sudatta", "subhūta", "palāśa"] ∨ B076.siteANj s site
      then [.add .aNj]
    else [.add candidate]

def plans (b : Source) (site : B076.Site) : List B076.Plan :=
  resolve b site (B075.placeAffix b.base)

def generate (q : Context) (b : Source) (site : B076.Site) (r : Sense) :
    List (B076.Plan × String) :=
  ((initial q b r).toList.flatMap (resolve b site)).map fun p =>
    (p, B076.realize b.stem site p)

theorem generate_iff (q : Context) (b : Source) (site : B076.Site) (r : Sense)
    (p : B076.Plan) (s : String) :
    (p, s) ∈ generate q b site r ↔
      Licensed q b r ∧ p ∈ plans b site ∧ B076.realize b.stem site p = s := by
  rw [generate, initial_eq]
  split
  · rename_i h
    rw [iff_true_intro h, true_and]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_map, Prod.mk.injEq, plans]
    constructor
    · rintro ⟨a, ha, rfl, hs⟩
      exact ⟨ha, hs⟩
    · rintro ⟨ha, hs⟩
      exact ⟨p, ha, rfl, hs⟩
  · rename_i h
    rw [iff_false_intro h, false_and]
    simp

/-- Independently refining the SLP1 proposal gives the IAST plans
provided the two encodings agree on the final-u test. This side
condition matters for au, which occupies one SLP1 position. -/
-- coverage: 4.2.71 | reconcile | The final u or ū proposal is preserved through ordinary selection except where the later site or lexical prescription intervenes.
-- connects: Panini.Batch.B075 | Panini.Batch.B076 | reconcile | Under the explicit encoding condition all ordinary and overriding plans agree, including the lists of alternatives.
theorem reconcile (s : String) (site : B076.Site)
    (h : B075.placeAffix (.plain s.toList) = .aY ↔ B076.uFinal (iast s) = true) :
    plans (.simple s) site = B076.plans (iast s) site := by
  simp only [plans, resolve, Source.stem, Source.base, h]
  split
  · rfl
  · rename_i e
    rw [Classical.byContradiction e]
    simp only [B076.ordinary, B076.lexicalANj, Bool.or_eq_true, List.contains_iff_mem]
    clear e h
    repeat' split
    all_goals simp_all

def stems (b : Source) (site : B076.Site) : List String :=
  (plans b site).map (B076.realize b.stem site)

def possibilities (q : Context) (b : Source) (site : B076.Site) (s : String) : List Sense :=
  [.presence, .cause, .residence, .proximity].filter fun r =>
    s ∈ (generate q b site r).map Prod.snd

/-- Recover all four readings supported by the database for an
arbitrary observed stem. Nothing in the derivation assumes a unique
intended fact. -/
theorem possibilities_iff (q : Context) (b : Source) (site : B076.Site)
    (r : Sense) (s : String) :
    r ∈ possibilities q b site s ↔ Licensed q b r ∧ s ∈ stems b site := by
  have mem : r ∈ [Sense.presence, .cause, .residence, .proximity] := by cases r <;> decide
  simp only [possibilities, List.mem_filter, mem, true_and, decide_eq_true_eq,
    stems, List.mem_map]
  constructor
  · rintro ⟨⟨p, t⟩, hp, rfl⟩
    obtain ⟨h, hm, he⟩ := (generate_iff ..).mp hp
    exact ⟨h, p, hm, he⟩
  · rintro ⟨h, p, hm, he⟩
    exact ⟨(p, s), (generate_iff ..).mpr ⟨h, hm, he⟩, rfl⟩

/-- The whole matup stem has at least three vowels in all three examples.
Using it to license añ would force the wrong marker twice. -/
def Possessor.expected : Possessor → String
  | .sidhraka => "saidhrakāvata" | .ahi => "āhimata" | .mala => "mālāvata"

-- coverage: 4.2.72 | matup_effect | Counting only the original aṅga gives añ on sidhraka but aṇ on ahi and mālā despite the extra vowel of matup.
-- connects: Panini.Batch.B075 | Panini.Batch.B150 | matup_effect | Vowel counting uses the prior base whereas the output includes the independent lengthening of sidhraka before matup.
-- connects: Panini.Batch.B075 | Panini.Batch.B076 | matup_effect | The pre-matup count selects the marker used in the overt place derivative of the full possessive stem.
theorem matup_effect (m : Possessor) :
    3 ≤ B075.vowelCount m.prior.toList ∧
    (plans (.possessor m) .other = [.add .aNj] ↔ m = .sidhraka) ∧
    (plans (.possessor m) .other = [.add .aN] ↔ m ≠ .sidhraka) ∧
    stems (.possessor m) .other = [m.expected] := by
  cases m <;> decide

example :
    let b := Source.possessor .mala
    possibilities ⟨true, true, .genitive, [fact b .residence, fact b .proximity]⟩
      b .other "mālāvata" = [.residence, .proximity] ∧
    possibilities ⟨true, true, .genitive, [fact b .residence]⟩
      b .other "mālāvata" = [.residence] ∧
    possibilities ⟨true, false, .genitive, [fact b .residence]⟩
      b .other "mālāvata" = [] := by decide

/-! ## Measuring a distinction lost in the spelling

For aṇ and añ the overt exponent contributes the last vowel. Measure
the stem after the junction and supply one suffix vowel. The pattern
records independent accent on the resulting derivative before any
feminine suffix is attached.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
-/

def melody (s : String) (a : B076.Affix) : B132.Pattern :=
  let n := B076.vowelCount (B076.attach s a).toList
  B132.byMarker (n - 2) 1 (if a = .aNj then "aY" else "aR")

-- coverage: 6.1.197 | accent_contrast | Overt añ shifts the independent peak to the first vowel while aṇ keeps it on its own vowel.
-- connects: Panini.Batch.B076 | Panini.Batch.B132 | accent_contrast | Equal graded forms with at least two vowels have different accent and the same contour length.
theorem accent_contrast (s : String) (h : 2 ≤ B076.vowelCount (B076.aStem s).toList) :
    let n := B076.vowelCount (B076.aStem s).toList
    B076.attach s .aN = B076.attach s .aNj ∧
    (melody s .aNj).length = n ∧ (melody s .aN).length = n ∧
    (melody s .aNj).idxOf .udatta = 0 ∧
    (melody s .aN).idxOf .udatta = n - 1 ∧
    melody s .aN ≠ melody s .aNj := by
  let n := B076.vowelCount (B076.aStem s).toList
  have hj : melody s .aNj = B132.acute 0 (n - 2 + 1) := rfl
  have hn : melody s .aN = B132.acute (n - 2 + 1) 0 := rfl
  change 2 ≤ n at h
  dsimp only
  rw [hn, hj, (B132.one_peak ..).1, (B132.one_peak ..).1,
    (B132.one_peak ..).2.1, (B132.one_peak ..).2.1]
  exact ⟨rfl, by omega, by omega, rfl, by omega, B132.different_sites (by omega)⟩

inductive Well where
  | datta | gupta | dirgha | sikhandin | roni | ajaka | karna
  deriving DecidableEq, Repr

def Well.source : Well → Source
  | .datta => .simple "datta" | .gupta => .simple "gupta"
  | .dirgha => .simple "dIrGavaratra" | .sikhandin => .simple "SiKaRqin"
  | .roni => .simple "roRI" | .ajaka => .simple "ajakaroRI"
  | .karna => .simple "karRavezwaka"

def Well.result : Well → String
  | .datta => "dātta" | .gupta => "gaupta" | .dirgha => "dairghavaratra"
  | .sikhandin => "śaikhaṇḍina" | .roni => "rauṇa" | .ajaka => "ājakaroṇa"
  | .karna => "kārṇaveṣṭaka"

/-- The locality and affix are deliberately absent from what we hear. -/
def heard (w : Well) (b : B076.Bank) : List (String × B132.Pattern) :=
  (plans w.source (.well b)).filterMap fun
    | .add a => some (B076.attach w.source.stem a, melody w.source.stem a)
    | _ => none

def Well.shortRegular (w : Well) : Bool := w = .datta ∨ w = .gupta

-- coverage: 4.2.73 | wells | The long maker dīrghavaratra gives añ on either bank, unlike the two short unlisted makers.
-- coverage: 4.2.74 | wells | The north bank adds añ on datta and gupta, without changing the written stem.
-- coverage: 4.2.78 | wells | Bare and compound-final roṇī resist the north and length conditions for añ.
-- coverage: 4.2.79 | wells | The k-upadha well name kārṇaveṣṭaka retains aṇ despite length and bank.
theorem wells (w : Well) (b : B076.Bank) :
    let a := if w = .dirgha ∨ (w.shortRegular ∧ b = .north)
      then B076.Affix.aNj else .aN
    plans w.source (.well b) = [.add a] ∧
    stems w.source (.well b) = [w.result] ∧
    heard w b = [(w.result, melody w.source.stem a)] ∧
    2 ≤ B076.vowelCount (B076.aStem w.source.stem).toList := by
  cases w <;> cases b <;> decide

/-- Include off-river controls. North can be distinguished from either
other location, but south and elsewhere make identical predictions. -/
def observe (accent : Bool) (w : Well) (b : B076.Bank) : List (String × B132.Pattern) :=
  (heard w b).map (fun (s, p) => (s, if accent then p else []))

def locate (accent : Bool) (w : Well) (record : List (String × B132.Pattern)) :
    List B076.Bank :=
  [.north, .south, .elsewhere].filter fun b => observe accent w b = record

-- connects: Panini.Batch.B076 | Panini.Batch.B132 | location_iff | Precisely characterize the recoverable information about the bank in a record with or without its independent accents.
theorem location_iff (accent : Bool) (w : Well) (source guess : B076.Bank) :
    guess ∈ locate accent w (observe accent w source) ↔
      (accent = true ∧ w.shortRegular = true → (guess = .north ↔ source = .north)) := by
  have all : guess ∈ [B076.Bank.north, .south, .elsewhere] := by cases guess <;> decide
  have ne := (accent_contrast w.source.stem (wells w source).2.2.2).2.2.2.2.2
  simp only [locate, List.mem_filter, all, true_and, decide_eq_true_eq, observe,
    (wells w guess).2.2.1, (wells w source).2.2.1, List.map_cons, List.map_nil,
    List.cons.injEq, Prod.mk.injEq, and_true]
  by_cases d : w = .dirgha
  · subst w
    cases accent <;> cases source <;> cases guess <;> decide
  · cases accent <;> cases source <;> cases guess <;>
      cases e : w.shortRegular <;> simp [e, d, ne, Ne.symm ne]

/-! A lexical exception can affect more than accent. The default
well decision would yield añ on śikhaṇḍin and hence remove in. Taking
the suvāstu exception first allows the non-patronymic aṇ to keep it.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.164.htm -/
def inStem (x : List Char) (a : B076.Affix) : List String :=
  let t := if a = .aN then B159.Taddhita.an .other else .anj
  (B159.joinBases (.i x) t B159.strengthen).map fun xs => iast (String.mk xs)

def afterWell (b : B076.Bank) : List String :=
  (plans Well.sikhandin.source (.well b)).flatMap fun
    | .add a => inStem "SiKaRq".toList a
    | _ => []

-- coverage: 4.2.77 | in_retained | The suvāstu-class exception for śikhaṇḍin overrides the ordinary long-base and northern-well provisions.
-- coverage: 6.4.164 | in_retained | The non-patronymic aṇ selected on the well retains in while hypothetical añ would delete it.
-- connects: Panini.Batch.B076 | Panini.Batch.B159 | in_retained | Confirm the lexical spelling by independent computation with the selected marker and contrast with the rejected output.
theorem in_retained (b : B076.Bank) :
    B076.siteANj Well.sikhandin.source.stem (.well b) = true ∧
    afterWell b = stems Well.sikhandin.source (.well b) ∧
    afterWell b = ["śaikhaṇḍina"] ∧
    inStem "SiKaRq".toList .aNj = ["śaikhaṇḍa"] ∧
    "śaikhaṇḍa" ∉ afterWell b := by
  cases b <;> decide

/-! ## Regional and lexical tests on the same town query

The eastern examples are Kakanda and Makanda. For the two initial
saṅkalādi entries even a non-feminine, non-well site gives añ.
Varying the region or gender in a test is a grammatical diagnostic,
without asserting the existence of another historical location.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm -/
inductive Founder where
  | kakanda | makanda | sankala | puskala
  deriving DecidableEq, Repr

def Founder.base : Founder → Source
  | .kakanda => .simple "kakanda" | .makanda => .simple "makanda"
  | .sankala => .simple "saNkala" | .puskala => .simple "puzkala"

def Founder.body : Founder → String
  | .kakanda => "kākand" | .makanda => "mākand"
  | .sankala => "sāṅkal" | .puskala => "pauṣkal"

def town (k : Founder) (r : B076.Region) (f : Bool) : List String :=
  (plans k.base (.town r f)).filterMap fun
    | .add a =>
      let stem := B076.attach k.base.stem a
      if !f then some stem else
      let suffixName := if a = .aN then "aṇ" else if a = .aNj then "añ" else ""
      if B064.aChoice false .general .name {stem, suffixName} = .ngip
        then some (B076.strip stem ++ "ī") else none
    | _ => none

-- coverage: 4.2.75 | town_iff | Saṅkala and Puṣkala receive añ independently of the regional and gender tests.
-- coverage: 4.2.76 | town_iff | Kakanda and Makanda require the feminine reading in one of the three regions for añ.
-- coverage: 4.1.15 | town_iff | Both resolutions to aṇ and añ feed ṅīp in the feminine town query.
-- connects: Panini.Batch.B076 | Panini.Batch.B064 | town_iff | Recompute the feminine ending from the chosen marker and compare the entire list with the place-name forms.
theorem town_iff (k : Founder) (r : B076.Region) (f : Bool) :
    (plans k.base (.town r f) = [.add .aNj] ↔
      k = .sankala ∨ k = .puskala ∨ (f = true ∧ r ≠ .elsewhere)) ∧
    town k r f = [k.body ++ (if f then "ī" else "a")] ∧
    town k r f = stems k.base (.town r f) := by
  cases k <;> cases r <;> cases f <;> decide

theorem recover_gender (k : Founder) (r t : B076.Region) (f g : Bool) :
    town k r f = town k t g ↔ f = g := by
  rw [(town_iff ..).2.1, (town_iff ..).2.1]
  cases k <;> cases f <;> cases g <;> decide

/-! The u-final proposal faces several later rules. Separate the river
case (including its own lexical exception) from the ordinary sites.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.85.htm -/
inductive UBase where
  | aradu | kaksatu | krkavaku | trisanku | suvastu | varnu | iksu
  deriving DecidableEq, Repr

def UBase.source : UBase → Source
  | .aradu => .simple "araqu" | .kaksatu => .simple "kakzatu"
  | .krkavaku => .simple "kfkavAku" | .trisanku => .simple "triSaNku"
  | .suvastu => .simple "suvAstu" | .varnu => .simple "varRu"
  | .iksu => .simple "ikzu"

def UBase.result : UBase → String
  | .aradu => "āraḍava" | .kaksatu => "kākṣatava"
  | .krkavaku => "kārkavākava" | .trisanku => "traiśaṅkava"
  | .suvastu => "sauvāstava" | .varnu => "vārṇava"
  | .iksu => "ikṣumatī"

def UBase.site (u : UBase) : B076.Site := if u = .iksu then .river else .other

-- coverage: 4.2.85 | u_resolution | River matup supersedes final-u añ for ikṣu, while suvāstu still takes aṇ on the river reading.
theorem u_resolution (u : UBase) :
    B075.placeAffix u.source.base = .aY ∧
    plans u.source u.site =
      [if u = .iksu then .add .matup else
        if B076.restoreAN u.source.stem then .add .aN else .add .aNj] ∧
    (B076.kPenult u.source.stem = true ↔ u = .krkavaku ∨ u = .trisanku) ∧
    stems u.source u.site = [u.result] ∧
    (u = .suvastu → plans u.source .river = [.add .aN] ∧
      stems u.source .river = ["sauvāstavī"]) := by
  cases u <;> decide

/-! ## Competing readings of sautaṅgami

The Kāśikā on 3.2.47 illustrates the *son* of the person named
Sutaṅgama. At 4.2.112 the same spelling supplies the negative control
for the gotra restriction. The Nyāsa reads the place as made by him.
Bālamanoramā reads it as his residence. We permit each of those two
interpretations on its own evidence. A son reading by itself would
not establish the technical gotra condition either.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.114.htm -/

def suta := Source.simple "sutaNgama"

def supportedName (named : Bool) : Bool :=
  let q := if named then Khac.named "suta" .gam else Khac.object "suta" .gam
  decide ((.khac, suta.stem) ∈ Khac.derive q)

def son : Option String :=
  if B068.regular suta.stem = .«iñ» then
    some (iast (B077.attach "sutaNgama" .iY)) else none

def territory : B077.History := ⟨"sutaNgama", .inAffix, .place⟩

-- coverage: 3.2.47 | homophones | The name generated with khac supplies the base for the geographical iñ, whereas the ordinary object analysis fails.
-- coverage: 4.2.80 | homophones | The sutaṅgama row contributes iñ to the place name and gives the same stem as the regular son derivative.
-- connects: Panini.Derivation.Khac | Panini.Batch.B076 | homophones | Match the khac name to the actual input of the paired place-name classes.
-- connects: Panini.Batch.B068 | Panini.Batch.B077 | homophones | The ordinary descent marker and the place-specific history yield identical intermediate spellings.
theorem homophones :
    supportedName true = true ∧ supportedName false = false ∧
    plans suta .other = [.add .iNj] ∧
    stems suta .other = ["sautaṅgami"] ∧
    stems suta .other = son.toList ∧
    son = some (iast (B077.priorStem territory)) := by decide +kernel

def secondary : B076.Plan × String → Option String
  | (.add .iNj, stem) =>
    if stem = iast (B077.priorStem territory) then some (iast (B077.secondaryStem territory))
    else none
  | _ => none

def belonging (q : Context) (named : Bool) (r : Sense) : List String :=
  if supportedName named ∧ (r = .cause ∨ r = .residence) then
    (generate q suta .other r).filterMap secondary
  else []

-- coverage: 4.2.112 | belonging_eq | The place iñ licensed by either commentary reading does not license the gotra-specific aṇ.
-- coverage: 4.2.114 | belonging_eq | In the tasya idam continuation the place reading takes cha, giving sautaṅgamīya.
-- connects: Panini.Batch.B076 | Panini.Batch.B077 | belonging_eq | The iñ plan and its realized stem jointly supply the non-gotra history for the next derivative.
theorem belonging_eq (q : Context) (named : Bool) (r : Sense) :
    B077.secondary territory = .cha ∧
    belonging q named r =
      if named ∧ (r = .cause ∨ r = .residence) ∧ Licensed q suta r
      then ["sautaṅgamīya"] else [] := by
  have e : supportedName named = named := by
    cases named
    · exact homophones.2.1
    · exact homophones.1
  refine ⟨by decide, ?_⟩
  have output : (generate q suta .other r).filterMap secondary =
      if Licensed q suta r then ["sautaṅgamīya"] else [] := by
    rw [generate, initial_eq]
    split <;> decide
  rw [belonging, e, output]
  by_cases g : named = true ∧ (r = .cause ∨ r = .residence)
  · simp only [g.1, g.2, true_and, if_true]
  · simp only [if_neg g, ← and_assoc, g, false_and, if_false]

example :
    let fs := [fact suta .cause, fact suta .residence]
    belonging ⟨true, true, .instrumental, fs⟩ true .cause = ["sautaṅgamīya"] ∧
    belonging ⟨true, true, .genitive, fs⟩ true .residence = ["sautaṅgamīya"] ∧
    belonging ⟨true, true, .genitive, fs⟩ true .cause = [] ∧
    belonging ⟨true, true, .genitive, fs⟩ false .residence = [] := by decide +kernel

/-! Multiple rows can match. For kumuda distinguish the two ika
exponents by their grade and retain the independent ḍmatup option.
For nyagrodha all three options come from the parallel lists.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.87.htm -/

def recover (q : Context) (b : Source) (r : Sense) (s : String) : List B076.Plan :=
  (generate q b .other r).filterMap fun (p, stem) => if stem = s then some p else none

theorem recover_iff (q : Context) (b : Source) (r : Sense) (s : String) (p : B076.Plan) :
    p ∈ recover q b r s ↔
      Licensed q b r ∧ p ∈ plans b .other ∧ B076.realize b.stem .other p = s := by
  rw [← generate_iff, recover, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, t⟩, h, e⟩
    dsimp only at e
    split at e
    · rename_i he
      cases Option.some.inj e
      exact he ▸ h
    · contradiction
  · intro h
    exact ⟨(p, s), h, by simp⟩

def kumuda := Source.simple "kumuda"
def nyagrodha := Source.simple "nyagroDa"

theorem overlapping :
    plans kumuda .other = [.add .Thac, .add .Thak, .add .Dmatup] ∧
    stems kumuda .other = ["kumudika", "kaumudika", "kumudvat"] ∧
    plans nyagrodha .other = [.add .ka, .add .Thac, .add .ini] ∧
    stems nyagrodha .other = ["nyagrodhaka", "nyagrodhika", "nyagrodhin"] := by decide

-- coverage: 4.2.87 | recover_kumuda | The observed kumudvat stem identifies ḍmatup among the three derivations on the licensed kumuda base.
theorem recover_kumuda (q : Context) (r : Sense) (s : String) (h : Licensed q kumuda r) :
    recover q kumuda r s =
      if s = "kumudika" then [.add .Thac]
      else if s = "kaumudika" then [.add .Thak]
      else if s = "kumudvat" then [.add .Dmatup] else [] := by
  have e : generate q kumuda .other r =
      [(.add .Thac, "kumudika"), (.add .Thak, "kaumudika"), (.add .Dmatup, "kumudvat")] := by
    rw [generate, initial_eq, if_pos h]
    decide
  rw [recover, e]
  by_cases h₁ : s = "kumudika"
  · subst s
    decide
  by_cases h₂ : s = "kaumudika"
  · subst s
    decide
  by_cases h₃ : s = "kumudvat"
  · subst s
    decide
  simp [h₁, h₂, h₃, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃]

end Panini.Derivation.PlaceOverrides
