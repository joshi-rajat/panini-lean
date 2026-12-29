import Panini.Batch.B064
import Panini.Batch.B067
import Panini.Batch.B083
import Panini.Batch.B084
import Panini.Batch.B091
import Panini.Batch.B127
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm

/-!
# What does āpūpikaḥ tell us about a person?

Kāśikā 4.4.60–73, including the case shift in 65, the two-base
interpretation of 67, the counting examples on 63–64, and the agāra
exception. Also compare 4.3.75 on income from the toll-house.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.172.htm

Retain B091's sample meanings and require a requested taddhita.
The supporting case of the base and the relation of the person in the
paraphrase are separate inputs. In particular, the beneficiary of hita
is expressed by the dative, as in the commentary. The local readings
have no second dependent in this model. Word forms are ordinary
unaccented direct cases at pause. The inflection routines project the
technical markers to the ordinary personal a/ā/ī paradigms. In addition
to B091's chatrādi sample we admit karman on the habitual reading per
6.4.172. The executable spelling stages are intended only for the stems
and environments proved below, with no general compound parser.
-/

namespace Panini.Derivation.CustomAndFood
open Panini.Batch Panini.Grammar
open B091 (Case Base Reading Affix Outcome)
open B160 (Direct Count)

inductive Link where
  | genitive | dative | local
  deriving Repr, DecidableEq

def link : Reading → Option Link
  | .opinion _ | .conduct _ | .lapse _ => some .genitive
  | .beneficial | .gift _ => some .dative
  | .appointed | .studies | .transacts | .dwells _ => some .local
  | .carries _ => none

def selection (k : Case) (b : Base) (r : Reading) :=
  if k = .nom ∧ b = .simple "karman" ∧ r = .conduct true
  then [Outcome.overt .«ṇa»] else B091.derive k b r

def choose (k : Case) (l : Link) (b : Base) (r : Reading) :=
  if link r = some l then selection k b r else []

/-- Only the letters needed by the local grade, boundary, and ṭh tests
are recoded. Uninspected consonants such as the digraph kh pass through.
The sample has no written hiatus ai or au. -/
def encode : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'E' :: encode cs
  | 'a' :: 'u' :: cs => 'O' :: encode cs
  | 'ā' :: cs => 'A' :: encode cs
  | 'ī' :: cs => 'I' :: encode cs
  | 'ū' :: cs => 'U' :: encode cs
  | c :: cs => c :: encode cs

def spell (cs : List Char) := String.join (cs.map fun
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | c => String.singleton c)

/-- Compound boundaries needed by the study, food and workplace examples.
The unjoined first member remains available to the vowel-count test. -/
def join (x y : String) :=
  let pre := String.mk x.toList.dropLast
  let post := y.drop 1
  match x.toList.getLast?, y.toList.head? with
  | some 'a', some 'a' =>
    pre ++ spell (B128.homogeneous [] .a .short .a .short []) ++ post
  | some 'i', some 'a' =>
    let glide := B126.beforeVowel (.p .i)
    pre ++ String.mk (glide.map (fun (p : B126.Phone) => B175.code p.radical)) ++ y
  | some 'a', some 'o' => pre ++ String.join (B127.ordinary .o) ++ post
  | _, _ => x ++ y

def joined : Base → String
  | .simple x => x
  | .compound x y => join x y

def seam : Base → Bool
  | .compound x "anya" => x.toList.getLast? == some 'i'
  | _ => false

/-- Ṭhak is k-marked. The c and n of the other ṭh suffixes confer
no such initial grade. Retain the original base until the ik test. -/
def parts (s : String) : Affix → Option (B170.Marker × List Char)
  | .«ṭhak» => some (.kit, B173.thaSuffix s "" ['W','a'])
  | .«ṭhac» | .«ṭiṭhan» | .«ṭhan» => some (.plain, B173.thaSuffix s "" ['W','a'])
  | .«aṇ» | .«ṇa» => some (.nit, ['a'])
  | _ => none

def stem (b : Base) (a : Affix) : Option String := do
  if b = .simple "karman" ∧ a = .«ṇa» then
    return spell (← (B159.joinBases (.a "karm".toList) .habitualNa B159.strengthen).head?)
  let base := encode (joined b).toList
  let (marker, ending) ← parts (String.mk base) a
  let raised := B170.strengthen (.taddhita marker (seam b)) base
  return spell (B158.aiEdit (.tad .other) raised ++ ending)

inductive Sex where
  | masc | fem
  deriving Repr, DecidableEq

/-- The i in ṭiṭhan is supplied as a pronunciation aid. Its initial
marker is available for feminine selection despite the shared ika.
Keep ṭhak and aṇ as named triggers in the separate B064 test. For
habitual ṇa we follow the aṇ analogy of Kāśikā on 6.4.172. -/
def female : Affix → B064.Route
  | .«ṭhak» => B064.fromSuffix "ṭhak" false
  | .«ṭiṭhan» => B064.fromSuffix "ṭiṭhan" true
  | .«aṇ» | .«ṇa» => B064.fromSuffix "aṇ" false
  | _ => .tap

def inflect (a : Affix) (g : Sex) (d : Direct) (n : Count) (w : String) :=
  let body := String.mk w.toList.dropLast
  match g with
  | .masc => Paradigm.forms body .masc (Feminine.row d) (Feminine.column n)
  | .fem =>
    let s : B063.Stri := if female a = B064.Route.ngip then B063.Stri.ngip else B063.Stri.tap
    Feminine.inflect body s d n

def finish (b : Base) (g : Sex) (d : Direct) (n : Count) : Outcome → List String
  | .overt a => (stem b a).toList.flatMap (inflect a g d n)
  | .luk _ => []

def forms (k : Case) (l : Link) (b : Base) (r : Reading) (g : Sex) (d : Direct) (n : Count) :=
  (choose k l b r).flatMap (finish b g d n)

def citation (k : Case) (l : Link) (b : Base) (r : Reading) := forms k l b r .masc .nom .sg

theorem evidence (k : Case) (l : Link) (b : Base) (r : Reading)
    (g : Sex) (d : Direct) (n : Count) (w : String) :
    w ∈ forms k l b r g d n ↔ link r = some l ∧
      ∃ a ∈ selection k b r, w ∈ finish b g d n a := by
  by_cases h : link r = some l <;> simp [forms, choose, List.mem_flatMap, h]

theorem caseRequired {k : Case} {l : Link} {b : Base} {r : Reading} {g : Sex}
    {d : Direct} {n : Count} {w : String} (h : w ∈ forms k l b r g d n) :
    k = B091.sourceCase r ∧ link r = some l := by
  obtain ⟨hr, a, ha, _⟩ := (evidence ..).mp h
  refine ⟨?_, hr⟩
  unfold selection at ha
  split at ha
  · rename_i ht
    obtain ⟨rfl, _, rfl⟩ := ht
    rfl
  · exact B091.successful_case ha


/-- A deliberately small inverse dictionary. The fixed grant of modaka
is a prediction of applying B091's general rule to this food. -/
inductive Food where
  | cake | spiral | sweet
  deriving DecidableEq, Repr

def Food.base : Food → Base
  | .cake => .simple "apūpa"
  | .spiral => .simple "śaṣkulī"
  | .sweet => .simple "modaka"

def Food.word : Food → String
  | .cake => "āpūpikaḥ"
  | .spiral => "śāṣkulikaḥ"
  | .sweet => "maudakikaḥ"

inductive Reason where
  | habit (regular : Bool) | benefit | grant (fixed : Bool)
  deriving DecidableEq, Repr

def Reason.reading : Reason → Reading
  | .habit h => .conduct h
  | .benefit => .beneficial
  | .grant h => .gift h

def Reason.required : Reason → Link
  | .habit _ => .genitive
  | _ => .dative

def Reason.active : Reason → Bool
  | .habit h | .grant h => h
  | .benefit => true

private theorem licensed (f : Food) (r : Reason) (k : Case) :
    B091.derive k f.base r.reading =
      if k = .nom ∧ r.active = true then [.overt .«ṭhak»] else [] := by
  have hn : B091.sourceCase r.reading = .nom := by cases r <;> rfl
  by_cases h : k = .nom
  · subst k
    cases r with
    | benefit => cases f <;> decide
    | habit flag | grant flag => cases flag <;> cases f <;> decide
  · simp [B091.derive, hn, h]

-- coverage: 4.4.61 | foodForms | A habitual eater of any sample food requires the genitive dependent and yields the same inflections as the two admissible dative readings.
-- coverage: 4.4.65 | foodForms | On three nominative food bases the beneficial reading with a dative dependent shares the habitual paradigm.
-- coverage: 4.4.66 | foodForms | The fixed grant of the same food shares that paradigm, while a one-off gift is excluded.
-- connects: Panini.Batch.B091 | Panini.Derivation.Feminine | foodForms | The case and fixedness tests propagate to both sexes and every modeled direct cell.
theorem foodForms (f : Food) (r : Reason) (k : Case) (l : Link)
    (g : Sex) (d : Direct) (n : Count) :
    forms k l f.base r.reading g d n =
      if k = .nom ∧ r.required = l ∧ r.active = true
      then finish f.base g d n (.overt .«ṭhak») else [] := by
  have h : link r.reading = some r.required := by cases r <;> rfl
  have hne : f.base ≠ .simple "karman" := by cases f <;> decide
  by_cases he : r.required = l <;> by_cases hk : k = .nom <;>
    by_cases ha : r.active = true <;>
      simp [forms, choose, selection, hne, h, licensed, he, hk, ha]

-- connects: Panini.Batch.B170 | Panini.Batch.B173 | foodCitation | Grading and the ṭh exponent together give the three independently specified citation forms.
theorem foodCitation (f : Food) :
    finish f.base .masc .nom .sg (.overt .«ṭhak») = [f.word] := by
  cases f <;> decide

def candidates : List (Food × Reason) :=
  [.cake, .spiral, .sweet].flatMap (fun (f : Food) =>
    [.habit true, .habit false, .benefit, .grant true, .grant false].map
      (fun (r : Reason) => (f, r)))

private theorem exhaustive (f : Food) (r : Reason) : (f, r) ∈ candidates := by
  cases r with
  | benefit => cases f <;> decide
  | habit flag | grant flag => cases flag <;> cases f <;> decide

/-- Retain a parse when its paraphrase agrees with the known relation,
if supplied, and actual forward computation gives the observed word. -/
def recover (k : Case) (known : Option Link) (w : String) : List (Food × Reason) :=
  candidates.filter fun (f, r) =>
    decide ((known = none ∨ known = some r.required) ∧
      w ∈ citation k r.required f.base r.reading)

theorem recover_iff (f : Food) (r : Reason) (k : Case) (known : Option Link) (w : String) :
    (f, r) ∈ recover k known w ↔
      (known = none ∨ known = some r.required) ∧ k = .nom ∧ r.active = true ∧ w = f.word := by
  simp only [recover, List.mem_filter, exhaustive, true_and, decide_eq_true_eq, citation,
    foodForms, foodCitation]
  split <;> simp_all

theorem uniqueFood {f f' : Food} {r r' : Reason} {k : Case} {l : Option Link} {w : String}
    (h : (f, r) ∈ recover k l w) (h' : (f', r') ∈ recover k l w) : f = f' := by
  have he := ((recover_iff ..).mp h).2.2.2.symm.trans ((recover_iff ..).mp h').2.2.2
  cases f <;> cases f' <;> first | rfl | exact absurd he (by decide)

theorem unresolvedGrant :
    recover .nom none "āpūpikaḥ" =
      [(.cake, .habit true), (.cake, .benefit), (.cake, .grant true)] ∧
    recover .nom (some .dative) "āpūpikaḥ" = [(.cake, .benefit), (.cake, .grant true)] ∧
    recover .nom (some .genitive) "āpūpikaḥ" = [(.cake, .habit true)] ∧
    recover .nom none "āpūpikam" = [] := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide


-- coverage: 4.4.60 | opinions | The nominative and genitive paraphrase requires the specified topics, with real forms for all three bases.
theorem opinions :
    citation .nom .genitive (.simple "asti") (.opinion .hereafter) = ["āstikaḥ"] ∧
    citation .nom .genitive (.simple "nāsti") (.opinion .hereafter) = ["nāstikaḥ"] ∧
    citation .nom .genitive (.simple "diṣṭa") (.opinion .evidence) = ["daiṣṭikaḥ"] ∧
    citation .nom .genitive (.simple "asti") (.opinion .other) = [] ∧
    citation .nom .genitive (.simple "diṣṭa") (.opinion .hereafter) = [] := by
  decide

-- coverage: 4.4.62 | habitual | All sampled chatrādi bases plus karman use the ṇa pipeline only on the habitual reading.
theorem habitual (b : Base) (hb : b ∈ B091.chatradi ∨ b = .simple "karman")
    (regular : Bool) (g : Sex) (d : Direct) (n : Count) :
    forms .nom .genitive b (.conduct regular) g d n =
      if regular then finish b g d n (.overt .«ṇa») else [] := by
  have hs : selection .nom b (.conduct regular) =
      if regular then [.overt .«ṇa»] else [] := by
    by_cases he : b = .simple "karman"
    · subst b
      cases regular <;> decide
    · obtain ⟨hyes, hno⟩ := B091.habitual_exception b (hb.resolve_right he)
      cases regular <;> simp [selection, he, hyes, hno]
  cases regular <;> simp [forms, choose, link, hs]

-- coverage: 6.4.172 | habitualExamples | Karman loses an before habitual ṇa and tapas exhibits the commentary's feminine ī analogy.
-- connects: Panini.Batch.B159 | Panini.Batch.B064 | habitualExamples | The ṭi deletion branch gives kārma and the corresponding habitual ṇa takes the aṇ feminine treatment.
theorem habitualExamples :
    citation .nom .genitive (.simple "karman") (.conduct true) = ["kārmaḥ"] ∧
    citation .nom .genitive (.simple "karman") (.conduct false) = [] ∧
    forms .nom .genitive (.simple "tapas") (.conduct true) .fem .nom .sg = ["tāpasī"] ∧
    citation .nom .genitive (.simple "chatra") (.conduct true) = ["chātraḥ"] ∧
    citation .nom .genitive (.simple "āsthā") (.conduct true) = ["āsthaḥ"] ∧
    citation .nom .genitive (.simple "sthā") (.conduct true) = [] := by decide

/-- The numeral has been identified independently. Apply the earlier
dvigu deletion screen to the short branch, using its modeled ṭhak.
B067 has no representation for ṭhac. -/
def counted (number : Nat) (first : String) (study : Bool) : List String :=
  let b := Base.compound first "anya"
  (choose .nom .genitive b (.lapse study)).flatMap fun o =>
    if o = .overt .«ṭhak» ∧ B067.attachNew (.forming number "anya") 44063 .Thak [] = []
    then [] else finish b .masc .nom .sg o

-- coverage: 4.4.63 | counted_eq | For a given numeral before anya and fewer than three first-member nuclei the study reading survives the earlier dvigu screen.
-- coverage: 4.4.64 | counted_eq | At or above the three-nucleus threshold the study reading passes ṭhac to inflection.
-- connects: Panini.Batch.B067 | Panini.Batch.B091 | counted_eq | The earlier restricted dvigu deletion leaves the short ṭhak branch available to spell the derivative.
theorem counted_eq (number : Nat) (first : String) (study : Bool) :
    counted number first study =
      if study then finish (.compound first "anya") .masc .nom .sg
        (.overt (if 3 ≤ B091.nuclei first.toList then .«ṭhac» else .«ṭhak»))
      else [] := by
  have retained : B067.attachNew (.forming number "anya") 44063 .Thak [] = [.Thak] := rfl
  cases study
  · rfl
  · by_cases ht : 3 ≤ B091.nuclei first.toList
    · have hl := (B091.long_lapse first true).mpr ⟨rfl, ht⟩
      rw [if_pos ht]
      simp [counted, choose, link, selection, hl]
    · have hs := (B091.short_lapse first).mpr (Nat.lt_of_not_ge ht)
      rw [if_neg ht]
      simp [counted, choose, link, selection, hs, retained]

-- connects: Panini.Batch.B126 | Panini.Batch.B170 | glideAndGrade | The glide at i plus a precedes a seam-sensitive strengthening step in two study compounds.
-- connects: Panini.Batch.B128 | Panini.Batch.B091 | glideAndGrade | The test uses the original first member even when the vowels coalesce at the compound boundary.
theorem glideAndGrade :
    join "dvi" "anya" = "dvyanya" ∧
    counted 2 "dvi" true = ["dvaiyanyikaḥ"] ∧
    counted 3 "tri" true = ["traiyanyikaḥ"] ∧
    counted 1 "eka" true = ["aikānyikaḥ"] ∧
    counted 12 "dvādaśa" true = ["dvādaśānyikaḥ"] ∧
    counted 13 "trayodaśa" true = ["trayodaśānyikaḥ"] ∧
    counted 14 "caturdaśa" true = ["caturdaśānyikaḥ"] ∧
    counted 14 "caturdaśa" false = [] := by
  decide

/-- A controlled replacement of ṭhac by ṭhak is inaudible in one
citation form and changes the other. -/
theorem counterfactualGrade :
    counted 12 "dvādaśa" true =
      finish (.compound "dvādaśa" "anya") .masc .nom .sg (.overt .«ṭhak») ∧
    counted 13 "trayodaśa" true ≠
      finish (.compound "trayodaśa" "anya") .masc .nom .sg (.overt .«ṭhak») := by
  decide


private theorem femaleStem (b : Base) (a : Affix) (w : String)
    (h : stem b a = some w) (hi : female a = B064.Route.ngip) (d : Direct) (n : Count) :
    finish b .fem d n (.overt a) =
      [String.mk w.toList.dropLast ++ Feminine.tail .ngip d n] := by
  simp [finish, h, inflect, hi, Feminine.inflect_eq]

-- coverage: 4.4.67 | twoGifts | The two-base reading gives the distinct ungraded ṭiṭhan stem bodies with ī endings throughout both direct cases.
-- connects: Panini.Batch.B127 | Panini.Batch.B091 | twoGifts | Joining māṃsa and odana by vṛddhi gives the body to which the special grant suffix attaches.
-- connects: Panini.Batch.B064 | Panini.Batch.B091 | twoGifts | The technical ṭ of the special grant suffix selects the ī series.
theorem twoGifts (d : Direct) (n : Count) :
    forms .nom .dative (.simple "śrāṇā") (.gift true) .fem d n =
      ["śrāṇik" ++ Feminine.tail .ngip d n] ∧
    forms .nom .dative (.compound "māṃsa" "odana") (.gift true) .fem d n =
      ["māṃsaudanik" ++ Feminine.tail .ngip d n] := by
  constructor
  · have h : choose .nom .dative (.simple "śrāṇā") (.gift true) = [.overt .«ṭiṭhan»] := by decide
    simp only [forms, h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact femaleStem _ _ "śrāṇika" (by decide) (by decide) d n
  · have h : choose .nom .dative (.compound "māṃsa" "odana") (.gift true) =
        [.overt .«ṭiṭhan»] := by decide
    simp only [forms, h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact femaleStem _ _ "māṃsaudanika" (by decide) (by decide) d n

-- coverage: 4.4.68 | bothGifts | The optional aṇ and retained ṭhak of bhakta give different stems with a shared ī inflection in the feminine.
-- connects: Panini.Batch.B091 | Panini.Batch.B158 | bothGifts | Both branches of the optional fixed grant undergo loss of final a before inflection.
theorem bothGifts (d : Direct) (n : Count) :
    forms .nom .dative (.simple "bhakta") (.gift true) .fem d n =
      ["bhākt" ++ Feminine.tail .ngip d n, "bhāktik" ++ Feminine.tail .ngip d n] := by
  have h : choose .nom .dative (.simple "bhakta") (.gift true) =
      [.overt .«aṇ», .overt .«ṭhak»] := by decide
  simp only [forms, h, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [femaleStem (.simple "bhakta") .«aṇ» "bhākta" (by decide) (by decide),
    femaleStem (.simple "bhakta") .«ṭhak» "bhāktika" (by decide) (by decide)]
  rfl

theorem grantControls :
    citation .nom .dative (.simple "śrāṇā") (.gift true) = ["śrāṇikaḥ"] ∧
    citation .nom .dative (.compound "māṃsa" "odana") (.gift true) = ["māṃsaudanikaḥ"] ∧
    citation .nom .dative (.simple "bhakta") (.gift true) = ["bhāktaḥ", "bhāktikaḥ"] ∧
    citation .nom .dative (.simple "bhakta") (.gift false) = [] ∧
    citation .nom .genitive (.simple "bhakta") (.gift true) = [] := by decide

/-- Place of origin, restricted to the toll-house. Use the chapter 4.3
spelling routine on the affix returned by the revenue-place test. -/
def revenue (c : B083.CaseRole) (role : B083.SourceRole) (g : Sex) (d : Direct) (n : Count) :=
  (B083.fromSource c role (.place .sulkasala)).flatMap fun
    | .«ṭhak» => (B084.simpleStem (B084.attach "śulkaśālā" .«ṭhak»)).toList.flatMap
        (inflect .«ṭhak» g d n)
    | _ => []

-- coverage: 4.3.75 | tollhouse | Only a principal ablative origin at the toll-house gives the revenue adjective in the B083 model.
-- coverage: 4.4.69 | tollhouse | Locative appointment gives the same inflected toll-house adjective as principal ablative source.
-- connects: Panini.Batch.B083 | Panini.Batch.B091 | tollhouse | The same place with two different paraphrase cases yields agreement of generated forms.
-- connects: Panini.Batch.B084 | Panini.Batch.B173 | tollhouse | The earlier simple stem routine agrees with the independent ṭh and grade computation here.
theorem tollhouse (c : B083.CaseRole) (role : B083.SourceRole) (g : Sex)
    (d : Direct) (n : Count) :
    revenue c role g d n =
      if c = .ablative ∧ role = .principal
      then forms .loc .local (.compound "śulka" "śālā") .appointed g d n else [] := by
  cases c <;> cases role <;> rfl

-- coverage: 4.4.70 | appointmentContrast | Three agāra compounds use ṭhan with no new initial grade, contrasting with the toll-house and an explicit counterfactual ṭhak.
theorem appointmentContrast :
    citation .loc .local (.compound "śulka" "śālā") .appointed = ["śaulkaśālikaḥ"] ∧
    citation .loc .local (.compound "deva" "agāra") .appointed = ["devāgārikaḥ"] ∧
    citation .loc .local (.compound "koṣṭha" "agāra") .appointed = ["koṣṭhāgārikaḥ"] ∧
    citation .loc .local (.compound "bhāṇḍa" "agāra") .appointed = ["bhāṇḍāgārikaḥ"] ∧
    finish (.compound "deva" "agāra") .masc .nom .sg (.overt .«ṭhak») = ["daivāgārikaḥ"] := by
  decide

/-- Compare possible outcomes under two *different* assumptions
about the person's relation to the place. Neither relation entails
the other. The appointment branch assumes an appropriate site. -/
theorem sameLocalForms (b : Base) (h : B091.endsIn "agāra" b = false)
    (g : Sex) (d : Direct) (n : Count) :
    (b ∈ B091.forbiddenPlaces ∨ b ∈ B091.forbiddenTimes →
      forms .loc .local b .studies g d n = forms .loc .local b .appointed g d n) ∧
    (B091.endsIn "kaṭhina" b = true ∨ b = .simple "prastāra" ∨ b = .simple "saṃsthāna" →
      forms .loc .local b .transacts g d n = forms .loc .local b .appointed g d n) := by
  have ha := (B091.ordinary_post b h .loc).mpr rfl
  constructor
  · intro hs
    simp [forms, choose, link, selection, ha, (B091.prohibited_study b).mpr hs]
  · intro ht
    simp [forms, choose, link, selection, ha, (B091.transaction_domain b).mpr ht]

-- coverage: 4.4.71 | studySites | The four prohibited place and time examples give real study derivatives, unlike the two ordinary controls.
theorem studySites :
    (["śmaśāna", "catuṣpatha", "caturdaśī", "amāvāsyā", "srughna", "pūrvāhṇa"].map
      (fun s => citation .loc .local (.simple s) .studies)) =
    [["śmāśānikaḥ"], ["cātuṣpathikaḥ"], ["cāturdaśikaḥ"], ["āmāvāsyikaḥ"], [], []] := by
  decide

-- coverage: 4.4.72 | transactions | A kaṭhina compound and both simple examples give distinct locative transaction forms.
theorem transactions :
    citation .loc .local (.compound "vaṃśa" "kaṭhina") .transacts = ["vāṃśakaṭhinikaḥ"] ∧
    citation .loc .local (.simple "prastāra") .transacts = ["prāstārikaḥ"] ∧
    citation .loc .local (.simple "saṃsthāna") .transacts = ["sāṃsthānikaḥ"] ∧
    citation .loc .local (.compound "deva" "agāra") .transacts = [] := by decide

-- coverage: 4.4.73 | nearby | Prescribed proximity and the locative base are necessary and sufficient for naikaṭikaḥ under the dwelling reading.
theorem nearby (k : Case) (required : Bool) :
    citation k .local (.simple "nikaṭa") (.dwells required) =
      if k = .loc ∧ required = true then ["naikaṭikaḥ"] else [] := by
  cases k <;> cases required <;> decide

end Panini.Derivation.CustomAndFood
