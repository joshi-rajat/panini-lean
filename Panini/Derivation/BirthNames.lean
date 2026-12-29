import Panini.Batch.B003
import Panini.Batch.B007
import Panini.Batch.B080
import Panini.Batch.B081
import Panini.Batch.B144
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Locative birth readings through an inflected form, 4.3.25–37

We assume that the supporter denotes the intended time or place and
that an eligible taddhita expression is sought. The source case and
whether the derivative conveys a conventional designation are inputs.
The latter governs 4.3.27 and 28 here. This follows the narrower of
the two readings mentioned at 4.3.27. The star names denote associated
times, and the four shelter examples have their indicated segmentation.
We omit the additional vārttikas on 4.3.34 and take only the Kāśikā
examples of bahulam at 4.3.37. The label aṇ is retained through luk
as in B081. These are ordinary unaccented masculine nominative singular
test forms. The autumn designation is normalized to that cell from
the plural examples for darbha and mudga.

B080 renders the retained locative in the time-of-day example. We also
follow the explicit optionality of the Kāśikā at 6.3.17 for the
locative before tana. Its gloss on 4.3.24 additionally illustrates
bare a from a nonlocative, outside this birth reading. The two
suffixes producing tana remain distinct even with a common spelling.
At pause both voicing options of 8.4.56 are kept, with the traditional
unvoiced citation first. Accents, external sandhi, and feminine target
forms are out of scope.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
-/

namespace Panini.Derivation.BirthNames

open Batch Grammar
open B080 (SourceCase)

inductive Plan where
  | early (p : B080.Plan)
  | late (p : B081.Plan)
  deriving DecidableEq, Repr

def Plan.luk : Plan → Bool
  | .early _ => false
  | .late p => p.luk

def narrow : SourceCase → B081.SupportingCase
  | .locative => .locative
  | _ => .other

/-- The two selectors have disjoint domains on this inventory. -/
def plans (w : String) (c : SourceCase) (named : Bool) : List Plan :=
  (B080.plans w (.born c named)).map Plan.early ++
  (B081.derive (narrow c) (.born named) w).map Plan.late

-- coverage: 4.3.25 | locative | Both birth selectors require the locative, including any compound in the open sthāna class.
-- connects: Panini.Batch.B080 | Panini.Batch.B081 | locative | A nonlocative cannot turn into a late choice after failure in the earlier birth selector.
theorem locative {w : String} {c : SourceCase} {named : Bool} {p : Plan}
    (hp : p ∈ plans w c named) : c = .locative := by
  cases c with
  | locative => rfl
  | genitive | ablative =>
    change p ∈ ([] : List Plan) at hp
    exact False.elim (List.not_mem_nil hp)

inductive Retention where
  | ordinary | retained | dropped
  deriving DecidableEq, Repr

structure Stem where
  base : String
  retention : Retention := .ordinary
  deriving DecidableEq, Repr

/-- The ṭ-marker of tuṭ positions t before the result of yu → ana. -/
def tana : Option String := do
  let body := (B159.glideAffix true ['y','u']).map String.singleton
  return String.join (← B003.edge body [.sound "t", .it "u", .it "ṭ"])

def timeStems (s : String) : List Stem :=
  tana.toList.flatMap fun right =>
    (B144.slots .locative s (some right) {}).map fun slot =>
      ⟨B144.readFirst s slot ++ right, if slot.isSome then .retained else .dropped⟩

-- coverage: 4.3.24 | tana_source | Both day parts admit the two tuṭ plans followed by ordinary ṭhañ.
-- coverage: 6.3.17 | tana_source | The locative before tana can remain or disappear, with retention agreeing with the B080 spelling.
-- connects: Panini.Batch.B003 | Panini.Batch.B159 | tana_source | Prefix the audible t of tuṭ to the replacement of nasalized yu.
-- connects: Panini.Batch.B080 | Panini.Batch.B144 | tana_source | B080's time rendering is exactly the retained first branch of B144.
theorem tana_source (s : String) (h : s ∈ B080.dayParts) :
    B080.timePlans s .ordinary .other = B080.augmentedPair ++ [B080.plain .thaJ] ∧
    tana = some "tana" ∧
    timeStems s =
      [⟨B080.render s ⟨.tyu,.tuT⟩,.retained⟩, ⟨s ++ "tana",.dropped⟩] ∧
    B080.render s ⟨.tyu,.tuT⟩ = B080.render s ⟨.tyuL,.tuT⟩ := by
  simp [B080.dayParts] at h
  rcases h with rfl | rfl <;> decide

/-- Under luk the feminine suffix of a dependent star or shelter
disappears before the masculine is inflected. Other finals remain. -/
def afterLuk (s : String) : String :=
  match s.data.reverse with
  | 'ā' :: xs => B007.realize (.taddhita .simple) .masculine true .taddhitaLuk ""
      (.femA (String.mk xs.reverse))
  | 'ī' :: xs => B007.realize (.taddhita .simple) .masculine true .taddhitaLuk ""
      (.femI (String.mk xs.reverse))
  | _ => s

/-- The vowel of visible aṇ directly follows śiras. The resulting
śīrṣa enters the strengthened compound and loses final a before aṇ. -/
def headCompound : Option String := do
  let head := B126.shirasBefore ⟨.taddhita, [.«ṇ»], [.p .a]⟩
  let body := "mfga".data ++ (Phonemes.slp (head.map Phonemes.from126)).data
  let graded := B170.strengthen (.taddhita .nit false) body
  Phonemes.slpToIAST? (String.mk (B158.aiEdit (.tad .other) graded ++ ['a']))

def plain (s : String) : Stem := { base := s }

def lateStems (p : B081.Plan) : List Stem :=
  match B081.visible p with
  | none => [plain (afterLuk p.base)]
  | some .«ṭyu» | some .«ṭyul» => timeStems p.base
  | some .«aṇ» =>
    if p.base = "mṛgaśiras" then headCompound.toList.map plain else (B081.stem? p).toList.map plain
  | some .vun =>
    let right := String.mk (B159.glideAffix true ['v','u'])
    [plain (B081.joinVowel p.base.data right)]
  | _ => (B081.stem? p).toList.map plain

def stems (w : String) : Plan → List Stem
  | .early p => [plain (B080.render w p)]
  | .late p => lateStems p

-- coverage: 6.1.62 | head_contrast | The visible vowel-initial aṇ alone puts the śīrṣa substitution into the output.
-- connects: Panini.Batch.B126 | Panini.Batch.B170 | head_contrast | The new final member keeps ī while the compound's first nucleus ṛ becomes ār.
-- connects: Panini.Batch.B081 | Panini.Batch.B126 | head_contrast | The missing visible mṛgaśiras projection is filled by final-member substitution exactly on the non-luk path.
theorem head_contrast :
    B081.stem? (B081.attach "mṛgaśiras" .«aṇ») = none ∧
    headCompound = some "mārgaśīrṣa" ∧
    lateStems (B081.erase (B081.attach "mṛgaśiras" .«aṇ»)) = [plain "mṛgaśiras"] ∧
    lateStems (B081.attach "mṛgaśiras" .«aṇ») = [plain "mārgaśīrṣa"] := by
  decide +kernel


/-! ## Pausal nominatives

Final a, i, u take the same s. On the consonant branches the s of su
drops first. For the as stem the lexical nominative operation still
sees the identity of su. A final j becomes a velar at the word edge.
Only the edited windows use SLP1. -/

def survives (x : Sound) : Bool :=
  B126.endingResidue (.p x) .neither .su [.p .s] = [.p .s]

def stopForms (pre : String) (last : Char) : List String :=
  let ctx : B187.Reading := { padaEnd := true }
  (B187.finals ctx ⟨[],last,[]⟩).flatMap fun c =>
    let voiced := (B187.wordVoice ctx ⟨[],c,[]⟩).last
    match Phonemes.readSound? voiced |>.bind B200.varga with
    | some place => (B200.finalStop place none).reverse.map fun x =>
      pre ++ String.singleton (B175.code x)
    | none => []

def asForms (pre : String) : List String :=
  (B151.noun .ordinary .su "as").flatMap fun suffix =>
    (Phonemes.slpToIAST? suffix).toList.flatMap fun tail => Paradigm.pause (pre ++ tail)

def nominative (s : String) : List String :=
  match s.data.reverse with
  | 's' :: 'a' :: xs => if survives .s then [] else asForms (String.mk xs.reverse)
  | 't' :: xs => if survives .t then [] else stopForms (String.mk xs.reverse) 't'
  | 'j' :: xs => if survives .j then [] else stopForms (String.mk xs.reverse) 'j'
  | 'a' :: _ => if survives .a then Paradigm.pause (s ++ "s") else []
  | 'i' :: _ => if survives .i then Paradigm.pause (s ++ "s") else []
  | 'u' :: _ => if survives .u then Paradigm.pause (s ++ "s") else []
  | _ => []

-- coverage: 8.2.30 | stop_alternatives | A final j in the erased aśvayuj and śatabhiṣaj paths is a velar before pause.
-- coverage: 8.4.56 | stop_alternatives | Both dental and velar final stops allow the two unaspirated pause options.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | stop_alternatives | The word-edge and voicing passes determine the place used in the last optional operation.
theorem stop_alternatives (pre : String) :
    stopForms pre 't' = [pre ++ "t", pre ++ "d"] ∧
    stopForms pre 'j' = [pre ++ "k", pre ++ "g"] := ⟨rfl, rfl⟩

-- coverage: 6.4.14 | as_nominative | Underlying as has ā before nominative su in the non-root mṛgaśiras path.
-- connects: Panini.Batch.B151 | Panini.Grammar.Paradigm | as_nominative | The lengthened as stem receives visarga at pause.
theorem as_nominative (pre : String) :
    B151.noun .ordinary .su "as" = ["As"] ∧ asForms pre = [pre ++ "āḥ"] := by
  have he : asForms pre = Paradigm.pause (pre ++ "ās") ++ [] ++ [] := rfl
  rw [he, List.append_nil, List.append_nil]
  refine ⟨rfl, ?_⟩
  have hh := (Paradigm.final_s (pre.data ++ ['ā'])).2.2
  rw [List.append_assoc, List.append_assoc] at hh
  exact hh

structure Result where
  plan : Plan
  stem : Stem
  word : String
  deriving DecidableEq, Repr

def reports (w : String) (c : SourceCase) (n : Bool) : List Result :=
  (plans w c n).flatMap fun p =>
    (stems w p).flatMap fun s => (nominative s.base).map (Result.mk p s)

def forms (w : String) (n : Bool) := (reports w .locative n).map Result.word

theorem reports_iff (w : String) (c : SourceCase) (n : Bool) (r : Result) :
    r ∈ reports w c n ↔
    r.plan ∈ plans w c n ∧ r.stem ∈ stems w r.plan ∧ r.word ∈ nominative r.stem.base := by
  cases r
  simp only [reports, List.mem_flatMap, List.mem_map, Result.mk.injEq]
  constructor
  · rintro ⟨p,hp,s,hs,v,hv,rfl,rfl,rfl⟩; exact ⟨hp,hs,hv⟩
  · rintro ⟨hp,hs,hv⟩; exact ⟨_,hp,_,hs,_,hv,rfl,rfl,rfl⟩

theorem wrong_case (w : String) (n : Bool) (c : SourceCase) (hc : c ≠ .locative) :
    reports w c n = [] := by
  cases c <;> first | contradiction | rfl

-- coverage: 4.3.35 | open_shelter | Every analysed nonempty preceding member plus sthāna gives the unstrengthened masculine nominative.
-- connects: Panini.Batch.B081 | Panini.Grammar.Paradigm | open_shelter | Only the vowel after luk is needed to inflect each member of the open compound class.
theorem open_shelter (first : String) (n : Bool) (h : 0 < first.toList.length) :
    reports (first ++ "sthāna") .locative n =
      [⟨.late (B081.erase (B081.attach (first ++ "sthāna") .«aṇ»)),
        plain (first ++ "sthāna"), first ++ "sthānaḥ"⟩] := by
  have he : B080.plans (first ++ "sthāna") (.born .locative n) = [] := by
    have heq (b : String) (hb : b.data.getLast? ≠ some 'a') : first ++ "sthāna" ≠ b := by
      intro e
      apply hb
      rw [← e, String.data_append, List.getLast?_append]
      rfl
    have hx : first ++ "sthāna" ≠ "mathurā" := heq _ (by decide)
    have hy : first ++ "sthāna" ≠ "prāvṛṣ" := heq _ (by decide)
    have hz : first ++ "sthāna" ≠ "śarad" := heq _ (by decide)
    unfold B080.plans
    simp only [ne_eq, not_true_eq_false, if_false]
  have hl : afterLuk (first ++ "sthāna") = first ++ "sthāna" := by
    unfold afterLuk
    rw [String.data_append, List.reverse_append]
    rfl
  have hw : nominative (first ++ "sthāna") = [first ++ "sthānaḥ"] := by
    unfold nominative
    rw [String.data_append, List.reverse_append]
    change Paradigm.pause ((first ++ "sthāna") ++ "s") = _
    have he := (Paradigm.final_s (first ++ "sthāna").data).2.2
    rw [String.data_append, List.append_assoc, List.append_assoc] at he
    rw [String.append_assoc]
    exact he
  simp [reports, plans, he, narrow, B081.compound_luk first n h, stems, lateStems,
    B081.visible, B081.erase, B081.attach, hl, plain, hw]


/-! ## Independent spelling predictions

A pair of identical strings can represent different ordered analyses.
Only entries with a marked column change when designation is selected.
These predictions are used to check the executable generator. -/

structure Example where
  source : String
  ordinary : List String
  designation : Option (List String) := none
  deriving DecidableEq, Repr

def fixed (s : String) (ws : List String) : Example := ⟨s,ws,none⟩
def varies (s : String) (ws : List String) (name : String) : Example := ⟨s,ws,some [name]⟩

def Example.column (x : Example) (named : Bool) :=
  if named then x.designation.getD x.ordinary else x.ordinary

def initial : List Example :=
  [fixed "mathurā" ["māthuraḥ"], fixed "prāvṛṣ" ["prāvṛṣikaḥ"],
   varies "śarad" ["śāradaḥ"] "śāradakaḥ",
   varies "pūrvāhṇa" ["pūrvāhṇetanaḥ","pūrvāhṇatanaḥ","pūrvāhṇetanaḥ","pūrvāhṇatanaḥ",
     "paurvāhṇikaḥ"] "pūrvāhṇakaḥ",
   varies "aparāhṇa" ["aparāhṇetanaḥ","aparāhṇatanaḥ","aparāhṇetanaḥ","aparāhṇatanaḥ",
     "āparāhṇikaḥ"] "aparāhṇakaḥ",
   varies "ārdrā" ["ārdraḥ"] "ārdrakaḥ", varies "mūla" ["maulaḥ"] "mūlakaḥ",
   varies "pradoṣa" ["prādoṣikaḥ","prādoṣaḥ"] "pradoṣakaḥ",
   varies "avaskara" ["āvaskaraḥ"] "avaskarakaḥ", fixed "pathi" ["panthakaḥ"]]

def optional : List Example :=
  [fixed "amāvāsyā" ["āmāvāsyaḥ","amāvāsyakaḥ","amāvāsyaḥ"],
   fixed "amāvasyā" ["āmāvasyaḥ","amāvasyakaḥ","amāvasyaḥ"],
   fixed "sindhu" ["sindhukaḥ","saindhavaḥ"], fixed "apakara" ["apakarakaḥ","āpakaraḥ"]]

def erased : List Example :=
  [fixed "śraviṣṭhā" ["śraviṣṭhaḥ"], fixed "phalgunī" ["phalgunaḥ"],
   fixed "anurādhā" ["anurādhaḥ"], fixed "svāti" ["svātiḥ"], fixed "tiṣya" ["tiṣyaḥ"],
   fixed "punarvasu" ["punarvasuḥ"], fixed "hasta" ["hastaḥ"], fixed "viśākhā" ["viśākhaḥ"],
   fixed "aṣāḍhā" ["aṣāḍhaḥ"], fixed "bahulā" ["bahulaḥ"],
   fixed "gosthāna" ["gosthānaḥ"], fixed "aśvasthāna" ["aśvasthānaḥ"],
   fixed "gośāla" ["gośālaḥ"], fixed "kharaśāla" ["kharaśālaḥ"]]

def alternating : List Example :=
  [fixed "vatsaśālā" ["vatsaśālaḥ","vātsaśālaḥ"],
   fixed "abhijit" ["abhijit","abhijid","ābhijitaḥ"],
   fixed "aśvayuj" ["aśvayuk","aśvayug","āśvayujaḥ"],
   fixed "śatabhiṣaj" ["śatabhiṣak","śatabhiṣag","śātabhiṣajaḥ"],
   fixed "rohiṇī" ["rohiṇaḥ","rauhiṇaḥ"], fixed "mṛgaśiras" ["mṛgaśirāḥ","mārgaśīrṣaḥ"]]

def examples := initial ++ optional ++ erased ++ alternating
def sources := examples.map Example.source

-- coverage: 4.3.25 | checked | Mathurā accepts the inherited locative birth plan through the masculine nominative.
-- coverage: 4.3.26 | checked | The birth reading of prāvṛṣ gives prāvṛṣikaḥ for both naming values.
-- coverage: 4.3.27 | checked | The ordinary śāradaḥ and designation śāradakaḥ stay distinct.
-- coverage: 4.3.28 | checked | In the six specified designations vun displaces ordinary alternatives including augmented tana.
-- coverage: 4.3.29 | checked | Pantha and vun combine to give panthakaḥ independently of naming.
-- coverage: 4.3.30 | checked | Both new moon bases preserve their original vowel quantity through the optional vun branch.
-- coverage: 4.3.31 | checked | The extra ungraded a option yields a third derivative for each new moon spelling.
-- coverage: 4.3.32 | checked | Both regional kan forms retain their original base through the nominative.
-- coverage: 4.3.33 | checked | Both paired supplementary suffixes give names distinct from the kan forms.
-- coverage: 4.3.34 | checked | Ten star times give the ungraded nominatives, including the unchanged short i and u finals.
-- coverage: 4.3.35 | checked | Two sthāna compounds and both specified shelters give only the ungraded form.
-- coverage: 4.3.36 | checked | The calf shelter and three consonant-final stars give both erased and overt paths with pausal variation.
-- coverage: 4.3.37 | checked | Two distinct nominatives each for rohiṇī and mṛgaśiras in the sampled bahulam class.
-- connects: Panini.Batch.B007 | Panini.Batch.B081 | checked | Under birth luk the feminine suffix disappears before the ungraded noun is inflected.
-- connects: Panini.Batch.B081 | Panini.Batch.B187 | checked | Final j becomes a velar only where erasure leaves it exposed at the word boundary.
-- connects: Panini.Batch.B081 | Panini.Batch.B151 | checked | The erased mṛgaśiras retains final as and lengthens before su, the overt branch takes the śīrṣa substitute.
theorem checked (n : Bool) : ∀ x ∈ examples, forms x.source n = x.column n := by
  unfold examples
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  cases n <;> repeat' first | apply And.intro | decide +kernel


/-! ## Inverse on the 34 listed supporters

The spelling index can select the supporter without discarding any
analysis. Each match is rederived, retaining the designation choice,
the original suffix and any loss or retention. The open class in
`open_shelter` contributes just its two listed instances here. -/

def owner (w : String) : Option Example :=
  examples.find? fun x => x.ordinary.contains w || (x.column true).contains w

private theorem indexed (n : Bool) :
    ∀ x ∈ examples, ∀ w ∈ x.column n, owner w = some x := by
  unfold examples
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  cases n <;> repeat' first | apply And.intro | decide +kernel

theorem owner_word {x : Example} {n : Bool} {r : Result}
    (hx : x ∈ examples) (hr : r ∈ reports x.source .locative n) :
    owner r.word = some x := by
  have hw : r.word ∈ forms x.source n := List.mem_map_of_mem hr
  rw [checked n x hx] at hw
  exact indexed n x hx r.word hw

theorem unique_source {x y : Example} {n m : Bool} {r t : Result}
    (hx : x ∈ examples) (hy : y ∈ examples) (hr : r ∈ reports x.source .locative n)
    (ht : t ∈ reports y.source .locative m) (he : r.word = t.word) : x = y := by
  apply Option.some.inj
  rw [← owner_word hx hr, ← owner_word hy ht, he]

def scan (s : String) (n : Bool) (w : String) :=
  (reports s .locative n).filter fun r => r.word == w

def recover (w : String) : List (String × Bool × Result) :=
  (owner w).toList.flatMap fun x => [false,true].flatMap fun n =>
    (scan x.source n w).map fun r => (x.source,n,r)

theorem recover_iff (w s : String) (n : Bool) (r : Result) :
    (s,n,r) ∈ recover w ↔ s ∈ sources ∧ r ∈ reports s .locative n ∧ r.word = w := by
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, scan, beq_iff_eq,
    Prod.mk.injEq, Option.mem_toList, sources]
  constructor
  · rintro ⟨x,hx,_,_,_,⟨hr,he⟩,rfl,rfl,rfl⟩
    exact ⟨⟨x,List.mem_of_find?_eq_some hx,rfl⟩,hr,he⟩
  · rintro ⟨⟨x,hx,rfl⟩,hr,rfl⟩
    exact ⟨x,owner_word hx hr,n,by cases n <;> simp,r,⟨hr,rfl⟩,rfl,rfl,rfl⟩


def nameSensitive := "śarad" :: B081.nameBases
def tanaWords := ["pūrvāhṇetanaḥ", "pūrvāhṇatanaḥ", "aparāhṇetanaḥ", "aparāhṇatanaḥ"]

private theorem columns (n : Bool) :
    ∀ x ∈ examples, ∀ w ∈ x.column n,
      (w ∈ x.column (!n) ↔ x.source ∉ nameSensitive) ∧
      ((x.column false).filter (· == w)).length + ((x.column true).filter (· == w)).length =
        if x.source ∈ nameSensitive ∧ w ∉ tanaWords then 1 else 2 := by
  unfold examples
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  cases n <;> repeat' first | apply And.intro | decide +kernel

-- coverage: 4.3.27 | other_reading | The nominative reveals the choice of naming for śarad as for the six bases of the next rule.
-- coverage: 4.3.28 | other_reading | Even the day parts with homophonous suffixes unambiguously indicate the naming flag.
theorem other_reading (x : Example) (hx : x ∈ examples)
    (w : String) (n : Bool) (hw : w ∈ forms x.source n) :
    w ∈ forms x.source (!n) ↔ x.source ∉ nameSensitive := by
  rw [checked n x hx] at hw
  rw [checked _ x hx]
  exact (columns n x hx w hw).1

private theorem length_scan (x : Example) (hx : x ∈ examples) (n : Bool) (w : String) :
    (scan x.source n w).length = ((x.column n).filter (· == w)).length := by
  rw [← checked n x hx]
  simp [forms, scan, List.filter_map, Function.comp_def]

theorem multiplicity (x : Example) (hx : x ∈ examples)
    (w : String) (n : Bool) (hw : w ∈ forms x.source n) :
    (recover w).length = if x.source ∈ nameSensitive ∧ w ∉ tanaWords then 1 else 2 := by
  rw [checked n x hx] at hw
  rw [recover, indexed n x hx w hw]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_map, length_scan x hx]
  exact (columns n x hx w hw).2

theorem controls :
    (recover "pūrvāhṇetanaḥ").map (fun r => (r.2.1,r.2.2.plan)) =
      [(false,.late (B081.attach "pūrvāhṇa" .«ṭyu»)), (false,.late (B081.attach "pūrvāhṇa" .«ṭyul»))] ∧
    (recover "pūrvāhṇakaḥ").map (fun r => (r.2.1,r.2.2.plan)) =
      [(true,.late (B081.attach "pūrvāhṇa" .vun))] ∧
    recover "mṛgaśiraḥ" = [] ∧ recover "mārgaśirasaḥ" = [] ∧
    recover "prāvṛṣeṇyaḥ" = [] ∧ recover "aśvayuj" = [] := by
  decide +kernel


/-- All previously available B081 stems are preserved. On this inventory
the missing projections are now total, and even with two affixes producing
the same surface a report cannot recur under a fixed designation flag. -/
theorem extension (n : Bool) :
    ∀ x ∈ examples, (reports x.source .locative n).Nodup ∧
      ∀ p ∈ B081.derive .locative (.born n) x.source,
        lateStems p ≠ [] ∧
        ∀ b ∈ (B081.stem? p).toList, lateStems p = [plain b] := by
  unfold examples
  rw [List.forall_mem_append, List.forall_mem_append, List.forall_mem_append]
  cases n <;> repeat' first | apply And.intro | decide +kernel

/-- Retaining or dropping the locative changes the last vowel before
the suffix. Neither choice separates the two affix identities. -/
-- coverage: 6.3.17 | two_affixes | All four day-part spellings have distinct ṭyu and ṭyul analyses with a shared retention decision.
theorem two_affixes :
    ∀ s ∈ B080.dayParts, ∀ b ∈ timeStems s,
      recover (b.base ++ "ḥ") =
        [ (s,false,⟨.late (B081.attach s .«ṭyu»), b, b.base ++ "ḥ"⟩),
          (s,false,⟨.late (B081.attach s .«ṭyul»), b, b.base ++ "ḥ"⟩) ] := by
  decide +kernel

end Panini.Derivation.BirthNames
