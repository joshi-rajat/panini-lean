import Panini.Table

/-!
# Selected niṣṭhā junctions and pada boundaries, 8.2.49–67

Text in rows 3737–3755 of the
[pinned sūtrapāṭha](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
The main interpretative source is the Kāśikā on the individual rules cited below.
The functions consume *analyzed* stems. Lexical identity, sense, register and
pada status are supplied by the caller. These are local operations, with no
claim to reconstruct the preceding derivation, accent or general rule priority.
-/

namespace Panini.Batch.B188

/-!
## A common junction for kta and ktavatu

The niṣṭhā affixes are taken after loss of markers. We preserve the remainder
of each affix and change its initial t. An input stem records final d separately,
so that the two contacts d+t and d+n can give tt and nn respectively. This
incorporates the relevant part of 8.2.42 and the eventual devoicing in the
retained t branch. The retroflex flag abbreviates later ṇatva *only* for the
listed stems. In particular it is independent of which replacement is chosen.
The output consists of IAST stems, before case endings. Empty lists indicate
cases outside the modeled licenses.
-/

inductive Nistha where
  | kta | ktavatu
  deriving DecidableEq, Repr

def Nistha.tail : Nistha → String
  | .kta => "a"
  | .ktavatu => "avat"

inductive Head where
  | t | n | k | v | m | l | zero
  deriving DecidableEq, Repr

structure Base where
  trunk : String
  dentalD : Bool := false
  retroflex : Bool := false
  deriving DecidableEq, Repr

def Base.contact (b : Base) : Head → String
  | .n =>
    let c := if b.retroflex then "ṇ" else "n"
    if b.dentalD then c ++ c else c
  | .t => if b.dentalD then "tt" else "t"
  | .k => "k"
  | .v => "v"
  | .m => "m"
  | .l => "l"
  | .zero => ""

def produce (b : Base) (xs : List Head) (s : Nistha) : List String :=
  xs.map fun h => b.trunk ++ b.contact h ++ s.tail

/-- For a fixed set of initial replacements the two affixes differ uniformly.
This theorem makes no assumption that the same choices are always licensed. -/
theorem extendNistha (b : Base) (xs : List Head) :
    produce b xs .ktavatu = (produce b xs .kta).map (· ++ "vat") := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (_ ++ "avat") :: produce b xs .ktavatu =
      ((_ ++ "a") ++ "vat") :: (produce b xs .kta).map (· ++ "vat")
    rw [ih, String.append_assoc _ "a" "vat"]
    rfl

theorem alternativesPreserved (b : Base) (xs : List Head) (s : Nistha) :
    (produce b xs s).length = xs.length := by
  simp [produce]

/-!
The Kāśikā contrasts the dice game with other uses of div in
[8.2.49](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.49.htm).
In [8.2.50](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.50.htm)
it distinguishes wind as the locus of cessation from wind as the instrument
that extinguishes a lamp. We model only kta for these lexical readings.
-/

inductive DivSense where
  | dice | exhaustion | gluttony
  deriving DecidableEq

def divKta (sense : DivSense) : List String :=
  let pre := match sense with
    | .dice => ""
    | .exhaustion => "pari"
    | .gluttony => "ā"
  produce { trunk := pre ++ "dyū" } (if sense = .dice then [.t] else [.n]) .kta

-- coverage: 8.2.49 | divContrast | Kta after div gives dyūta for dice but n after the prepared ā and pari bases.
theorem divContrast :
    divKta .dice = ["dyūta"] ∧ divKta .exhaustion = ["paridyūna"] ∧
    divKta .gluttony = ["ādyūna"] := by decide

inductive Locus where
  | wind | fire | lamp (windInstrument : Bool) | monk
  deriving DecidableEq

def nirVaKta (loc : Locus) : List String :=
  produce { trunk := "nirvā", retroflex := true }
    (if loc = .wind then [.t] else [.n]) .kta

-- coverage: 8.2.50 | nirVaLocus | Nis plus vā in kta distinguishes wind as locus from a lamp extinguished by wind.
theorem nirVaLocus (loc : Locus) :
    (nirVaKta loc = ["nirvāta"] ↔ loc = .wind) ∧
    (nirVaKta loc = ["nirvāṇa"] ↔ loc ≠ .wind) := by
  cases loc with
  | lamp wind => cases wind <;> decide
  | _ => decide

/-!
The following four stems are taken after the relevant base changes, in
particular pac → pak and pra + styai → prastī. See Kāśikā and Bālamanoramā on
[8.2.51](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.51.htm),
[8.2.52](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.52.htm),
[8.2.53](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.53.htm)
and [8.2.54](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.54.htm).
The last has a t alternative after samprasāraṇa, with no n branch.
-/

inductive Verb where
  | shush | pac | kshai | styai
  deriving DecidableEq

inductive Preverb where
  | pra | ud | sam
  deriving DecidableEq

def special (v : Verb) (p : List Preverb) (s : Nistha) : List String :=
  match v, p with
  | .shush, [] => produce { trunk := "śuṣ" } [.k] s
  | .pac, [] => produce { trunk := "pak" } [.v] s
  | .kshai, [] => produce { trunk := "kṣā" } [.m] s
  | .styai, [.pra] => produce { trunk := "prastī" } [.m, .t] s
  | _, _ => []

-- coverage: 8.2.51 | dryStem | K replaces the initial t of either niṣṭhā after unprefixed śuṣ.
theorem dryStem (s : Nistha) :
    special .shush [] s = ["śuṣk" ++ s.tail] := by cases s <;> decide

-- coverage: 8.2.52 | cookedStem | V replaces initial t after pac with independently prepared pak.
theorem cookedStem (s : Nistha) :
    special .pac [] s = ["pakv" ++ s.tail] := by cases s <;> decide

-- coverage: 8.2.53 | diminishedStem | M is mandatory in both unprefixed kṣai participles.
theorem diminishedStem (s : Nistha) :
    special .kshai [] s = ["kṣām" ++ s.tail] ∧
    "kṣāt" ++ s.tail ∉ special .kshai [] s := by cases s <;> decide

-- coverage: 8.2.54 | praStyaiChoices | Pra plus styai has both m and retained t but no n after samprasāraṇa.
theorem praStyaiChoices (s : Nistha) :
    special .styai [.pra] s = ["prastīm" ++ s.tail, "prastīt" ++ s.tail] ∧
    "prastīn" ++ s.tail ∉ special .styai [.pra] s ∧
    special .styai [] s = [] := by cases s <;> decide

/-!
Kāśikā and Siddhānta Kaumudī on [8.2.55](https://sanskritvidya.com/panini/8/2/55).
We model the core lexical licenses, including ud as part of the lāgh input.
The additional vārttika examples utphulla and saṃphulla are outside this
operation. For the last three roots the model uses omission of both iṭ and t.
-/

inductive Exceptional where
  | phal | kshib | krsh | lagh
  deriving DecidableEq

def exceptional (r : Exceptional) (p : List Preverb) (s : Nistha) : List String :=
  match r, p, s with
  | .phal, [], _ => produce { trunk := "phul" } [.l] s
  | .kshib, [], .kta => produce { trunk := "kṣīb" } [.zero] s
  | .krsh, [], .kta => produce { trunk := "kṛś" } [.zero] s
  | .lagh, [.ud], .kta => produce { trunk := "ullāgh" } [.zero] s
  | _, _, _ => []

-- coverage: 8.2.55 | exceptionalBoundary | Four lexical licenses, the built-in ud of lāgh and the extension of l to ktavatu only for phal.
theorem exceptionalBoundary (r : Exceptional) (p : List Preverb) (s : Nistha) :
    exceptional r (.pra :: p) s = [] ∧
    (exceptional r p .ktavatu ≠ [] ↔ r = .phal ∧ p = []) ∧
    (exceptional r p .kta ≠ [] ↔ p = if r = .lagh then [.ud] else []) := by
  cases r <;> cases p with
  | nil => cases s <;> decide
  | cons x xs => cases x <;> cases xs <;> simp [exceptional, produce]

theorem exceptionalForms :
    exceptional .phal [] .kta = ["phulla"] ∧
    exceptional .phal [] .ktavatu = ["phullavat"] ∧
    exceptional .kshib [] .kta = ["kṣība"] ∧
    exceptional .krsh [] .kta = ["kṛśa"] ∧
    exceptional .lagh [.ud] .kta = ["ullāgha"] := by decide

/-!
## Optionality, prohibitions and lexical exceptions

For comparison, the local default below covers d and r from 8.2.42 and
*only* the four relevant cluster-initial ā stems from 8.2.43. The prepared
inputs include sam + und after nasal loss, mūrch after loss of ch, and the
intervening iṭ in vid 'know'. For vid we use the Kāśikā's distinctions in
[8.2.56](https://sanskritdictionary.com/panini/8-2-56) and
[8.2.58](https://sanskritdictionary.com/panini/8-2-58). Compare the prohibitions
in [8.2.57](https://sanskritvidya.com/panini/8/2/57), the noun for a piece
in [8.2.59](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.59.htm)
and the debt example in [8.2.60](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.60.htm).
-/

def ordinary (b : Base) : Head :=
  if b.dentalD || b.trunk.toList.getLast? == some 'r' ||
      ["trā", "ghrā", "dhyā", "khyā"].contains b.trunk then .n else .t

inductive VidSense where
  | know | exist | consider | obtain | possessions | renown
  deriving DecidableEq

inductive BhidSense where
  | piece | split
  deriving DecidableEq

inductive RSense where
  | debt | truth
  deriving DecidableEq

inductive Root where
  | nud | vid (use : VidSense) | samUnd | tra | ghra | hri
  | dhya | khya | prr | murch | mad
  | bhid (use : BhidSense) | r (use : RSense)
  deriving DecidableEq

def prepared : Root → Base
  | .nud => ⟨"nu", true, false⟩
  | .vid .know => ⟨"vidi", false, false⟩
  | .vid _ => ⟨"vi", true, false⟩
  | .samUnd => ⟨"samu", true, false⟩
  | .tra => ⟨"trā", false, true⟩
  | .ghra => ⟨"ghrā", false, true⟩
  | .hri => ⟨"hrī", false, true⟩
  | .dhya => ⟨"dhyā", false, false⟩
  | .khya => ⟨"khyā", false, false⟩
  | .prr => ⟨"pūr", false, true⟩
  | .murch => ⟨"mūr", false, true⟩
  | .mad => ⟨"ma", true, false⟩
  | .bhid _ => ⟨"bhi", true, false⟩
  | .r _ => ⟨"ṛ", false, true⟩

/-- The semantic lexicalizations in 58–60 are exercised only with kta. -/
def choices (v : Root) (s : Nistha) : List Head :=
  match v with
  | .nud | .vid .consider | .samUnd | .tra | .ghra | .hri => [.n, .t]
  | .dhya | .khya | .prr | .murch | .mad => [.t]
  | .vid .possessions | .vid .renown | .bhid .piece => if s = .kta then [.t] else []
  | .r .debt => if s = .kta then [.n] else []
  | .r .truth => if s = .kta then [ordinary (prepared v)] else []
  | _ => [ordinary (prepared v)]

def forms (v : Root) (s : Nistha) : List String :=
  produce (prepared v) (choices v s) s

-- coverage: 8.2.56 | twoDistinctStems | Exactly the six modeled inputs including vid 'consider' yield two distinct niṣṭhā stems.
theorem twoDistinctStems (v : Root) (s : Nistha) :
    (forms v s).Nodup ∧
    ((forms v s).length = 2 ↔
      v ∈ [.nud, .vid .consider, .samUnd, .tra, .ghra, .hri]) := by
  cases v <;> cases s
  all_goals first | decide | (rename_i u; cases u <;> decide)

theorem optionalContrast :
    forms .nud .kta = ["nunna", "nutta"] ∧
    forms .samUnd .kta = ["samunna", "samutta"] ∧
    forms .tra .kta = ["trāṇa", "trāta"] ∧
    forms .ghra .kta = ["ghrāṇa", "ghrāta"] ∧
    forms .hri .kta = ["hrīṇa", "hrīta"] ∧
    ordinary (prepared .hri) = .t ∧ ordinary (prepared .tra) = .n := by decide

-- coverage: 8.2.57 | blockExpectedN | Dhyā, khyā, pṝ, mūrch and mad all override the local nasal default in both affixes.
theorem blockExpectedN (v : Root) (s : Nistha)
    (h : v ∈ [.dhya, .khya, .prr, .murch, .mad]) :
    ordinary (prepared v) = .n ∧ choices v s = [.t] ∧
    forms v s ≠ produce (prepared v) [.n] s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases s <;> decide

theorem blockedForms :
    forms .dhya .kta = ["dhyāta"] ∧ forms .khya .kta = ["khyāta"] ∧
    forms .prr .kta = ["pūrta"] ∧ forms .murch .kta = ["mūrta"] ∧
    forms .mad .kta = ["matta"] := by decide

-- coverage: 8.2.58 | vidReadings | Only possession and renown require vitta alone among these six kta readings.
theorem vidReadings (v : VidSense) :
    (forms (.vid v) .kta = ["vitta"] ↔ v = .possessions ∨ v = .renown) ∧
    ("vitta" ∈ forms (.vid v) .kta ↔
      v = .consider ∨ v = .possessions ∨ v = .renown) := by
  cases v <;> decide

theorem vidNonlexical :
    forms (.vid .know) .kta = ["vidita"] ∧
    forms (.vid .exist) .kta = ["vinna"] ∧
    forms (.vid .consider) .kta = ["vinna", "vitta"] ∧
    forms (.vid .obtain) .kta = ["vinna"] := by decide

-- coverage: 8.2.59 | bhidReadings | The noun for a piece retains t, unlike the result of the splitting action.
theorem bhidReadings :
    prepared (.bhid .piece) = prepared (.bhid .split) ∧
    forms (.bhid .piece) .kta = ["bhitta"] ∧
    forms (.bhid .split) .kta = ["bhinna"] := by decide

-- coverage: 8.2.60 | debtContrast | The debt sense of ṛ gives ṛṇa, contrasting with ṛta for truth.
theorem debtContrast :
    ordinary (prepared (.r .debt)) = .t ∧
    forms (.r .debt) .kta = ["ṛṇa"] ∧ forms (.r .truth) .kta = ["ṛta"] := by decide

/-!
[Kāśikā 8.2.61](https://sanskritvidya.com/panini/8/2/61) gives the six
Vedic stems and the contrast niṣaṇṇa in ordinary speech. We restrict this
operation to licensing the exceptional kta forms. The ū of sūr is part of
the cited Vedic allomorph. The tvar analysis is selected for pratūr.
-/

inductive Passage where
  | naSad | niSad | naUnd | praTvar | sr | gur
  deriving DecidableEq

def poeticBase : Passage → Base
  | .naSad => ⟨"nasa", true, false⟩
  | .niSad => ⟨"niṣa", true, true⟩
  | .naUnd => ⟨"anu", true, false⟩
  | .praTvar => ⟨"pratūr", false, true⟩
  | .sr => ⟨"sūr", false, true⟩
  | .gur => ⟨"gūr", false, true⟩

def specialKta (vedic : Bool) (stem : Passage) : List String :=
  if vedic then produce (poeticBase stem) [.t] .kta else []

-- coverage: 8.2.61 | registerContrast | Six Vedic lexical kta bases take t only within the Vedic license.
theorem registerContrast (vedic : Bool) (stem : Passage) :
    (specialKta vedic stem ≠ [] ↔ vedic = true) ∧
    specialKta true stem ≠ produce (poeticBase stem) [.n] .kta := by
  cases vedic <;> cases stem <;> decide

theorem vedicForms :
    [.naSad, .niSad, .naUnd, .praTvar, .sr, .gur].flatMap (specialKta true) =
      ["nasatta", "niṣatta", "anutta", "pratūrta", "sūrta", "gūrta"] ∧
    produce (poeticBase .niSad) [ordinary (poeticBase .niSad)] .kta = ["niṣaṇṇa"] := by
  decide

/-!
## Pada-final ś and the two nasal rules

The Kāśikā on [8.2.62](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.62.htm)
includes dṛś in kvip, even though the immediate derivation lacks kvin.
We test this against spṛś in its non-water kvin use and the optional
[8.2.63](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.63.htm)
naś in jīva-naś. The three inputs end in ś. Only the voiced continuation
is modeled, with the local outcomes of velarization or ṣ-substitution and
final voicing combined. We abstract away any other changes to the following
word and do not decide the extension to other roots or derivations.
-/

inductive ShStem where
  | sprshKvin | drshKvip | nashKvip
  deriving DecidableEq

def shAlternatives (stem : ShStem) (pada : Bool) : List Sound :=
  if !pada then [.«ś»]
  else if stem = .nashKvip then [.kh, .«ṣ»] else [.kh]

def voiceFinal : Sound → Sound
  | .kh => .g
  | .«ṣ» => .«ḍ»
  | x => x

def shWindow (stem : ShStem) (pada : Bool) (left right : List Sound) :
    List (List Sound) :=
  (shAlternatives stem pada).map fun x => left ++ (voiceFinal x :: right)

-- coverage: 8.2.62 | velarFinal | In voiced contexts final ś of spṛś with kvin and dṛś with kvip gives g at the pada boundary.
theorem velarFinal (stem : ShStem) (h : stem ≠ .nashKvip) (left right : List Sound) :
    shWindow stem true left right = [left ++ (.g :: right)] ∧
    shWindow stem false left right = [left ++ (.«ś» :: right)] := by
  cases stem <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (h rfl)

-- coverage: 8.2.63 | nashAlternation | Only final naś with kvip admits both g and ḍ before the modeled voiced continuation.
theorem nashAlternation (left right : List Sound) :
    shWindow .nashKvip true left right =
      [left ++ (.g :: right), left ++ (.«ḍ» :: right)] ∧
    (shWindow .nashKvip true left right).Nodup ∧
    shWindow .nashKvip false left right = [left ++ (.«ś» :: right)] := by
  refine ⟨rfl, ?_, rfl⟩
  change [left ++ (Sound.g :: right), left ++ (Sound.«ḍ» :: right)].Nodup
  simp

theorem onlyNashOptional (stem : ShStem) (pada : Bool) (left right : List Sound) :
    (shWindow stem pada left right).length = 2 ↔ stem = .nashKvip ∧ pada = true := by
  cases stem <;> cases pada <;> simp [shWindow, shAlternatives]

/-!
Compare [8.2.64](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.64.htm)
and [8.2.65](https://sanskritdictionary.com/panini/8-2-65). The former can
apply at pada end even without a following affix. The latter also applies
internally before affixal m or v. We use Panini.Sound for the affix onset.
The input Boolean marks whether the target is the final sound of a root.
No subsequent deletion of a stem-final n is applied.
-/

inductive Site where
  | pada | affix (sounds : List Sound) | internal
  deriving DecidableEq

def nasalSite : Site → Bool
  | .pada | .affix (.m :: _) | .affix (.v :: _) => true
  | _ => false

def rootNasal (rootEnd : Bool) (target : Sound) (site : Site) : Sound :=
  if rootEnd ∧ target = .m ∧ nasalSite site then .n else target

theorem changeIff (rootEnd : Bool) (target : Sound) (site : Site) :
    rootNasal rootEnd target site ≠ target ↔
      rootEnd = true ∧ target = .m ∧ nasalSite site = true := by
  unfold rootNasal
  split
  · next h => exact ⟨fun _ => h, fun _ => by rw [h.2.1]; decide⟩
  · next h => simp [h]

-- coverage: 8.2.64 | mAtPada | Among arbitrary targets the pada operation changes exactly root-final m to n.
theorem mAtPada (rootEnd : Bool) (target : Sound) :
    (rootNasal rootEnd target .pada ≠ target ↔ rootEnd = true ∧ target = .m) ∧
    rootNasal true .m .pada = .n := by
  exact ⟨by simp [changeIff, nasalSite], rfl⟩

-- coverage: 8.2.65 | internalAffix | At an internal affix boundary the extra m-to-n rule sees precisely onsets m or v.
theorem internalAffix (rootEnd : Bool) (target first : Sound) (rest : List Sound) :
    rootNasal rootEnd target (.affix (first :: rest)) ≠ target ↔
      rootEnd = true ∧ target = .m ∧ (first = .m ∨ first = .v) := by
  rw [changeIff]
  cases first <;> simp [nasalSite]

theorem internalContrasts (rest : List Sound) :
    rootNasal true .m (.affix (.m :: rest)) = .n ∧
    rootNasal true .m (.affix (.v :: rest)) = .n ∧
    rootNasal true .m (.affix (.au :: rest)) = .m ∧
    rootNasal false .m (.affix (.m :: rest)) = .m ∧
    rootNasal true .m .internal = .m ∧ rootNasal true .m (.affix []) = .m := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
## Ru and the exceptional vocative length

The marker ru is kept separate from an ordinary r. In these IAST windows
the relevant endings are single Unicode characters. Compare Kāśikā and
Bālamanoramā on [8.2.66](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm).
For [8.2.67](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.67.htm)
we follow the Kāśikā's explanation of the three named vocatives. The
derivation up to an as-final stem is supplied. We display only their
pausal forms, using the relevant visarga outcome of 8.3.15. The additional
ukthaśas example mentioned in the commentary is outside this three-word test.
-/

inductive Final where
  | ru | plain (c : Char)
  deriving DecidableEq

def ruAt (pada : Bool) (left : List Char) (last : Char) : Final :=
  if pada = true ∧ (last = 's' ∨
      (last = 'ṣ' ∧ left.reverse.take 4 = ['u', 'j', 'a', 's'])) then
    .ru
  else .plain last

-- coverage: 8.2.66 | ruBoundary | At a pada edge all s and the final ṣ of sajuṣ yield ru, with internal targets excluded.
theorem ruBoundary (before : List Char) :
    ruAt true before 's' = .ru ∧
    ruAt true (before ++ ['s', 'a', 'j', 'u']) 'ṣ' = .ru ∧
    ruAt false before 's' = .plain 's' ∧
    ruAt false (before ++ ['s', 'a', 'j', 'u']) 'ṣ' = .plain 'ṣ' := by
  simp [ruAt]

theorem otherRetroflex (before : List Char)
    (h : before.reverse.take 4 ≠ ['u', 'j', 'a', 's']) :
    ruAt true before 'ṣ' = .plain 'ṣ' := by
  simp [ruAt, h]

theorem ruTests :
    ruAt true "agni".toList 's' = .ru ∧
    ruAt true "saju".toList 'ṣ' = .ru ∧
    ruAt true "ju".toList 'ṣ' = .plain 'ṣ' ∧
    ruAt true "agi".toList 'r' = .plain 'r' := by decide

/-- Input is the part before terminal as, e.g. avay for avayas. -/
def vocativeAs (body : String) : String :=
  match ruAt true (body ++ "a").toList 's' with
  | .ru => body ++ if body ∈ ["avay", "śvetav", "puroḍ"] then "āḥ" else "aḥ"
  | .plain c => body ++ "a" ++ String.singleton c

-- coverage: 8.2.67 | vocativeLength | Special long ā in three as-stem vocatives at pause, contrasting with manas.
theorem vocativeLength :
    vocativeAs "avay" = "avayāḥ" ∧ vocativeAs "śvetav" = "śvetavāḥ" ∧
    vocativeAs "puroḍ" = "puroḍāḥ" ∧ vocativeAs "man" = "manaḥ" := by decide

theorem regularVocative (body : String) (h : body ∉ ["avay", "śvetav", "puroḍ"]) :
    vocativeAs body = body ++ "aḥ" := by
  unfold vocativeAs
  simp only [(ruBoundary _).1, if_neg h]

end Panini.Batch.B188
