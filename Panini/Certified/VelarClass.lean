import Panini.RuleExact
import Panini.Batch.B173
import Panini.Certified.VerbAlternation
import Panini.Certified.RepeatedBase

/-!
# Exceptional stems and two Vedic distributions

The text numbers are those of the pinned sūtras. Lexical keys refer
to entries in their grammatical senses, excluding unrelated homonyms.
Phonetic comparisons disregard accent. In the first two sections we
use SLP1 with one character per sound. The last uses B126 phones.

## 7.3.53  Nyaṅkvādi

The Nyāsa explains that the gaṇa is cited with its changes already
made. We implement the sanction of these formations, identifying them
by **input** analysis, computing the exceptional consonant and
returning the whole normalized nominal stem. Neither ghit nor ṇyat
is required here. For the two ruh entries the Kāśikā itself specifies
the dental dh. The vīrudh stem is prior to word-final devoicing.
We follow the Puṣpā Kāśikā list, including its reported kṣaṇe, ṭāp
and u readings. Other recensions of the gaṇa differ. In particular
we use the four accusative upapadas enumerated in this commentary.
The three locative first members belong to the construction in which
something ripens by itself. Their endings survive. For the scope of
saṃjñā we follow the Padamañjarī, which includes megha, and its
glosses of the established designations, including both interpretations
of argha. Outside those uses an ordinary h, as in avadāha, gets no
special sanction at this step.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.53.htm
* https://sanskritvidya.com/hi/panini/7/3/53
-/

namespace Panini.Certified.VelarClass

abbrev Text := List Char

inductive Prior where
  | bare | up (p : String) | loc (stem : String) | object (stem : String) | nyak
  deriving DecidableEq

inductive Formation where
  | unadiU | ac | acTap | exceptionalU | rak | an | ghan | kvip | other
  deriving DecidableEq

structure Basis where
  root : String
  prior : Prior
  suffix : Formation
  deriving DecidableEq

inductive Use where
  | ordinary | ripeningItself | cloudName | heatName | quantityForSale | price
  | otherName
  deriving DecidableEq

structure Noun where
  source : Basis
  meaning : Use
  out : Text

/-- The three uṇādi u entries, the locative and accusative formations
of pac, and the remaining prescribed analyses. The lexical inventory
stores no output string. -/
def bases : List Basis :=
  [⟨"aYc",.up "ni",.unadiU⟩, ⟨"masj",.bare,.unadiU⟩, ⟨"Brasj",.bare,.unadiU⟩,
   ⟨"pac",.loc "dUra",.ac⟩, ⟨"pac",.loc "Pala",.ac⟩, ⟨"pac",.loc "kzaRa",.ac⟩,
   ⟨"pac",.loc "dUra",.acTap⟩, ⟨"pac",.loc "Pala",.acTap⟩,
   ⟨"pac",.loc "dUra",.exceptionalU⟩, ⟨"pac",.loc "Pala",.exceptionalU⟩,
   ⟨"taYc",.bare,.rak⟩, ⟨"vaYc",.bare,.rak⟩,
   ⟨"saYj",.up "vi+ati",.ac⟩, ⟨"saYj",.up "anu",.ac⟩,
   ⟨"sfj",.up "ava",.ac⟩, ⟨"sfj",.up "upa",.ac⟩,
   ⟨"pac",.object "Svan",.an⟩, ⟨"pac",.object "mAMsa",.an⟩,
   ⟨"pac",.object "kapota",.an⟩, ⟨"pac",.object "ulUka",.an⟩,
   ⟨"mih",.bare,.ac⟩, ⟨"arh",.bare,.ghan⟩,
   ⟨"dah",.up "ava",.ghan⟩, ⟨"dah",.up "ni",.ghan⟩,
   ⟨"ruh",.nyak,.ac⟩, ⟨"ruh",.up "vi",.kvip⟩]

def usage (b : Basis) (m : Use) : Bool :=
  if b.root == "mih" then m == .cloudName
  else if b.root == "dah" then m == .heatName
  else if b.root == "arh" then [Use.quantityForSale,.price].contains m
  else match b.prior with
    | .loc _ => m == .ripeningItself
    | _ => true

def Intended (b : Basis) (m : Use) : Prop :=
  (b.root = "mih" → m = .cloudName) ∧
  (b.root = "dah" → m = .heatName) ∧
  (b.root = "arh" → m = .quantityForSale ∨ m = .price) ∧
  (∀ s, b.prior = .loc s → m = .ripeningItself)

/-- We combine the known changes of the flanking material for this
lexicon alone. The long ā of the locative pac forms belongs to the
nipātana. The other changes include loss of s in bhṛgu, voicing in
madgu, and the prefix length in vīrudh. -/
def firstPart : Prior → Text
  | .bare => []
  | .nyak => "nyag".toList
  | .up "ni" => "ni".toList
  | .up "vi+ati" => "vyati".toList
  | .up "vi" => "vI".toList
  | .up x => x.toList
  | .loc x => x.toList.dropLast ++ ['e']
  | .object "Svan" => "Sva".toList
  | .object x => x.toList

def inside (b : Basis) : Text :=
  match b.root with
  | "aYc" => "nyaN".toList
  | "masj" => "mad".toList
  | "Brasj" => "Bf".toList
  | "pac" => "pA".toList
  | "taYc" | "vaYc" => b.root.toList.take 2
  | "saYj" => "zaN".toList
  | "sfj" => "sar".toList
  | "mih" => "me".toList
  | "dah" => "dA".toList
  | "ruh" => if b.suffix == .kvip then "ru".toList else "ro".toList
  | _ => b.root.toList.dropLast

def front (b : Basis) :=
  (if b.root == "aYc" then [] else firstPart b.prior) ++ inside b

def ending : Formation → Text
  | .unadiU | .exceptionalU => ['u']
  | .ac | .an | .ghan => ['a']
  | .acTap => ['A']
  | .rak => ['r','a']
  | .kvip | .other => []

def exchange (root : String) (old : Char) : Option Char :=
  if old == 'h' && root == "ruh" then some 'D'
  else if ['c','j','h'].contains old then some (Batch.B173.velar old)
  else none

def stem (b : Basis) : Option Text :=
  b.root.toList.getLast?.bind fun edge =>
    (exchange b.root edge).bind fun c =>
      some (front b ++ [c] ++ ending b.suffix)

def nyanku (q : Noun) :=
  bases.contains q.source && usage q.source q.meaning && stem q.source == some q.out

def Edge (r : String) (x y : Char) :=
  (x = 'c' ∧ y = 'k') ∨ (x = 'j' ∧ y = 'g') ∨
  (x = 'h' ∧ r ≠ "ruh" ∧ y = 'G') ∨ (x = 'h' ∧ r = "ruh" ∧ y = 'D')

def Sanction (q : Noun) :=
  q.source ∈ bases ∧ Intended q.source q.meaning ∧
    ∃ body last new, q.source.root.toList = body ++ [last] ∧
      Edge q.source.root last new ∧
      q.out = front q.source ++ new :: ending q.source.suffix

private theorem exchange_iff (r : String) (x y : Char) :
    exchange r x = some y ↔ Edge r x y := by
  by_cases h : x = 'h'
  · by_cases a : r = "ruh" <;> simp [exchange,Edge,h,a,Batch.B173.velar,eq_comm (b := y)]
  by_cases c : x = 'c'
  · simp [exchange,Edge,c,Batch.B173.velar,eq_comm (b := y)]
  by_cases j : x = 'j'
  · simp [exchange,Edge,j,Batch.B173.velar,eq_comm (b := y)]
  simp [exchange,Edge,h,c,j]

private theorem usage_iff (b : Basis) (m : Use) (hb : b ∈ bases) :
    usage b m = true ↔ Intended b m := by
  have compatible : ∀ s, b.prior = .loc s → b.root = "pac" := by
    have hs : bases.all (fun k => match k.prior with
      | .loc _ => k.root == "pac"
      | _ => true) = true := by decide
    have hc := List.all_eq_true.mp hs b hb
    intro s e
    simpa [e] using hc
  cases e : b.prior with
  | loc s =>
    have r := compatible s e
    simp [usage,Intended,r,e]
  | _ =>
    by_cases c : b.root = "mih"
    · simp [usage,Intended,e,c]
    by_cases h : b.root = "dah"
    · simp [usage,Intended,e,h]
    by_cases a : b.root = "arh" <;> simp [usage,Intended,e,c,h,a]

private def summer : Noun := ⟨⟨"dah",.up "ni",.ghan⟩,.heatName,"nidAGa".toList⟩

-- coverage: 7.3.53 | exactClass | Compute the licensed nyaṅkvādi stems, including altered h, the two dental exceptions and the reported locative variants.
-- reading: 7.3.53 | exactClass | Puṣpā Kāśikā list with Nyāsa on its exceptional shapes and Padamañjarī on the four conventional designations | Lexical root, first-member construction, suffix history, meaning and proposed stem in SLP1 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
theorem exactClass : RuleExact "7.3.53" nyanku Sanction := by
  refine ⟨?_,⟨summer,by decide⟩,⟨{summer with meaning := .ordinary},by decide⟩⟩
  intro q
  simp only [nyanku,Bool.and_eq_true,and_assoc,List.contains_iff_mem,beq_iff_eq,Sanction]
  apply and_congr_right
  intro hb
  rw [usage_iff _ _ hb]
  apply and_congr_right
  intro _
  simp only [stem,Option.bind_eq_some,Option.pure_def,Option.some.injEq,
    exchange_iff,List.getLast?_eq_some_iff,List.append_assoc,List.singleton_append]
  constructor
  · rintro ⟨x,⟨bs,h⟩,y,e,o⟩
    exact ⟨bs,x,y,h,e,o.symm⟩
  · rintro ⟨bs,x,y,h,e,o⟩
    exact ⟨x,⟨bs,h⟩,y,e,o.symm⟩

/-- Check every shape, including the locative variants and the two
forms with dh. The independent use restrictions are tested separately. -/
theorem spellings : bases.filterMap stem =
    ["nyaNku","madgu","Bfgu","dUrepAka","PalepAka","kzaRepAka",
     "dUrepAkA","PalepAkA","dUrepAku","PalepAku","takra","vakra",
     "vyatizaNga","anuzaNga","avasarga","upasarga","SvapAka","mAMsapAka",
     "kapotapAka","ulUkapAka","meGa","arGa","avadAGa","nidAGa","nyagroDa","vIruD"].map
       String.toList := by decide

example : nyanku ⟨⟨"pac",.loc "dUra",.exceptionalU⟩,.ripeningItself,"dUrepAku".toList⟩ ∧
    ¬nyanku ⟨⟨"pac",.loc "kzaRa",.exceptionalU⟩,.ripeningItself,"kzaRepAku".toList⟩ ∧
    ¬nyanku ⟨⟨"pac",.loc "dUra",.ac⟩,.ordinary,"dUrepAka".toList⟩ ∧
    ¬nyanku ⟨⟨"pac",.object "Svan",.ac⟩,.ordinary,"SvapAka".toList⟩ ∧
    ¬nyanku ⟨⟨"ruh",.up "vi",.kvip⟩,.ordinary,"vIruG".toList⟩ := by decide

example : nyanku ⟨⟨"mih",.bare,.ac⟩,.cloudName,"meGa".toList⟩ ∧
    ¬nyanku ⟨⟨"mih",.bare,.ac⟩,.otherName,"meGa".toList⟩ ∧
    nyanku ⟨⟨"arh",.bare,.ghan⟩,.price,"arGa".toList⟩ ∧
    nyanku ⟨⟨"arh",.bare,.ghan⟩,.quantityForSale,"arGa".toList⟩ ∧
    ¬nyanku ⟨⟨"arh",.bare,.ghan⟩,.ordinary,"arGa".toList⟩ ∧
    nyanku ⟨⟨"ruh",.nyak,.ac⟩,.ordinary,"nyagroDa".toList⟩ ∧
    nyanku ⟨⟨"ruh",.up "vi",.kvip⟩,.ordinary,"vIruD".toList⟩ := by decide

/-!
## Positive evidence for a Vedic occurrence

These two bahulam prescriptions concern different operations. In
both we ask which *local results* the supplied tradition supports
for a particular occurrence. A source is an identified passage in
a given recension, an ordered sequence of complete words, with an
independent analysis of the verb at the specified index. A key
distinguishes root, inflection (lakāra, person, etc.) and formative
history. Multiple recitations can supply different positive evidence.

A matching passage must exhibit the corresponding sounds. The source
contains neither an edit label nor a call to the rule. We take
independently segmented words at the specified phonological stage,
with external sandhi undone. Where vowel coalescence obscures the
segments, independent resolution is required for the testimony to
count. An empty list of results means no matching evidence at this
site. It makes no negative assertion about an unrecorded passage.
Completeness for the text presumes its complete analyzed evidence.
-/

inductive Path where | unextended | sic | slu
  deriving DecidableEq

structure Address where
  passage : String
  index : Nat
  inflection : String
  deriving DecidableEq

structure Key where
  address : Address
  entry : String
  path : Path
  effectiveEnding : Text
  deriving DecidableEq

structure Citation where
  key : Key
  words : List String

def nuclei (t : Text) := t.filter Batch.B175.vowels.contains

inductive Compare where | vocalism | whole

def view : Compare → Text → Text
  | .vocalism => nuclei
  | .whole => id

def heard (how : Compare) (evidence : List Citation) (k : Key) (expected : Text) :=
  evidence.any fun c =>
    c.key == k && c.words[k.address.index]?.any fun s => view how s.toList == expected

def Witness (how : Compare) (evidence : List Citation) (k : Key) (expected : Text) :=
  ∃ c ∈ evidence, c.key = k ∧
    ∃ w, c.words[k.address.index]? = some w ∧ view how w.toList = expected

theorem heard_iff (how : Compare) (evidence : List Citation) (k : Key) (t : Text) :
    heard how evidence k t = true ↔ Witness how evidence k t := by
  have choice (s : Option String) :
      (s.any fun u => view how u.toList == t) = true ↔
      ∃ w, s = some w ∧ view how w.toList = t := by
    cases s <;> simp
  simp only [heard,Witness,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,choice]

/-- One reading of one token cannot support distinct sound projections. -/
theorem singleReading {how : Compare} {k : Key} {x y : Text} {c : Citation}
    (a : Witness how [c] k x) (b : Witness how [c] k y) : x = y := by
  obtain ⟨u,h,_,s,hx,rfl⟩ := a
  obtain ⟨v,g,_,t,hy,rfl⟩ := b
  simp only [List.mem_singleton] at h g
  subst u v
  rw [hx] at hy
  rw [Option.some.inj hy]

/-!
## 7.3.97  Vedic īṭ after as or sic

The Nyāsa says that vā chandasi would suffice here and that bahulam
also serves a later purpose. The Kāśikā contrasts āḥ with āsīt and cites
examples on each side also for sic. We give the attested readings
at a site, prior to loss of the exposed single consonant and to
independent changes in the preceding stem. We use as 'be' itself
or an aṅga with terminal sic. A former as replaced by bhū and a
sic already subject to luk do not satisfy those analyses. Supply
the currently effective ending, stripped of its it letters.

The diagnostic is the complete vowel sequence of the analyzed word.
The body is the formation through the aṅga with independently known
vocalism, including separate augments such as aṭ or iṭ if present.
We compare at a boundary with vowels still separately resolved. The
ending is just one consonant, so īṭ adds exactly one final long ī to
that sequence. Later loss of t or s and conversion to final visarga do not
affect this comparison. The returned ending still includes its
consonant in both branches. This test isolates īṭ without deciding
whether a different augment occurs in a Vedic prohibition with mā.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.97.htm
* https://www.ashtadhyayi.com/padamanjari/28?scroll=padamanjari-73097
-/

section Ending
open VerbAlternation (Boundary Single single single_iff Adds)

structure Augment where
  b : Boundary
  address : Address
  body : Text
  tradition : List Citation

def Augment.key (q : Augment) : Key :=
  ⟨q.address,q.b.word,if q.b.sic then .sic else .unextended,q.b.a.text⟩

def endingChoices (q : Augment) : List Text :=
  if q.b.vedic && single q.b.a && (q.b.word == "as" || q.b.sic) then
    let choices : List Text := [['I'],[]]
    choices.filterMap fun add =>
      if heard .vocalism q.tradition q.key (nuclei q.body ++ add)
      then some (add ++ q.b.a.text) else none
  else []

def endingRun (q : Augment) := (endingChoices q).contains q.b.out

def VedicEnding (q : Augment) :=
  q.b.vedic = true ∧ Single q.b.a ∧ (q.b.word = "as" ∨ q.b.sic = true) ∧
  ((Witness .vocalism q.tradition q.key (nuclei q.body ++ ['I']) ∧ Adds q.b 'I') ∨
   (Witness .vocalism q.tradition q.key (nuclei q.body) ∧ q.b.out = q.b.a.text))

private theorem ending_iff (q : Augment) : endingRun q = true ↔ VedicEnding q := by
  have h : (q.b.vedic && single q.b.a && (q.b.word == "as" || q.b.sic)) = true ↔
      q.b.vedic = true ∧ Single q.b.a ∧ (q.b.word = "as" ∨ q.b.sic = true) := by
    simp [single_iff,and_assoc]
  unfold endingRun endingChoices
  rw [List.contains_iff_mem]
  split
  · rename_i ok
    obtain ⟨v,e,b⟩ := h.mp ok
    simp only [List.mem_filterMap,List.mem_cons,List.not_mem_nil,or_false,
      or_and_right,exists_or,exists_eq_left,Option.ite_none_right_eq_some,
      Option.some.injEq]
    simp [VedicEnding,Adds,v,e,b,heard_iff,eq_comm (b := q.b.out)]
  · rename_i bad
    simpa only [VedicEnding,List.not_mem_nil, false_iff] using
      (fun x : VedicEnding q => bad (h.mpr ⟨x.1,x.2.1,x.2.2.1⟩))

private def tip : VerbAlternation.Suffix :=
  {cls := .sarva, text := ['t'],marks := [.p],tin := true}

private def wasKey : Key := ⟨⟨"MS 1.5.12",3,"laṅ tip"⟩,"as",.unextended,['t']⟩
private def shortKey : Key := ⟨⟨"Kāśikā salila",5,"laṅ tip"⟩,"as",.unextended,['t']⟩
private def flowKey : Key := ⟨⟨"RV 9.107.9",1,"luṅ tip"⟩,"kzar",.sic,['t']⟩
private def hideKey : Key := ⟨⟨"RV 10.28.4",1,"luṅ tip"⟩,"tsar",.sic,['t']⟩
private def fearKey : Key := ⟨⟨"Kāśikā putraka",0,"luṅ sip"⟩,"BI",.sic,['s']⟩

private def sayings : List Citation :=
  [⟨wasKey,["ahar","vAva","tarhi","AsIt","na","rAtriH"]⟩,
   ⟨shortKey,["ApaH","eva","idam","salilam","sarvam","AH"]⟩,
   ⟨flowKey,["goBiH","akzAH"]⟩,⟨hideKey,["pratyaYcam","atsAH"]⟩,
   ⟨fearKey,["aBEzIH","mA","putraka"]⟩]

private def was : Augment :=
  ⟨{word := "as",vedic := true,a := tip,out := ['I','t']},wasKey.address,"As".toList,sayings⟩
private def shortWas : Augment :=
  {was with address := shortKey.address, b := {was.b with out := ['t']}}
private def fear : Augment :=
  ⟨{word := "BI",vedic := true,sic := true,a := {tip with text := ['s']},out := ['I','s']},
    fearKey.address,"aBEz".toList,sayings⟩

-- coverage: 7.3.97 | exactVedicEnding | In a Vedic passage after as or terminal sic give the supported īṭ or unaugmented realization of a one-consonant sārvadhātuka.
-- reading: 7.3.97 | exactVedicEnding | Kāśikā and Nyāsa on the two attested treatments under bahulam, identified by the additional final long ī at the resolved vowel boundary | Current root or sic history, register, suffix, address, independent stem vocalism and aligned text witnesses, proposed ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.97.htm
theorem exactVedicEnding : RuleExact "7.3.97" endingRun VedicEnding := by
  refine ⟨ending_iff,⟨was,by decide⟩,⟨{was with address := shortKey.address},by decide⟩⟩

/-- The evidence distinguishes augmentation from its absence even if
other consonants in the word have disappeared. -/
theorem distinctVowels (q : Augment) (c : Citation)
    (a : Witness .vocalism [c] q.key (nuclei q.body ++ ['I'])) :
    ¬ Witness .vocalism [c] q.key (nuclei q.body) := by
  intro b
  have e := congrArg List.length (singleReading a b)
  simp at e

/-- Even matching vocalism cannot extend this rule to a former as
replaced by bhū after sic has undergone luk. -/
theorem pastAs (q : Augment) (h : q.b.word = "BU") (lost : q.b.sic = false) :
    endingChoices q = [] := by
  simp [endingChoices,h,lost]

example : endingChoices was = [['I','t']] ∧ endingChoices shortWas = [['t']] ∧
    endingChoices fear = [['I','s']] ∧
    endingChoices {shortWas with
      address := flowKey.address,body := "akzArs".toList,
      b := {shortWas.b with word := "kzar",sic := true}} = [['t']] ∧
    endingChoices {shortWas with
      address := hideKey.address,body := "atsArs".toList,
      b := {shortWas.b with word := "tsar",sic := true}} = [['t']] := by decide

example : endingChoices {was with tradition := []} = [] ∧
    endingChoices {was with b := {was.b with vedic := false}} = [] ∧
    endingChoices {was with b := {was.b with a := {tip with text := ['t','i']}}} = [] ∧
    endingChoices {was with b := {was.b with a := {tip with text := ['i']}}} = [] ∧
    endingChoices {fear with b := {fear.b with sic := false}} = [] ∧
    endingChoices {was with b := {was.b with a := {tip with cls := .ardha}}} = [] := by decide

end Ending

/-!
## 7.4.78  The vowel of the abhyāsa in ślu

The domain is ślu itself, including Vedic ślu of śap in roots
outside juhotyādi. We do not carry a three-root count into this
rule. Take the abhyāsa already reduced to its onset and one vowel,
after any liquid-vowel adjustment. This is the same stage as in
RepeatedBase at 7.4.76–77. Test the entire copy with short i in the
vowel position, or with its earlier vowel undisturbed, against the
whole recorded word. These alternatives are local spellings. If the
old vowel is itself i there is only one spelling.

The flanks include the preceding material, independently analyzed
following base and ending. They are synchronized with the testimony.
The following base may already show consonant changes, e.g. ṣṭ in
vivaṣṭi across the base-ending boundary, or an independently resolved
junction can be used throughout. The comparison uses SLP1 after
encoding the B126 phones. The test suite follows the Puṣpā readings,
including jigharti and the two unaltered formations with jan and dhan.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.78.htm
-/

section Repetition
open Batch.B126 (Form Phone)
open RepeatedBase (Copy)

def encode : Phone → Char
  | .p x => Batch.B175.code x
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

structure Slu where
  copy : Copy
  vedic : Bool
  address : Address
  before : Text
  ending : Text
  tradition : List Citation

def Slu.key (q : Slu) : Key := ⟨q.address,q.copy.root,.slu,q.ending⟩

def Slu.word (q : Slu) (new : Form) :=
  q.before ++ (new ++ q.copy.base).map encode ++ q.ending

def observedCopy (q : Slu) (new : Form) :=
  Witness .whole q.tradition q.key
    (q.before ++ new.map encode ++ q.copy.base.map encode ++ q.ending)

def alternates (changed original : Form) :=
  if changed == original then [original] else [changed,original]

def copies (q : Slu) : List Form :=
  let initial := q.copy.form.dropLast
  if q.vedic && q.copy.trigger == .slu && initial.all Phone.hal &&
      q.copy.form.getLast?.any Phone.vowel then
    (alternates (initial ++ [.p .i]) q.copy.form).filter fun variant =>
      heard .whole q.tradition q.key (q.word variant)
  else []

def copyRun (q : Slu) := (copies q).contains q.copy.out

def Spelling (c : Copy) :=
  ∃ start old, c.form = start ++ [old] ∧ (∀ x ∈ start, Phone.hal x = true) ∧
    old.vowel = true ∧ (c.out = start ++ [.p .i] ∨ c.out = start ++ [old])

def VedicCopy (q : Slu) :=
  q.vedic = true ∧ q.copy.trigger = .slu ∧ Spelling q.copy ∧
    observedCopy q q.copy.out

private theorem spelling_iff (c : Copy) :
    (c.form.dropLast.all Phone.hal = true ∧ c.form.getLast?.any Phone.vowel = true ∧
      (c.out = c.form.dropLast ++ [.p .i] ∨ c.out = c.form)) ↔ Spelling c := by
  have h (o : Option Phone) :
      o.any Phone.vowel = true ↔ ∃ x, o = some x ∧ x.vowel = true := by
    cases o <;> simp
  rw [h,List.all_eq_true]
  simp only [Spelling,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨hh,⟨x,⟨xs,hx⟩,hv⟩,ha⟩
    rw [hx] at hh ha
    exact ⟨xs,x,hx,by simpa using hh,hv,by simpa using ha⟩
  · rintro ⟨xs,x,hx,hh,hv,ho⟩
    rw [hx]
    exact ⟨by simpa using hh,⟨x,⟨xs,rfl⟩,hv⟩,by simpa using ho⟩

private theorem copy_iff (q : Slu) : copyRun q = true ↔ VedicCopy q := by
  have alt (x y z : Form) : z ∈ alternates x y ↔ z = x ∨ z = y := by
    by_cases e : x = y <;> simp [alternates,e]
  have h (b : Bool) (xs : List Form) :
      q.copy.out ∈ (if b then xs else []) ↔ b = true ∧ q.copy.out ∈ xs := by
    cases b <;> simp
  simp only [copyRun,copies,List.contains_iff_mem,h,Bool.and_eq_true,beq_iff_eq,
    List.mem_filter,alt,heard_iff]
  rw [VedicCopy,← spelling_iff]
  simp [Slu.word,observedCopy,and_assoc,List.append_assoc,heard_iff,alt]

private def song (id : String) (index : Nat) (r tail : String) : Key :=
  ⟨⟨id,index,"3sg active"⟩,r,.slu,tail.toList⟩

private def want := song "RV 7.16.11" 1 "vaś" "wi"
private def speak := song "RV 9.97.7" 1 "vac" "ti"
private def join := song "RV 1.38.8" 3 "sac" "ti"
private def sprinkle := song "Kāśikā soma" 0 "ghṛ" "ti"
private def give := song "Kāśikā brūyāt" 0 "dā" "ti"
private def beget := song "MS 1.9.1" 0 "jan" "at"
private def bear := song "RV 10.73.1" 3 "dhan" "at"

private def lines : List Citation :=
  [⟨want,["pUrRAm","vivazwi"]⟩,⟨speak,["janimA","vivakti"]⟩,
   ⟨join,["vatsam","na","mAtA","sizakti"]⟩,⟨sprinkle,["jiGarti","somam"]⟩,
   ⟨give,["dadAti","iti","evam","brUyAt"]⟩,⟨beget,["jajanat","indram"]⟩,
   ⟨bear,["mAtA","yat","vIram","daDanat","DanizWA"]⟩]

private def verse (k : Key) (onset : Sound) (body : Form) (vowel : Sound) : Slu :=
  ⟨{trigger := .slu,root := k.entry,form := [.p onset,.p .a],base := body,out := [.p onset,.p vowel]},
   true,k.address,[],k.effectiveEnding,lines⟩

private def vivakti := verse speak .v [.p .v,.p .a,.p .k] .i
private def dadati := verse give .d [.p .d,.aa] .a

-- coverage: 7.4.78 | exactVedicCopy | At Vedic ślu compute the attested abhyāsa with short i or its original vowel by comparing the complete aligned word.
-- reading: 7.4.78 | exactVedicCopy | Puṣpā Kāśikā on Vedic distribution within ślu, with the Nyāsa's root identifications and positive evidence for both treatments | Register, effective ślu history, reduced copy, independently aligned word flanks, occurrence, root, inflection, segmented testimony and proposed copy | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactVedicCopy : RuleExact "7.4.78" copyRun VedicCopy := by
  refine ⟨copy_iff,⟨vivakti,by decide⟩,?_⟩
  exact ⟨{dadati with copy := {dadati.copy with out := [.p .d,.p .i]}},by decide⟩

/-- Matching one full word with fixed flanks determines the phonetic
copy even when the surrounding base has already changed. -/
theorem oneSpelling (q : Slu) (c : Citation) {x y : Form}
    (a : observedCopy {q with tradition := [c]} x)
    (b : observedCopy {q with tradition := [c]} y) : x.map encode = y.map encode := by
  have h := singleReading a b
  simpa using h

theorem citedCopies :
    copyRun (verse want .v [.p .v,.p .a,.p .«ṣ»] .i) ∧
    copyRun vivakti ∧ copyRun (verse join .s [.p .«ṣ»,.p .a,.p .k] .i) ∧
    copyRun (verse sprinkle .j [.p .gh,.p .a,.p .r] .i) ∧ copyRun dadati ∧
    copyRun (verse beget .j [.p .j,.p .a,.p .n] .a) ∧
    copyRun (verse bear .d [.p .dh,.p .a,.p .n] .a) := by decide

example : copies {vivakti with vedic := false} = [] ∧
    copies {vivakti with copy := {vivakti.copy with trigger := .lit}} = [] ∧
    copies {vivakti with copy := {vivakti.copy with root := "vaś"}} = [] ∧
    copies {vivakti with tradition := []} = [] ∧
    copies {vivakti with address := {speak.address with index := 0}} = [] ∧
    copies {vivakti with before := ['a']} = [] ∧
    ¬copyRun {vivakti with copy := {vivakti.copy with out := [.p .v,.ii]}} ∧
    ¬copyRun {vivakti with copy := {vivakti.copy with out := [.p .v,.p .a]}} := by decide

end Repetition
end Panini.Certified.VelarClass
