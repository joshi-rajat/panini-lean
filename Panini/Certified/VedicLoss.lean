import Panini.RuleExact
import Panini.Certified.Declension
import Panini.Certified.LexicalChanges
import Panini.Batch.B123

/-!
# Three Vedic distributions with bahulam

These are **positive usage judgments** on the Kāśikā's reading. At a
Vedic locus we construct both candidates, including the untouched one
illustrated by na ca bhavati, and compare each to textual evidence.
No blanket optionality follows from the mere presence of a Vedic tag.
An empty list reports no licensed reading on this evidence. It is not
a grammatical prohibition. Two different witnesses can support two
traditions at the same locus. No priority over other rules is inferred.

The external input is an independently analysed and aligned set of
citations. Each supplies a whole, unaccented word in lower-case IAST,
its neighbours, lexical and morphological identification and locus.
Agreement is required in *all* of these. The analysis names no local
decision. In particular there is no annotation saying that a segment
was lost, preserved or vocalized. In general compare texts normalized
to this boundary, abstracting from independent operations such as
later sandhi. We also give concrete forward projections to compare
with the cited words directly. The convention must be common to
both candidates. It never changes the local output. The completeness
of the textual evidence at a locus is external, not a claim about
the contents of a particular Vedic corpus.

Numbering follows the sūtra text in the pinned table and the Kāśikā.
Some numbers internal to the Nyāsa pages differ from the headings.
-/

namespace Panini.Certified.VedicLoss

open Batch
abbrev Form := List Char

structure Citation (K : Type) where
  locus : String
  analysis : K
  before : List String
  word : String
  after : List String
  deriving DecidableEq

structure Window (K : Type) where
  register : B161.Register
  locus : String
  before : List String
  after : List String
  readings : List (Citation K)

variable {K V : Type}

def Cited (w : Window K) (k : K) (t : Form) : Prop :=
  ∃ r ∈ w.readings, r.locus = w.locus ∧ r.analysis = k ∧
    r.before = w.before ∧ r.word.data = t ∧ r.after = w.after

def seen [DecidableEq K] (w : Window K) (k : K) (t : Form) : Bool :=
  w.readings.contains ⟨w.locus,k,w.before,⟨t⟩,w.after⟩

theorem seen_iff [DecidableEq K] (w : Window K) (k : K) (t : Form) :
    seen w k t = true ↔ Cited w k t := by
  simp only [seen, List.contains_iff_mem]
  constructor
  · exact fun h => ⟨_,h,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨l,a,b,⟨f⟩,r⟩,m,hl,ha,hb,hf,hr⟩
    simp only at hl ha hb hf hr
    subst l a b f r
    exact m

def select [DecidableEq K] (w : Window K) (k : K) (eligible : Bool)
    (printWord : V → Form) (change keep : V) : List V :=
  if w.register == .vedic && eligible then
    [change,keep].filter fun v => seen w k (printWord v)
  else []

theorem approved [DecidableEq K] [BEq V] [LawfulBEq V] (w : Window K) (k : K) (ok : Bool)
    (p : V → Form) (x y v : V) :
    (select w k ok p x y).contains v = true ↔
    w.register = .vedic ∧ ok = true ∧ (v = x ∨ v = y) ∧ Cited w k (p v) := by
  rw [List.contains_iff_mem]
  unfold select
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [h.1,h.2, List.mem_filter, seen_iff]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [← and_assoc,h]

theorem noWitness [DecidableEq K] (w : Window K) (k : K) (ok : Bool)
    (p : V → Form) (x y : V) (h : w.readings = []) :
    select w k ok p x y = [] := by
  simp [select,seen,h]

/-!
## Hveñ

Hvaḥ continues here without the earlier doubling restriction. The
lexeme hveñ has two possible live shapes. We compute the shape with
6.1.45 using the effective affix after independently decided loss.
The Kāśikā on आदेच उपदेशेऽशिति exempts an *initial* ś-it. Compare the
Bālamanoramā under ह्वः संप्रसारणम् on the prior ā substitution.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.32.htm

The output is **before** 6.1.108. The live vowel survives the change
of v to u. For huve the Kāśikā at बहुलं छन्दसि takes śap-luk
(2.4.73), then saṃprasāraṇa and uvaṅ. The intermediate h-u-ā
before contraction is explicit in the siddhi of huve under this
heading in Pāṇinīya Aṣṭādhyāyī Pravacanam, part 5
https://jainqq.org/booktext/Paniniya_Ashtadhyayi_Pravachanam_Part_05/003300
In hvayāmi the retained śap leaves e and the glide itself remains.
These present-tense examples impose no tense or voice restriction.
-/

structure Invocation where
  root : String
  following : Option LexicalChanges.Suffix
  morphology : List String
  pre : Form
  post : Form
  deriving DecidableEq

def hveSite (a : Invocation) : LexicalChanges.FinalSite :=
  ⟨.upadesaRoot,[.con .h,.con .v],.vow .e,a.following,[.con .h,.con .v,.vow .aa]⟩

def liveHve (a : Invocation) : Form :=
  if LexicalChanges.lexA (hveSite a) then "hvā".data else "hve".data

def InitialSh (a : Invocation) :=
  ∃ s, a.following = some s ∧ s.initialIt = some .sh

theorem priorA (a : Invocation) :
    LexicalChanges.lexA (hveSite a) = true ↔ ¬ InitialSh a := by
  rw [LexicalChanges.exactFinalA.iff_spec]
  simp [LexicalChanges.FinalA,LexicalChanges.Ec,hveSite,InitialSh]

inductive Comparison where
  | normalized | joinedPresent
  deriving DecidableEq

/-- The present comparison is for the two illustrated environments.
The suffix side is exposed as e or āmi. For comparison only we
project contraction followed by uvaṅ, e → ay, and the ordinary
ā + e → ai junction (6.1.88) on the competing unvocalized path.
Elsewhere compare words normalized to this stage. -/
def callText (a : Invocation) (mode : Comparison) (root : Form) : Form :=
  a.pre ++
    (if mode == .joinedPresent && (a.post == "e".data || a.post == "āmi".data) then
      match root.reverse with
      | 'e' :: 'u' :: rest | 'ā' :: 'u' :: rest => rest.reverse ++ ['u','v'] ++ a.post
      | 'e' :: rest => rest.reverse ++ ['a','y'] ++ a.post
      | 'ā' :: rest => if a.post == "e".data then rest.reverse ++ ['a','i']
                       else root ++ a.post
      | _ => root ++ a.post
    else root ++ a.post)

structure Call where
  frame : Window Invocation
  verb : Invocation
  mode : Comparison
  proposedRoot : Form

/-- Replace only the glide before the current final vowel, using
the shared saṃprasāraṇa table. -/
def replaceGlide (root : Form) : Form :=
  match root.reverse, B123.glideVowel .v with
  | vowel :: 'v' :: start, some .u => start.reverse ++ ['u',vowel]
  | _, _ => root

def calls (q : Call) :=
  let root := liveHve q.verb
  select q.frame q.verb (q.verb.root == "hveñ")
    (callText q.verb q.mode) (replaceGlide root) root

def call (q : Call) := (calls q).contains q.proposedRoot

def Calling (q : Call) : Prop :=
  q.frame.register = .vedic ∧ q.verb.root = "hveñ" ∧
    ((InitialSh q.verb ∧ (q.proposedRoot = ['h','u','e'] ∨ q.proposedRoot = ['h','v','e'])) ∨
     (¬ InitialSh q.verb ∧ (q.proposedRoot = ['h','u','ā'] ∨ q.proposedRoot = ['h','v','ā']))) ∧
    Cited q.frame q.verb (callText q.verb q.mode q.proposedRoot)

def middle : Invocation :=
  ⟨"hveñ",some ⟨.other,none,[.tt]⟩,["laṭ","śap-luk","ātmanepada","uttama","eka"],[],"e".data⟩
def active : Invocation :=
  ⟨"hveñ",some ⟨.other,some .sh,[.p]⟩,["laṭ","śap","parasmaipada","uttama","eka"],[],"āmi".data⟩
def hymns : List (Citation Invocation) := [
  ⟨"Kāśikā 6.1.34 a",middle,["indrāgnī"],"huve",[]⟩,
  ⟨"Kāśikā 6.1.34 b",middle,["devīṃ","sarasvatīṃ"],"huve",[]⟩,
  ⟨"Kāśikā 6.1.34 c",active,[],"hvayāmi",["marutaḥ","śivān"]⟩]

def indra : Call :=
  ⟨⟨.vedic,"Kāśikā 6.1.34 a",["indrāgnī"],[],hymns⟩,middle,.joinedPresent,"huā".data⟩
def maruts : Call :=
  ⟨⟨.vedic,"Kāśikā 6.1.34 c",[],["marutaḥ","śivān"],hymns⟩,active,.joinedPresent,"hve".data⟩

-- coverage: 6.1.34 | exactVedicCall | Vedic hveñ has v → u or retention according to the locus, preserving the e of hve or ā of hvā before contraction.
-- reading: 6.1.34 | exactVedicCall | Kāśikā on bahulam for hvayati with prior 6.1.45, giving huā on the huve path and retained hve in hvayāmi independently of doubling. | Root identity, effective following affix with marker positions, morphology and flanking sounds, register, locus and aligned textual readings under a common spelling convention, proposed root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVedicCall : RuleExact "6.1.34" call Calling := by
  refine ⟨?_,⟨indra,by decide⟩,⟨{indra with proposedRoot := "hue".data},by decide⟩⟩
  intro q
  unfold call calls Calling
  dsimp only
  rw [approved,beq_iff_eq]
  by_cases h : InitialSh q.verb <;> simp [liveHve,priorA,h,replaceGlide,B123.glideVowel]

theorem invocations :
    calls indra = ["huā".data] ∧ calls maruts = ["hve".data] ∧
    calls {indra with verb := active} = [] ∧
    calls {indra with frame.register := .ordinary} = [] ∧
    calls {indra with frame.before := ["devīṃ","sarasvatīṃ"]} = [] ∧
    calls {indra with frame := {indra.frame with
      locus := "Kāśikā 6.1.34 b", before := ["devīṃ","sarasvatīṃ"]}} = ["huā".data] := by decide

/-- The live vowel cannot be inferred from the surface huve alone.
Even though both putative contractions give the same spelling, only
the one consistent with the effective suffix is admissible. -/
theorem glideControls :
    liveHve middle = "hvā".data ∧ liveHve active = "hve".data ∧
    liveHve {active with following := none} = "hvā".data ∧
    liveHve {active with following := some ⟨.other,none,[.sh]⟩} = "hvā".data ∧
    replaceGlide (liveHve active) = "hue".data ∧
    replaceGlide (liveHve middle) = "huā".data ∧
    callText middle .joinedPresent "huā".data = "huve".data ∧
    callText middle .joinedPresent "hue".data = "huve".data ∧
    callText middle .joinedPresent "hvā".data = "hvai".data ∧
    callText active .joinedPresent "hve".data = "hvayāmi".data ∧
    call {indra with proposedRoot := "hue".data} = false ∧
    call {indra with proposedRoot := "hu".data} = false ∧
    call {indra with proposedRoot := "hvā".data} = false ∧
    call {maruts with proposedRoot := "hue".data} = false ∧
    call {maruts with proposedRoot := "hvā".data} = false := by decide

/-!
## The short substitute śi

The Nyāsa at the heading शेश्छन्दसि बहुलम् identifies the substitute
of 7.1.20. We check its derivation at a live direct plural slot using
the prior certified operation. A homophonous final vowel and the long
pronominal śī of 7.1.17 do not supply this affix. There is no restriction
to a particular final sound. Loss leaves the identity of the affix
available to subsequent rules by pratyayalakṣaṇa.

On the examples the Nyāsa explicitly supplies num (7.1.72), length
(6.4.8) and final n-loss (8.2.7). The optional comparison convention
for ordinary short-a stems applies those further effects to both
readings before comparing the word, with the place of surviving n
from the independent ṇatva analysis. Elsewhere one can always compare
normalized words at the local stage. Neither convention infers the
case from a surface ending shared by two slots.
-/

open B161 (Case Count Sup source)
open Declension (Gender)

structure Nominal where
  lemma : String
  stem : Form
  kind : Declension.Class
  gender : Gender
  c : Case
  n : Count
  deriving DecidableEq

/-- The current affix and its source survive in the derivational history.
The residue is the actual segment string after this operation. -/
structure Word where
  stem : Form
  original : Sup
  affix : Form
  residue : Form
  deriving DecidableEq

def Word.lopa (v : Word) : Word := {v with residue := []}

inductive Place where
  | dental | retroflex
  deriving DecidableEq

inductive NounSpelling where
  | normalized | ordinaryA (place : Place)

def nounText (mode : NounSpelling) (v : Word) : Form :=
  match mode, v.stem.reverse with
  | .ordinaryA place, 'a' :: rest =>
    let nasal := if place == .retroflex then 'ṇ' else 'n'
    let tail := if v.residue.isEmpty then [] else nasal :: v.residue
    rest.reverse ++ 'ā' :: tail
  | _, _ => v.stem ++ v.residue

structure Neuter where
  frame : Window Nominal
  noun : Nominal
  live : B160.Ending
  mode : NounSpelling
  proposed : Word

def upstream (q : Neuter) : Declension.Request Declension.Plural :=
  ⟨⟨q.noun.stem,q.noun.kind,q.noun.gender⟩,q.noun.c,q.noun.n,q.live⟩

def plurals (q : Neuter) :=
  let a := q.noun
  let s : Word := ⟨a.stem,source a.c a.n,"śi".data,"śi".data.tail⟩
  select q.frame a (Declension.run (.both .pl) Declension.neuterPlural (upstream q))
    (nounText q.mode) s.lopa s

def plural (q : Neuter) := (plurals q).contains q.proposed

def OfShi (q : Neuter) : Prop :=
  q.frame.register = .vedic ∧
    (((q.noun.c = .nom ∨ q.noun.c = .acc) ∧ q.noun.n = .pl) ∧
      q.noun.gender = .neuter ∧ ¬Declension.SixClass (upstream q).host ∧
      q.live = .replace "śi") ∧
    q.proposed.stem = q.noun.stem ∧ q.proposed.original = source q.noun.c q.noun.n ∧
    q.proposed.affix = ['ś','i'] ∧ (q.proposed.residue = [] ∨ q.proposed.residue = ['i']) ∧
    Cited q.frame q.noun (nounText q.mode q.proposed)

private theorem word_iff (v : Word) (stem a r : Form) (s : Sup) :
    (v = (Word.mk stem s a r).lopa ∨ v = ⟨stem,s,a,r⟩) ↔
      v.stem = stem ∧ v.original = s ∧ v.affix = a ∧
        (v.residue = [] ∨ v.residue = r) := by
  cases v
  simp [Word.lopa, and_or_left]

def field (c : Case) : Nominal := ⟨"kṣetra","kṣetra".data,.other,.neuter,c,.pl⟩
def forest (c : Case) : Nominal := ⟨"vana","vana".data,.other,.neuter,c,.pl⟩

/-- The detached illustrations admit either direct case analysis. -/
def neuterExamples (c : Case) : List (Citation Nominal) := [
  ⟨"Kāśikā 6.1.70 a",field c,["yā"],"kṣetrā",[]⟩,
  ⟨"Kāśikā 6.1.70 b",forest c,["yā"],"vanā",[]⟩,
  ⟨"Kāśikā 6.1.70 c",field c,["yāni"],"kṣetrāṇi",[]⟩,
  ⟨"Kāśikā 6.1.70 d",forest c,["yāni"],"vanāni",[]⟩]

def shortField : Neuter :=
  ⟨⟨.vedic,"Kāśikā 6.1.70 a",["yā"],[],neuterExamples .nom⟩,
   field .nom,.replace "śi",.ordinaryA .retroflex,⟨"kṣetra".data,.jas,"śi".data,[]⟩⟩

def fullForest : Neuter :=
  ⟨⟨.vedic,"Kāśikā 6.1.70 d",["yāni"],[],neuterExamples .acc⟩,
   forest .acc,.replace "śi",.ordinaryA .dental,⟨"vana".data,.shas,"śi".data,['i']⟩⟩

-- coverage: 6.1.70 | exactShortShi | Vedic loss or preservation of the short śi substituting for jas or śas, retaining affix history and requiring textual support for the proposed realization.
-- reading: 6.1.70 | exactShortShi | Kāśikā and Nyāsa on the short substitute of 7.1.20, including neuter plural forms with num and length after loss. | Live slot and replacement, stem, class and gender, register and aligned word evidence, proposed form with history. Later phonology is normalized or projected independently. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.70.htm
theorem exactShortShi : RuleExact "6.1.70" plural OfShi := by
  refine ⟨?_,⟨shortField,by decide⟩,⟨{shortField with live := .replace "śī"},by decide⟩⟩
  intro q
  unfold plural plurals OfShi
  dsimp only
  rw [approved, Declension.shortShi.iff_spec,word_iff]
  simp only [Declension.shortShiSpec,Declension.Slot,and_assoc]
  rfl

theorem shortAndLong :
    plurals shortField = [shortField.proposed] ∧ plurals fullForest = [fullForest.proposed] ∧
    plurals {shortField with frame := {shortField.frame with
        locus := "Kāśikā 6.1.70 c",before := ["yāni"]}} =
      [⟨"kṣetra".data,.jas,"śi".data,['i']⟩] ∧
    plurals {fullForest with frame := {fullForest.frame with
        locus := "Kāśikā 6.1.70 b",before := ["yā"]}} =
      [⟨"vana".data,.shas,"śi".data,[]⟩] ∧
    plurals {fullForest with live := .luk} = [] ∧
    plural {shortField with proposed.affix := []} = false := by decide

/-!
## Syaḥ

Under स्यश्छन्दसि बहुलम् the Nyāsa takes syaḥ as quoting the nominative
singular of tyad (prathamā, ekavacana). The same s is at stake as
in the preceding rule. The Padamañjarī on 6.1.132 distinguishes
this su from the locative plural and relates it to the bearer of
the number it denotes. We check that link even when earlier compound
material precedes the current pronoun. We take hal, su-lopa and the
saṃhitā domain, with no fresh k or nañ test. The current pronoun
must itself be sya. This excludes syaka and the differently shaped
feminine and neuter forms.
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/षष्ठोऽध्यायः/प्रथमः_पादः

In lower-case normalized IAST the initial grapheme suffices for hal,
since an aspirated stop and its plain counterpart start with the
same letter. A gap, vowel, empty word, anusvāra or visarga is not
such a consonant. No word is skipped when testing adjacency.
-/

def onset (xs : List String) : Option Char :=
  xs.head?.bind fun w => w.data.head?

def hal (xs : List String) : Bool :=
  (onset xs).any (("kgṅcjñṭḍṇtdnpbm".data ++ "yrlv".data ++ "śṣsh".data).contains ·)

def Follows (xs : List String) :=
  ∃ w ws c cs, xs = w :: ws ∧ w.data = c :: cs ∧
    (c ∈ "kgṅcjñṭḍṇtdnpbm".data ∨ c ∈ "yrlv".data ∨ c ∈ "śṣsh".data)

theorem hal_iff (xs : List String) : hal xs = true ↔ Follows xs := by
  cases xs with
  | nil => simp [hal,onset,Follows]
  | cons w ws =>
    rcases w with ⟨cs⟩
    cases cs <;> simp only [hal,onset,Follows,List.head?_cons,List.head?_nil,Option.bind_some,
      Option.any_none,Option.any_some,List.contains_iff_mem,List.mem_append,or_assoc] <;>
        simp [or_assoc]

structure Reference where
  lemma : String
  pre : Form
  stem : Form
  owner : Nat
  numberOf : Nat
  c : Case
  n : Count
  deriving DecidableEq

inductive PronounSpelling where
  | normalized | withRu
  deriving DecidableEq

/-- For the retained -as before a voiced consonant this comparison
also supports the downstream -o spelling, e.g. syo nipatet.
Elsewhere -s is kept in normalized spelling. -/
def syaText (xs : List String) (mode : PronounSpelling) (v : Word) : Form :=
  if mode == .withRu && (onset xs).any ("gṅjñḍṇdnbmyrlvh".data.contains ·) &&
      v.residue == ['s'] && v.stem.getLast? == some 'a' then
    v.stem.dropLast ++ ['o']
  else v.stem ++ v.residue

structure Junction where
  frame : Window Reference
  pronoun : Reference
  connected : Bool
  live : Sup
  exponent : Form
  mode : PronounSpelling
  proposed : Word

def junctures (q : Junction) :=
  let a := q.pronoun
  let s : Word := ⟨a.pre ++ a.stem,source a.c a.n,"su".data,q.exponent⟩
  select q.frame a
    (q.connected && hal q.frame.after && a.lemma == "tyad" && a.stem == "sya".data &&
     a.owner == a.numberOf && s.original == .su && q.live == .su && q.exponent == ['s'])
    (syaText q.frame.after q.mode) s.lopa s

def junction (q : Junction) := (junctures q).contains q.proposed

def OfSya (q : Junction) : Prop :=
  q.frame.register = .vedic ∧ q.connected = true ∧ Follows q.frame.after ∧
    q.pronoun.lemma = "tyad" ∧ q.pronoun.stem = "sya".data ∧
    q.pronoun.owner = q.pronoun.numberOf ∧ q.pronoun.c = .nom ∧ q.pronoun.n = .sg ∧
    q.live = .su ∧ q.exponent = ['s'] ∧
    q.proposed.stem = q.pronoun.pre ++ "sya".data ∧
    q.proposed.original = .su ∧ q.proposed.affix = ['s','u'] ∧
    (q.proposed.residue = [] ∨ q.proposed.residue = ['s']) ∧
    Cited q.frame q.pronoun (syaText q.frame.after q.mode q.proposed)

theorem firstSingular (c : Case) (n : Count) :
    source c n = .su ↔ c = .nom ∧ n = .sg := by cases c <;> cases n <;> decide

def thatOne : Reference := ⟨"tyad",[],"sya".data,1,1,.nom,.sg⟩

/-- The Puṣpā edition of the Kāśikā identifies the first two loci.
The neighbours here are the commentary's excerpt, including its
pause form somaḥ at the end of the quotation.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://vmlt.in/rigveda/04/040
https://vedshala.org/hi/rigveda/9/97/46 -/
def verses : List (Citation Reference) := [
  ⟨"RV 4.40.4",thatOne,["uta"],"sya",["vājī"]⟩,
  ⟨"RV 9.97.46",thatOne,["eṣa"],"sya",["te","pavata","indra","somaḥ"]⟩,
  ⟨"Kāśikā 6.1.133 c",thatOne,["yatra"],"syo",["nipatet"]⟩]

def horse : Junction :=
  ⟨⟨.vedic,"RV 4.40.4",["uta"],["vājī"],verses⟩,thatOne,true,.su,['s'],.withRu,
    ⟨"sya".data,.su,"su".data,[]⟩⟩

def fall : Junction :=
  ⟨⟨.vedic,"Kāśikā 6.1.133 c",["yatra"],["nipatet"],verses⟩,thatOne,true,.su,['s'],.withRu,
    ⟨"sya".data,.su,"su".data,['s']⟩⟩

-- coverage: 6.1.133 | exactSya | In Vedic saṃhitā before a consonant delete or keep s of singular nominative su attached to sya of tyad according to the reading.
-- reading: 6.1.133 | exactSya | Kāśikā with Nyāsa on syaḥ as a citation of tyad in the nominative singular. The sustained s can be observed in syo before n. | Pronoun identity and sounds, number bearer, case, count, live affix and segment, contact, register, neighbouring words and textual evidence, proposed word. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.133.htm
theorem exactSya : RuleExact "6.1.133" junction OfSya := by
  refine ⟨?_,⟨horse,by decide⟩,⟨{horse with connected := false},by decide⟩⟩
  intro q
  unfold junction junctures OfSya
  dsimp only
  rw [approved,word_iff]
  simp only [Bool.and_eq_true,beq_iff_eq,firstSingular,hal_iff,and_assoc]
  by_cases h : q.pronoun.stem = "sya".data
  · by_cases e : q.exponent = ['s']
    · by_cases s : source q.pronoun.c q.pronoun.n = .su
      · rw [h,e,s]
      · rw [firstSingular] at s
        simp [h,e,← and_assoc,s]
    · simp [e]
  · simp [h]

theorem syaReadings :
    junctures horse = [horse.proposed] ∧ junctures fall = [fall.proposed] ∧
    junctures {horse with frame := ⟨.vedic,"RV 9.97.46",["eṣa"],
      ["te","pavata","indra","somaḥ"],verses⟩} = [horse.proposed] ∧
    junctures {horse with live := .sup} = [] ∧
    junctures {horse with exponent := []} = [] ∧
    junctures {fall with frame.register := .ordinary} = [] ∧
    hal ["atra","vājī"] = false ∧ hal ["","nipatet"] = false ∧
    hal ["khalu"] = true := by decide

/-!
## Discrimination

No single token can justify both alternatives, even under the
joined comparison conventions. In particular, a single reading
which fails to support loss cannot automatically be counted as
evidence for retention.
-/

theorem twoWords [DecidableEq K] [BEq V] [LawfulBEq V] (w : Window K) (k : K) (ok : Bool)
    (p : V → Form) (x y : V) (d : p x ≠ p y)
    (first : (select w k ok p x y).contains x = true)
    (second : (select w k ok p x y).contains y = true) :
    ∃ a ∈ w.readings, ∃ b ∈ w.readings, a.word ≠ b.word := by
  rw [approved] at first second
  obtain ⟨a,ha,_,_,_,ea,_⟩ := first.2.2.2
  obtain ⟨b,hb,_,_,_,eb,_⟩ := second.2.2.2
  exact ⟨a,ha,b,hb,fun h => d (ea.symm.trans ((congrArg String.data h).trans eb))⟩

theorem callDistinct (a : Invocation) (m : Comparison) :
    callText a m ['h','u','e'] ≠ callText a m ['h','v','e'] := by
  unfold callText
  split <;> simp

theorem aDistinct (a : Invocation) (m : Comparison) :
    callText a m ['h','u','ā'] ≠ callText a m ['h','v','ā'] := by
  unfold callText
  split <;> simp
  split <;> simp

theorem liveDistinct (a : Invocation) (m : Comparison) :
    callText a m (replaceGlide (liveHve a)) ≠ callText a m (liveHve a) := by
  unfold liveHve
  split
  · exact aDistinct a m
  · exact callDistinct a m

theorem pluralDistinct (m : NounSpelling) (t : Form) (s : Sup) :
    nounText m ⟨t,s,"śi".data,[]⟩ ≠ nounText m ⟨t,s,"śi".data,['i']⟩ := by
  cases m with
  | normalized => simp [nounText]
  | ordinaryA p =>
    simp only [nounText]
    split <;> simp

theorem syaDistinct (xs : List String) (m : PronounSpelling) (pre : Form) :
    syaText xs m ⟨pre ++ "sya".data,.su,"su".data,[]⟩ ≠
    syaText xs m ⟨pre ++ "sya".data,.su,"su".data,['s']⟩ := by
  simp [syaText,List.dropLast_append_of_ne_nil]
  split <;> simp

/-- Even exact textual agreement cannot override the structural limits. -/
theorem otherRoot (q : Call) (h : q.verb.root ≠ "hveñ") : calls q = [] := by
  simp [calls,select,beq_eq_false_iff_ne.mpr h]

theorem wrongSlot (q : Neuter) (h : q.noun.n ≠ .pl) : plural q = false := by
  rw [← Bool.not_eq_true,exactShortShi.iff_spec]
  simp [OfShi,h]

theorem notBeforeVowel (q : Junction) (h : hal q.frame.after = false) :
    junctures q = [] := by
  simp [junctures,select,h]

end Panini.Certified.VedicLoss
