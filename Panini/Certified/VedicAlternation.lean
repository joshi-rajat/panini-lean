import Panini.Certified.RootFormation
import Panini.Certified.Absolutives
import Panini.Derivation.AffixClass

/-!
# Vedic alternants and evidence from the construction

Take the Kāśikā with the Nyāsa on the three rules below. The assignments
are local analyses of transmitted readings. The witness collection is
independent of the proposals being tested. A witness consists of a
philological address with a lexical analysis and a string of sounds.
The address distinguishes context and intended sense even when a word
recurs in one verse. A differing recension, host or construction is
not evidence at that address.

In comparisons we use SLP1, normalizing other phonological operations
to the stated stage. The witnesses never specify which alternative to
take. More than one analysis may survive neutralization of a contrast.
No matching text means lack of evidence in this collection. It neither
proves a grammatical prohibition nor gives a default reading. Exhaustive
coverage of a tradition requires independent evidence for that tradition.
-/
namespace Panini.Certified.VedicAlternation

open Batch.B063 (Slot Class)
open RootFormation (Complex Frame Verbal verbal verbal_iff)
abbrev Text := List Char
def w (s : String) := s.toList

/-- Morphology identified at the locus apart from the disputed
operation. For an ending use its source mode and full tiṅ address. -/
inductive Target where
  | personal (mode : Absolutives.Mode) (slot : Slot)
  | suffix (name : String)
  | word
  deriving DecidableEq

structure Address where
  tradition : String
  passage : String
  sense : String
  lexeme : Complex
  target : Target
  deriving DecidableEq

structure Evidence where
  vedic : Bool
  atSite : Address
  left : Text
  right : Text
  corpus : List (Address × Text)

def corroborates (e : Evidence) (xs : Text) :=
  e.corpus.contains (e.atSite, (e.left ++ xs) ++ e.right)

def Cited (e : Evidence) (xs : Text) :=
  ∃ c ∈ e.corpus, c.1 = e.atSite ∧ c.2 = e.left ++ (xs ++ e.right)

theorem corroborates_iff (e : Evidence) (xs : Text) :
    corroborates e xs ↔ Cited e xs := by
  simp only [corroborates,Cited,List.contains_iff,List.append_assoc]
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl⟩
  · rintro ⟨⟨k,s⟩,h,rfl,rfl⟩
    exact h

theorem no_evidence (e : Evidence) (h : e.corpus = []) (xs : Text) : ¬ Cited e xs := by
  simp [Cited,h]

/-! ## Sip before leṭ

Retain the whole stem and ending slot, distinguishing the interposed
sip from the identically named second-person ending. Nyāsa treats i
as an aid to pronunciation and p as a marker with accentual effect.
Thus only s enters the comparison. In particular the i of joṣiṣat is
a later iṭ. The comparison for joṣiṣat removes iṭ, restores dental s before
8.3.59 and reverses grade, keeping the independent leṭ material to
the right.
With no sip, a separate class sign can occur. Its contribution is
independently resolved outside this boundary, as are augment length
and the inflected ending. The quoted patāti has no s at this boundary.
-/

structure SipSite where
  frame : Frame
  slot : Slot
  evidence : Evidence

structure Insert where
  stem : Complex
  sound : Text
  markers : List Char
  tense : RootFormation.L
  slot : Slot
  deriving DecidableEq

structure SipQuery where
  site : SipSite
  out : Insert

def insert (x : SipSite) (material : Text × List Char) : Insert :=
  ⟨x.frame.stem,material.1,material.2,x.frame.ending,x.slot⟩

def boundary (x : SipSite) :=
  x.evidence.vedic && x.frame.ending == .letVedic &&
    x.evidence.atSite.target == .personal .letVedic x.slot &&
    x.evidence.atSite.lexeme == x.frame.stem && verbal x.frame

def sipPlans (x : SipSite) : List Insert :=
  if boundary x then
    ([(['s'],['p']),([],[])].filter fun p => corroborates x.evidence p.1).map (insert x)
  else []

def sip (q : SipQuery) := (sipPlans q.site).contains q.out

def SipSpec (q : SipQuery) :=
  let f := q.site.frame
  let e := q.site.evidence
  e.vedic ∧ f.ending = .letVedic ∧ e.atSite.target = .personal .letVedic q.site.slot ∧
  e.atSite.lexeme = f.stem ∧ Verbal f ∧
    ((Cited e ['s'] ∧ q.out = ⟨f.stem,['s'],['p'],.letVedic,q.site.slot⟩) ∨
     (Cited e [] ∧ q.out = ⟨f.stem,[],[],.letVedic,q.site.slot⟩))

private def third : Slot := ⟨.parasmai,.third,.sg⟩
private def jusAddress : Address := ⟨"Kāśikā","3.1.34","enjoy",⟨"juz",[]⟩,.personal .letVedic third⟩
private def jus : SipSite :=
  ⟨⟨jusAddress.lexeme,true,.letVedic⟩,third,
   ⟨true,jusAddress,w "juz",w "at",[(jusAddress,w "juzsat")]⟩⟩
private def patAddress : Address := ⟨"Kāśikā","3.1.34","fall",⟨"pat",[]⟩,.personal .letVedic third⟩
private def pat : SipSite :=
  ⟨⟨patAddress.lexeme,true,.letVedic⟩,third,
   ⟨true,patAddress,w "pat",w "Ati",[(patAddress,w "patAti")]⟩⟩

-- coverage: 3.1.34 | exactSip | Interpose s with the p marker or pass without it at a Vedic leṭ boundary as evidenced by the construction, retaining the root and ending.
-- reading: 3.1.34 | exactSip | Kāśikā usage distribution and Nyāsa on articulatory i, accentual p and independent iṭ. | Independent root or sanādi history, leṭ and personal slot, register, address and readings normalized at the medial boundary. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.34.htm
theorem exactSip : RuleExact "3.1.34" sip SipSpec := by
  refine ⟨?_,⟨⟨jus,insert jus (['s'],['p'])⟩,by decide⟩,
    ⟨⟨pat,insert pat (['s'],['p'])⟩,by decide⟩⟩
  intro q
  by_cases h : q.site.frame.ending = .letVedic <;>
    simp [sip,sipPlans,SipSpec,List.mem_ite_nil_right,boundary,verbal_iff,
      List.mem_filter,corroborates_iff,h,List.mem_map,insert,and_assoc,eq_comm (b := q.out)]

private def cyuAddress : Address :=
  ⟨"Kāśikā","3.1.34","cause to move",⟨"cyu",[.localAffix .nic]⟩,.personal .letVedic third⟩
private def cyu : SipSite :=
  ⟨⟨cyuAddress.lexeme,false,.letVedic⟩,third,
   ⟨true,cyuAddress,w "cyAvay",w "Ati",[(cyuAddress,w "cyAvayAti")]⟩⟩

example : sipPlans pat = [insert pat ([],[])] ∧
    sipPlans jus = [insert jus (['s'],['p'])] ∧
    sipPlans cyu = [insert cyu ([],[])] ∧
    sipPlans {jus with slot := ⟨.atmane,.first,.du⟩} = [] ∧
    sipPlans {jus with evidence := {jus.evidence with corpus := []}} = [] ∧
    sipPlans {jus with frame := {jus.frame with independentRoot := false}} = [] ∧
    sipPlans {jus with frame := {jus.frame with ending := .lot}} = [] := by decide

/-!
## Multiple effects of a Vedic affix

The Kāśikā takes up the whole section 3.4.113–116, including liṭ,
benedictive liṅ, and the remainder such as ktin. The basis of
prescription has the meaning used in Certified.Absolutives. Simply
being attached to a named root is insufficient.

A test is a particular class-sensitive operation at this affix. The
independent ordinary derivation gives the predicted text at the
compared locus under its two treatments. The candidate supplies the
designation used at **each** test, not just one for the whole word.
An ordered list of observations covers the independently measurable
segments of one normalized citation, retaining intervening sounds.
If the two treatments coincide in a segment they are observationally
indistinguishable there. We require one and the same citation for
the complete profile. In particular separate parallel passages cannot
be spliced into evidence for mixed treatment.

For the example below the two ordinary calculations are executable
earlier analyses using 6.4.67 and 7.2.79. Other class-sensitive
derivations supply their corresponding contrasts independently.
-/

structure Test where
  fromSarva : Text
  fromArdha : Text

def interpretations (a : Test) : List (Class × Text) :=
  [(.sarvadhatuka,a.fromSarva),(.ardhadhatuka,a.fromArdha)]

abbrev Profile := List Class × Text

def analyses : List Test → List Profile
  | [] => [([],[])]
  | a :: tests =>
      (interpretations a).flatMap fun z =>
        (analyses tests).map fun r => (z.1 :: r.1,z.2 ++ r.2)

inductive Explains : List Test → List Class → Text → Prop where
  | nil : Explains [] [] []
  | sarva {ts cs xs} (a : Test) : Explains ts cs xs →
      Explains (a :: ts) (.sarvadhatuka :: cs) (a.fromSarva ++ xs)
  | ardha {ts cs xs} (a : Test) : Explains ts cs xs →
      Explains (a :: ts) (.ardhadhatuka :: cs) (a.fromArdha ++ xs)

theorem analyses_iff (ts : List Test) (cs : List Class) (xs : Text) :
    (cs,xs) ∈ analyses ts ↔ Explains ts cs xs := by
  induction ts generalizing cs xs with
  | nil =>
    constructor
    · simp only [analyses,List.mem_singleton,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact .nil
    · intro h
      cases h
      exact List.mem_singleton.mpr rfl
  | cons a ts ih =>
    simp only [analyses,interpretations,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨⟨c,t⟩,h,e⟩|⟨⟨c,t⟩,h,e⟩) <;> cases e
      · exact .sarva a ((ih c t).mp h)
      · exact .ardha a ((ih c t).mp h)
    · intro h
      cases h with
      | sarva _ r => exact .inl ⟨_,(ih _ _).mpr r,rfl⟩
      | ardha _ r => exact .inr ⟨_,(ih _ _).mpr r,rfl⟩

structure Probe where
  affix : Absolutives.Basis
  evidence : Evidence
  first : Test
  rest : List Test
  proposed : List Class

def assign (q : Probe) :=
  q.evidence.vedic && q.affix == .dhatoh && q.evidence.atSite.target != .word &&
    (analyses (q.first :: q.rest)).any fun z =>
      z.1 == q.proposed && corroborates q.evidence z.2

def Assignment (q : Probe) :=
  q.evidence.vedic ∧ q.affix = .dhatoh ∧ q.evidence.atSite.target ≠ .word ∧
  ∃ text, Explains (q.first :: q.rest) q.proposed text ∧ Cited q.evidence text

open Derivation.AffixClass (sthe firstPlural endPass)
private def siteSthe : Address := ⟨"Ṛgveda","6.47.8","seek shelter",⟨"sTA",[]⟩,
  .personal .ling ⟨.parasmai,.first,.pl⟩⟩
private def stemOf (c : Class) : Text := (sthe c).headD []
private def endingOf (c : Class) : Text :=
  endPass c (firstPlural.sounds.map Derivation.ItAugment.code)
private def prayer : Probe :=
  ⟨.dhatoh,⟨true,siteSthe,w "upa",[],[(siteSthe,w "upasTeyAma")]⟩,
    ⟨stemOf .sarvadhatuka,stemOf .ardhadhatuka⟩,
    [⟨endingOf .sarvadhatuka,endingOf .ardhadhatuka⟩],
    [.ardhadhatuka,.sarvadhatuka]⟩

-- coverage: 3.4.117 | exactClasses | Assign sārvadhātuka or ārdhadhātuka at each of an affix's diagnostic sites, allowing mixed effects supported together in one Vedic reading.
-- reading: 3.4.117 | exactClasses | Kāśikā on the full dhātoḥ section and Nyāsa on simultaneous effects in upa stheyāma. | Affix prescription basis, independent phonological contrasts at the sites of the same affix, register, address, normalized texts and ordered designations. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm
theorem exactClasses : RuleExact "3.4.117" assign Assignment := by
  refine ⟨?_,⟨prayer,by decide⟩,
    ⟨{prayer with proposed := [.sarvadhatuka,.sarvadhatuka]},by decide⟩⟩
  intro q
  simp only [assign,Assignment,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.any_eq_true,
    corroborates_iff,and_assoc]
  constructor
  · rintro ⟨v,f,nonword,⟨cs,xs⟩,h,e,c⟩
    change cs = q.proposed at e
    subst cs
    exact ⟨v,f,nonword,xs,(analyses_iff _ _ _).mp h,c⟩
  · rintro ⟨v,f,nonword,xs,h,c⟩
    exact ⟨v,f,nonword,(q.proposed,xs),(analyses_iff _ _ _).mpr h,rfl,c⟩

theorem mixed (c d : Class) :
    assign {prayer with proposed := [c,d]} ↔
      c = .ardhadhatuka ∧ d = .sarvadhatuka := by
  cases c <;> cases d <;> decide

example : ¬ assign {prayer with affix := .nominal} ∧
    ¬ assign {prayer with affix := .namedRoot} ∧
    ¬ assign {prayer with evidence := {prayer.evidence with vedic := false}} ∧
    ¬ assign {prayer with proposed := [.ardhadhatuka]} := by decide


/-- An independent contrast for a non-personal affix. Compare the
nominal stem of svastaye before dative realization. The as to bhū
choice is from 2.4.52, calculated by the existing ktin derivation. -/
private def siteKtin : Address :=
  ⟨"Ṛgveda","10.178.2","well-being",⟨"as",[]⟩,.suffix "ktin"⟩
private def baseKtin (c : Class) : Text :=
  match Derivation.AffixClass.nounBases true c with
  | ["subhūti"] => w "suBUti"
  | [s] => w s
  | _ => []
private def welfare : Probe :=
  ⟨.dhatoh,⟨true,siteKtin,[],[],[(siteKtin,w "svasti")]⟩,
    ⟨baseKtin .sarvadhatuka,baseKtin .ardhadhatuka⟩,[],[.sarvadhatuka]⟩

example : assign welfare ∧ ¬assign {welfare with proposed := [.ardhadhatuka]} := by decide

/-!
## The scope of vyatyaya

Follow the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.85.htm .
The specific grammatical slot is supplied by the ordinary derivation,
before vyatyaya. For the agent class signs its environment includes
kartari and sārvadhātuke. By contrast the concluding verse expressly
extends the phenomenon to nominal and other operations. We read kartṛ
there as standing for the kārakas, kāla as the tense-bearing suffix,
upagraha as the choice of pada, nara as person, and yaṅ as yak through
aṅ of 86. The earlier sya and following signs are included too.
See also the Bhāṣya and Padamañjarī printed at
https://sanskritvidya.com/panini/3/1/85 .

One query identifies a single departure from the ordinary analysis.
Distinct departures can be investigated at the same address, e.g.
the gaṇa sign and pada in maranti. The usual choices are independent
inputs. They need no exceptional warrant. The paradigm is a separate
ordinary morphological resource giving the realizations consequent
on a feature, including counterfactual ones. It supplies neither the
attested variant nor the distribution of variants by passage. As
always, an inference depends on the accuracy of the two sources.

For sup, tiṅ, pada, gender, person, tense and kāraka the paradigm gives
the actual inflected alternatives. For consonants, vowels and accent
it supplies the preceding base only and we spell the replacement.
Accent is compared on a specified syllable, with /, underscore and
backslash for the three pitches. Vowel quantity includes pluta.
For a marker chain the paradigm supplies just the stem in its
corresponding independently determined grade. We realize the ordered
markers below, before subsequent lopa, retroflexion or coalescence.
This allows a combination to be tested without taking its identity
from the transmitted text. Even if two chains sound alike, their
marked elements stay distinct in the output. Only the hypothesized
derivation of a cited word is claimed.

For śnam we use the placement after the last vowel before further
reduction. On cli and tasi compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm .
-/

inductive Sign where
  | sya | tasi | sip | am | cli | sic | ksa | cang | ang | cin
  | yak | sap | syan | snu | sa | snam | u | sna | sanac | sayac | blessingAng
  deriving DecidableEq

def signBody : Sign → Text
  | .sya => w "sya"
  | .tasi => w "tAs"
  | .sip | .sic => ['s']
  | .am => w "Am"
  | .cli => ['l']
  | .ksa => w "sa"
  | .cang | .ang | .blessingAng | .sap | .sa => ['a']
  | .cin => ['i']
  | .yak | .syan => w "ya"
  | .snu => w "nu"
  | .snam => w "na"
  | .u => ['u']
  | .sna => w "nA"
  | .sanac => w "Ana"
  | .sayac => w "Aya"

def applySign (t : Text) (m : Sign) : Text :=
  if m == .snam then
    let coda := t.reverse.takeWhile fun c => !Batch.B175.vowels.contains c
    t.take (t.length - coda.length) ++ signBody m ++ coda.reverse
  else t ++ signBody m

inductive Gender where | masculine | feminine | neuter
  deriving DecidableEq
inductive Role where | source | recipient | instrument | location | object | agent
  deriving DecidableEq
inductive Pitch where | high | low | falling
  deriving DecidableEq

inductive Domain where
  | sup | ting | voice | gender | person | tense | consonant | vowel | pitch | karaka | signs
  deriving DecidableEq

inductive Feature where
  | sup (row : Fin 21)
  | ting (slot : Slot)
  | voice (voice : Batch.B063.Pada)
  | gender (gender : Gender)
  | person (person : Batch.B063.Person)
  | tense (lakara : Absolutives.Mode)
  | consonant (sym : Batch.B123.C)
  | vowel (v : Batch.B123.V) (pluta : Bool)
  | pitch (tone : Pitch)
  | karaka (role : Role)
  | signs (chain : List Sign)
  deriving DecidableEq

def field : Feature → Domain
  | .sup _ => .sup
  | .ting _ => .ting
  | .voice _ => .voice
  | .gender _ => .gender
  | .person _ => .person
  | .tense _ => .tense
  | .consonant _ => .consonant
  | .vowel .. => .vowel
  | .pitch _ => .pitch
  | .karaka _ => .karaka
  | .signs _ => .signs

def markTone : Pitch → Char
  | .high => '/' | .low => '_' | .falling => '\\'

def spell (t : Text) : Feature → Text
  | .signs ms => ms.foldl applySign t
  | .consonant sym => t ++ [Batch.B175.code (Derivation.Reduplication.consonant sym)]
  | .vowel v p => t ++ Derivation.Reduplication.slp ⟨[],v,[]⟩ ++ (if p then ['3'] else [])
  | .pitch a => t ++ [markTone a]
  | _ => t

/-- The ordinary position determines which local requirements apply.
A sign transposed from a different environment does not impose its
normal selection conditions anew, as in sip after nī before loṭ.
The earlier slots from 33 to 66 do not share the kartari restriction. -/
inductive Position where
  | other | preceding | objectOrAction | agent
  deriving DecidableEq

def position : Feature → Position
  | .signs (.yak :: _) => .objectOrAction
  | .signs (.sap :: _) | .signs (.syan :: _) | .signs (.snu :: _) | .signs (.sa :: _)
  | .signs (.snam :: _) | .signs (.u :: _) | .signs (.sna :: _) | .signs (.sanac :: _)
  | .signs (.sayac :: _) | .signs (.blessingAng :: _) => .agent
  | .signs _ => .preceding
  | _ => .other

structure Variation where
  evidence : Evidence
  usual : Feature
  furtherOrdinary : List Feature := []
  paradigm : List (Feature × Text)
  verbalFrame : Option Frame := none
  sarva : Bool := false
  agent : Bool := false
  objectOrAction : Bool := false

def host (x : Variation) := x.verbalFrame.any fun f =>
  verbal f && f.stem == x.evidence.atSite.lexeme

def Host (x : Variation) :=
  ∃ f, x.verbalFrame = some f ∧ Verbal f ∧ f.stem = x.evidence.atSite.lexeme

theorem host_iff (x : Variation) : host x ↔ Host x := by
  cases h : x.verbalFrame <;> simp [host,Host,h,verbal_iff]

def context (x : Variation) :=
  match position x.usual with
  | .other => true
  | .preceding => host x
  | .objectOrAction => host x && x.sarva && x.objectOrAction
  | .agent => host x && x.sarva && x.agent

def Context (x : Variation) :=
  (position x.usual ≠ .other → Host x) ∧
  (position x.usual = .agent → x.sarva ∧ x.agent) ∧
  (position x.usual = .objectOrAction → x.sarva ∧ x.objectOrAction)

theorem context_iff (x : Variation) : context x ↔ Context x := by
  cases h : position x.usual <;> simp [context,Context,h,host_iff,and_assoc]

structure Replacement where
  address : Address
  before : Feature
  after : Feature
  text : Text
  deriving DecidableEq

structure Query where
  site : Variation
  result : Replacement

def transform (x : Variation) (p : Feature × Text) : Replacement :=
  ⟨x.evidence.atSite,x.usual,p.1,x.evidence.left ++ spell p.2 p.1 ++ x.evidence.right⟩

/-- The Kāśikā enumerates a transposed sign or a combination of two
or three. The current proposal does not introduce a separate zero
affix. Elision of an underlying sign is a distinct operation. -/
def sizeOK : Feature → Bool
  | .signs ms => [1,2,3].contains ms.length
  | _ => true

def SizeOK (f : Feature) :=
  ∀ ms, f = .signs ms → 1 ≤ ms.length ∧ ms.length ≤ 3

theorem size_iff (f : Feature) : sizeOK f ↔ SizeOK f := by
  cases f <;> simp [sizeOK,SizeOK,List.contains_iff_mem]
  omega

def changes (x : Variation) : List Replacement :=
  if x.evidence.vedic && context x then
    (x.paradigm.filter fun p =>
      field p.1 == field x.usual && sizeOK p.1 &&
      !(x.usual :: x.furtherOrdinary).contains p.1 &&
      corroborates x.evidence (spell p.2 p.1)).map (transform x)
  else []

def vyatyaya (q : Query) := (changes q.site).contains q.result

def Substitution (q : Query) :=
  let x := q.site
  let r := q.result
  let e := x.evidence
  e.vedic ∧ Context x ∧ r.address = e.atSite ∧ r.before = x.usual ∧
  field r.after = field x.usual ∧ SizeOK r.after ∧ r.after ≠ x.usual ∧ r.after ∉ x.furtherOrdinary ∧
    ∃ t, (r.after,t) ∈ x.paradigm ∧ Cited e (spell t r.after) ∧
      r.text = e.left ++ (spell t r.after ++ e.right)

private def bhidAddress : Address := ⟨"Ṛgveda","8.40.11","split",⟨"Bid",[]⟩,.personal .lat third⟩
private def bhid : Variation :=
  {evidence := ⟨true,bhidAddress,[],w "ti",[(bhidAddress,w "Bedati")]⟩
   usual := .signs [.snam]
   paradigm := [(.signs [.snam],w "Bid"),(.signs [.sap],w "Bed")]
   verbalFrame := some ⟨bhidAddress.lexeme,true,.lat⟩
   sarva := true, agent := true}

private def bhedati : Replacement :=
  ⟨bhidAddress,.signs [.snam],.signs [.sap],w "Bedati"⟩

-- coverage: 3.1.85 | exactExchange | Replace the ordinary value within a Vedic grammatical field by the cited alternative, including multiple markers, and return the changed analysis and complete comparison text.
-- reading: 3.1.85 | exactExchange | Kāśikā and Nyāsa on marker transposition and the extended enumeration in the concluding verse, with kartṛ denoting kārakas. | Ordinary grammatical slot and options, independent paradigms, root and role when applicable, textual address and normalized Vedic readings. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.85.htm
theorem exactExchange : RuleExact "3.1.85" vyatyaya Substitution := by
  refine ⟨?_,⟨⟨bhid,bhedati⟩,by decide⟩,
    ⟨⟨{bhid with agent := false},bhedati⟩,by decide⟩⟩
  rintro ⟨x,⟨a,b,c,s⟩⟩
  have nb (t : Bool) : (!t) = true ↔ ¬ t = true := by cases t <;> decide
  simp only [vyatyaya,changes,List.contains_iff,List.mem_ite_nil_right,
    Bool.and_eq_true,context_iff,List.mem_map,List.mem_filter,beq_iff_eq,
    nb,size_iff,List.mem_cons,not_or,corroborates_iff,
    transform,Replacement.mk.injEq,Substitution,List.append_assoc]
  constructor
  · rintro ⟨⟨v,h⟩,⟨d,t⟩,⟨p,⟨⟨f,z⟩,u⟩,w⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨v,h,rfl,rfl,f,z,u.1,u.2,t,p,w,rfl⟩
  · rintro ⟨v,h,rfl,rfl,f,z,u,m,t,p,w,rfl⟩
    exact ⟨⟨v,h⟩,⟨c,t⟩,⟨p,⟨⟨f,z⟩,u,m⟩,w⟩,rfl,rfl,rfl,rfl⟩



/-!
The Nyāsa's neṣatu has sip followed by śap. For taruṣema it takes
benedictive liṅ under the Vedic sārvadhātuka treatment, with u, sip
and aṅ in sequence. The comparison for the latter restores yāsma
and the last a before the independent ending operations. Other
accounts take śap for the third sign. We keep the Nyāsa's analysis
of the blessing distinct from that of a general optative.
-/

private def leadAddress : Address :=
  ⟨"Kāśikā","3.1.85","lead",⟨"nI",[]⟩,.personal .lot third⟩
private def lead : Variation :=
  {evidence := ⟨true,leadAddress,[],w "tu",[(leadAddress,w "nesatu")]⟩
   usual := .signs [.sap]
   paradigm := [(.signs [.sap],w "ne"),(.signs [.sip,.sap],w "ne")]
   verbalFrame := some ⟨leadAddress.lexeme,true,.lot⟩
   sarva := true, agent := true}
private def crossAddress : Address :=
  ⟨"Ṛgveda","7.48.2","cross, blessing",⟨"tF",[]⟩,.personal .ling ⟨.parasmai,.first,.pl⟩⟩
private def cross : Variation :=
  {evidence := ⟨true,crossAddress,[],w "yAsma",[(crossAddress,w "tarusayAsma")]⟩
   usual := .signs [.sap]
   paradigm := [(.signs [.sap],w "tar"),(.signs [.u,.sip,.blessingAng],w "tar")]
   verbalFrame := some ⟨crossAddress.lexeme,true,.lin⟩
   sarva := true, agent := true}

theorem sign_examples :
    changes bhid = [bhedati] ∧
    spell (w "Bid") (.signs [.snam]) = w "Binad" ∧
    changes lead = [⟨leadAddress,.signs [.sap],.signs [.sip,.sap],w "nesatu"⟩] ∧
    changes cross =
      [⟨crossAddress,.signs [.sap],.signs [.u,.sip,.blessingAng],w "tarusayAsma"⟩] := by
  decide

example : changes {lead with sarva := false} = [] ∧
    changes {lead with furtherOrdinary := [.signs [.sip,.sap]]} = [] ∧
    changes {cross with evidence := {cross.evidence with vedic := false}} = [] ∧
    changes {bhid with evidence :=
      {bhid.evidence with corpus := [(leadAddress,w "Bedati")]}} = [] := by decide

/-- The Nyāsa independently gives takṣati where ordinary number
agreement would call for takṣanti. A candidate in another domain
does not become a tiṅ replacement merely by reproducing the sound. -/
private def fashion : Address :=
  ⟨"Kāśikā tradition","3.1.85","fashion a post",⟨"takz",[]⟩,.word⟩
private def agreement : Variation :=
  {evidence := ⟨true,fashion,[],[],[(fashion,w "takzati")]⟩
   usual := .ting Batch.B063.jhi
   paradigm := [(.ting Batch.B063.jhi,w "takzanti"),(.ting third,w "takzati"),
     (.voice .parasmai,w "takzati")]}

example : changes agreement =
    [⟨fashion,.ting Batch.B063.jhi,.ting third,w "takzati"⟩] := by decide

end Panini.Certified.VedicAlternation
