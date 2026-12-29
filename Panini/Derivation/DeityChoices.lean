import Panini.Batch.B008
import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B067
import Panini.Batch.B073
import Panini.Batch.B074
import Panini.Batch.B080
import Panini.Batch.B126
import Panini.Batch.B145
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B171
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B178
import Panini.Batch.B195
import Panini.Grammar.Paradigm

/-!
# Names, offerings, temporal adjectives and relatives, 4.2.21–36

Use nominative source words in the full-moon and deity constructions,
locative in the comparison with a temporal adjective and genitive
for the two family relations. The choice to form a derivative has
been made. We assume a connected paraphrase and the lexical readings
of the examples. A deity is the ritual recipient. Ka means Prajāpati,
Mahārāja here denotes Vaiśravaṇa, and the pitṛ offering concerns the
Fathers. The Soma verse below takes the already chosen deity affix
into a separate feminine example.

Outputs are unaccented. We follow B073 for the assimilated n in
apānnapāt and the unstrengthened śunāsīrya reading. For the latter
compare the cited Kāśikā print, since witnesses vary. We keep both
t's in kārttikī throughout this computation. A missing entry means
only that the selected sample does not provide an analysis.

Kāśikā and Siddhāntakaumudī ad loc. We follow the project's sūtra
numbers, corresponding to the Kāśikā body in the Sanskrit Documents
pages. Their navigation headings can differ by one.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.32.htm
https://www.wilbourhall.org/pdfs/kashika.pdf#page=159
https://www.premabase.com/siddhanta-kaumudi/p28/textbook/index.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.36.htm
-/

namespace Panini.Derivation.DeityChoices

open Batch Grammar
open B073 (Case Interval Role)

/-- Affixes distinguished even where the unaccented exponents coincide. -/
inductive Suffix where
  | an | yat | thak | ghan | gha | cha | tyan
  | dhak | thanj | enya | vyat | dulac | damahac
  deriving DecidableEq, Repr

inductive Sense where
  | calendar (t : Interval) (conventional : Bool)
  | recipient (r : Role)
  | during | brother | father
  deriving DecidableEq, Repr

def offering := Sense.recipient .sacrificialRecipient

def early : B073.Affix → Option Suffix
  | .«aṇ» => some .an | .yat => some .yat | .«ṭhak» => some .thak
  | .ghan => some .ghan | .gha => some .gha | .cha => some .cha
  | .«ṭyaṇ» => some .tyan | .«ḍhañ» => none

def late : B074.Affix → Option Suffix
  | .aN => some .an | .Dhak => some .dhak | .ThaJ => some .thanj
  | .eNya => some .enya | .vyat => some .vyat | .Dulac => some .dulac
  | .DAmahac => some .damahac | _ => none

def asCase : Case → B074.SourceCase
  | .nom => .nom | .loc => .loc | .gen => .gen | _ => .other

def select (w : String) (c : Case) : Sense → List Suffix
  | .calendar t b => (B073.select w c (.fullMoonIn t b)).filterMap early
  | .recipient r =>
    (B073.select w c (.belongsTo r)).filterMap early ++
      (if r = .sacrificialRecipient then
        (B074.license (asCase c) .deity w).filterMap late else [])
  | .during => (B074.license (asCase c) .existingAt w).filterMap late
  | .brother => (B074.license (asCase c) .brother w).filterMap late
  | .father => (B074.license (asCase c) .father w).filterMap late

def allowed (c : Case) : Sense → Bool
  | .calendar t b => c == .nom && B073.calendar t && b
  | .recipient r => c == .nom && r == .sacrificialRecipient
  | .during => c == .loc
  | .brother | .father => c == .gen

-- coverage: 4.2.24 | required_frame | Only a nominative ritual recipient licenses the offering operation in either inventory.
-- connects: Panini.Batch.B073 | Panini.Batch.B074 | required_frame | An ordinary owner or family member cannot enter the later inventory by having the right case alone.
theorem required_frame (w : String) (c : Case) (s : Sense) (h : allowed c s = false) :
    select w c s = [] := by
  cases s with
  | calendar t b =>
    simp [allowed] at h
    simp [select,B073.select,B073.permit,B073.fits,B073.supportingCase]
    intro _ hc ht hb
    exact False.elim (Bool.false_ne_true ((h hc ht).symm.trans hb))
  | recipient r =>
    cases c <;> cases r <;> first | rfl | contradiction
  | _ => cases c <;> first | rfl | contradiction

/-! ### One boundary computation for both inventories

Convert vowels to single SLP1 tokens. Consonants of ordinary input
stems are retained as IAST, as none of these grade or final-vowel
operations inspects an internal consonant cluster. Affix inputs use
SLP1. The raw exponent is the material after removal of markers,
before the ph/ḍh/kh/ch/gh and ṭh rules. For kin nouns the two
ḍ-marked forms delete ṭi.
-/

def encode : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'E' :: encode cs
  | 'a' :: 'u' :: cs => 'O' :: encode cs
  | 'ā' :: cs => 'A' :: encode cs
  | 'ī' :: cs => 'I' :: encode cs
  | 'ū' :: cs => 'U' :: encode cs
  | 'ṛ' :: cs => 'f' :: encode cs
  | x :: cs => x :: encode cs

def iast (xs : List Char) : String :=
  String.join (xs.map fun
    | 'E' => "ai" | 'O' => "au" | 'A' => "ā" | 'I' => "ī" | 'U' => "ū"
    | 'f' => "ṛ" | x => String.singleton x)

def mark : Suffix → B170.Marker
  | .an | .tyan => .nit
  | .thanj => .nyit
  | .dhak | .thak => .kit
  | _ => .plain

def raw : Suffix → List Char
  | .an => ['a'] | .yat | .tyan => ['y','a']
  | .thak | .thanj => ['W','a']
  | .gha | .ghan => ['G','a'] | .cha => ['C','a'] | .dhak => ['Q','a']
  | .enya => "eṇya".data | .vyat => "vya".data
  | .dulac => "ula".data | .damahac => "Amaha".data

def exposed (b : List Char) (s : Suffix) :=
  B173.thaSuffix (String.mk b) "" (B159.expandInitial (raw s))

def attached (w : String) : Suffix → String
  | .an => B073.attachedBase w .«aṇ»
  | .gha => B073.attachedBase w .gha
  | .cha => B073.attachedBase w .cha
  | _ => w

def graded (w : String) (s : Suffix) : List Char :=
  B170.strengthen (.taddhita (mark s) false) (encode (attached w s).data)

def expansion (x : Sound) : List Char :=
  (B126.beforeVowel (.p x)).map fun
    | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F' | .p sound => B175.code sound

def gradedR (b : List Char) (z : List Char) :=
  let ending := B178.rFinal [] (.other ⟨z.head? == some 'y',false,false,false⟩)
  b.dropLast ++ encode ending.data

def body (b : List Char) (s : Suffix) (z : List Char) : List Char :=
  match s with
  | .vyat => b
  | .dulac | .damahac => B159.cutTi b
  | _ =>
    let u := B158.uEdit (.tad .other) b
    match u.getLast? with
    | some 'E' => u.dropLast ++ expansion .ai
    | some 'o' => u.dropLast ++ expansion .o
    | some 'f' =>
      if z.head? = some 'y' then B158.aiEdit (.tad .other) (gradedR u z)
      else u.dropLast ++ expansion .«ṛ»
    | _ => B158.aiEdit (.tad .other) u

def spell (w : String) (s : Suffix) : String :=
  let b := graded w s
  let z := exposed b s
  iast (body b s z ++ z)

abbrev Form := Suffix × String
def derive (w : String) (c : Case) (r : Sense) : List Form :=
  (select w c r).map fun s => (s,spell w s)

def stems (w : String) (c : Case) (r : Sense) := (derive w c r).map Prod.snd

theorem derivation_iff (w : String) (c : Case) (r : Sense) (s : Suffix) (v : String) :
    (s,v) ∈ derive w c r ↔ s ∈ select w c r ∧ spell w s = v := by
  simp [derive, and_left_comm, and_assoc, and_comm]

-- coverage: 4.2.25 | ka | Nominative Ka as Prajāpati supplies ki. The actual aṇ grade then feeds ai replacement.
-- connects: Panini.Batch.B073 | Panini.Batch.B170 | ka | The changed vowel in ki is the first vowel reached by the ṇit grade operation.
-- connects: Panini.Batch.B170 | Panini.Batch.B126 | ka | The resulting kai supplies āy before the audible a.
theorem ka :
    select "ka" .nom offering = [.an] ∧ attached "ka" .an = "ki" ∧
    iast (graded "ka" .an) = "kai" ∧ derive "ka" .nom offering = [(.an,"kāya")] := by decide


/-! ### Complete rows within the combined sample -/

abbrev Row := String × List Form

def moons : List Row :=
  [("pauṣī",[(.an,"pauṣa")]),
   ("āgrahāyaṇī",[(.thak,"āgrahāyaṇika")]),
   ("aśvattha",[(.thak,"āśvatthika")]),
   ("phālgunī",[(.an,"phālguna"),(.thak,"phālgunika")]),
   ("śravaṇā",[(.an,"śrāvaṇa"),(.thak,"śrāvaṇika")]),
   ("kārttikī",[(.an,"kārttika"),(.thak,"kārttikika")]),
   ("caitrī",[(.an,"caitra"),(.thak,"caitrika")])]

def gods : List Row :=
  [("indra",[(.an,"aindra")]),
   ("ka",[(.an,"kāya")]),
   ("śukra",[(.ghan,"śukriya")]),
   ("aponapāt",[(.gha,"aponaptriya"),(.cha,"aponaptrīya")]),
   ("apānnapāt",[(.gha,"apānnaptriya"),(.cha,"apānnaptrīya")]),
   ("mahendra",[(.gha,"mahendriya"),(.an,"māhendra"),(.cha,"mahendrīya")]),
   ("soma",[(.tyan,"saumya")]),
   ("vāyu",[(.yat,"vāyavya")]),
   ("ṛtu",[(.yat,"ṛtavya")]),
   ("pitṛ",[(.yat,"pitrya")]),
   ("uṣas",[(.yat,"uṣasya")]),
   ("dyāvāpṛthivī",[(.yat,"dyāvāpṛthivya"),(.cha,"dyāvāpṛthivīya")]),
   ("śunāsīra",[(.yat,"śunāsīrya"),(.cha,"śunāsīrīya")]),
   ("marutvat",[(.yat,"marutvatya"),(.cha,"marutvatīya")]),
   ("agnīṣoma",[(.yat,"agnīṣomya"),(.cha,"agnīṣomīya")]),
   ("vāstoṣpati",[(.yat,"vāstoṣpatya"),(.cha,"vāstoṣpatīya")]),
   ("gṛhamedha",[(.yat,"gṛhamedhya"),(.cha,"gṛhamedhīya")])]

def named : List Row :=
  [("agni",[(.dhak,"āgneya")]),
   ("mahārāja",[(.thanj,"māhārājika")]),
   ("proṣṭhapada",[(.thanj,"prauṣṭhapadika")])]

def times : List Row :=
  [("māsa",[(.thanj,"māsika")]),
   ("ardhamāsa",[(.thanj,"ārdhamāsika")]),
   ("saṃvatsara",[(.thanj,"sāṃvatsarika")]),
   ("vasanta",[(.an,"vāsanta")]),
   ("prāvṛṣ",[(.enya,"prāvṛṣeṇya")])]

def brothers : List Row :=
  [("pitṛ",[(.vyat,"pitṛvya")]),("mātṛ",[(.dulac,"mātula")])]

def fathers : List Row :=
  [("pitṛ",[(.damahac,"pitāmaha")]),("mātṛ",[(.damahac,"mātāmaha")])]

def agrees (xs : List Row) (c : Case) (r : Sense) : Prop :=
  ∀ b ys, (b,ys) ∈ xs → derive b c r = ys

theorem check_rows {xs : List Row} {c : Case} {r : Sense}
    (h : xs.map (fun x => derive x.1 c r) = xs.map Prod.snd) : agrees xs c r :=
  fun b ys hy => List.map_eq_map_iff.mp h (b,ys) hy

-- coverage: 4.2.21 | intervals | Only a conventional half-month, month or year named after the nominative full moon yields one of the seven rows.
-- coverage: 4.2.22 | intervals | Exclusive ṭhak produces āgrahāyaṇika and āśvatthika in each licensed interval.
-- coverage: 4.2.23 | intervals | Both suffixes and their different bodies survive for each of the four optional moon names.
-- connects: Panini.Batch.B073 | Panini.Batch.B173 | intervals | The calendar licence supplies a ṭh exponent expanded before deletion of the base vowel.
theorem intervals {w : String} {ys : List Form} (h : (w,ys) ∈ moons)
    (c : Case) (t : Interval) (b : Bool) :
    derive w c (.calendar t b) =
      if c = .nom ∧ B073.calendar t ∧ b then ys else [] := by
  have ready : agrees moons .nom (.calendar .month true) := by
    apply check_rows
    decide +kernel
  split
  · rename_i h'
    obtain ⟨rfl,ht,rfl⟩ := h'
    have e := ready w ys h
    cases t <;> first | exact e | contradiction
  · rename_i h'
    have he : allowed c (.calendar t b) = false := by
      simpa [allowed,and_assoc] using h'
    simp [derive, required_frame w c _ he]

-- coverage: 4.2.26 | early_offerings | Śukra alone uses ghan in the table, despite its shared iya with gha.
-- coverage: 4.2.27 | early_offerings | Both water names take the special naptṛ form with gha.
-- coverage: 4.2.28 | early_offerings | Cha is a second choice on each of those two water names.
-- coverage: 4.2.29 | early_offerings | All three distinct Mahendra stems, including aṇ with initial vṛddhi.
-- coverage: 4.2.30 | early_offerings | Ṭyaṇ gives saumya from Soma.
-- coverage: 4.2.31 | early_offerings | The four yat formations have distinct boundary behavior, including the ṛ and u finals.
-- coverage: 4.2.32 | early_offerings | All six further bases preserve separate yat and cha outputs.
-- coverage: 7.1.2 | early_offerings | The actual gha, ghan and cha exponents expand to iya and īya.
-- coverage: 6.4.146 | early_offerings | Final u of vāyu and ṛtu gives o before the subsequent av expansion.
-- connects: Panini.Batch.B073 | Panini.Batch.B159 | early_offerings | Verify the full parallel lists of iya and īya outcomes through the initial consonant substitutions.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | early_offerings | The u grade operation and glide expansion yield the yat derivatives ending in avya.
theorem early_offerings : agrees gods .nom offering := by
  apply check_rows
  decide +kernel

-- coverage: 4.2.33 | other_offerings | Agni has ḍhak with first-vowel strengthening and ḍh expansion.
-- coverage: 4.2.35 | other_offerings | Mahārāja and Proṣṭhapada take ṭhañ on the recipient reading.
-- connects: Panini.Batch.B074 | Panini.Batch.B170 | other_offerings | Apply the kit or ñit grade of the actually chosen suffixes and obtain the named forms.
-- connects: Panini.Batch.B074 | Panini.Batch.B159 | other_offerings | The initial replacement in ḍhak yields eya in āgneya.
theorem other_offerings : agrees named .nom offering ∧ agrees times .nom offering ∧
    agrees times .loc .during := by
  refine ⟨check_rows ?_,check_rows ?_,check_rows ?_⟩ <;> decide +kernel

-- coverage: 4.2.36 | family | The parent and genitive relation jointly distinguish four derivatives, with ṭi retained for vyat.
-- connects: Panini.Batch.B074 | Panini.Batch.B159 | family | Reconstruct the kin terms using the ṭi operation for the two ḍ-marked suffixes.
theorem family : agrees brothers .gen .brother ∧ agrees fathers .gen .father := by
  exact ⟨check_rows (by decide), check_rows (by decide)⟩


/-! ### Cross-checks and subsequent uses of the chosen affix

For the shared temporal inventory, use B080's ordinary register.
Saṃvatsara is in B074 only. For the Agni pair take the same lexical
identities throughout, matching the later ṣ spelling in the citation
key without treating the tripādī operation as an early rule.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.34.htm
https://www.premabase.com/siddhanta-kaumudi/p28/textbook/index.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.28.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.82.htm
-/

def timeSuffix : B080.Affix → Option Suffix
  | .thaJ => some .thanj | .aN => some .an | .eNya => some .enya | _ => none

def existing (w : String) :=
  (B080.plans w (.during .ordinary .other)).filterMap fun p =>
    (timeSuffix p.affix).map (fun s => (s,B080.render w p))

-- coverage: 4.2.34 | transfer | Both affix and realization of ordinary temporal bhava reappear for the same time as a deity, changing case.
-- coverage: 4.3.11 | transfer | Māsa and ardhamāsa supply the ṭhañ branch of this transfer.
-- coverage: 4.3.16 | transfer | Ordinary vasanta supplies aṇ instead of generic temporal ṭhañ.
-- coverage: 4.3.17 | transfer | The prāvṛṣ exception eṇya transfers, unlike the birth affix.
-- connects: Panini.Batch.B074 | Panini.Batch.B080 | transfer | Compare the actual temporal planner's full results to the independent recipient and locative analyses.
theorem transfer (w : String) (h : w ∈ ["māsa","ardhamāsa","vasanta","prāvṛṣ"]) :
    derive w .nom offering = existing w ∧ derive w .loc .during = existing w ∧
    stems w .nom offering = (B074.derive .loc .existingAt w).map Prod.snd ∧
    existing w ≠ [] ∧ derive w .loc offering = [] ∧ derive w .nom .during = [] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem context_not_transferred :
    existing "vasanta" = [(.an,"vāsanta")] ∧
    B080.forms "vasanta" (.during .vedic .other) = ["vāsantika"] ∧
    (B080.plans "prāvṛṣ" (.born .locative false)).map B080.Plan.affix = [.thaP] ∧
    derive "prāvṛṣ" .nom offering = [(.enya,"prāvṛṣeṇya")] := by decide

def wives (w : String) (c : Case) (r : Sense) :=
  (derive w c r).flatMap fun p =>
    if r = .brother then B065.stems (B065.forms49 (p.2.dropRight 1) true .wife)
    else []

-- coverage: 7.4.27 | parent | The yat reading of pitṛ has intermediate pitrī and loses ī before ya. The genitive kinship outputs do not undergo this step.
-- coverage: 4.1.49 | parent | Mātula as the actual maternal uncle designation feeds the two wife forms.
-- connects: Panini.Batch.B073 | Panini.Batch.B074 | parent | The same pitṛ input serves as a recipient, a brother's relative and a father's relative in different paraphrases.
-- connects: Panini.Batch.B178 | Panini.Batch.B158 | parent | Compute the rī substitute and final ī loss in sequence.
-- connects: Panini.Batch.B074 | Panini.Batch.B065 | parent | The genitive brother relation produces the male title passed to the feminine procedure.
theorem parent :
    iast (gradedR (graded "pitṛ" .yat) (raw .yat)) = "pitrī" ∧
    derive "pitṛ" .nom offering = [(.yat,"pitrya")] ∧
    derive "pitṛ" .gen .brother = [(.vyat,"pitṛvya")] ∧
    derive "pitṛ" .gen .father = [(.damahac,"pitāmaha")] ∧
    derive "pitṛ" .nom (.recipient .familyMember) = [] ∧
    wives "mātṛ" .gen .brother = ["mātulānī","mātulī"] ∧
    wives "mātṛ" .nom .brother = [] ∧ wives "mātṛ" .gen .father = [] := by decide +kernel

def ta : B008.Phone := .c (.stop .retroflex .voiceless)
def na : B008.Phone := .c (.stop .retroflex .nasal)
def tyan := [ta,.c .y,B008.oral .a,na]
def erased := (B008.analyse (.affix true false) tyan).flatMap B008.Piece.lost

/-- Feminine ṛk example in SK 1232. The deity relation has already
selected ṭyaṇ. Use the retained ṭ marker for the feminine operation. -/
def verse (p : Form) : Option String := do
  guard (p.1 = .tyan)
  let a : B064.AStem := {stem := p.2,tit := decide (ta ∈ erased)}
  guard (B064.aChoice false .general .ordinary a = .ngip)
  return iast (B158.yaEdit .otherTad .feminineI (encode a.stem.data) ++ ['I'])

-- coverage: 4.1.15 | soma | The ṭ marker of ṭyaṇ triggers ṅīp on the feminine Soma verse.
-- coverage: 6.4.150 | soma | The postconsonantal y of the actually selected taddhita drops before feminine ī, yielding saumī.
-- connects: Panini.Batch.B008 | Panini.Batch.B064 | soma | The ṭ absent from ya is the marker needed for feminine suffix selection.
-- connects: Panini.Batch.B073 | Panini.Batch.B158 | soma | Carry saumya through postconsonantal -ya loss, controlling for lexical y.
theorem soma :
    B008.surface (.affix true false) tyan = [.c .y,B008.oral .a] ∧
    erased = [ta,na] ∧
    (derive "soma" .nom offering).filterMap verse = ["saumī"] ∧
    B158.yaEdit .lexical .feminineI (encode (spell "soma" .tyan).data) = "sOmy".data ∧
    (derive "soma" .gen offering).filterMap verse = [] := by decide +kernel

def agniSoma (a : B145.Association) : List String :=
  (B145.deity a .agni .soma).flatMap fun l =>
    (B195.nominal true l "soma").map (l ++ ·)

def paired (a : B145.Association) (c : Case) (r : Role) :=
  (agniSoma a).flatMap fun w => derive w c (.recipient r)

-- coverage: 6.3.27 | soma_pair | In an established pairing Agni before Soma has long ī.
-- coverage: 8.3.82 | soma_pair | Only the long first stem gives the ṣ spelling of this coordinated deity name.
-- connects: Panini.Batch.B145 | Panini.Batch.B195 | soma_pair | Verify the second-member spelling against the length selected for the first member.
-- connects: Panini.Batch.B195 | Panini.Batch.B073 | soma_pair | The paired deity key gives two derivatives where Soma alone gives ṭyaṇ.
theorem soma_pair (a : B145.Association) (c : Case) (r : Role) :
    agniSoma a = [if a = .unestablished then "agnisoma" else "agnīṣoma"] ∧
    paired a c r =
      if a ≠ .unestablished ∧ c = .nom ∧ r = .sacrificialRecipient
      then [(.yat,"agnīṣomya"),(.cha,"agnīṣomīya")] else [] := by
  cases a <;> cases c <;> cases r <;> decide

/-- A separate default aṇ example, Agni and Marut. Here the selected
affix causes both members to strengthen, and the first member has
short i. This supplement to B073 is outside the inverse inventory. -/
def agniMarut (c : Case) (r : Role) : List String := Id.run do
  if !allowed c (.recipient r) then return []
  let some i := B067.propose 42024 (.compound "agni" "marut") | return []
  if i.suffix != .aN then return []
  let (l,t) := B171.compound "agni" "marut" "aR" .offeringDvandva
  let g := if l ≠ "agni" ∧ t ≠ "marut" then B145.Grade.both else .plain
  return (B145.deity .jointOffering .agni .marut g).map (· ++ iast t.data ++ "a")

-- coverage: 7.3.21 | graded_pair | The default aṇ on the coordinated ritual pair strengthens each member.
-- coverage: 6.3.28 | graded_pair | The double grade selects āgni before the second member of āgnimāruta.
-- connects: Panini.Batch.B067 | Panini.Batch.B171 | graded_pair | The aṇ default supplies the marked suffix on the Agni and Marut pair.
-- connects: Panini.Batch.B171 | Panini.Batch.B145 | graded_pair | The two-member vṛddhi history selects the short i for the first deity.
theorem graded_pair (c : Case) (r : Role) :
    agniMarut c r = if c = .nom ∧ r = .sacrificialRecipient then ["āgnimāruta"] else [] := by
  cases c <;> cases r <;> decide


/-! ### Recovering the reading of an inflected word

Use nominative singular throughout as the *output* case. Take a
masculine interval or male relative, and a neuter offering or temporal
adjective. These gender choices are supplied by the examples. They
do not govern the case of the paraphrase input. The inverse covers
exactly the earlier tables, excluding the supplementary Agni-Marut
example and the second-order feminine uses.
-/

structure Query where
  lemma : String
  relationCase : Case
  meaning : Sense
  deriving DecidableEq, Repr

def Query.forms (q : Query) := derive q.lemma q.relationCase q.meaning

def Query.gender (q : Query) : Paradigm.Gender :=
  match q.meaning with
  | .recipient _ | .during => .neuter
  | _ => .masc

abbrev Entry := Query × List Form

def group (c : Case) (s : Sense) (rows : List Row) : List Entry :=
  rows.map fun row => (⟨row.1,c,s⟩,row.2)

def spans := [Interval.halfMonth,.month,.year]

def catalog : List Entry :=
  (spans.flatMap fun t => group .nom (.calendar t true) moons) ++
    group .nom offering (gods ++ named ++ times) ++
    group .loc .during times ++ group .gen .brother brothers ++ group .gen .father fathers

theorem catalog_eq (q : Query) (ys : List Form) (h : (q,ys) ∈ catalog) :
    q.forms = ys := by
  have eq : catalog.map (fun e => e.1.forms) = catalog.map Prod.snd := by decide +kernel
  exact List.map_eq_map_iff.mp eq (q,ys) h

structure Analysis where
  query : Query
  form : Form
  deriving DecidableEq, Repr

def inventory := catalog.flatMap fun e => e.2.map (Analysis.mk e.1)

theorem entry_iff (x : Analysis) :
    x ∈ inventory ↔ x.query ∈ catalog.map Prod.fst ∧ x.form ∈ x.query.forms := by
  obtain ⟨q,f⟩ := x
  simp only [inventory,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨q',ys⟩,h,f',hf,e⟩
    cases e
    exact ⟨⟨(_,ys),h,rfl⟩,by simpa only [catalog_eq _ _ h] using hf⟩
  · rintro ⟨⟨⟨q',ys⟩,h,rfl⟩,hf⟩
    exact ⟨(_,ys),h,_,by simpa only [catalog_eq _ _ h] using hf,rfl⟩

def nominative (x : Analysis) := x.form.2 ++ if x.query.gender = .neuter then "m" else "ḥ"

-- connects: Panini.Batch.B073 | Panini.Grammar.Paradigm | nominative_exact | Every recorded output is an actual a-stem and its fast nominative spelling agrees with the ordinary inflectional model.
theorem nominative_exact (x : Analysis) (h : x ∈ inventory) :
    x.form ∈ x.query.forms ∧
    Paradigm.forms (x.form.2.dropRight 1) x.query.gender .nom .sg = [nominative x] := by
  have all : inventory.map (fun y => y.form.2.dropRight 1 ++ "a") =
      inventory.map (fun y => y.form.2) := by decide +kernel
  have hs : x.form.2.dropRight 1 ++ "a" = x.form.2 := List.map_eq_map_iff.mp all x h
  refine ⟨((entry_iff x).mp h).2, ?_⟩
  let b := x.form.2.dropRight 1
  have word : ∀ g : Paradigm.Gender, Paradigm.forms b g .nom .sg =
      [b ++ "a" ++ (if g = .neuter then "m" else "ḥ")] := by
    have tm (v : Bool) : Paradigm.tails .masc v .nom .sg = ["aḥ"] := by cases v <;> decide
    have tn (v : Bool) : Paradigm.tails .neuter v .nom .sg = ["am"] := by cases v <;> decide
    intro g
    cases g <;> simp [Paradigm.forms, tm, tn, String.append_assoc] <;> rfl
  rw [word, show b ++ "a" = x.form.2 from hs]
  rfl

def parse (word : String) : List Analysis :=
  inventory.filter fun x => nominative x == word

theorem parse_iff (word : String) (x : Analysis) :
    x ∈ parse word ↔ (x.query ∈ catalog.map Prod.fst ∧ x.form ∈ x.query.forms) ∧
      nominative x = word := by
  simp [parse,entry_iff]

def readings (x : Analysis) : List Analysis :=
  let w := x.query.lemma
  match x.query.meaning with
  | .calendar .. => spans.map fun t => ⟨⟨w,.nom,.calendar t true⟩,x.form⟩
  | _ =>
    if w ∈ times.map Prod.fst then
      [⟨⟨w,.nom,offering⟩,x.form⟩,⟨⟨w,.loc,.during⟩,x.form⟩]
    else [x]

/-- The only ambiguities are the span of a calendar name and the
transfer between a time deity and an ordinary temporal adjective.
Neither phenomenon loses the input lemma or affix within this sample. -/
theorem recovery (x : Analysis) (h : x ∈ inventory) :
    parse (nominative x) = readings x := by
  have eq : inventory.map (fun y => parse (nominative y)) = inventory.map readings := by
    decide +kernel
  exact List.map_eq_map_iff.mp eq x h

theorem counts :
    inventory.length = 77 ∧ inventory.Nodup ∧
    (inventory.map nominative).eraseDups.length = 50 := by decide +kernel

theorem recovered_words :
    parse "māsikam" =
      [⟨⟨"māsa",.nom,offering⟩,(.thanj,"māsika")⟩,
       ⟨⟨"māsa",.loc,.during⟩,(.thanj,"māsika")⟩] ∧
    (parse "phālgunikaḥ").length = 3 ∧
    parse "pitryam" = [⟨⟨"pitṛ",.nom,offering⟩,(.yat,"pitrya")⟩] ∧
    parse "pitṛvyaḥ" = [⟨⟨"pitṛ",.gen,.brother⟩,(.vyat,"pitṛvya")⟩] ∧
    parse "mahendrīyam" = [⟨⟨"mahendra",.nom,offering⟩,(.cha,"mahendrīya")⟩] ∧
    parse "mahendram" = [] ∧ parse "śukrīyam" = [] := by decide +kernel

end Panini.Derivation.DeityChoices
