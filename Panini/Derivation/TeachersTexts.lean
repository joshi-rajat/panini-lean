import Panini.Derivation.StudyForms
import Panini.Batch.B126
import Panini.Batch.B197

/-!
# From a teacher's name to the nominative of the students

4.3.101–111 in a selection of traditions. Inputs are lexical analyses,
including an immediate teacher where relevant. The biographies and the
ancient attribution are traditional examples from the commentaries.
We compare an independent formation of the inner stem with Provenance,
then extend the thematic nominatives of StudyForms to the -in class.
The target is a masculine student or knower at pause. No accents, no
independent use of the restricted text names and no general treatment
of unrelated works by a named teacher.

Kāśikāvṛtti, including Nyāsa on 108 and 110 and Bālamanoramā on 104.
For 109 we use the spelling of the sūtra heading and the stem in
chāgaleyinaḥ. Manuscript readings with a nasal are outside the sample.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.106.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.108.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.111.htm
-/

namespace Panini.Derivation.TeachersTexts

open Batch Grammar
open B063 (Count)
open Provenance (Course)

inductive Subject where
  | course (k : Course)
  | varatantu | khandika | ukha | kaushika
  | haridru | tumburu | ulapa | tandya
  | aitareya | kathaShatha
  deriving DecidableEq, Repr

def Subject.speaker : Subject → B084.Speaker
  | .course k => k.speaker
  | .varatantu => {name := "varatantu"}
  | .khandika => {name := "khaṇḍika"}
  | .ukha => {name := "ukha"}
  | .kaushika => {name := "kauśika", sage := true}
  | .haridru => {name := "haridru", lineage := ["kalāpin","vaiśampāyana"]}
  | .tumburu => {name := "tumburu", lineage := ["kalāpin","vaiśampāyana"]}
  | .ulapa => {name := "ulapa", lineage := ["kalāpin","vaiśampāyana"]}
  | .tandya => {name := "tāṇḍya", lineage := ["vaiśampāyana"]}
  | .aitareya => {name := "aitareya", sage := true, ancient := true}
  | .kathaShatha => {name := "kaṭhaśāṭha"}

def Subject.genre : Subject → B084.Genre
  | .course k => k.genre
  | .kaushika => .kalpa
  | .aitareya | .tandya => .brahmana
  | _ => .mantra

def Subject.prior : Subject → B084.Affix
  | .course k => k.prior
  | .kaushika | .aitareya | .tandya => .cha
  | _ => .«aṇ»

def proposal (x : Subject) := B084.transmission x.speaker x.genre x.prior

inductive Suffix where
  | an | cha | chan | nini | ini | dhinuk | luk
  deriving DecidableEq, Repr

def standard : Option B084.Affix → Option Suffix
  | none => some .luk
  | some .«aṇ» => some .an
  | some .cha => some .cha
  | some .«chaṇ» => some .chan
  | some .«ṇini» => some .nini
  | _ => none

def special : B085.Affix → Option Suffix
  | .«aṇ» => some .an
  | .«ḍhinuk» => some .dhinuk
  | .«ṇini» => some .nini
  | .ini => some .ini
  | _ => none

/-- A failed teacher/manual pairing has no special derivation here.
Only Kaṭha and Caraka have inner luk in this inventory. -/
def resolve (x : Subject) (p : B084.Plan) : Option Suffix :=
  match x with
  | .course (.paired t w) => (B085.proclaimed t w).head?.bind special
  | _ => standard p.visible

def selected (x : Subject) := resolve x (proposal x)

def valid : Subject → Prop
  | .course k => Provenance.valid k
  | _ => True

instance (x : Subject) : Decidable (valid x) := by
  cases x <;> unfold valid <;> infer_instance

theorem selection_iff (x : Subject) : (selected x).isSome = true ↔ valid x := by
  cases x with
  | course k =>
    cases k with
    | grammar s => cases s <;> decide
    | paired t w => cases t <;> cases w <;> decide
    | _ => decide
  | _ => decide

/-! ## The inner stem

Use SLP1 for local edits and IAST on both public boundaries. The only
-in inputs to aṇ in this sample use the vārttika on ṭi loss cited at
4.3.108, which overrides 6.4.164 for Kalāpin. Pārāśarya and Tāṇḍya
are the two patronymic -ya bases. We use the marker-free ḍhin after
segmentation of ḍhinuk and keep its k for the grade test.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.164.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.151.htm
-/

private def encode : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'E' :: encode cs
  | 'a' :: 'u' :: cs => 'O' :: encode cs
  | 'k' :: 'h' :: cs => 'K' :: encode cs
  | 'ṭ' :: 'h' :: cs => 'W' :: encode cs
  | 'c' :: 'h' :: cs => 'C' :: encode cs
  | 'b' :: 'h' :: cs => 'B' :: encode cs
  | c :: cs =>
    let s := match c with
      | 'ā' => 'A' | 'ī' => 'I' | 'ṛ' => 'f' | 'ṇ' => 'R'
      | 'ḍ' => 'q' | 'ś' => 'S' | 'ṣ' => 'z' | _ => c
    s :: encode cs

def display (xs : List Char) : String := String.join (xs.map fun
  | 'A' => "ā" | 'I' => "ī" | 'E' => "ai" | 'O' => "au" | 'f' => "ṛ"
  | 'K' => "kh" | 'W' => "ṭh" | 'C' => "ch" | 'B' => "bh" | 'R' => "ṇ"
  | 'q' => "ḍ" | 'S' => "ś" | 'z' => "ṣ" | c => String.singleton c)

def Suffix.marker : Suffix → B170.Marker
  | .an | .chan | .nini => .nit
  | .dhinuk => .kit
  | .cha | .ini | .luk => .plain

def Suffix.exponent : Suffix → List Char
  | .an => ['a']
  | .cha | .chan => B159.expandInitial ['C','a']
  | .nini | .ini => ['i','n']
  | .dhinuk => B159.expandInitial ['Q','i','n']
  | .luk => []

def exposed (b : String) (a : Suffix) : List Char :=
  let cs := encode b.toList
  if a = .luk then cs else
    let strong := B170.strengthen (.taddhita a.marker false) cs
    let y := if b ∈ ["pārāśarya","tāṇḍya"] then B158.YSource.patronymic else .otherTad
    let f := B158.Next.tad .other
    let cut := B158.nEdit f strong
    B158.uEdit f (B158.yaEdit y f cut)

/-- All overt exponents are vowel-initial. Only o from final u
needs an ec expansion on this set of bases. -/
def join (cs ending : List Char) : List Char :=
  if cs.getLast? = some 'o' ∧ ending.head?.any B158.vowel = true then
    cs.dropLast ++ (B126.beforeVowel (.p .o)).filterMap (fun
      | .p .a => some 'a' | .p .v => some 'v' | _ => none) ++ ending
  else cs ++ ending

def underlying (b : String) (a : Suffix) : List Char :=
  join (exposed b a) a.exponent

def base (x : Subject) : Option (List Char) :=
  (selected x).map (underlying (proposal x).stem)

def spell (x : Subject) := (base x).map display

-- connects: Panini.Derivation.Provenance | Panini.Batch.B158 | agreement | The inner title of every licensed earlier course agrees with the independent boundary edits, including ṭi loss.
-- connects: Panini.Batch.B085 | Panini.Batch.B159 | agreement | The special orders for the manuals and two pupils feed the same exponent routine as the other traditions.
theorem agreement (k : Course) :
    spell (.course k) = (Provenance.transmit k .instr .promulgate).map (·.stem) := by
  cases k with
  | grammar s => cases s <;> decide
  | paired t w => cases t <;> cases w <;> decide
  | _ => decide

-- coverage: 4.3.108 | kalapin_exception | The Kalāpin reading loses in before the special aṇ despite the general non-patronymic retention rule.
-- coverage: 6.4.164 | kalapin_exception | Identify the precise difference between general in retention and the lexical vārttika used here.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | kalapin_exception | The lexical exception restores ṭi deletion at a boundary where ordinary non-patronymic aṇ preserves in.
theorem kalapin_exception :
    let k := Subject.course (.paired .«kalāpin» .vedic)
    (proposal k).suffix = .«ṇini» ∧ selected k = some .an ∧
    B159.nBases (.i "kalAp".toList) (.an .other) = ["kalApin".toList] ∧
    B158.nEdit (.tad .other) "kalApin".toList = "kalAp".toList ∧
    exposed (proposal k).stem .an = "kAlAp".toList ∧
    spell k = some "kālāpa" ∧ spell k ≠ some "kālāpina" := by decide

-- coverage: 4.3.109 | chagalin_exception | Replacing the direct-pupil ṇini by ḍhinuk gives eyin after the same ṭi loss.
-- coverage: 6.4.144 | chagalin_exception | Chagalin supplies chāgal before either vowel-initial suffix.
-- connects: Panini.Batch.B084 | Panini.Batch.B085 | chagalin_exception | The direct-pupil trigger produces a provisional choice superseded by the name-specific one.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | chagalin_exception | The reduced stem combines with expanded ḍh to give the longer exponent.
theorem chagalin_exception :
    let k := Subject.course (.paired .chagalin .vedic)
    (proposal k).suffix = .«ṇini» ∧ selected k = some .dhinuk ∧
    exposed (proposal k).stem .dhinuk = "CAgal".toList ∧
    spell k = some "chāgaleyin" ∧
    display (underlying (proposal k).stem .nini) = "chāgalin" := by decide

-- coverage: 4.3.102 | u_results | Varatantu gives chaṇ with the same final-u treatment as the two ṇini examples.
-- coverage: 4.3.104 | u_results | The direct students Haridru and Tumburu yield ṇini with a visible av boundary.
-- coverage: 6.4.146 | u_results | Three u-final transmitters receive guṇa before the selected suffixes.
-- coverage: 6.1.78 | u_results | Each resulting o is expanded before the independently computed vowel-initial exponent.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | u_results | The final vowel from taddhita guṇa supplies the input of the av junction.
theorem u_results :
    [Subject.varatantu,.haridru,.tumburu].map selected = [some .chan,some .nini,some .nini] ∧
    exposed "varatantu" .chan = "vAratanto".toList ∧
    exposed "haridru" .nini = "hAridro".toList ∧ exposed "tumburu" .nini = "tOmburo".toList ∧
    [Subject.varatantu,.haridru,.tumburu].map spell =
      [some "vāratantavīya",some "hāridravin",some "taumburavin"] ∧
    B084.simpleStem (proposal .haridru) = none := by decide

/-- The control changes only the sequence of earlier teachers, never
the speaker or the mantra reading. -/
-- coverage: 4.3.104 | direct_only | A remote Kalāpin or Vaiśampāyana cannot justify the ṇini rendering of Haridru.
theorem direct_only (teachers : List String) :
    let p := B084.transmission {Subject.haridru.speaker with lineage := teachers} .mantra .«aṇ»
    (standard p.visible).map (fun a => display (underlying p.stem a)) = some "hāridravin" ↔
      (∃ rest, teachers = "kalāpin" :: rest) ∨
      (∃ rest, teachers = "vaiśampāyana" :: rest) := by
  rw [← B084.pupil_iff "haridru" teachers (by decide) (by decide)]
  let a := B084.spokenAffix {name := "haridru", lineage := teachers} .mantra .«aṇ»
  change (standard (some a)).map (fun f => display (underlying "haridru" f)) =
    some "hāridravin" ↔ a = .«ṇini»
  cases a <;> decide

/-! ## Outer study and nominative formation

The second step is required even when the first suffix has disappeared.
We ask whether there is an elided student or knower suffix. We need
only elision here. The Bālamanoramā and Nyāsa on 108 differ on the
identity of that silent suffix for Kālāpa. B075 uses aṇ uniformly as
a representative, and the theorem below projects to the common test.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

structure Frame where
  expounder : B084.Case := .instr
  act : B084.Activity := .promulgate
  text : B075.Vibhakti := .acc
  studies : Bool := true
  knows : Bool := false
  deriving DecidableEq, Repr

def Frame.authorized (f : Frame) : Prop :=
  f.expounder = .instr ∧ f.act = .promulgate ∧
  f.text = .acc ∧ (f.studies = true ∨ f.knows = true)

instance (f : Frame) : Decidable f.authorized := by
  unfold Frame.authorized
  infer_instance

def agent (f : Frame) : Option Unit :=
  B075.license () (f.text = .acc ∧ (f.studies = true ∨ f.knows = true))

-- coverage: 4.2.59 | agent_iff | Either recitation or knowledge suffices, with the text in the accusative.
-- coverage: 4.2.64 | agent_iff | Every successful prokta agent formation hides its own suffix, independently of the inner stem.
theorem agent_iff (f : Frame) (t : B075.Tradition) :
    agent f = some () ↔ ∃ a, B075.study (.prokta t) f.text f.studies f.knows = some (.elided a) := by
  simp [agent, B075.license, B075.proktaLuk]
  cases f.studies <;> simp

def student (x : Subject) (f : Frame) : Option (List Char) := do
  let p ← B084.prokta x.speaker f.expounder f.act x.genre x.prior
  let a ← resolve x p
  let _ ← agent f
  return underlying p.stem a

-- coverage: 4.3.101 | student_eq | No inner or outer exception bypasses the instrumental promulgator and the selected speech act.
-- connects: Panini.Batch.B084 | Panini.Batch.B075 | student_eq | The inner case of the expounder and the outer case of the text govern the same analysis independently.
theorem student_eq (x : Subject) (f : Frame) :
    student x f = if f.authorized then base x else none := by
  by_cases hc : f.expounder = .instr
  · by_cases ha : f.act = .promulgate
    · by_cases h : f.text = .acc ∧ (f.studies = true ∨ f.knows = true)
      · simp [Frame.authorized, h, hc, ha, student, B084.prokta, agent, B075.license,
          base, selected, proposal]
        cases resolve x (B084.transmission x.speaker x.genre x.prior) <;> rfl
      · simp [Frame.authorized, h, hc, ha, student, B084.prokta, agent, B075.license]
    · simp [Frame.authorized, hc, ha, student, B084.prokta]
  · simp [Frame.authorized, hc, student, B084.prokta]

theorem eligible (x : Subject) (f : Frame) :
    (student x f).isSome = true ↔ f.authorized ∧ valid x := by
  rw [student_eq]
  split <;> simp [*, base, selection_iff]

/-- Correct precisely the n which survives in the strong -in endings.
The prefix passed to the earlier window is the material *before* in.
The singular tail ī has no remaining n to convert. -/
def nasalTail (pre : List Char) (tail : String) : String :=
  match tail.toList with
  | 'i' :: 'n' :: rest => display ['i', B197.inPada (pre ++ ['i'])] ++ String.mk rest
  | _ => tail

def nominatives (cs : List Char) (n : Count) : List String :=
  match cs.reverse with
  | 'a' :: back => Paradigm.forms (display back.reverse) .masc .nom n
  | 'n' :: 'i' :: back =>
    let pre := back.reverse
    (Possessor.inTails n).map fun t => display pre ++ nasalTail pre t
  | _ => []

def forms (x : Subject) (f : Frame) (n : Count) :=
  (student x f).toList.flatMap (nominatives · n)

def ordinary (x : Subject) (n : Count) := (base x).toList.flatMap (nominatives · n)

theorem forms_eq (x : Subject) (f : Frame) (n : Count) :
    forms x f n = if f.authorized then ordinary x n else [] := by
  rw [forms, student_eq]
  split <;> rfl

-- coverage: 8.4.2 | in_forms | The surviving n of the dual and plural depends on a transparent path to a trigger through i.
-- connects: Panini.Derivation.Possessor | Panini.Batch.B197 | in_forms | Apply the whole-word nasal test only after the preexisting nominative window preserves an n.
theorem in_forms (pre : List Char) (n : Count) :
    nominatives (pre ++ ['i','n']) n = [display pre ++
      match n with
      | .sg => "ī"
      | .du => if B197.inPada (pre ++ ['i']) = 'R' then "iṇau" else "inau"
      | .pl => if B197.inPada (pre ++ ['i']) = 'R' then "iṇaḥ" else "inaḥ"] := by
  simp only [nominatives, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.append_nil, List.cons_append, List.nil_append, List.reverse_reverse]
  unfold nasalTail B197.inPada
  cases B197.scan false (pre ++ ['i']).reverse <;> cases n <;> rfl

private theorem thematic (k : Course) (hk : Provenance.valid k)
    (ha : (Provenance.expected k).data.getLast? = some 'a') (n : Count) :
    ordinary (.course k) n =
      Paradigm.forms ((Provenance.expected k).dropRight 1) .masc .nom n := by
  cases k with
  | grammar s => cases s <;> exact List.append_nil _
  | paired t w =>
    change w = Provenance.assignment t at hk
    subst w
    cases t <;> first | contradiction | exact List.append_nil _
  | _ => first | contradiction | exact List.append_nil _

-- connects: Panini.Derivation.StudyForms | Panini.Derivation.Provenance | thematic_agreement | The extended student derivation preserves every valid a-final result of the earlier program on all three nominatives.
theorem thematic_agreement (k : Course) (hk : Provenance.valid k)
    (ha : (Provenance.expected k).data.getLast? = some 'a')
    (v : B075.Vibhakti) (r u : Bool) (n : Count) :
    forms (.course k) {text := v, studies := r, knows := u} n =
      StudyForms.pupils k v r u n := by
  rw [forms_eq, thematic k hk ha, StudyForms.pupils_eq k hk ha]
  simp [Frame.authorized]

-- coverage: 4.3.102 | four_plurals | All four named transmitters have chaṇ in the Vedic selection. A verse retains aṇ for Tittiri.
-- connects: Panini.Batch.B084 | Panini.Grammar.Paradigm | four_plurals | Four chaṇ selections give nominative plurals in īyāḥ after the student suffix disappears.
theorem four_plurals :
    [Subject.course .tittiri,.varatantu,.khandika,.ukha].map selected =
      [some .chan,some .chan,some .chan,some .chan] ∧
    [Subject.course .tittiri,.varatantu,.khandika,.ukha].map (fun x => forms x {} .pl) =
      [["taittirīyāḥ"],["vāratantavīyāḥ"],["khāṇḍikīyāḥ"],["aukhīyāḥ"]] ∧
    B084.spokenAffix Course.tittiri.speaker .verse .«aṇ» = .«aṇ» := by decide

-- coverage: 4.3.103 | in_plurals | The two Kalpa sages give nominatives in inaḥ while the non-sage Kāśyapa control retains cha.
-- coverage: 4.3.104 | in_plurals | Four immediate pupils have ṇini with both dental and retroflex realizations of n.
-- coverage: 4.3.105 | in_plurals | Two ancient Brāhmaṇa readings yield bhāllavinaḥ and aitareyiṇaḥ.
-- coverage: 4.3.106 | in_plurals | The joint Kaṭhaśāṭha and simple Śaunaka yield ṇini, absent in Śaunaka's phonetics.
-- connects: Panini.Batch.B084 | Panini.Derivation.Possessor | in_plurals | The surviving ṇini stems now use the strong ending operations for the in class.
theorem in_plurals :
    [Subject.course .kasyapa,.kaushika,.haridru,.tumburu,.ulapa,.tandya,
     .course .bhallava,.aitareya,.course .saunaka,.kathaShatha].map (fun x => forms x {} .pl) =
      [["kāśyapinaḥ"],["kauśikinaḥ"],["hāridraviṇaḥ"],["taumburaviṇaḥ"],
       ["aulapinaḥ"],["tāṇḍinaḥ"],["bhāllavinaḥ"],["aitareyiṇaḥ"],
       ["śaunakinaḥ"],["kāṭhaśāṭhinaḥ"]] ∧
    B084.simpleStem (B084.transmission {name := "kāśyapa"} .kalpa .cha) =
      some "kāśyapīya" ∧
    B084.simpleStem (B084.transmission Course.saunaka.speaker .phonetics .cha) =
      some "śaunakīya" := by decide

-- coverage: 4.3.107 | luk_difference | In the Vedic Kaṭha and Caraka readings inner luk suppresses two different suffixes and blocks strengthening. The joint name keeps ṇini.
-- connects: Panini.Batch.B084 | Panini.Batch.B170 | luk_difference | Compare the ordinary verse grade with the unchanged bases after inner luk, then decline as students.
theorem luk_difference :
    (proposal (.course .katha)).suffix = .«ṇini» ∧
    (proposal (.course .caraka)).suffix = .«aṇ» ∧
    [Subject.course .katha,.course .caraka,.kathaShatha].map selected =
      [some .luk,some .luk,some .nini] ∧
    [Subject.course .katha,.course .caraka].map (fun x => forms x {} .pl) =
      [["kaṭhāḥ"],["carakāḥ"]] ∧
    [Course.katha, .caraka].map (fun k =>
      (standard (B084.transmission k.speaker .verse k.prior).visible).map
        (fun a => display (underlying k.speaker.name a))) =
      [some "kāṭha",some "cāraka"] := by decide

-- coverage: 4.3.110 | manual_plurals | The monk and actor manuals take ṇini for the corresponding teachers, with y or ṭi deletion and independent nasal environments.
-- coverage: 4.3.111 | manual_plurals | The two corresponding ini results retain their initial grades, unlike hypothetical ṇini.
-- coverage: 6.4.151 | manual_plurals | Pārāśarya loses the postconsonantal y of the patronymic before ṇini.
-- connects: Panini.Batch.B085 | Panini.Batch.B197 | manual_plurals | The two ordered manuals of each rule feed a nasal test which distinguishes pārāśariṇaḥ from the other plurals.
theorem manual_plurals :
    [B085.Teacher.«pārāśarya», .«śilālin», .karmanda, .«kṛśāśva»].map
      (fun t => forms (.course (.paired t (Provenance.assignment t))) {} .pl) =
       [["pārāśariṇaḥ"],["śailālinaḥ"],["karmandinaḥ"],["kṛśāśvinaḥ"]] ∧
    exposed "pārāśarya" .nini = "pArASar".toList ∧
    display (underlying "karmanda" .nini) = "kārmandin" ∧
    display (underlying "kṛśāśva" .nini) = "kārśāśvin" ∧
    forms (.course (.paired .karmanda .«naṭaSūtra»)) {} .pl = [] := by decide

/-! ## Recovery

Generate the index through all teacher/work combinations. In particular,
there is no manual exclusion list in the inverse engine. Failed pairings
contribute no words. Only the two understood activities remain ambiguous.
-/

def subjects : List Subject :=
  let teachers : List B085.Teacher :=
    [.«kalāpin»,.chagalin,.«pārāśarya»,.«śilālin»,.karmanda,.«kṛśāśva»]
  let works : List B085.Work := [.vedic,.«bhikṣuSūtra»,.«naṭaSūtra»,.other]
  let basic : List Course := [.grammar .«pāṇini»,.grammar .«āpiśali»,.katha,.caraka,
    .tittiri,.kasyapa,.bhallava,.saunaka]
  basic.map Subject.course ++
    (teachers.flatMap fun t => works.map (fun w => .course (.paired t w))) ++
    [.varatantu,.khandika,.ukha,.kaushika,.haridru,.tumburu,.ulapa,.tandya,.aitareya,.kathaShatha]

theorem all_subjects (x : Subject) : x ∈ subjects := by
  cases x with
  | course k =>
    cases k with
    | grammar s => cases s <;> decide
    | paired t w => cases t <;> cases w <;> decide
    | _ => decide
  | _ => decide

def numbers : List Count := [.sg,.du,.pl]

theorem all_numbers (n : Count) : n ∈ numbers := by cases n <;> decide

def index : List (String × Subject × Count) :=
  subjects.flatMap fun x => numbers.flatMap fun n =>
    (ordinary x n).map fun w => (w,x,n)

theorem indexed (w : String) (x : Subject) (n : Count) :
    (w,x,n) ∈ index ↔ w ∈ ordinary x n := by
  simp only [index, List.mem_flatMap, List.mem_map, Prod.mk.injEq, all_subjects,
    all_numbers, true_and]
  constructor
  · rintro ⟨y,m,s,h,rfl,rfl,rfl⟩
    exact h
  · exact fun h => ⟨x,n,w,h,rfl,rfl,rfl⟩

theorem distinct : (index.map Prod.fst).Nodup := by decide +kernel

def recover (s : String) : Option (Subject × Count) := index.lookup s

private theorem lookup_exact (keys : List (String × Subject × Count))
    (h : (keys.map Prod.fst).Nodup) (w : String) (r : Subject × Count) :
    keys.lookup w = some r ↔ (w,r) ∈ keys := by
  induction keys with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨s,p⟩ := a
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hs : w = s
    · subst s
      have absent : (w,r) ∉ rest := fun hx => h.1 (List.mem_map.mpr ⟨_,hx,rfl⟩)
      simp [absent, eq_comm]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hs, hs, ih h.2]

theorem recover_iff (w : String) (x : Subject) (n : Count) :
    recover w = some (x,n) ↔ w ∈ ordinary x n := by
  rw [recover, lookup_exact index distinct, indexed]

theorem inverse (x : Subject) (f : Frame) (n : Count) (s : String) :
    s ∈ forms x f n ↔ f.authorized ∧ recover s = some (x,n) := by
  rw [forms_eq, recover_iff]
  split <;> simp [*]

theorem ambiguity (x : Subject) (v : B075.Vibhakti) (n : Count) :
    forms x {text := v, studies := true, knows := false} n =
      forms x {text := v, studies := false, knows := true} n := by
  simp [forms_eq, Frame.authorized]

private theorem check_lengths :
    ∀ x ∈ subjects, ∀ n ∈ numbers, (ordinary x n).length = if valid x then 1 else 0 := by
  decide +kernel

-- coverage: 4.3.110 | form_count | The paired ṇini manuals have one result in each number. All crossed manual pairings contribute none.
-- coverage: 4.3.111 | form_count | The two ini pairings also yield exactly one form per number after all role and case tests.
theorem form_count (x : Subject) (f : Frame) (n : Count) :
    (forms x f n).length = if f.authorized ∧ valid x then 1 else 0 := by
  rw [forms_eq]
  by_cases h : f.authorized
  · simpa only [h, if_true, true_and] using check_lengths x (all_subjects x) n (all_numbers n)
  · simp [h]

theorem inverse_checks :
    index.length = 72 ∧
    recover "hāridravī" = some (.haridru,.sg) ∧
    recover "hāridraviṇau" = some (.haridru,.du) ∧
    recover "hāridraviṇaḥ" = some (.haridru,.pl) ∧
    recover "hāridravinaḥ" = none ∧
    recover "pārāśarinaḥ" = none ∧ recover "kārmandinaḥ" = none ∧
    recover "kālāpināḥ" = none ∧ recover "kālāpāḥ" =
      some (.course (.paired .«kalāpin» .vedic), .pl) := by
  decide +kernel

end Panini.Derivation.TeachersTexts
