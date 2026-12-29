import Panini.Batch.B008
import Panini.Batch.B023
import Panini.Batch.B038
import Panini.Batch.B049
import Panini.Batch.B050
import Panini.Batch.B051
import Panini.Batch.B053
import Panini.Batch.B126
import Panini.Batch.B128
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B175

/-!
# Action, agent and named participant in the ghañ section

The Kāśikā on 3.3.16–27 supplies the contrasts, including the proviso
on spṛś, the non-name example lābha, the two bracketings with pra
and bhū, and the exceptional ac readings of nī. For measurement we
follow the Nyāsa on 20, with nis + ci and the competing ap of 58.
We also admit the explicit ā + ru alternation of 50.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm

This is a comparison of ghañ, ac and ap, including the indicated
agentive ac competitor. It does not exhaust agent suffixes, feminine
derivation, alternative treatments under bahulam or Vedic exceptions.
The generic selector assumes a meaningful combination of root, prefix
and role. The inverse ranges over the explicit readings below. Forms
are unaccented stems, so loss of accent can lose affix information.
-/

namespace Panini.Derivation.ActionMeaning

open Panini.Batch

abbrev Suffix := B049.Nominal

inductive Root where
  | pad | ruj | vish | sprsh | sr | pac | tyaj | throw | labh | ci
  | study | go | ru | yu | dru | du | shri | nii | bhu | kshu | hear | stu | flow
  deriving Repr, DecidableEq

inductive Prefix where
  | bare | sam | upa | adhi | pra | nis | vi | ava | ud | aa
  deriving Repr, DecidableEq

/-- The two special ac readings at 24 and 26 are individually cited.
We never infer a free option to use ac with any nī. -/
inductive Context where
  | ordinary | royalPolicy | assessment
  deriving Repr, DecidableEq

structure Query where
  root : Root
  pre : Prefix := .bare
  use : B053.Use := B053.action
  quality : B049.Quality := .ordinary
  amount : Option B049.Amount := none
  context : Context := .ordinary
  deriving Repr

def agent : B053.Use := ⟨.agent, false⟩
def patient (named : Bool) : B053.Use := ⟨.patient, named⟩

def meaning (u : B053.Use) (q : B049.Quality) : B049.Meaning :=
  match u.role with
  | .event => .action
  | .agent => .participant .agent u.named q
  | .patient => .participant .object u.named q
  | .instrument => .participant .instrument u.named q
  | .locus => .participant .locus u.named q

def Root.early : Root → Option B049.Root
  | .pad => some .pad | .ruj => some .ruj | .vish => some .vish
  | .sprsh => some .sprsh | .sr => some .sr | .pac => some .pac
  | .tyaj => some .tyaj | .throw => some .asThrow | .ci => some .ci
  | .study => some .iStudy | .go => some .iGo | .ru => some .ru
  | .yu => some .yu | .dru => some .dru | .du => some .du
  | _ => none

/-- Bare here also stands for the lack of a *relevant* prefix test
in the first selector. The separate cases ā + ru and nis + ci below
supply their own positive and negative rules. -/
def Prefix.early : Prefix → Option B049.Preverb
  | .sam => some .sam | .upa => some .upa
  | .adhi => some .adhi | .pra => some .pra
  | _ => none

def Root.later : Root → Option B050.Root
  | .shri => some .shri | .nii => some .nii | .bhu => some .bhu
  | .kshu => some .kshu | .hear => some .hear | .dru => some .dru
  | .stu => some .stu | .flow => some .flow
  | _ => none

def Prefix.later : Prefix → B050.Preverb
  | .sam => .sam | .upa => .upa | .pra => .pra | .vi => .vi
  | .ava => .ava | .ud => .ud | .aa => .aa | .nis => .nir
  | .adhi | .bare => .bare

def early (q : Query) : Option Suffix := do
  let root ← q.root.early
  B049.nominal ⟨root, q.pre.early⟩ (meaning q.use q.quality) q.amount

def later (q : Query) : Bool :=
  q.pre != .adhi && q.root.later.any fun r =>
    (B050.selectGhan q.pre.later r .ordinary).isSome

def fromBase : B051.Base → Suffix
  | .ghan => .ghan | .ac => .ac | .ap => .ap

def fromAffix : B051.Affix → Option Suffix
  | .ghan => some .ghan | .ac => some .ac | .ap => some .ap
  | _ => none

def background (r : Root) : Suffix :=
  fromBase (B051.byEnding (match r with
    | .nii => .ii | .shri | .ci | .study | .go => .i
    | .bhu => .uu
    | .dru | .flow | .du | .yu | .ru | .hear | .kshu | .stu => .u
    | .sr => .shortR
    | _ => .medialA ""))

def citedAc (q : Query) : Bool :=
  q.root == .nii && ((q.pre == .bare && q.context == .royalPolicy) ||
    (q.pre == .ud && q.context == .assessment))

/-- Agents have their own domain. Besides afflictive spṛś, the
commentary explicitly admits a pacādi ac for ordinary touching. -/
def agentPaths (q : Query) : List Suffix :=
  if q.root = .sprsh ∧ q.quality ≠ .affliction then [.ac]
  else if q.root = .pac ∧ B038.groupAffix "pac" false q.use.named = some .ac
    then [.ac]
  else (early q).toList

def choose (q : Query) : List Suffix :=
  if q.use.role = .agent then agentPaths q
  else if q.root = .labh ∧ q.use.role = .patient ∧ q.pre = .bare then [.ghan]
  else if !B053.eligible q.use then []
  else if q.amount.isSome then [(early q).getD .ghan]
  else if citedAc q then [.ac]
  else if q.root = .ci ∧ q.pre = .nis then [fromBase (B051.defaultOf .ci .nis)]
  else if q.root = .ru ∧ q.pre = .aa then
    (B051.choices .ru .aa .ordinary).filterMap fromAffix
  else if q.root = .ru ∧ q.pre ≠ .bare then [.ghan]
  else if later q then [.ghan]
  else [(early q).getD (background q.root)]

-- connects: Panini.Batch.B049 | Panini.Batch.B053 | role_gate | Every represented role passes the inherited event or name gate or has a separate early agent licence.
-- coverage: 3.3.18 | role_gate | An event passes independently of its naming status in 3.3.16–23.
-- coverage: 3.3.19 | role_gate | For object, instrument and locus the inherited route requires a name, before the lābha exception.
theorem role_gate (b : B049.Base) (u : B053.Use) (q : B049.Quality)
    (amount : Option B049.Amount) :
    (B049.nominal b (meaning u q) amount).isSome =
      (B053.eligible u || (u.role == .agent && B049.agentLicense b.root q)) := by
  rcases u with ⟨r, n⟩
  cases r <;> cases n <;> simp [meaning, B049.nominal, B053.eligible]
  all_goals split <;> simp_all

-- connects: Panini.Batch.B049 | Panini.Batch.B050 | running | Sam + dru inherits the early rule and pra + dru corrects its provisional ap using the later rule.
-- coverage: 3.3.23 | running | Sam + dru takes ghañ throughout the inherited event and non-agent name domain.
-- coverage: 3.3.27 | running | Pra + dru also takes ghañ despite its early weak grade, while bare dru keeps ap.
theorem running (u : B053.Use) :
    let q : Query := { root := .dru, use := u }
    (early {q with pre := .pra}).toList = (if B053.eligible u then [.ap] else []) ∧
    choose {q with pre := .pra} = (if B053.eligible u then [.ghan] else []) ∧
    choose {q with pre := .sam} = (if B053.eligible u then [.ghan] else []) ∧
    choose q = (if B053.eligible u then [.ap] else []) := by
  rcases u with ⟨r, n⟩
  cases r <;> cases n <;> decide


/-! ## From a suffix with markers to the root plus a -/

def citation : Suffix → List B008.Phone
  | .ghan => [.c (.stop .velar .voicedAsp), B008.oral .a, .c (.stop .palatal .nasal)]
  | .ac => [B008.oral .a, .c (.stop .palatal .voiceless)]
  | .ap => [B008.oral .a, .c (.stop .labial .voiceless)]

def markers (k : Suffix) :=
  (B008.analyse (.affix false false) (citation k)).flatMap B008.Piece.lost

def visible (k : Suffix) : List Char :=
  (B008.surface (.affix false false) (citation k)).filterMap fun x =>
    if x = B008.oral .a then some 'a' else none

def gradeMark (k : Suffix) : B170.Marker :=
  if B008.Phone.c (.stop .palatal .nasal) ∈ markers k then .nyit else .plain

def velarMark (k : Suffix) : B173.Affix :=
  if B008.Phone.c (.stop .velar .voicedAsp) ∈ markers k then .ghan
  else if k = .ac then .ac else .other

-- connects: Panini.Batch.B008 | Panini.Batch.B170 | hidden | Only the lost ñ triggers vṛddhi.
-- connects: Panini.Batch.B008 | Panini.Batch.B173 | hidden | Only the lost gh makes this a ghit input to the velar rule.
-- coverage: 1.3.3 | hidden | The three distinct final consonants are it.
-- coverage: 1.3.8 | hidden | Ghañ also loses its initial aspirated velar.
-- coverage: 1.3.9 | hidden | Each of the three affixes leaves just a.
theorem hidden (k : Suffix) :
    markers k = (match k with
      | .ghan => [.c (.stop .velar .voicedAsp), .c (.stop .palatal .nasal)]
      | .ac => [.c (.stop .palatal .voiceless)]
      | .ap => [.c (.stop .labial .voiceless)]) ∧
    visible k = ['a'] ∧ (gradeMark k = .nyit ↔ k = .ghan) ∧
    (velarMark k = .ghan ↔ k = .ghan) := by cases k <;> decide

def Root.text : Root → String
  | .pad => "pad" | .ruj => "ruj" | .vish => "viS" | .sprsh => "spfS"
  | .sr => "sf" | .pac => "pac" | .tyaj => "tyaj" | .throw => "as"
  | .labh => "laB" | .ci => "ci" | .study | .go => "i"
  | .ru => "ru" | .yu => "yu" | .du => "du"
  | .shri => B050.spelling .shri | .nii => B050.spelling .nii
  | .bhu => B050.spelling .bhu | .kshu => B050.spelling .kshu
  | .hear => B050.spelling .hear | .dru => B050.spelling .dru
  | .stu => B050.spelling .stu | .flow => B050.spelling .flow

def velar (r : Root) (k : Suffix) : List Char :=
  match r.text.toList.reverse with
  | [] => []
  | c :: tail =>
    let site : B173.FinalSite :=
      { body := String.mk tail.reverse, last := c, affix := velarMark k }
    tail.reverse ++ [B173.finalSound site]

/-- Give a marked vṛddhi site precedence over regular guṇa. In the
absence of a vṛddhi site the other grades remain possible, notably
ruj → rug → rog and spṛś → sparś. -/
def graded (r : Root) (k : Suffix) : List Char :=
  let b := velar r k
  let v := B170.strengthen (.ordinary (gradeMark k)) b
  if v ≠ b then v
  else B175.regular b .simple
    { kind := .ardha, first := (visible k).headD 'a',
      pit := (markers k).contains (.c (.stop .labial .voiceless)) }

def code : B126.Phone → Char
  | .p phoneme => B175.code phoneme
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def ec : Char → Option Sound
  | 'e' => some .e | 'E' => some .ai
  | 'o' => some .o | 'O' => some .au
  | _ => none

def beforeA (xs : List Char) : List Char :=
  match xs.reverse with
  | [] => []
  | c :: tail =>
    match ec c with
    | none => xs
    | some vowel => tail.reverse ++ (B126.ecExpansion vowel).map code

def member (r : Root) (k : Suffix) : List Char := beforeA (graded r k) ++ visible k

-- connects: Panini.Batch.B170 | Panini.Batch.B173 | palatals | Pāc and tyāj require both marker effects, while the velarized rug instead feeds guṇa.
-- connects: Panini.Batch.B173 | Panini.Batch.B175 | palatals | The velar and light-vowel changes combine to give roga.
-- coverage: 7.3.52 | palatals | Final c or j becomes k or g in pac, tyaj and ruj with ghañ, in contrast to agentive ac after pac.
-- coverage: 7.3.86 | palatals | Guṇa in ruj and spṛś survives despite the ñ marker because there is no vṛddhi site.
-- coverage: 7.2.116 | palatals | Ghañ lengthens penultimate a in pāka and tyāga.
theorem palatals :
    velar .pac .ghan = "pak".toList ∧ velar .tyaj .ghan = "tyag".toList ∧
    velar .ruj .ghan = "rug".toList ∧ member .ruj .ghan = "roga".toList ∧
    member .pac .ac = "paca".toList ∧ member .pac .ghan = "pAka".toList ∧
    member .tyaj .ghan = "tyAga".toList ∧
    member .sprsh .ghan = "sparSa".toList ∧ member .sprsh .ac = "sparSa".toList := by
  decide

/-- Pra joins initial ā of ās by contraction. Niś- is supplied as the
joined form of nis before c. At adhi + āya the last i becomes y.
Other single prefixes use the local spelling conventions of B050. -/
def join (p : Prefix) (xs : List Char) : String :=
  match p, xs with
  | .pra, 'A' :: tail => String.mk (B128.homogeneous ['p','r'] .a .short .a .long tail)
  | .adhi, 'A' :: _ => String.mk (['a','D'] ++ (B126.beforeVowel (.p .i)).map code ++ xs)
  | .adhi, _ => "aDi" ++ String.mk xs
  | .nis, 'c' :: _ => "niS" ++ String.mk xs
  | _, _ => B050.join p.later (String.mk xs)

def iast (s : String) : String :=
  String.mk <| s.toList.flatMap fun
    | 'A' => ['ā'] | 'M' => ['ṃ'] | 'S' => ['ś'] | 'z' => ['ṣ'] | 'R' => ['ṇ']
    | 'B' => ['b', 'h'] | 'D' => ['d', 'h'] | x => [x]

def stem (q : Query) (k : Suffix) : String := iast (join q.pre (member q.root k))

abbrev Output := Suffix × String

def derive (q : Query) : List Output := (choose q).map fun k => (k, stem q k)

theorem derive_iff (q : Query) (k : Suffix) (w : String) :
    (k,w) ∈ derive q ↔ k ∈ choose q ∧ w = stem q k := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨ha, rfl⟩
  · rintro ⟨h, rfl⟩
    exact List.mem_map.mpr ⟨k, h, rfl⟩

-- connects: Panini.Batch.B049 | Panini.Batch.B051 | measured | B049's nonempty measure beats even the lexical ap of nis + ci supplied by B051.
-- coverage: 3.3.20 | measured | The same action or designated object yields niścāya with a supplied count or unit and niścaya without it.
-- coverage: 3.3.58 | measured | Unmeasured nis + ci uses lexical ap instead of the general ac of ci.
theorem measured (a : Option B049.Amount) (u : B053.Use)
    (hu : u = B053.action ∨ u = patient true) :
    derive { root := .ci, pre := .nis, use := u, amount := a } =
      if a.isSome then [(.ghan, "niścāya")] else [(.ap, "niścaya")] := by
  rcases hu with rfl | rfl <;> cases a <;> rfl


-- connects: Panini.Batch.B050 | Panini.Batch.B126 | later_spelling | Computing the root contact from marker status agrees with B050's beforeA on every shared root, for strong and weak paths.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | later_spelling | Both vowel grades run through the same derivation of the stem.
-- coverage: 7.2.115 | later_spelling | The eight shared final i, ī, u, ū lexemes take vṛddhi under ghañ.
-- coverage: 7.3.84 | later_spelling | The non-ñit path gives guṇa instead on the vowel-final sample.
-- coverage: 6.1.78 | later_spelling | Across the shared sample, e, ai, o, au lead to ay, āy, av, āv respectively before a.
theorem later_spelling (r : Root) (b : B050.Root) (h : r.later = some b) (k : Suffix) :
    String.mk (member r k) = B050.beforeA (k == .ghan) (B050.spelling b) ++ "a" := by
  cases r <;> simp [Root.later] at h <;> subst b <;> cases k <;> decide

-- connects: Panini.Batch.B049 | Panini.Batch.B051 | sound | The preverb rule is modified by exactly the two-way choice for ā in this prefix set.
-- coverage: 3.3.22 | sound | All supported prefixes introduce ghañ for ru, bare ru has ap.
-- coverage: 3.3.50 | sound | Within this comparison ā alone adds ap beside the prefixed ghañ.
theorem sound (p : Prefix) :
    choose {root := .ru, pre := p} =
      if p = .bare then [.ap] else if p = .aa then [.ghan, .ap] else [.ghan] := by
  cases p <;> decide

-- coverage: 3.3.17 | lasting | The restricted sṛ agent route gives sāra only for enduring agents, independently of a naming flag.
theorem lasting (q : B049.Quality) (named : Bool) :
    derive {root := .sr, use := ⟨.agent, named⟩, quality := q} =
      if q = .enduring then [(.ghan, "sāra")] else [] := by
  cases q <;> cases named <;> decide

-- connects: Panini.Batch.B049 | Panini.Batch.B038 | cooking | Agentive pacādi ac and action ghañ use the same root with distinct palatal outcomes.
-- coverage: 3.1.134 | cooking | Simple pac as agent uses ac in paca.
-- coverage: 3.3.18 | cooking | Simple pac as the action uses ghañ in pāka.
theorem cooking :
    derive { root := .pac, use := agent } = [(.ac, "paca")] ∧
    derive { root := .pac } = [(.ghan, "pāka")] ∧
    derive { root := .pac, use := patient false } = [] := by
  decide

-- connects: Panini.Batch.B049 | Panini.Batch.B128 | spear | The patient name from pra + as is licensed before contraction of the adjacent a vowels.
-- coverage: 3.3.19 | spear | The patient of throwing needs designation here, contrasting the explicit unnamed patient of labh.
-- coverage: 6.1.101 | spear | Pra and the lengthened ās merge at the boundary of prāsa.
theorem spear (n : Bool) :
    derive { root := .throw, pre := .pra, use := patient n } =
      (if n then [(.ghan, "prāsa")] else []) ∧
    derive { root := .labh, use := patient n } = [(.ghan, "lābha")] ∧
    derive { root := .throw, pre := .pra, use := ⟨.agent, n⟩ } = [] := by
  cases n <;> decide

/-- The prādi construction presupposes a connected, independent
particle. Therefore the inner bhū is bare at the suffix decision. -/
def compound (u : B023.ParticleUse) : List Output :=
  if B023.analyze (.particle "pra" u) = some (.tatpurusa, .required) then
    (derive { root := .bhu }).map fun p => (p.1, "pra" ++ p.2)
  else []

-- connects: Panini.Batch.B023 | Panini.Batch.B050 | bracketing | A compound takes already formed bhāva, whereas pra as a preverb blocks that path.
-- coverage: 2.2.18 | bracketing | The connected pra particle permits the tatpuruṣa with bhāva.
-- coverage: 3.3.24 | bracketing | Pra + bhū as a single verbal base gives prabhava, in contrast to the outer composition yielding prabhāva.
theorem bracketing (u : B023.ParticleUse) :
    compound u = (if u = .connected then [(.ghan, "prabhāva")] else []) ∧
    derive { root := .bhu, pre := .pra } = [(.ap, "prabhava")] := by
  cases u <;> decide

/-- Only the two commentary contexts specifically request the
exceptional use of ac, distinguished from ordinary bhāva. -/
-- coverage: 3.3.26 | lead | Ordinary ava and ud before nī take ghañ, paired against pra with ac.
-- coverage: 3.3.113 | lead | At bare nī and ud + nī the cited exceptional readings select ac in naya and unnaya.
theorem lead (c : Context) :
    derive {root := .nii, context := c} =
      (if c = .royalPolicy then [(.ac, "naya")] else [(.ghan, "nāya")]) ∧
    derive {root := .nii, pre := .ud, context := c} =
      (if c = .assessment then [(.ac, "unnaya")] else [(.ghan, "unnāya")]) ∧
    derive {root := .nii, pre := .ava, context := c} = [(.ghan, "avanāya")] ∧
    derive {root := .nii, pre := .pra, context := c} = [(.ac, "praṇaya")] := by
  cases c <;> decide


/-! ## Reading inventory

The counted niścāya is the final member of the rice example. The
amount is semantic data, not an extra segment. The two lābha paths
contrast the event with a thing obtained. For the inverse we keep the
two spṛś agents of the commentary. The three prefix/grade comparisons
with nī include its separately cited ac uses. -/

inductive Reading where
  | stepper | causePain | enter | affliction | touch | enduring
  | cook | cooking | abandon | missile | gain | thingGained | pile | counted
  | study | go | bareRu | upaRu | samRu | aaRu | samYu | praYu | samDru | samDu
  | rely | praRely | lead | policy | praLead | become | praBecome | outerPra
  | bareKshu | viKshu | hear | viHear | avaLead | udLead | assessment
  | run | praRun | praise | praPraise | flow | praFlow
  deriving Repr, DecidableEq

def Reading.query : Reading → Query
  | .stepper => {root := .pad, use := agent}
  | .causePain => {root := .ruj, use := agent}
  | .enter => {root := .vish, use := agent}
  | .affliction => {root := .sprsh, use := agent, quality := .affliction}
  | .touch => {root := .sprsh, use := agent}
  | .enduring => {root := .sr, use := agent, quality := .enduring}
  | .cook => {root := .pac, use := agent}
  | .cooking => {root := .pac}
  | .abandon => {root := .tyaj}
  | .missile => {root := .throw, pre := .pra, use := patient true}
  | .gain => {root := .labh}
  | .thingGained => {root := .labh, use := patient false}
  | .pile => {root := .ci, pre := .nis}
  | .counted => {root := .ci, pre := .nis, use := patient true, amount := some (.count 1)}
  | .study => {root := .study, pre := .adhi}
  | .go => {root := .go}
  | .bareRu => {root := .ru}
  | .upaRu => {root := .ru, pre := .upa}
  | .samRu => {root := .ru, pre := .sam}
  | .aaRu => {root := .ru, pre := .aa}
  | .samYu => {root := .yu, pre := .sam}
  | .praYu => {root := .yu, pre := .pra}
  | .samDru => {root := .dru, pre := .sam}
  | .samDu => {root := .du, pre := .sam}
  | .rely => {root := .shri}
  | .praRely => {root := .shri, pre := .pra}
  | .lead => {root := .nii}
  | .policy => {root := .nii, context := .royalPolicy}
  | .praLead => {root := .nii, pre := .pra}
  | .become | .outerPra => {root := .bhu}
  | .praBecome => {root := .bhu, pre := .pra}
  | .bareKshu => {root := .kshu}
  | .viKshu => {root := .kshu, pre := .vi}
  | .hear => {root := .hear}
  | .viHear => {root := .hear, pre := .vi}
  | .avaLead => {root := .nii, pre := .ava}
  | .udLead => {root := .nii, pre := .ud}
  | .assessment => {root := .nii, pre := .ud, context := .assessment}
  | .run => {root := .dru}
  | .praRun => {root := .dru, pre := .pra}
  | .praise => {root := .stu}
  | .praPraise => {root := .stu, pre := .pra}
  | .flow => {root := .flow}
  | .praFlow => {root := .flow, pre := .pra}

def generate (r : Reading) : List Output :=
  if r = .outerPra then compound .connected else derive r.query

def inventory : Reading → List Output
  | .stepper => [(.ghan, "pāda")]
  | .causePain => [(.ghan, "roga")]
  | .enter => [(.ghan, "veśa")]
  | .affliction => [(.ghan, "sparśa")]
  | .touch => [(.ac, "sparśa")]
  | .enduring => [(.ghan, "sāra")]
  | .cook => [(.ac, "paca")]
  | .cooking => [(.ghan, "pāka")]
  | .abandon => [(.ghan, "tyāga")]
  | .missile => [(.ghan, "prāsa")]
  | .gain | .thingGained => [(.ghan, "lābha")]
  | .pile => [(.ap, "niścaya")]
  | .counted => [(.ghan, "niścāya")]
  | .study => [(.ghan, "adhyāya")]
  | .go => [(.ac, "aya")]
  | .bareRu => [(.ap, "rava")]
  | .upaRu => [(.ghan, "uparāva")]
  | .samRu => [(.ghan, "saṃrāva")]
  | .aaRu => [(.ghan, "ārāva"), (.ap, "ārava")]
  | .samYu => [(.ghan, "saṃyāva")]
  | .praYu => [(.ap, "prayava")]
  | .samDru => [(.ghan, "saṃdrāva")]
  | .samDu => [(.ghan, "saṃdāva")]
  | .rely => [(.ghan, "śrāya")]
  | .praRely => [(.ac, "praśraya")]
  | .lead => [(.ghan, "nāya")]
  | .policy => [(.ac, "naya")]
  | .praLead => [(.ac, "praṇaya")]
  | .become => [(.ghan, "bhāva")]
  | .praBecome => [(.ap, "prabhava")]
  | .outerPra => [(.ghan, "prabhāva")]
  | .bareKshu => [(.ap, "kṣava")]
  | .viKshu => [(.ghan, "vikṣāva")]
  | .hear => [(.ap, "śrava")]
  | .viHear => [(.ghan, "viśrāva")]
  | .avaLead => [(.ghan, "avanāya")]
  | .udLead => [(.ghan, "unnāya")]
  | .assessment => [(.ac, "unnaya")]
  | .run => [(.ap, "drava")]
  | .praRun => [(.ghan, "pradrāva")]
  | .praise => [(.ap, "stava")]
  | .praPraise => [(.ghan, "prastāva")]
  | .flow => [(.ap, "srava")]
  | .praFlow => [(.ghan, "prasrāva")]

-- connects: Panini.Batch.B049 | Panini.Batch.B126 | paradigm | The iṅ exception supplies ñit before sandhi at both edges of adhyāya.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | paradigm | Prefix-conditioned ghañ displaces the regular ac or ap on the selected vowel-final roots.
-- connects: Panini.Batch.B049 | Panini.Batch.B173 | paradigm | The roga agent and pāka and tyāga events each use the marker-dependent velar alternation.
-- coverage: 3.3.16 | paradigm | Pad, ruj and viś agent stems and the afflictive agent of spṛś contrast with its homophonous ordinary ac agent.
-- coverage: 3.3.21 | paradigm | Adhi + iṅ study gives adhyāya, contrasting i of going with ac.
-- coverage: 3.3.23 | paradigm | Sam with yu, dru and du gives āv, with prayava as a weak control.
-- coverage: 3.3.24 | paradigm | Bare śri, nī and bhū take ghañ in these regular readings, contrasted with prefixed ac or ap.
-- coverage: 3.3.25 | paradigm | Vi gives vikṣāva and viśrāva, paired with bare kṣava and śrava.
-- coverage: 3.3.27 | paradigm | With pra, dru, stu and sru have strong stems, while their bare forms use ap.
-- coverage: 3.3.56 | paradigm | Regular ac in aya, praśraya and praṇaya despite the contrasting strong paths.
-- coverage: 3.3.57 | paradigm | Regular ap includes bare dru, stu, sru and prefixed bhū where the exceptional strong grade is absent.
-- coverage: 6.1.77 | paradigm | The i of adhi becomes y before the ā of the graded iṅ member.
theorem paradigm (r : Reading) : generate r = inventory r := by
  cases r <;> decide


/-! ## Inverse and the two kinds of ambiguity -/

def readings : List Reading :=
  [.stepper, .causePain, .enter, .affliction, .touch, .enduring,
   .cook, .cooking, .abandon, .missile, .gain, .thingGained, .pile, .counted,
   .study, .go, .bareRu, .upaRu, .samRu, .aaRu, .samYu, .praYu, .samDru, .samDu,
   .rely, .praRely, .lead, .policy, .praLead, .become, .praBecome, .outerPra,
   .bareKshu, .viKshu, .hear, .viHear, .avaLead, .udLead, .assessment,
   .run, .praRun, .praise, .praPraise, .flow, .praFlow]

theorem complete (r : Reading) : r ∈ readings := by cases r <;> decide

abbrev Analysis := Reading × Suffix

/-- Index the independently checked inventory, with no preference
between homographs. -/
def analyse (w : String) : List Analysis :=
  readings.flatMap fun r =>
    (inventory r).filterMap fun p => if p.2 = w then some (r, p.1) else none

theorem analyse_iff (w : String) (r : Reading) (k : Suffix) :
    (r,k) ∈ analyse w ↔ (k,w) ∈ generate r := by
  rw [paradigm]
  constructor
  · intro h
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨b,v⟩, hb, he⟩ := List.mem_filterMap.mp ha
    split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rename_i hw
      change v = w at hw
      exact hw ▸ hb
    · contradiction
  · intro h
    exact List.mem_flatMap.mpr ⟨r, complete r,
      List.mem_filterMap.mpr ⟨(k,w), h, by simp⟩⟩

def alternatives (r : Reading) (k : Suffix) : List Analysis :=
  match r with
  | .affliction | .touch => [(.affliction, .ghan), (.touch, .ac)]
  | .gain | .thingGained => [(.gain, .ghan), (.thingGained, .ghan)]
  | _ => [(r,k)]

theorem recover (r : Reading) (p : Output) (hp : p ∈ generate r) :
    analyse p.2 = alternatives r p.1 := by
  rw [paradigm] at hp
  have hall : (inventory r).all
      (fun q => decide (analyse q.2 = alternatives r q.1)) = true := by
    cases r <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hp)

/-- A fixed reading has at most two surface stems and has two only
under the later ā + ru rule. -/
theorem branching (r : Reading) :
    (generate r).length = (if r = .aaRu then 2 else 1) ∧
    ((generate r).map Prod.snd).Nodup := by
  rw [paradigm]
  cases r <;> decide

theorem ambiguous_iff (w : String) :
    (analyse w).length > 1 ↔ w = "sparśa" ∨ w = "lābha" := by
  constructor
  · intro h
    have hn : analyse w ≠ [] := by intro he; simp [he] at h
    obtain ⟨⟨r,k⟩, hm⟩ := List.exists_mem_of_ne_nil (analyse w) hn
    have hp := (analyse_iff _ _ _).mp hm
    have he : analyse w = alternatives r k := recover _ _ hp
    rw [he] at h
    rw [paradigm] at hp
    cases r <;> simp [alternatives] at h <;> simp [inventory] at hp <;> simp [hp.2]
  · rintro (rfl | rfl) <;> decide

/-- Recovering the suffix and recovering the meaning are distinct tasks.
At lābha the agentless event and unnamed patient both use ghañ. -/
theorem suffix_ambiguous_iff (w : String) :
    (∃ a ∈ analyse w, ∃ b ∈ analyse w, a.2 ≠ b.2) ↔ w = "sparśa" := by
  constructor
  · rintro ⟨⟨r,k⟩, ha, ⟨s,l⟩, hb, hne⟩
    have hp := (analyse_iff _ _ _).mp ha
    have he : analyse w = alternatives r k := recover _ _ hp
    rw [he] at ha hb
    change k ≠ l at hne
    cases r <;> simp [alternatives] at ha hb
    all_goals first
      | exact False.elim (hne hb.2.symm)
      | rw [paradigm] at hp; simp [inventory] at hp; exact hp.2
      | rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all [alternatives]
  · rintro rfl
    exact ⟨(.affliction, .ghan), by decide, (.touch, .ac), by decide, by decide⟩


/-- Full scope of the non-agent gate, even in the presence of a
measure, a later prefix rule or one of the special ac readings.
The sole departure from B053.eligible is the patient of bare labh. -/
-- connects: Panini.Batch.B049 | Panini.Batch.B053 | nonagent_domain | Exact scope of the action or non-agent designation condition after incorporating the lābha exception.
-- coverage: 3.3.19 | nonagent_domain | No measured or prefixed path revives an unnamed non-agent in the comparison except for the selected patient of labh.
theorem nonagent_domain (q : Query) (h : q.use.role ≠ .agent) :
    derive q ≠ [] ↔ B053.eligible q.use = true ∨
      (q.root = .labh ∧ q.use.role = .patient ∧ q.pre = .bare) := by
  simp only [derive, List.map_eq_nil_iff, choose, if_neg h]
  split
  · rename_i hl
    simp [hl]
  · rename_i hl
    rw [or_iff_left hl]
    cases he : B053.eligible q.use
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, iff_true]
      repeat' first | exact List.cons_ne_nil _ _ | split

-- coverage: 3.3.20 | amount_priority | In an eligible context a supplied count or unit preempts all ac and ap paths in this comparison.
theorem amount_priority (q : Query) (a : B049.Amount) (hu : B053.eligible q.use = true) :
    choose {q with amount := some a} = [.ghan] := by
  have ha : q.use.role ≠ .agent := by
    intro h
    simp [B053.eligible, h] at hu
  simp only [choose, ha, if_false, hu, Bool.not_true, Bool.false_eq_true,
    Option.isSome_some, if_true]
  split
  · rfl
  · simp only [List.cons.injEq, and_true]
    unfold early
    cases h : q.root.early with
    | none => rfl
    | some r =>
      generalize q.use = u at ha ⊢
      rcases u with ⟨role, named⟩
      cases role <;> cases named <;> first | rfl | exact (ha rfl).elim

end Panini.Derivation.ActionMeaning
