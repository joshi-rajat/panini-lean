import Std

/-!
# Ātmanepada in 1.3.13–32

This module computes the contribution of this passage to the choice of a
finite ending. The input is an analysed use of a root, including its
semantic arguments, preverbs, and what the lakāra expresses. The result
is an underlying taṄ suffix or no grant from these rules. In particular
`none` leaves open grants from 1.3.12, 1.3.72 and elsewhere. No competition
with later rules, derivation of surface stems, or parsing of raw text.

The primary reading throughout is the Kāśikā on the respective rules.
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/तृतीयः_पादः
The numbering and the longer reading of 1.3.29 follow the project's text.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
-/

namespace Panini.Batch.B009

/-! ## Underlying taṄ endings

Use the nine suffixes of the second series in 3.4.78 in the order of
1.4.100–102 of the project text. The Sanskrit Documents edition numbers
the two rules on person and number one lower.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.101.htm
-/

inductive Person where
  | prathama | madhyama | uttama
  deriving DecidableEq, Repr

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

structure Slot where
  person : Person
  number : Number
  deriving DecidableEq, Repr

/-- In order, त आताम् झ, थास् आथाम् ध्वम्, इट् वहि महिङ्. -/
inductive Ending where
  | ta | atam | jha | thas | atham | dhvam | it | vahi | mahing
  deriving DecidableEq, Repr

def ending : Slot → Ending
  | ⟨.prathama, .singular⟩ => .ta
  | ⟨.prathama, .dual⟩ => .atam
  | ⟨.prathama, .plural⟩ => .jha
  | ⟨.madhyama, .singular⟩ => .thas
  | ⟨.madhyama, .dual⟩ => .atham
  | ⟨.madhyama, .plural⟩ => .dhvam
  | ⟨.uttama, .singular⟩ => .it
  | ⟨.uttama, .dual⟩ => .vahi
  | ⟨.uttama, .plural⟩ => .mahing

def Ending.slot (e : Ending) : Slot :=
  let p := match e with
    | .ta | .atam | .jha => Person.prathama
    | .thas | .atham | .dhvam => .madhyama
    | _ => .uttama
  let n := match e with
    | .ta | .thas | .it => Number.singular
    | .atam | .atham | .vahi => .dual
    | _ => .plural
  ⟨p, n⟩

theorem ending_iff (s : Slot) (e : Ending) : ending s = e ↔ e.slot = s := by
  have left (t : Slot) : (ending t).slot = t := by
    rcases t with ⟨p, n⟩
    cases p <;> cases n <;> rfl
  have right (x : Ending) : ending x.slot = x := by cases x <;> rfl
  constructor
  · rintro rfl
    exact left s
  · rintro rfl
    exact right e

/-! ## Exchange of actions, 1.3.14–16

Each pair (i,j) records i performing j's task. The records belong to one
event of the indicated kind and contain the complete relevant assignments.
We model bilateral exchange, with optional other participants. Motion and
violence refer to the meaning of the root itself. Only linked upapadas of
this verb are given, in either word order. The additional cases of the vārttikas
(e.g. hasādi, hṛ and paraspara) are outside this fragment.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.16.htm
-/

inductive Upapada where
  | itaretara | anyonya | other
  deriving DecidableEq, Repr

structure Event where
  tasks : List (Nat × Nat) := []
  motion : Bool := false
  violence : Bool := false
  linked : List Upapada := []
  deriving Repr

def exchanged (tasks : List (Nat × Nat)) : Bool :=
  tasks.any fun pair => decide (pair.1 ≠ pair.2 ∧ (pair.2, pair.1) ∈ tasks)

theorem exchanged_iff (tasks : List (Nat × Nat)) :
    exchanged tasks = true ↔
      ∃ i j, i ≠ j ∧ (i, j) ∈ tasks ∧ (j, i) ∈ tasks := by
  simp only [exchanged, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hne, hji⟩
    exact ⟨i, j, hne, hij, hji⟩
  · rintro ⟨i, j, hne, hij, hji⟩
    exact ⟨(i, j), hij, hne, hji⟩

def reciprocal (v : Event) : Bool :=
  exchanged v.tasks && !(v.motion || v.violence) &&
    decide (.itaretara ∉ v.linked ∧ .anyonya ∉ v.linked)

theorem reciprocal_iff (v : Event) : reciprocal v = true ↔
    (∃ i j, i ≠ j ∧ (i, j) ∈ v.tasks ∧ (j, i) ∈ v.tasks) ∧
    v.motion = false ∧ v.violence = false ∧
    .itaretara ∉ v.linked ∧ .anyonya ∉ v.linked := by
  simp [reciprocal, exchanged_iff, and_assoc]

/-! ## Parsed material to the left of the root

The list proceeds outwards from the root. Kāśikā on 1.3.17–21 distinguishes
an upasarga from the same sounds in a word or as a karmapravacanīya, and
allows an intervening augment in nyaviśata. The scanner skips only augments
of this verbal base and consults the nearest preverb.
-/

inductive Preverb where
  | ni | pari | vi | ava | para | aa | anu | sam | pra | ud | upa | other
  deriving DecidableEq, Repr

inductive Left where
  | upasarga (u : Preverb)
  | augment
  | karmapravacaniya (u : Preverb)
  | separateWord
  deriving DecidableEq, Repr

def preverb : List Left → Option Preverb
  | .augment :: tail => preverb tail
  | .upasarga p :: _ => some p
  | _ => none

theorem preverb_iff (xs : List Left) (p : Preverb) :
    preverb xs = some p ↔
      ∃ n rest, xs = List.replicate n .augment ++ .upasarga p :: rest := by
  constructor
  · induction xs with
    | nil => simp [preverb]
    | cons x xs ih =>
      cases x with
      | upasarga u =>
        intro h
        have hu : u = p := Option.some.inj h
        exact ⟨0, xs, by rw [hu]; rfl⟩
      | augment =>
        intro h
        obtain ⟨n, rest, hx⟩ := ih h
        exact ⟨n+1, rest, by rw [List.replicate_succ, hx]; rfl⟩
      | _ => simp [preverb]
  · rintro ⟨n, rest, rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, preverb] using ih

/-! ## Arguments and senses

The kāraka analysis includes unexpressed objects. Thus a surface omission
does not by itself establish akarmakatva. A mantra is effective in 1.3.25
only as an instrument. Owner IDs distinguish opening one's own mouth from
opening another's in the Kāśikā and Nyāsa on 1.3.20. Analogical extensions
to other openings are omitted.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.20.htm
-/

inductive Entity where
  | mouth (owner : Nat) | mantra | other
  deriving DecidableEq, Repr

inductive Argument where
  | karman (x : Entity)
  | karana (x : Entity)
  | other (x : Entity)
  deriving DecidableEq, Repr

def akarmaka (args : List Argument) : Bool :=
  args.all fun a => match a with
    | .karman _ => false
    | _ => true

theorem akarmaka_iff (args : List Argument) :
    akarmaka args = true ↔ ∀ x, Argument.karman x ∉ args := by
  rw [akarmaka, List.all_eq_true]
  constructor
  · intro h x hx
    have hf : false = true := h (.karman x) hx
    contradiction
  · intro h a ha
    cases a with
    | karman x => exact False.elim (h x ha)
    | _ => rfl

/-- Disambiguated roots. The two ṛ entries are the bhvādi and juhotyādi
roots. Distinguish lexical ṛcch and the jñāna and lābha senses of vid. -/
inductive Root where
  | vish | kriBuy | ji | daGive | krid | stha | tap | yam | han
  | gam | rcch | prach | svar | rBhva | rJuhoty | shru | vidKnow | vidGain
  | hve | krDo | other
  deriving DecidableEq, Repr

/-- Local semantic analyses. The Boolean parameters record emphasis in a
narration or a religious purpose in an expenditure. -/
inductive Sense where
  | ordinary | opening
  | revealIntent | takeAsArbiter | strive | rise | ariseAsRevenue
  | harmfulDisclosure | rebuke | service | rashAct | improveExisting
  | narrate (emphatic : Bool) | expend (religious : Bool)
  deriving DecidableEq, Repr

structure Frame where
  left : List Left := []
  args : List Argument := []
  actor : Nat := 0
  sense : Sense := .ordinary
  /-- For 1.3.31 the context of a call can be a rivalry. -/
  rivalry : Bool := false
  deriving Repr

/-! ## Lexical grants

The first group needs no check for absence of an object. For krīḍ we
consider play, excluding the special discussion of sounds of carts.
For 1.3.23 we restrict attention to unprefixed sthā in the two senses
illustrated. For 1.3.24 we use the commentary's īhā reading, separating
striving from rising and the accrual of revenue. For upa + sthā only
1.3.25–26 are applied, omitting the further vārttikas.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.24.htm

The seven senses for 1.3.32 below follow Kāśikā on that rule. The
expenditure example is restricted to allocation for a religious purpose.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.32.htm
-/

def krSense : Sense → Bool
  | .harmfulDisclosure | .rebuke | .service | .rashAct | .improveExisting => true
  | .narrate emphatic => emphatic
  | .expend religious => religious
  | _ => false

def independent (r : Root) (f : Frame) : Bool :=
  let u := preverb f.left
  match r with
  | .vish => decide (u = some .ni)
  | .kriBuy => decide (u ∈ [some .pari, some .vi, some .ava])
  | .ji => decide (u ∈ [some .vi, some .para])
  | .daGive => decide (u = some .aa) &&
      !(decide (f.sense = .opening) && decide (.karman (.mouth f.actor) ∈ f.args))
  | .krid => decide (u ∈ [some .anu, some .sam, some .pari, some .aa])
  | .stha =>
      decide (u ∈ [some .sam, some .ava, some .pra, some .vi]) ||
      decide (u = none ∧ f.sense ∈ [.revealIntent, .takeAsArbiter]) ||
      decide (u = some .ud ∧ f.sense = .strive) ||
      decide (u = some .upa ∧ .karana .mantra ∈ f.args)
  | .hve => decide (u ∈ [some .ni, some .sam, some .upa, some .vi]) ||
      (decide (u = some .aa) && f.rivalry)
  | .krDo => krSense f.sense
  | _ => false

/-! The akarmaka condition is inherited from 1.3.26 through 1.3.29,
ending before 1.3.30. No own-limb extension for tap, yam or han, nor
addition of dṛś to the sam series. ṛcch represents the independent root,
and both gaṇas of ṛ are included.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.29.htm
-/

def samSeries : List Root :=
  [.gam, .rcch, .prach, .svar, .rBhva, .rJuhoty, .shru, .vidKnow]

def conditioned : Option Preverb → List Root
  | some .upa => [.stha]
  | some .ud | some .vi => [.tap]
  | some .aa => [.yam, .han]
  | some .sam => samSeries
  | _ => []

theorem conditioned_iff (u : Option Preverb) (r : Root) :
    r ∈ conditioned u ↔
      (r = .stha ∧ u = some .upa) ∨
      (r = .tap ∧ (u = some .ud ∨ u = some .vi)) ∨
      ((r = .yam ∨ r = .han) ∧ u = some .aa) ∨
      (r ∈ samSeries ∧ u = some .sam) := by
  cases u with
  | none => simp [conditioned]
  | some u => cases u <;> simp [conditioned]

def lexical (r : Root) (f : Frame) : Bool :=
  independent r f || (akarmaka f.args && decide (r ∈ conditioned (preverb f.left)))

/-! ## Choosing the suffix

Assume the construction and its agreement target already licensed, as in
the Kāśikā on 1.3.13 citing 3.4.69. The impersonal construction here is
third singular. The karmakartṛ discussion and nonfinite forms are omitted.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.13.htm
-/

inductive Construction where
  | bhava
  | karman (slot : Slot)
  | agent (slot : Slot) (event : Event)
  deriving Repr

def offer (r : Root) (f : Frame) : Construction → Option Ending
  | .bhava => some (ending ⟨.prathama, .singular⟩)
  | .karman s => some (ending s)
  | .agent s v =>
      if reciprocal v || lexical r f then some (ending s) else none

-- coverage: 1.3.13 | nonagent_endings | Licensed impersonal and patient uses select the corresponding underlying middle endings.
theorem nonagent_endings (r : Root) (f : Frame) (s : Slot) (e : Ending) :
    (offer r f .bhava = some e ↔ e.slot = ⟨.prathama, .singular⟩) ∧
    (offer r f (.karman s) = some e ↔ e.slot = s) := by
  simp only [offer, Option.some.injEq, ending_iff, and_self]

theorem agent_iff (r : Root) (f : Frame) (s : Slot) (v : Event) (e : Ending) :
    offer r f (.agent s v) = some e ↔
      (reciprocal v = true ∨ lexical r f = true) ∧ e.slot = s := by
  cases hv : reciprocal v <;> cases hl : lexical r f <;>
    simp [offer, hv, hl, ending_iff]

-- coverage: 1.3.14 | exchange_only | Bilateral exchange of tasks with distinct agents on roots outside the lexical list, subject to 1.3.15–16.
theorem exchange_only (f : Frame) (s : Slot) (v : Event) (e : Ending) :
    offer .other f (.agent s v) = some e ↔
      ((∃ i j, i ≠ j ∧ (i, j) ∈ v.tasks ∧ (j, i) ∈ v.tasks) ∧
        v.motion = false ∧ v.violence = false ∧
        .itaretara ∉ v.linked ∧ .anyonya ∉ v.linked) ∧ e.slot = s := by
  simp [agent_iff, reciprocal_iff, lexical, independent, conditioned_iff, samSeries]

/-- An agent construction without reciprocal action. -/
def plain (r : Root) (f : Frame) (s : Slot) : Option Ending :=
  offer r f (.agent s {})

private theorem without_exchange (r : Root) (f : Frame) (s : Slot) (v : Event)
    (h : reciprocal v = false) : offer r f (.agent s v) = plain r f s := by
  have he : reciprocal {} = false := rfl
  simp [plain, offer, h, he]

-- coverage: 1.3.15 | motion_or_violence | Either meaning cancels the exchange grant while preserving independent lexical grants.
theorem motion_or_violence (r : Root) (f : Frame) (s : Slot) (v : Event)
    (h : v.motion = true ∨ v.violence = true) :
    offer r f (.agent s v) = plain r f s := by
  apply without_exchange
  rcases h with hm | hv
  · simp [reciprocal, hm]
  · simp [reciprocal, hv]

-- coverage: 1.3.16 | explicit_reciprocal | Linked itaretara or anyonya cancels only the exchange route in this segment.
theorem explicit_reciprocal (r : Root) (f : Frame) (s : Slot) (v : Event)
    (h : .itaretara ∈ v.linked ∨ .anyonya ∈ v.linked) :
    offer r f (.agent s v) = plain r f s := by
  apply without_exchange
  rcases h with hi | ha
  · simp [reciprocal, hi]
  · simp [reciprocal, ha]

theorem plain_iff (r : Root) (f : Frame) (s : Slot) :
    plain r f s = some (ending s) ↔
      independent r f = true ∨
      (∀ x, Argument.karman x ∉ f.args) ∧ r ∈ conditioned (preverb f.left) := by
  have he : reciprocal {} = false := rfl
  cases hi : independent r f <;> simp [plain, offer, he, lexical, hi, akarmaka_iff]

/-! ## Root-specific consequences in the absence of exchange

All the following results concern the output of the same suffix selector.
In particular any grant survives the choice of person and number. A missing
grant is local to this passage.
-/

-- coverage: 1.3.17 | ni_vish | The nearest upasarga of viś must be ni, allowing intervening verbal augments.
theorem ni_vish (f : Frame) (s : Slot) :
    plain .vish f s = some (ending s) ↔
      ∃ n rest, f.left = List.replicate n .augment ++ .upasarga .ni :: rest := by
  rw [← preverb_iff]
  simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.18 | kri_buy | Exchange of goods with krī and the upasargas pari, vi or ava.
theorem kri_buy (f : Frame) (s : Slot) :
    plain .kriBuy f s = some (ending s) ↔
      preverb f.left = some .pari ∨ preverb f.left = some .vi ∨
      preverb f.left = some .ava := by
  simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.19 | ji_prefix | Ji in the scope of vi or parā, with independent words excluded by the scanner.
theorem ji_prefix (f : Frame) (s : Slot) :
    plain .ji f s = some (ending s) ↔
      preverb f.left = some .vi ∨ preverb f.left = some .para := by
  simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.20 | da_opening | The āṅ grant for dā excludes opening the agent's own mouth, in the literal reading.
theorem da_opening (f : Frame) (s : Slot) :
    plain .daGive f s = some (ending s) ↔
      preverb f.left = some .aa ∧
      (f.sense = .opening → Argument.karman (.mouth f.actor) ∉ f.args) := by
  by_cases hs : f.sense = .opening <;>
    simp [plain_iff, independent, conditioned_iff, samSeries, hs]

-- coverage: 1.3.21 | krid_play | Krīḍ in the play sense with anu, sam, pari or the inherited āṅ.
theorem krid_play (f : Frame) (s : Slot) :
    plain .krid f s = some (ending s) ↔
      preverb f.left = some .anu ∨ preverb f.left = some .sam ∨
      preverb f.left = some .pari ∨ preverb f.left = some .aa := by
  simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.22 | stha_prefixes | Sam, ava, pra or vi with sthā suffices independently of the argument roles.
theorem stha_prefixes (f : Frame) (s : Slot)
    (h : preverb f.left ∈ [some .sam, some .ava, some .pra, some .vi]) :
    plain .stha f s = some (ending s) := by
  apply (plain_iff ..).2
  exact .inl (by simp only [independent, decide_eq_true h, Bool.true_or])

-- coverage: 1.3.23 | bare_stha | Unprefixed sthā in disclosure of one's intention or acceptance of an arbiter.
theorem bare_stha (f : Frame) (s : Slot) (hu : preverb f.left = none) :
    plain .stha f s = some (ending s) ↔
      f.sense = .revealIntent ∨ f.sense = .takeAsArbiter := by
  simp [plain_iff, independent, conditioned_iff, hu]

-- coverage: 1.3.24 | ud_stha | Ud plus sthā in the striving sense, excluding rising and accrual of revenue.
theorem ud_stha (f : Frame) (s : Slot) (hu : preverb f.left = some .ud) :
    plain .stha f s = some (ending s) ↔ f.sense = .strive := by
  simp [plain_iff, independent, conditioned_iff, hu]

theorem upa_stha (f : Frame) (s : Slot) (hu : preverb f.left = some .upa) :
    plain .stha f s = some (ending s) ↔
      Argument.karana .mantra ∈ f.args ∨ ∀ x, Argument.karman x ∉ f.args := by
  simp [plain_iff, independent, conditioned_iff, hu]

-- coverage: 1.3.25 | transitive_upa | For transitive upa plus sthā the mantra must serve as instrument in this fragment.
theorem transitive_upa (f : Frame) (s : Slot) (hu : preverb f.left = some .upa)
    {x : Entity} (hx : Argument.karman x ∈ f.args) :
    plain .stha f s = some (ending s) ↔ Argument.karana .mantra ∈ f.args := by
  rw [upa_stha f s hu]
  exact or_iff_left (fun h => h x hx)

-- coverage: 1.3.26 | upa_without_mantra | Without a mantra instrument the additional upa plus sthā grant requires absence of a karman.
theorem upa_without_mantra (f : Frame) (s : Slot) (hu : preverb f.left = some .upa)
    (hm : Argument.karana .mantra ∉ f.args) :
    plain .stha f s = some (ending s) ↔ ∀ x, Argument.karman x ∉ f.args := by
  rw [upa_stha f s hu, or_iff_right hm]

-- coverage: 1.3.27 | tap_iff | Intransitive tap with ud or vi, excluding extensions concerning one's own limbs.
theorem tap_iff (f : Frame) (s : Slot) :
    plain .tap f s = some (ending s) ↔
      (∀ x, Argument.karman x ∉ f.args) ∧
      (preverb f.left = some .ud ∨ preverb f.left = some .vi) := by
  simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.28 | yam_han | Both yam and han after āṅ inherit the requirement of intransitivity.
theorem yam_han (r : Root) (hr : r = .yam ∨ r = .han) (f : Frame) (s : Slot) :
    plain r f s = some (ending s) ↔
      (∀ x, Argument.karman x ∉ f.args) ∧ preverb f.left = some .aa := by
  rcases hr with rfl | rfl <;> simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.29 | sam_iff | The longer sam series with independent ṛcch, both ṛ groups and vid in the knowledge sense requires intransitivity.
theorem sam_iff (r : Root) (hr : r ∈ samSeries) (f : Frame) (s : Slot) :
    plain r f s = some (ending s) ↔
      (∀ x, Argument.karman x ∉ f.args) ∧ preverb f.left = some .sam := by
  simp [samSeries] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [plain_iff, independent, conditioned_iff, samSeries]

-- coverage: 1.3.30 | hve_iff | Ni, sam, upa or vi grant taṄ after hve even with an object, plus the separate challenge case.
theorem hve_iff (f : Frame) (s : Slot) :
    plain .hve f s = some (ending s) ↔
      preverb f.left = some .ni ∨ preverb f.left = some .sam ∨
      preverb f.left = some .upa ∨ preverb f.left = some .vi ∨
      (preverb f.left = some .aa ∧ f.rivalry = true) := by
  simp [plain_iff, independent, conditioned_iff, samSeries, or_assoc]

-- coverage: 1.3.31 | competitive_call | A call with āṅ requires rivalry in the surrounding context.
theorem competitive_call (f : Frame) (s : Slot) (hu : preverb f.left = some .aa) :
    plain .hve f s = some (ending s) ↔ f.rivalry = true := by
  simp [hve_iff, hu]

theorem krSense_iff (sense : Sense) :
    krSense sense = true ↔
      sense = .harmfulDisclosure ∨ sense = .rebuke ∨ sense = .service ∨
      sense = .rashAct ∨ sense = .improveExisting ∨
      sense = .narrate true ∨ sense = .expend true := by
  cases sense with
  | narrate b | expend b => cases b <;> decide
  | _ => decide

-- coverage: 1.3.32 | kr_do | Kṛ in seven Kāśikā readings, including emphatic narration and expenditure for a religious purpose.
theorem kr_do (f : Frame) (s : Slot) :
    plain .krDo f s = some (ending s) ↔
      f.sense = .harmfulDisclosure ∨ f.sense = .rebuke ∨ f.sense = .service ∨
      f.sense = .rashAct ∨ f.sense = .improveExisting ∨
      f.sense = .narrate true ∨ f.sense = .expend true := by
  simp [plain_iff, independent, conditioned_iff, samSeries, krSense_iff]

/-! ## Interactions and negative controls -/

theorem plain_none_iff (r : Root) (f : Frame) (s : Slot) :
    plain r f s = none ↔ ¬ plain r f s = some (ending s) := by
  have he : reciprocal {} = false := rfl
  cases hl : lexical r f <;> simp [plain, offer, he, hl]

/-- With a karman, changing just the root crosses the 1.3.29–30 boundary.
The shared preverb sam continues to license hve. -/
theorem sam_object_boundary (r : Root) (hr : r ∈ samSeries) (f : Frame) (s : Slot)
    (hu : preverb f.left = some .sam) {x : Entity} (hx : Argument.karman x ∈ f.args) :
    plain r f s = none ∧ plain .hve f s = some (ending s) := by
  rw [plain_none_iff, sam_iff r hr, hve_iff]
  exact ⟨fun h => h.1 x hx, .inr (.inl hu)⟩

theorem reciprocal_examples :
    let s : Slot := ⟨.prathama, .dual⟩
    let swap : Event := {tasks := [(3, 4), (4, 3)]}
    offer .other {} (.agent s swap) = some .atam ∧
    offer .other {} (.agent s {tasks := [(3, 3), (4, 4)]}) = none ∧
    offer .other {} (.agent s {tasks := [(3, 4)]}) = none ∧
    offer .gam {} (.agent s {swap with motion := true}) = none ∧
    offer .han {} (.agent s {swap with violence := true}) = none ∧
    offer .other {} (.agent s {swap with linked := [.other, .anyonya]}) = none ∧
    offer .other {} (.agent s {swap with linked := [.itaretara]}) = none := by
  decide

theorem preverb_examples :
    let s : Slot := ⟨.prathama, .singular⟩
    plain .vish {left := [.augment, .upasarga .ni]} s = some .ta ∧
    plain .vish {left := [.upasarga .pra]} s = none ∧
    plain .vish {left := [.separateWord, .upasarga .ni]} s = none ∧
    plain .krid {left := [.karmapravacaniya .anu]} s = none ∧
    plain .krid {left := [.upasarga .anu]} s = some .ta ∧
    plain .krid {left := [.upasarga .aa]} s = some .ta := by
  decide

theorem mouth_owner_examples :
    let s : Slot := ⟨.prathama, .singular⟩
    let f : Frame := {left := [.upasarga .aa, .upasarga .vi],
                      sense := .opening, actor := 5, args := [.karman (.mouth 5)]}
    plain .daGive f s = none ∧
    plain .daGive {f with actor := 6} s = some .ta := by
  decide

theorem stha_examples :
    let s : Slot := ⟨.prathama, .singular⟩
    let ud : Frame := {left := [.upasarga .ud]}
    let upa : Frame := {left := [.upasarga .upa]}
    plain .stha {ud with sense := .strive} s = some .ta ∧
    plain .stha {ud with sense := .rise} s = none ∧
    plain .stha {ud with sense := .ariseAsRevenue} s = none ∧
    plain .stha {upa with args := [.karman .mantra]} s = none ∧
    plain .stha {upa with args := [.karman .other, .karana .mantra]} s = some .ta ∧
    plain .stha {upa with args := [.karman .other, .karana .other]} s = none ∧
    plain .stha {upa with args := [.karana .other]} s = some .ta := by
  decide

theorem sense_examples :
    let s : Slot := ⟨.prathama, .singular⟩
    let sam : Frame := {left := [.upasarga .sam]}
    let call : Frame := {left := [.upasarga .aa], args := [.karman .other]}
    plain .vidKnow sam s = some .ta ∧ plain .vidGain sam s = none ∧
    plain .hve call s = none ∧ plain .hve {call with rivalry := true} s = some .ta ∧
    plain .krDo {sense := .narrate true} s = some .ta ∧
    plain .krDo {sense := .narrate false} s = none ∧
    plain .krDo {sense := .expend true} s = some .ta ∧
    plain .krDo {} s = none := by
  decide

end Panini.Batch.B009

