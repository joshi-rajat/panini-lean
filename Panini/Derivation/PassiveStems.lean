import Panini.Derivation.VerbalStem
import Panini.Grammar.Perfect
import Panini.Integration.Retroflex
import Panini.Batch.B036
import Panini.Batch.B154
import Panini.Batch.B170
import Panini.Batch.B178
import Panini.Batch.B186
import Panini.Batch.B187
import Panini.Batch.B200

/-!
# When the middle ending leaves the stem ambiguous

A restricted third-person study of 3.1.64–74. We compare the agentive
present, ordinary non-agent readings and selected cases of an agent
receiving operations of the object. The last comparison uses the same
semantic input at laṭ and luṅ, and includes the separate tap prohibition.
The input supplies the relevant lexical use and an already authorized
pada for the agentive examples. Number is grammatical. An impersonal
reading always requires the third singular. Accent, preverb choice,
external sandhi and word-final changes such as s to visarga are excluded.

The Kāśikāvṛtti on 3.1.64–74, 87–88 supplies the restrictions and examples.
For 67 we follow its additional grant for karma-kartṛ. In the cases
examined below it prevails over the ordinary agent prescription.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
For the interaction with the stem changes of 7.3.74–75 and 82, compare
medyati with midyate and the different treatments of bhram and klam.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
For final u before yak and the two occurrences of ya compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.25.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.69.htm
For the divādi homonym of bhram see the commentaries on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.70.htm
-/

namespace Panini.Derivation.PassiveStems

open Panini.Batch Panini.Grammar Panini.Integration
open B018 (Pada Vacana)

/-! ## From the affix identity to the third-person word -/

/-- The strong singular and weak dual/plural of śnu use the real
personal suffix. On the weak plural branch u meets the vowel of anti.
The śṛ of 3.1.74 has already replaced śru at this point. -/
def nuForm (st : B035.Stage) (e : Personal.Material) : String :=
  let left := String.mk st.left
  let xs := B159.jhEdit (.simple (B035.body st.sign).toList) (VerbalStem.encode e.ending.toList)
  let a := VerbalStem.personalAffix e (xs.headD 't') xs.tail
  let graded := B175.regular (B035.body st.sign).toList .simple a
  let glide := match graded.reverse, xs with
    | 'u' :: rev, 'a' :: _ =>
      rev.reverse ++ ((B126.beforeVowel (.p .u)).map fun x => B175.code x.radical)
    | _, _ => graded
  let retro := match glide with
    | 'n' :: rest => (if Retroflex.nasalAfter left = 'R' then 'ṇ' else 'n') :: rest
    | _ => glide
  left ++ String.mk retro ++ VerbalStem.spellEnding xs

/-- For thematic stems śyan and yak have the same body but distinct
effects on the root. Śnu takes the unaltered output of B035, which may
already have a different root. -/
def word (root : B174.Stem) (d : Pada) (n : Vacana) (s : B035.Stage) : String :=
  let e := Personal.realize .lat ⟨.prathama, n⟩ d
  if s.sign = .shnu then nuForm s e
  else
    let base := match s.sign, root.vowel, root.right with
      | .yak, 'u', "" => B178.ordinary ⟨root.left, .u⟩ .yak
      | _, _, _ => B174.change root {affix := VerbalStem.sign s.sign, pada := VerbalStem.series d}
    VerbalStem.front {s with left := base.toList} ++ VerbalStem.boundary e

structure Form where
  marker : B035.Affix
  spelling : String
  deriving DecidableEq, Repr

def realize (root : B174.Stem) (d : Pada) (n : Vacana) (pre : String)
    (stages : List B035.Stage) : List Form :=
  stages.map fun s => ⟨s.sign, pre ++ word root d n s⟩

theorem realize_iff (root : B174.Stem) (d : Pada) (n : Vacana) (pre : String)
    (xs : List B035.Stage) (a : B035.Affix) (w : String) :
    ⟨a, w⟩ ∈ realize root d n pre xs ↔
      ∃ s ∈ xs, s.sign = a ∧ pre ++ word root d n s = w := by
  simp [realize]

/-! ## Ordinary agent and non-agent readings

The two roots of shining take the middle in these examples. For pac
and su choose the parasmaipada agentive use. The intransitive readings
are shining, growing plump (mid), restlessness, weariness and exertion.
The other three roots have an object. We normalize sam before y to saṃ.
The unprefixed and prefixed yas entries are divādi yas of effort. -/

inductive Preverb where
  | bare | sam | pra | aa
  deriving DecidableEq, Repr

inductive Verb where
  | pac | mid | bhrash | bhlash | bhram | klam | yas (p : Preverb) | su | shru
  deriving DecidableEq, Repr

def Verb.root : Verb → B174.Stem
  | .pac => ⟨"p", 'a', "c"⟩
  | .mid => ⟨"m", 'i', "d"⟩
  | .bhrash => ⟨"bhr", 'ā', "ś"⟩
  | .bhlash => ⟨"bhl", 'ā', "ś"⟩
  | .bhram => ⟨"bhr", 'a', "m"⟩
  | .klam => ⟨"kl", 'a', "m"⟩
  | .yas _ => ⟨"y", 'a', "s"⟩
  | .su => ⟨"s", 'u', ""⟩
  | .shru => ⟨"śr", 'u', ""⟩

def Verb.gana : Verb → B035.Gana
  | .su => .svadi
  | .mid | .yas _ | .bhram | .klam => .divadi
  | _ => .bhvadi

def Verb.preverb : Verb → Option String
  | .yas .sam => some "sam"
  | .yas .pra => some "pra"
  | .yas .aa => some "ā"
  | _ => none

def Verb.before (v : Verb) : String :=
  match v.preverb with
  | some "sam" => "saṃ"
  | x => x.getD ""

def Verb.object : Verb → Option Nat
  | .pac | .su | .shru => some 0
  | _ => none

def Verb.role (v : Verb) (agent : Bool) : B061.Role :=
  if agent then .agent else B061.nonAgent { root := v.root.text, objectId := v.object }

def Verb.series (v : Verb) (agent : Bool) : Pada :=
  if agent ∧ v ≠ .bhrash ∧ v ≠ .bhlash then .parasmai else .atmane

def stages (v : Verb) (agent : Bool) (n : Vacana) : List B035.Stage :=
  if v.role agent = .process ∧ n ≠ .eka then []
  else B035.vikarana v.gana v.root.text v.preverb .ordinary (VerbalStem.stemUse (v.role agent))

def present (v : Verb) (agent : Bool) (n : Vacana) : List Form :=
  realize v.root (v.series agent) n v.before (stages v agent n)

def forms (v : Verb) (agent : Bool) (n : Vacana) : List String :=
  (present v agent n).map Form.spelling

theorem preserved (v : Verb) (agent : Bool) (n : Vacana) :
    (present v agent n).map Form.marker = (stages v agent n).map B035.Stage.sign ∧
    (forms v agent n).length = (stages v agent n).length := by
  simp [forms, present, realize, Function.comp_def]


def signs : Verb → List B035.Affix
  | .pac => [.shap]
  | .mid | .yas .pra | .yas .aa => [.shyan]
  | .su | .shru => [.shnu]
  | _ => [.shyan, .shap]

-- coverage: 3.1.67 | present_markers | Yak alone on the selected non-agent uses, with only singular licensed for an impersonal reading.
-- coverage: 3.1.68 | present_markers | Pac has ordinary śap and the optional roots retain it next to śyan.
-- coverage: 3.1.69 | present_markers | Regular divādi mid has only śyan, as does yas with pra or ā.
-- coverage: 3.1.70 | present_markers | The four sampled optional roots admit both agentive markers at all three numbers.
-- connects: Panini.Batch.B061 | Panini.Batch.B035 | present_markers | The presence of an object determines whether yak can supply nonsingular words.
theorem present_markers (v : Verb) (n : Vacana) :
    (present v true n).map Form.marker = signs v ∧
    (present v false n).map Form.marker =
      if v.object.isSome ∨ n = .eka then [.yak] else [] := by
  rw [(preserved ..).1, (preserved ..).1]
  cases v <;> cases n <;> first | rfl | exact ⟨rfl, rfl⟩ | rename_i p; cases p <;> decide

-- coverage: 3.1.71 | yas_choices | Unprefixed divādi yas produces both thematic words at the same person and number.
-- coverage: 3.1.72 | yas_choices | Sam is the sole prefixed option admitting both, contrasting pra and ā on the same root.
-- connects: Panini.Batch.B035 | Panini.Derivation.VerbalStem | yas_choices | Carry both licensed markers through the selected third-person boundary and retain the preverb.
theorem yas_choices (p : Preverb) (n : Vacana) :
    let v := Verb.yas p
    let tail := VerbalStem.expected .lat ⟨.prathama, n⟩ .parasmai
    forms v true n =
      if p = .bare ∨ p = .sam then [v.before ++ "yasy" ++ tail, v.before ++ "yas" ++ tail]
      else [v.before ++ "yasy" ++ tail] := by
  cases p <;> cases n <;> decide +kernel

def paradigm (v : Verb) (agent : Bool) : List String :=
  [Vacana.eka, .dvi, .bahu].flatMap (forms v agent)

-- coverage: 3.1.73 | nu_words | Svādi su retains the root before śnu and gives the three agentive words.
-- coverage: 3.1.74 | nu_words | Śru becomes śṛ on the śnu branch alone.
-- coverage: 7.4.25 | nu_words | The untouched short u of su and śru lengthens before yak.
-- coverage: 6.1.77 | nu_words | Weak u gives v before the plural vowel in both śnu stems.
-- coverage: 8.4.1 | nu_words | The ṛ trigger of the śṛ substitute changes the following n to ṇ in all three words.
-- connects: Panini.Batch.B035 | Panini.Batch.B178 | nu_words | The coupled śṛ and śnu substitution contrasts with the original u available to the yak operation.
-- connects: Panini.Batch.B035 | Panini.Integration.Retroflex | nu_words | The root selected together with the marker controls the dental or retroflex nasal of śnu.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | nu_words | After the number-sensitive grade test the weak u becomes a glide before the plural ending.
theorem nu_words :
    paradigm .su true = ["sunoti", "sunutas", "sunvanti"] ∧
    paradigm .shru true = ["śṛṇoti", "śṛṇutas", "śṛṇvanti"] ∧
    paradigm .su false = ["sūyate", "sūyete", "sūyante"] ∧
    paradigm .shru false = ["śrūyate", "śrūyete", "śrūyante"] := by decide +kernel

-- coverage: 7.3.74 | y_changes | Divādi bhram has long ā only before śyan, including the contrast with yak.
-- coverage: 7.3.75 | y_changes | Klam lengthens on both agentive branches but not on the impersonal yak branch.
-- coverage: 7.3.82 | y_changes | Mid takes guṇa before the ś-marked agentive suffix and stays weak before yak.
-- connects: Panini.Batch.B035 | Panini.Batch.B174 | y_changes | Lexically conditioned root changes separate some pairs with the same ya body.
theorem y_changes :
    forms .bhram true .eka = ["bhrāmyati", "bhramati"] ∧
    forms .bhram false .eka = ["bhramyate"] ∧
    forms .klam true .eka = ["klāmyati", "klāmati"] ∧
    forms .klam false .eka = ["klamyate"] ∧
    paradigm .mid true = ["medyati", "medyatas", "medyanti"] ∧
    paradigm .mid false = ["midyate"] := by decide +kernel

/-- Shortlist possible markers by searching both readings at a given
number. Equal spellings are deliberately retained across the readings. -/
def parse (v : Verb) (n : Vacana) (w : String) : List (Bool × B035.Affix) :=
  [true, false].flatMap fun a =>
    ((present v a n).filter (fun f => f.spelling == w)).map (fun f => (a, f.marker))

theorem parse_iff (v : Verb) (n : Vacana) (w : String) (a : Bool) (k : B035.Affix) :
    (a, k) ∈ parse v n w ↔ ⟨k, w⟩ ∈ present v a n := by
  cases a <;> simp [parse, Form.mk.injEq]
  all_goals
    constructor
    · rintro ⟨⟨m, s⟩, ⟨h, rfl⟩, rfl⟩
      exact h
    · intro h
      exact ⟨⟨k, w⟩, ⟨h, rfl⟩, rfl⟩

private def common (v : Verb) (n m : Vacana) : List String :=
  (forms v true n).filter (forms v false m |>.contains ·)

private theorem shared_table (v : Verb) (n m : Vacana) :
    common v n m = if n = .eka ∧ m = .eka ∧ (v = .bhrash ∨ v = .bhlash)
      then [v.root.text ++ "yate"] else [] := by
  cases v <;> cases n <;> cases m <;>
    first | decide +kernel | rename_i p; cases p <;> decide +kernel

/-- Two separate analyses of a single unaccented spelling. Number may
vary independently in the two searches. -/
-- coverage: 3.1.67 | same_word | Only the two shining roots in the singular can share a full yak form with the agentive reading in this lexicon.
-- coverage: 3.1.70 | same_word | Each common word retains independent śyan and yak analyses, excluding the śap alternative.
-- connects: Panini.Batch.B035 | Panini.Grammar.Personal | same_word | Resolve the overlap after actual middle or active inflection and the impersonal number test.
theorem same_word (v : Verb) (n m : Vacana) (w : String) :
    (w ∈ forms v true n ∧ w ∈ forms v false m) ↔
      n = .eka ∧ m = .eka ∧ (v = .bhrash ∨ v = .bhlash) ∧
        w = v.root.text ++ "yate" ∧ parse v n w = [(true, .shyan), (false, .yak)] := by
  have h : w ∈ common v n m ↔ w ∈ forms v true n ∧ w ∈ forms v false m := by
    simp [common]
  rw [← h, shared_table]
  split
  · rename_i hx
    obtain ⟨rfl, rfl, hv⟩ := hx
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, hv, rfl, by rcases hv with rfl | rfl <;> decide +kernel⟩
    · exact fun h => h.2.2.2.1
  · rename_i hx
    exact ⟨by simp, fun h => False.elim (hx ⟨h.1, h.2.1, h.2.2.1⟩)⟩


/-!
## Which inherited marker survives in the agent treated like an object?

The second lexical sample compares two readings of each affected
participant. In the ordinary passive we already have the object.
In the other analysis the participant acts as agent. For bhid and rudh
we require identity of the former patient and of the affected event as
in B036. Rudh extends that test to obstruction, with the actual sense
of obstruction assumed. Tap has its special test on the direct object
tapas, allowing the effect to differ. The regret example is separately
requested as impersonal luṅ. We use precombined anvava (anu + ava)
for the cited rudh and regret examples. Other words are unprefixed.

B036 describes the inherited operations only. B035 decides whether
the inherited ciṇ actually applies. We take the independently supplied
alternative to ciṇ in these cases to be aniṭ sic. For rudh this is
explicit in the Nyāsa. No unrestricted equation of 'other' with sic is
intended. See the Kāśikā and Nyāsa on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.64.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.88.htm
and the ordinary passive luṅ table for tap at
https://sanskritvidya.com/dhatu/tap
-/

inductive Change where
  | bhid | rudh | tap
  deriving DecidableEq, Repr

def Change.root : Change → B174.Stem
  | .bhid => ⟨"bh", 'i', "d"⟩
  | .rudh => ⟨"r", 'u', "dh"⟩
  | .tap => ⟨"t", 'a', "p"⟩

def Change.sound : Change → B005.Root
  | .bhid => Perfect.Root.bhid.analysis
  | .rudh => ⟨[.r], .u, [.dh]⟩
  | .tap => ⟨[.t], .a, [.p]⟩

inductive Reading where
  | passive
  | acting (s : B036.Comparison)
  | regret
  deriving Repr

def inherited (v : Change) (s : B036.Comparison) (slot : B036.Slot) :
    Option (Option B036.Inherited × B036.Pada) :=
  match v with
  | .bhid => B036.operations .bhid s slot false
  | .tap => B036.operations .tap s slot false
  | .rudh =>
    if s.priorRole = .patient ∧ s.prior = s.now then
      some (some (B036.ordinary slot), .atmane)
    else none

def available (v : Change) (r : Reading) (slot : B036.Slot) : Bool :=
  match r with
  | .passive => true
  | .acting s => inherited v s slot == some (some (B036.ordinary slot), .atmane)
  | .regret => decide (v = .tap ∧ slot = .aoristThirdSingular)

def Licit (v : Change) (s : B036.Comparison) : Prop :=
  match v with
  | .tap => s.directObject = some .tapas
  | _ => s.priorRole = .patient ∧ s.prior = s.now

instance (v : Change) (s : B036.Comparison) : Decidable (Licit v s) := by
  cases v <;> unfold Licit <;> infer_instance

-- coverage: 3.1.87 | available_iff | Match the prior patient and the event for bhid and the supplied obstruction reading of rudh.
-- coverage: 3.1.88 | available_iff | The special transfer for tap requires the direct object tapas and does not require the two effects to agree.
theorem available_iff (v : Change) (s : B036.Comparison) (slot : B036.Slot) :
    available v (.acting s) slot = true ↔ Licit v s := by
  simp only [available, beq_iff_eq]
  cases v with
  | bhid => exact B036.bhid_transfer_iff s slot false
  | tap => simp [inherited, B036.operations, B036.transfer, B036.blocked, Licit]
  | rudh => simp [inherited, Licit]

def prefixed (v : Change) (r : Reading) : Bool :=
  v == .rudh || match r with | .regret => true | _ => false

/-- In this exercise the participant is singular. The transfer has
already granted the object operation, so the same yak path is used. -/
def current (v : Change) (r : Reading) : List Form :=
  if available v r .present then
    let g := if v = .tap then B035.Gana.bhvadi else .rudhadi
    realize v.root .atmane .eka (if prefixed v r then "anvava" else "")
      (B035.vikarana g v.root.text none .ordinary (.sarva .karma))
  else []

def decisions (v : Change) (r : Reading) : List B035.CliChoice :=
  if available v r .aoristThirdSingular then
    let (sense, use) := match r with
      | .passive => (B035.Sense.ordinary, B035.PastUse.karma)
      | .acting _ => (.ordinary, .karmaKartari)
      | .regret => (.regret, .bhava)
    B035.cli v.root.text sense (.lungTa use)
  else []

-- coverage: 3.1.64 | grant_then_test | Rudh has the inherited ciṇ proposal but the prohibition excludes it in the licensed agent-as-object reading.
-- coverage: 3.1.65 | grant_then_test | Tap with tapas keeps the inherited present operation while losing the proposed ciṇ.
-- coverage: 3.1.66 | grant_then_test | The ordinary passives of all three roots keep ciṇ at luṅ ta.
-- connects: Panini.Batch.B036 | Panini.Batch.B035 | grant_then_test | Resolve the inherited proposal with the root-specific prohibition before choosing aorist phonology.
theorem grant_then_test (v : Change) (s : B036.Comparison) :
    decisions v .passive = [.cin] ∧
    decisions v (.acting s) =
      (if Licit v s then (if v = .bhid then [.cin] else [.other]) else []) ∧
    (current v (.acting s)).map Form.marker = if Licit v s then [.yak] else [] := by
  simp only [decisions, current, available_iff]
  by_cases h : Licit v s <;> cases v <;>
    simp only [h, ↓reduceIte] <;> refine ⟨?_, ?_, ?_⟩ <;> first | rfl | trivial

/-! ## Finishing the aorist

The ciṇ choice gives i after grade and removes the following ta.
On the sic route, determine kit before guṇa. In the actual consonant
junctions the s then drops. After dh the new contact with t gives
dh in the ending, and the preceding dh becomes d. Keep the two
deletions separate in the computation.
-/

def cinBase (v : Change) : List Char :=
  let strong := B170.strengthen (.ordinary .nit) (Perfect.slp v.sound)
  B175.regular strong .simple {kind := .ardha, first := 'i', tag := .cin}

def ta : B156.Ending := ⟨'t', "a", .ngit, true⟩

def sicBase (v : Change) : List Char :=
  let marked := B005.finite v.sound .sic true .s .other
  B175.regular (Perfect.slp marked.1) .simple
    {kind := .ardha, first := 's', mark := if marked.2 = .kit then .kit else .free}

def sicContact (v : Change) : List Char :=
  let left := sicBase v
  let last := v.sound.coda.getLast?.getD .a
  let erase := B186.neighbors (.anga [] (.basic last)) (.suffix (.basic .t) [.basic .a])
  let right := if erase then ta.text.toList else 's' :: ta.text.toList
  match left.reverse with
  | [] => right
  | c :: rev =>
    let edge := B187.dentalDh (B187.verb (String.mk (Perfect.slp v.sound))) ⟨rev.reverse, c, right⟩
    let stop := match edge.last, edge.right.head? with
      | 'D', some 'D' => B175.code (B200.before .dental true true .dh)
      | 'd', some 't' => B175.code (B200.before .dental true false .t)
      | x, _ => x
    edge.lead ++ stop :: edge.right

def iast (xs : List Char) : String :=
  String.join (xs.map fun
    | 'A' => "ā" | 'D' => "dh" | 'B' => "bh" | c => String.singleton c)

def withAugment (pre : Bool) (xs : List Char) : String :=
  let aug := (B154.augment .ordinary false .lun (xs.headD 'a') xs.tail).1
  iast (match pre, aug with
    | true, 'a' :: rest => B128.homogeneous "anvav".toList .a .short .a .short rest
    | _, _ => aug)

def finalPast (v : Change) (pre : Bool) : B035.CliChoice → List String
    | .cin => (B156.derive (.cin (String.mk (cinBase v))) ta).map fun w =>
        withAugment pre w.toList
    | .other => [withAugment pre (sicContact v)]

def past (v : Change) (r : Reading) : List String :=
  (decisions v r).flatMap (finalPast v (prefixed v r))


-- coverage: 1.2.11 | rudh_contact | Middle sic after closed rudh is kit, blocking the guṇa seen with ciṇ.
-- coverage: 8.2.26 | rudh_contact | The s of sic disappears between dh and t, exposing a new junction.
-- coverage: 8.2.40 | rudh_contact | The newly adjacent root-final dh changes ending-initial t into dh.
-- coverage: 8.4.53 | rudh_contact | Before the new dh the first aspirate becomes its voiced unaspirated counterpart.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | rudh_contact | The middle kit decision distinguishes the weak sic and graded ciṇ stems of rudh.
-- connects: Panini.Batch.B186 | Panini.Batch.B187 | rudh_contact | Removal of the s permits a new dh at the start of the ending.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | rudh_contact | The derived right-hand dh conditions deaspiration of the left-hand dh.
theorem rudh_contact :
    (B005.finite Change.rudh.sound .sic true .s .other).2 = .kit ∧
    sicBase .rudh = "ruD".toList ∧ cinBase .rudh = "roD".toList ∧
    B186.neighbors (.anga [] (.basic .dh)) (.suffix (.basic .t) [.basic .a]) = true ∧
    (B187.dentalDh (B187.verb "ruD") ⟨['r','u'], 'D', ta.text.toList⟩).sounds = "ruDDa".toList ∧
    sicContact .rudh = "rudDa".toList := by decide +kernel

def sharedPresent : Change → String
  | .bhid => "bhidyate"
  | .rudh => "anvavarudhyate"
  | .tap => "tapyate"

def pastSpelling : Change → Bool → String
  | .bhid, _ => "abhedi"
  | .rudh, true => "anvavāruddha"
  | .rudh, false => "anvavārodhi"
  | .tap, true => "atapta"
  | .tap, false => "atāpi"

-- coverage: 6.4.104 | passive_words | The three ordinary passive aorists retain the i of ciṇ and drop ta.
-- coverage: 7.2.116 | passive_words | The a of tap lengthens before the ṇ-marked ciṇ of the passive.
-- connects: Panini.Batch.B035 | Panini.Batch.B156 | passive_words | The ordinary choice of ciṇ gives an i-final aorist by loss of the third singular middle ending.
-- connects: Panini.Batch.B170 | Panini.Batch.B156 | passive_words | The strengthened stem of tap survives the loss of ta.
theorem passive_words (v : Change) :
    current v .passive = [⟨.yak, sharedPresent v⟩] ∧
    past v .passive = [pastSpelling v false] := by
  cases v <;> decide +kernel

-- coverage: 3.1.67 | acting_words | When the selected agents receive object operations, yak survives and śap is excluded even for tap.
-- coverage: 3.1.64 | acting_words | The transferred obstruction reading leads to anvavāruddha instead of anvavārodhi.
-- coverage: 3.1.65 | acting_words | The tapas grant leads to tapyate in the present and atapta with surviving ta in luṅ.
-- connects: Panini.Batch.B036 | Panini.Batch.B156 | acting_words | Compute the fate of ta after transfer and the two special ciṇ prohibitions.
theorem acting_words (v : Change) (s : B036.Comparison) :
    current v (.acting s) = (if Licit v s then [⟨.yak, sharedPresent v⟩] else []) ∧
    past v (.acting s) = (if Licit v s then [pastSpelling v true] else []) := by
  have pre : prefixed v (.acting s) = (v == .rudh || false) := rfl
  simp only [current, available_iff, past, (grant_then_test v s).2.1, pre]
  by_cases h : Licit v s <;> cases v <;> simp only [h, ↓reduceIte] <;>
    constructor <;> first | rfl | trivial

-- coverage: 3.1.65 | regret | The non-transferred impersonal regret reading also blocks ciṇ for tap, giving the prefixed example.
-- connects: Panini.Batch.B035 | Panini.Batch.B154 | regret | Attach the past augment to the ungraded tap stem in the cited anutāpa construction.
theorem regret :
    decisions .tap .regret = [.other] ∧ past .tap .regret = ["anvavātapta"] ∧
    past .tap .passive = ["atāpi"] ∧ past .bhid .regret = [] := by decide +kernel

/-- The same present is a necessary but insufficient test for the same
aorist. Failure of the transfer conditions yields no transferred forms. -/
theorem diagnostic (v : Change) (s : B036.Comparison) :
    (current v (.acting s) = current v .passive ↔ Licit v s) ∧
    (past v (.acting s) = past v .passive ↔ Licit v s ∧ v = .bhid) ∧
    (current v (.acting s) = [] ∧ past v (.acting s) = [] ↔ ¬ Licit v s) := by
  rw [(acting_words v s).1, (acting_words v s).2, (passive_words v).1, (passive_words v).2]
  by_cases h : Licit v s <;> cases v <;> simp [h, pastSpelling] <;> decide

theorem concrete_controls :
    let a : B036.Comparison := ⟨.patient, ⟨1, .pain⟩, ⟨1, .attain⟩, some .tapas⟩
    let b : B036.Comparison := ⟨.patient, ⟨2, .split⟩, ⟨2, .split⟩, none⟩
    current .tap (.acting a) = [⟨.yak, "tapyate"⟩] ∧
    past .tap (.acting a) = ["atapta"] ∧
    current .tap (.acting {a with directObject := some .gold}) = [] ∧
    past .bhid (.acting b) = ["abhedi"] ∧
    past .bhid (.acting {b with priorRole := .tool}) = [] ∧
    past .bhid (.acting {b with now := ⟨3, .split⟩}) = [] := by decide +kernel

end Panini.Derivation.PassiveStems
