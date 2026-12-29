import Panini.Batch.B042
import Panini.Batch.B043
import Panini.Batch.B126
import Panini.Batch.B151
import Panini.Batch.B153
import Panini.Batch.B154
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B185

/-!
# From Vedic kṛt selection to recoverable readings, 3.2.70–77

The Kāśikā supplies the examples, the two analyses of uktha, and the
restriction of upa + yaj to chandas even after 75. For the local changes
compare the Nyāsa on 71 (ṇ for vṛddhi), 74 (pā 'drink'), 75 (tuk and
vi + jan) and 77 (śam in a name). We take the Kāśikā's kvip at 77.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.77.htm

The lexicon selects *requests* to make of the rules. E.g. for su + pā
we investigate the attested kvanip path among the candidates of 74.
We retain the two paths for kāma + duh (including 61) and the special
pair overriding ac for śam + sthā. A general kvip candidate at 76 is
not sufficient evidence to add a lexeme to the lexicon. Unrestricted
register means only that the rule has no register test here, including
for the selected extensions in 75. It makes no claim about attestation
of each item in every period.

Results are graded IAST intermediates before gender marking, accent and
pada rules. In particular ukthaśās uses the strong shape. For weak
ukthaśas see https://sanskrit.uohyd.ac.in/SKT/MW/36.html (s.v. उक्थशस्).
For example the intermediate kāmadugha precedes feminine kāmadughā.
The first members puro- and śaṃ- are given in their joined forms.
Except for selected n-stems we stop before inflection, in particular
before the special pada alternations of śvetavāh and its companions.
-/

namespace Panini.Derivation.VedicNouns

open Panini.Batch
abbrev Register := B043.Register

def earlyRegister : Register → B042.Register
  | .bhasa => .ordinary | .brahmana => .vedic | .mantra => .mantra

inductive Suffix where
  | kvip | kap | nvin | vic | manin | kvanip | vanip | ka
  deriving Repr, DecidableEq

/-- The result role in the mantra group can differ from the companion's role. -/
inductive Input where
  | milk (left : B042.Left)
  | recited (root : B042.MantraRoot) (word : String)
      (first : Option B042.Role) (result : B042.Role)
  | other (root : B043.Root) (left : B043.Companion)
  deriving Repr, DecidableEq

inductive Reading where
  | desire | white | praiseObject | praiseMeans | offering
  | ava | upa | giveWell | drinkWell | giveMuch | drinkGhee | drinkKilala
  | injure | morning | born | bare | name
  deriving Repr, DecidableEq

def Reading.input : Reading → Input
  | .desire => .milk (.nominal "kāma" .object)
  | .white => .recited .vah "śveta" (some .agent) .object
  | .praiseObject => .recited .sams "uktha" (some .object) .agent
  | .praiseMeans => .recited .sams "uktha" (some .instrument) .agent
  | .offering => .recited .das "puras" none .object
  | .ava => .other .yaj (.preverb "ava")
  | .upa => .other .yaj (.preverb "upa")
  | .giveWell => .other .daa (.preverb "su")
  | .drinkWell => .other .paa (.preverb "su")
  | .giveMuch => .other .daa (.nominal "bhūri" .object .particular)
  | .drinkGhee => .other .paa (.nominal "ghṛta" .object .particular)
  | .drinkKilala => .other .paa (.nominal "kīlāla" .object .particular)
  | .injure => .other .shr (.preverb "su")
  | .morning => .other .i (.nominal "prātar" .other .particular)
  | .born => .other .jan (.preverb "vi")
  | .bare => .other .rish .bare
  | .name => .other .sthaa (.nominal "śam" .other .particular)

def Input.left : Input → String
  | .milk (.nominal w _) | .milk (.preverb w) => w
  | .recited _ w _ _ => if w = "puras" then "puro" else w
  | .other _ (.preverb w) => w
  | .other _ (.nominal w _ _) => if w = "śam" then "śaṃ" else w
  | _ => ""

abbrev Candidate := Suffix × String

def early : B042.Stem → Option Candidate
  | (.kvip, w) => some (.kvip, w)
  | (.kap, w) => some (.kap, w)
  | (.nvin, w) => some (.nvin, w)
  | _ => none

def later (w : String) : B043.Affix → Option Candidate
  | .nvin => some (.nvin, w) | .vic => some (.vic, w)
  | .manin => some (.manin, w) | .kvanip => some (.kvanip, w)
  | .vanip => some (.vanip, w) | .kvip => some (.kvip, w)
  | .ka => some (.ka, w)
  | _ => none

def initial (g : Register) : Input → List Candidate
  | .milk l => (B042.duhBases l (earlyRegister g) []).filterMap early
  | .recited r w p s => (B042.mantraBases (earlyRegister g) r w p s).filterMap early
  | .other r l => (B043.initial g r l).filterMap (later r.form)

/-- Limit the four-way long-ā rule to the examples under investigation.
For the other extensions take the specific result independently of
the general availability of kvip. -/
def request : Reading → Suffix → Bool
  | .giveWell, k => k == .manin
  | .drinkWell, k => k == .kvanip
  | .giveMuch, k | .drinkGhee, k => k == .vanip
  | .drinkKilala, k => k == .vic
  | .name, k => k == .ka || k == .kvip
  | .desire, _ => true
  | _, k => k != .kvip

def select (g : Register) (r : Reading) : List Candidate :=
  (initial g r.input).filter fun p => request r p.1

-- coverage: 3.2.76 | default_candidate | Every B043 root and companion including bare has kvip among the initial candidates in each register.
theorem default_candidate (g : Register) (r : B043.Root) (l : B043.Companion) :
    (Suffix.kvip, r.form) ∈ initial g (.other r l) := by
  apply List.mem_filterMap.mpr
  exact ⟨.kvip, by simp [B043.initial], rfl⟩

-- coverage: 3.2.73 | upa_limit | At upa + yaj the vic path includes brāhmaṇa but cannot be recovered via the unrestricted extension in ordinary speech.
-- coverage: 3.2.75 | upa_limit | The observed extension supplies no vic for this yaj compound in bhāṣā.
theorem upa_limit (g : Register) :
    initial g Reading.upa.input =
      (if g = .bhasa then [] else [(Suffix.vic, "yaj")]) ++ [(.kvip, "yaj")] ∧
    select g .upa = (if g = .bhasa then [] else [(.vic, "yaj")]) ∧
    B043.observed .yaj (.preverb "upa") = [] := by
  cases g <;> decide


/-- Segmented affixes after separating markers and pronunciation vowels.
Only k, ṇ and p status are consulted in this fragment. -/
def Suffix.affix : Suffix → B126.Affix
  | .kvip => ⟨.krt, [.k, .p], [.p .v]⟩
  | .kap => ⟨.krt, [.k, .p], [.p .a]⟩
  | .nvin => ⟨.krt, [.«ṇ», .n], [.p .v]⟩
  | .vic => ⟨.krt, [.c], [.p .v]⟩
  | .manin => ⟨.krt, [.n], [.p .m, .p .a, .p .n]⟩
  | .kvanip => ⟨.krt, [.k, .p], [.p .v, .p .a, .p .n]⟩
  | .vanip => ⟨.krt, [.p], [.p .v, .p .a, .p .n]⟩
  | .ka => ⟨.krt, [.k], [.p .a]⟩

def code : B126.Phone → Char
  | .p phoneme => B175.code phoneme
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def Suffix.body (k : Suffix) : List Char :=
  (B126.viResidue k.affix.body).map code

-- coverage: 6.1.67 | silent_iff | The three singleton v residues disappear, leaving the van of kvanip and vanip intact.
theorem silent_iff (k : Suffix) :
    k.body = [] ↔ k = .nvin ∨ k = .vic ∨ k = .kvip := by
  cases k <;> decide

/-- Transliteration only for second members in this sample. -/
def slp (s : String) : List Char :=
  if s = "dugh" then ['d', 'u', 'G']
  else if s = "sthā" then ['s', 'T', 'A']
  else s.toList.map fun
    | 'ā' => 'A' | 'ī' => 'I' | 'ṛ' => 'f'
    | 'ś' => 'S' | 'ṣ' => 'z' | 'ḍ' => 'q'
    | c => c

def iast (xs : List Char) : String :=
  String.mk <| xs.flatMap fun
    | 'A' => ['ā'] | 'I' => ['ī'] | 'f' => ['ṛ']
    | 'S' => ['ś'] | 'z' => ['ṣ'] | 'q' => ['ḍ']
    | 'G' => ['g', 'h'] | 'T' => ['t', 'h']
    | c => [c]

/-- The same kit test controls ā deletion and replacement by ī. We
consult the surviving onset here. In particular the v of kvip has gone
in śaṃsthā, whereas the v of kvanip still conditions ī in supīvan.
This follows the forms at 77 without generalizing the rule for elided
affixes to other derivations. -/
def longRoot (r : B154.RootA) (k : Suffix) : List Char :=
  let e : B154.Ending :=
    ⟨k.body, if k.affix.markers.contains .k then .kit else .plain, true, false⟩
  if e.marked && B154.startsConsonant e.body && r.inGroup then r.onset ++ ['I']
  else B154.beforeVowel r.onset e

/-- The 7.3 computation needs initial material before vi elision,
and k status. The 7.2 computation needs ṇ independently of elision.
Only the root i is short-vowel-final at the tuk boundary here. -/
def bases (k : Suffix) (w : String) : List (List Char) :=
  if w = "jan" ∧ k = .vanip then B153.nasal .jan .vanip
  else if w = "dā" then [longRoot .da k]
  else if w = "pā" then [longRoot .drink k]
  else if w = "sthā" then [longRoot .stha k]
  else if w = "i" then [(B126.beforeKrt [] (.p .i) k.affix).map code]
  else
    let marks := k.affix.markers
    let a : B175.Affix := {
      kind := .ardha
      first := ((k.affix.body.map code).headD 'v')
      rest := (k.affix.body.map code).drop 1
      pit := marks.contains .p
      mark := if marks.contains .k then .kit else .free }
    let m : B170.Marker := if marks.contains .«ṇ» then .nit else .plain
    [B170.strengthen (.ordinary m) (B175.regular (slp w) .simple a)]

/-- Stem formation from a selected path. The affix identity survives
even when the entire affix has been deleted. -/
def realize (left : String) (p : Candidate) : List Candidate :=
  (bases p.1 p.2).map fun b => (p.1, left ++ iast (b ++ p.1.body))

def stems (g : Register) (r : Reading) : List Candidate :=
  (select g r).flatMap (realize r.input.left)

-- connects: Panini.Batch.B042 | Panini.Batch.B126 | milking | The two local bases for kāma + duh receive different affix residues.
-- coverage: 3.2.61 | milking | The kvip path beside kap has duh before any later h alternations.
-- coverage: 3.2.70 | milking | Kap takes dugh and supplies a in kāmadugha before feminine marking, in each register.
theorem milking (g : Register) :
    select g .desire = [(.kvip, "duh"), (.kap, "dugh")] ∧
    stems g .desire = [(.kvip, "kāmaduh"), (.kap, "kāmadugha")] := by
  cases g <;> decide

-- connects: Panini.Batch.B043 | Panini.Batch.B154 | naming | Of the two paths for śam + sthā, only ka has a vowel left to condition ā deletion.
-- coverage: 3.2.77 | naming | Both ka and kvip with śam in the naming reading remain even in ordinary usage.
-- coverage: 6.4.64 | naming | The ā of sthā disappears before kit ka, contrasting retained ā with kvip.
theorem naming (g : Register) :
    select g .name = [(.ka, "sthā"), (.kvip, "sthā")] ∧
    stems g .name = [(.ka, "śaṃstha"), (.kvip, "śaṃsthā")] := by
  cases g <;> decide


inductive Range where
  | mantraOnly | vedic | unrestricted
  deriving Repr, DecidableEq

def Range.allows : Range → Register → Bool
  | .mantraOnly, g => g == .mantra
  | .vedic, g => g != .bhasa
  | .unrestricted, _ => true

def Reading.range : Reading → Range
  | .white | .praiseObject | .praiseMeans | .offering | .ava => .mantraOnly
  | .upa | .giveWell | .drinkWell | .giveMuch | .drinkGhee | .drinkKilala => .vedic
  | _ => .unrestricted

/-- Independent expected stems. The forward computation never consults
this list or the register partition. -/
def inventory : Reading → List Candidate
  | .desire => [(.kvip, "kāmaduh"), (.kap, "kāmadugha")]
  | .white => [(.nvin, "śvetavāh")]
  | .praiseObject | .praiseMeans => [(.nvin, "ukthaśās")]
  | .offering => [(.nvin, "puroḍāś")]
  | .ava => [(.nvin, "avayāj")]
  | .upa => [(.vic, "upayaj")]
  | .giveWell => [(.manin, "sudāman")]
  | .drinkWell => [(.kvanip, "supīvan")]
  | .giveMuch => [(.vanip, "bhūridāvan")]
  | .drinkGhee => [(.vanip, "ghṛtapāvan")]
  | .drinkKilala => [(.vic, "kīlālapā")]
  | .injure => [(.manin, "suśarman")]
  | .morning => [(.kvanip, "prātaritvan")]
  | .born => [(.vanip, "vijāvan")]
  | .bare => [(.vic, "reṣ")]
  | .name => [(.ka, "śaṃstha"), (.kvip, "śaṃsthā")]

-- connects: Panini.Batch.B042 | Panini.Batch.B170 | paradigm | The mantra nipātana of śas feeds ṇ-conditioned vṛddhi in both uktha readings.
-- connects: Panini.Batch.B043 | Panini.Batch.B170 | paradigm | At yaj, the ava path grades the root under ṇvin and upa with vic leaves a short.
-- connects: Panini.Batch.B043 | Panini.Batch.B126 | paradigm | Of the two kvanip examples, only i in the prātar compound gets tuk.
-- connects: Panini.Batch.B043 | Panini.Batch.B153 | paradigm | The vi + jan example of the extension selects vanip and undergoes contraction.
-- connects: Panini.Batch.B043 | Panini.Batch.B154 | paradigm | Pā in the Vedic examples takes ī in supīvan while ghṛtapāvan and kīlālapā retain ā.
-- connects: Panini.Batch.B043 | Panini.Batch.B175 | paradigm | The observed śṛ and riṣ paths exhibit final and internal guṇa.
-- coverage: 3.2.71 | paradigm | Three prescribed combinations yield four mantra readings, with two identical ukthaśās stems.
-- coverage: 3.2.72 | paradigm | Mantra-only ava + yaj with ṇvin gives avayāj before pada operations.
-- coverage: 3.2.74 | paradigm | Long ā with a companion yields five selected Vedic examples covering manin, kvanip, vanip and vic.
-- coverage: 3.2.75 | paradigm | Four witnessed extensions including bare riṣ lack the Vedic filter in this reading of dṛśyante.
-- coverage: 6.1.71 | paradigm | Short i before pit kvanip gains t in prātaritvan.
-- coverage: 6.4.41 | paradigm | The nasal site in jan before vanip gives jā in vijāvan.
-- coverage: 6.4.66 | paradigm | Among the three pā drink requests only consonant-initial kit kvanip conditions ī.
-- coverage: 7.2.116 | paradigm | In the ṇvin selections the penultimate a of vah, śas and yaj is lengthened.
-- coverage: 7.3.84 | paradigm | The śṛ of suśarman grades before manin.
-- coverage: 7.3.86 | paradigm | The light i of riṣ grades before vic in the selected bare stem.
theorem paradigm (g : Register) (r : Reading) :
    stems g r = if r.range.allows g then inventory r else [] := by
  cases r <;> cases g <;> decide

/-- Empty results diagnose a register exclusion in this lexicon. -/
theorem exact_size (g : Register) (r : Reading) :
    (stems g r).length =
      if r.range.allows g then (if r = .desire ∨ r = .name then 2 else 1) else 0 := by
  rw [paradigm]
  split
  · cases r <;> decide
  · rfl

theorem path_iff (g : Register) (r : Reading) (p : Candidate) :
    p ∈ stems g r ↔ r.range.allows g ∧ p ∈ inventory r := by
  rw [paradigm]
  cases h : r.range.allows g <;> simp


/-! ## Inverting the derivation -/

def readings : List Reading :=
  [.desire, .white, .praiseObject, .praiseMeans, .offering, .ava, .upa,
   .giveWell, .drinkWell, .giveMuch, .drinkGhee, .drinkKilala, .injure,
   .morning, .born, .bare, .name]

theorem complete (r : Reading) : r ∈ readings := by cases r <;> decide

abbrev Analysis := Reading × Suffix

/-- Use the checked inventory as a precomputed index. -/
def lookup (w : String) : List Analysis :=
  readings.flatMap fun r =>
    (inventory r).filterMap fun p => if p.2 = w then some (r, p.1) else none

def analyse (g : Register) (w : String) : List Analysis :=
  (lookup w).filter fun a => a.1.range.allows g

theorem lookup_iff (w : String) (r : Reading) (k : Suffix) :
    (r, k) ∈ lookup w ↔ (k, w) ∈ inventory r := by
  constructor
  · intro h
    obtain ⟨r', _, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨k', w'⟩, hm, he⟩ := List.mem_filterMap.mp hp
    split at he
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rename_i hew
      change w' = w at hew
      exact hew ▸ hm
    · contradiction
  · intro h
    exact List.mem_flatMap.mpr ⟨r, complete r,
      List.mem_filterMap.mpr ⟨(k, w), h, by simp⟩⟩

theorem analyse_iff (g : Register) (w : String) (r : Reading) (k : Suffix) :
    (r, k) ∈ analyse g w ↔ (k, w) ∈ stems g r := by
  simp [analyse, lookup_iff, path_iff, and_comm]

def alternatives (r : Reading) (k : Suffix) : List Analysis :=
  match r with
  | .praiseObject | .praiseMeans => [(.praiseObject, k), (.praiseMeans, k)]
  | _ => [(r, k)]

/-- The ambiguity of uktha is the only lost reading distinction in this
sample, even if the register was not given to the analyser. -/
theorem recover {r : Reading} {p : Candidate} (h : p ∈ inventory r) :
    lookup p.2 = alternatives r p.1 := by
  have hall : (inventory r).all
      (fun q => decide (lookup q.2 = alternatives r q.1)) = true := by
    cases r <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hall _ h)

/-- A stem obtained in one register can be queried in any other.
The suffix and all compatible readings survive exactly on its range. -/
theorem cross_register {g : Register} {r : Reading} {k : Suffix} {w : String}
    (h : (k, w) ∈ stems g r) (g' : Register) :
    analyse g' w = if r.range.allows g' then alternatives r k else [] := by
  have hl : lookup w = alternatives r k := recover ((path_iff _ _ _).mp h).2
  unfold analyse
  rw [hl]
  cases r <;> cases g' <;> rfl

theorem ambiguous_iff (g : Register) (w : String) :
    (analyse g w).length > 1 ↔ g = .mantra ∧ w = "ukthaśās" := by
  constructor
  · intro h
    obtain ⟨⟨r, k⟩, hm⟩ := List.exists_mem_of_ne_nil (analyse g w)
      (show analyse g w ≠ [] from by intro he; simp [he] at h)
    have hs := (analyse_iff _ _ _ _).mp hm
    rw [cross_register hs g] at h
    rw [path_iff] at hs
    cases r <;> cases g <;>
      simp [alternatives, Reading.range, Range.allows, inventory] at h hs ⊢
    all_goals exact hs.2
  · rintro ⟨rfl, rfl⟩
    decide


theorem same_suffix_and_range {g g' : Register} {r r' : Reading}
    {k k' : Suffix} {w : String} (h : (k, w) ∈ stems g r)
    (h' : (k', w) ∈ stems g' r') :
    k' = k ∧ r'.range = r.range := by
  have hm := (lookup_iff w r' k').mpr ((path_iff _ _ _).mp h').2
  have hl : lookup w = alternatives r k := recover ((path_iff _ _ _).mp h).2
  rw [hl] at hm
  cases r <;> simp [alternatives] at hm
  all_goals try cases hm with
    | inl h => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | inr h => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  all_goals obtain ⟨rfl, rfl⟩ := hm; exact ⟨rfl, rfl⟩

/-- A raw lexical label cannot force a wrong argument assignment. -/
-- coverage: 3.2.71 | praise_roles | In a mantra uktha with śaṃs permits precisely object or instrument for the first member and agent for the result.
theorem praise_roles (g : Register) (first result : B042.Role) :
    initial g (.recited .sams "uktha" (some first) result) = [(.nvin, "śas")] ↔
      g = .mantra ∧ (first = .object ∨ first = .instrument) ∧ result = .agent := by
  cases g <;> cases first <;> cases result <;> decide


/-! ## Non-neuter n-stems in the singular

Only the final -man or -van is needed by the segmental computation.
The input is assumed to be one of these kṛt stems. The rest of the
word is held aside, so first members are never transliterated through
the restricted second-member alphabet. We keep the distinction between
direct address and ordinary nominative after loss of the su consonant.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.8.htm
-/

def nominalRegister : Register → B151.Register
  | .bhasa => .ordinary
  | _ => .vedic

def inflectTail (g : Register) (voc : Bool) (onset : Char) : List String :=
  let e : B151.Ending := if voc then .sambuddhi else .su
  let context : B185.Ending := if voc then .sambuddhi else .other
  let su := B126.endingResidue (.p .n) .neither .su [.p .s]
  let edge := B185.nLopa ⟨[], .n⟩ true su.isEmpty context
  (B151.noun (nominalRegister g) e (String.mk [onset, 'a', 'n'])).map fun v =>
    iast (v.toList.dropLast ++ edge.map B175.code ++ su.map code)

def singular (g : Register) (voc : Bool) (r : Reading) : List Candidate :=
  (stems g r).flatMap fun p =>
    match p.2.toList.reverse with
    | 'n' :: 'a' :: c :: xs =>
      if c = 'm' ∨ c = 'v' then
        (inflectTail g voc c).map fun s => (p.1, String.mk xs.reverse ++ s)
      else []
    | _ => []

-- connects: Panini.Batch.B151 | Panini.Batch.B185 | final_contrast | Lengthened ā and n deletion coincide in the nominative and both are absent in direct address.
-- connects: Panini.Batch.B126 | Panini.Batch.B185 | final_contrast | The su consonant is lost in both uses, while vocative protects the n.
-- coverage: 6.4.8 | final_contrast | Non-neuter man and van have ā in the nominative singular and short a in direct address.
-- coverage: 6.1.68 | final_contrast | The singleton s of su disappears after the final n of each selected kṛt type.
-- coverage: 8.2.7 | final_contrast | Final n exposed by su loss disappears in the non-vocative forms.
-- coverage: 8.2.8 | final_contrast | Retain final n in the singular vocative of man and van.
theorem final_contrast (g : Register) :
    inflectTail g false 'm' = ["mā"] ∧ inflectTail g true 'm' = ["man"] ∧
    inflectTail g false 'v' = ["vā"] ∧ inflectTail g true 'v' = ["van"] := by
  cases g <;> decide

def nStem (p : Candidate) : Bool :=
  p.1 == .manin || p.1 == .kvanip || p.1 == .vanip

def expectedSingular (voc : Bool) (p : Candidate) : Candidate :=
  if voc then p else (p.1, String.mk (p.2.toList.dropLast.dropLast ++ ['ā']))

-- connects: Panini.Batch.B043 | Panini.Batch.B151 | singular_exact | The register-filtered manin, kvanip and vanip paths alone feed the selected non-neuter singular inflection.
theorem singular_exact (g : Register) (voc : Bool) (r : Reading) :
    singular g voc r = ((stems g r).filter nStem).map (expectedSingular voc) := by
  unfold singular
  rw [paradigm]
  cases r <;> cases g <;> cases voc <;> decide

theorem singular_examples :
    singular .brahmana false .drinkWell = [(.kvanip, "supīvā")] ∧
    singular .brahmana true .drinkWell = [(.kvanip, "supīvan")] ∧
    singular .bhasa false .drinkWell = [] ∧
    singular .bhasa false .injure = [(.manin, "suśarmā")] ∧
    singular .mantra false .morning = [(.kvanip, "prātaritvā")] ∧
    singular .mantra false .born = [(.vanip, "vijāvā")] := by
  decide


/-- Test a proposed n-stem singular by restoring the stem edge before
lookup. The n-stem test excludes the other vocative hypotheses. -/
def analyseN (g : Register) (voc : Bool) (w : String) : List Analysis :=
  let candidates :=
    if voc then analyse g w
    else if w.toList.getLast? = some 'ā' then
      analyse g (String.mk (w.toList.dropLast ++ ['a', 'n']))
    else []
  candidates.filter fun a => nStem (a.2, w)

/-- Even though kvanip and vanip both give -vā, full-word lookup
recovers the particular suffix as well as the reading. -/
theorem singular_recovery (g : Register) (voc : Bool) (r : Reading)
    (p : Candidate) (hp : p ∈ singular g voc r) :
    analyseN g voc p.2 = [(r, p.1)] := by
  rw [singular_exact, paradigm] at hp
  have hall : ((if r.range.allows g then inventory r else []).filter nStem
      |>.map (expectedSingular voc)).all
        (fun a => decide (analyseN g voc a.2 = [(r, a.1)])) = true := by
    cases r <;> cases g <;> cases voc <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hp)

theorem singular_controls :
    analyseN .mantra false "supīvā" = [(.drinkWell, .kvanip)] ∧
    analyseN .mantra false "ghṛtapāvā" = [(.drinkGhee, .vanip)] ∧
    analyseN .bhasa false "supīvā" = [] ∧
    analyseN .mantra false "supīvan" = [] ∧
    analyseN .mantra false "kīlālapā" = [] ∧
    analyseN .mantra true "śaṃsthā" = [] := by
  decide

end Panini.Derivation.VedicNouns
