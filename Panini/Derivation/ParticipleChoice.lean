import Panini.Batch.B022
import Panini.Batch.B027
import Panini.Batch.B035
import Panini.Batch.B045
import Panini.Batch.B046
import Panini.Batch.B126
import Panini.Batch.B154
import Panini.Batch.B155
import Panini.Batch.B163
import Panini.Batch.B169
import Panini.Batch.B186
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes
import Panini.Derivation.Possessor

/-!
# Recognizing two histories of a present participial form

The Kāśikā treats śānan, cānaś and the special śatṛ prescriptions
here as direct grants, independent of the laṭ substitution. We ask
which analyses have local support. Neither the order of the resulting
list nor the coexistence of two proposals decides external priority.
In particular an empty list says nothing against a finite verb.

One ongoing event and one masculine agent are supplied. For a link the
head is the subject of another predicate, assumed to be in the same
scene. For agreement it is the referent of the head noun. We ask about
the direct suffixes on ten selected lexical readings, restricting the
three cānaś contexts to one example each from the commentary. For all
other direct readings we fix the neutral occurrence tag. This choice
bounds the sample and does not prescribe a general incompatibility
with other meanings. For the comparison with laṭ we take only four supplied ātmanepada analyses,
including cooking and sacrifice for oneself and study with adhi + iṅ.
We omit other padas, voice alternations, other tenses, accent and the
broader nominative discussion under 3.2.124. The two licenses remain
separate even if the whole word is identical.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.129.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.130.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.132.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.133.htm
-/

namespace Panini.Derivation.ParticipleChoice

open Batch Grammar Integration
open B045 (Affix Event Reading Denotation Relation Target)
open B063 (Count)

inductive Root where
  | purify | sacrifice | adorn | carry | cook | study | sustain | hate | press | deserve
  deriving DecidableEq, Repr

inductive Site where
  | first | address | accusative | link (rel : Relation) (target : Target)
  deriving DecidableEq, Repr

structure Scene where
  event : Event
  now : Nat
  agent : Nat
  head : Nat
  site : Site := .first
  denotes : Denotation := .agent
  reading : Reading := .occurrence
  arduous : Bool := false
  enemy : Bool := false
  ritual : Bool := false
  sponsor : Option Nat := none
  praise : Bool := false
  deriving DecidableEq, Repr

def Root.early : Root → Option B045.Base
  | .purify => some .pung
  | .sacrifice => some .yaj
  | .adorn => some .bhusa
  | .carry => some .vah
  | .cook => some .pac
  | .study => some .adhiIng
  | .sustain => some .dhari
  | .hate => some .dvis
  | _ => none

def Root.sense : Root → Reading
  | .adorn => .disposition
  | .carry => .stageOfLife
  | .cook => .capacity
  | _ => .occurrence

def Root.direct : Root → Affix
  | .purify | .sacrifice => .sanan
  | .adorn | .carry | .cook => .canas
  | _ => .satr

def Scene.use (s : Scene) : B046.Use :=
  { present := s.event.ongoing s.now, ritualPressing := s.ritual
    patron := s.sponsor == some s.agent, praise := s.praise }

/-- The two branches consume the same event and the same agent.
A mere officiant in a ritual is distinct from its sponsor. -/
private def localGrants (r : Root) (s : Scene) : List Affix :=
  match r.early with
  | some b =>
    B045.direct s.event s.now ⟨b,s.denotes,r.sense,s.arduous,s.enemy⟩
  | none =>
    let base : B046.Base := {root := if r = .press then "su" else "arh"}
    if s.denotes = .agent ∧ B046.proposes s.use base .satr then [.satr] else []

def direct (r : Root) (s : Scene) :=
  if s.agent = s.head ∧ s.reading = r.sense then localGrants r s else []

def Root.condition (r : Root) (s : Scene) : Bool :=
  match r with
  | .study | .sustain => !s.arduous
  | .hate => s.enemy
  | .press => s.ritual && s.sponsor == some s.agent
  | .deserve => s.praise
  | _ => true

def Active (s : Scene) : Prop :=
  (s.event.start ≤ s.now ∧ s.now < s.event.finish) ∧ s.denotes = .agent ∧ s.agent = s.head

def Special (r : Root) (s : Scene) : Prop :=
  Active s ∧ s.reading = r.sense ∧ r.condition s

instance (s : Scene) : Decidable (Active s) := by unfold Active; infer_instance
instance (r : Root) (s : Scene) : Decidable (Special r s) := by unfold Special; infer_instance

private theorem local_eq (r : Root) (s : Scene) :
    localGrants r s =
      if s.event.ongoing s.now ∧ s.denotes = .agent ∧ r.condition s
      then [r.direct] else [] := by
  cases r <;> simp [localGrants, Root.early, Root.condition, Root.direct, Root.sense,
    B045.direct, List.filter_cons, B045.Description.special, B046.ritualPrincipal, B046.praiseOnly,
    Scene.use, and_assoc, and_left_comm, and_comm]

-- connects: Panini.Batch.B045 | Panini.Batch.B046 | direct_eq | All direct grants use the same event window, agent role and referent identity, with separate lexical and semantic tests.
-- coverage: 3.2.128 | direct_eq | Present agent śānan on pūṅ and yaj without a replacement site.
-- coverage: 3.2.129 | direct_eq | The three cānaś examples select disposition for adorning, a life stage for carrying and capacity for cooking.
-- coverage: 3.2.130 | direct_eq | On adhi + iṅ and dhāri the śatṛ branch excludes an agent acting with difficulty.
-- coverage: 3.2.131 | direct_eq | Direct dviṣ requires the agent to be an enemy regardless of difficulty.
-- coverage: 3.2.132 | direct_eq | A ritual pressing licenses direct śatṛ only for the agent identified as sponsor.
-- coverage: 3.2.133 | direct_eq | The direct arh proposal requires praise.
theorem direct_eq (r : Root) (s : Scene) :
    direct r s = if Special r s then [r.direct] else [] := by
  rw [direct, local_eq]
  simp only [Special, Active, B045.Event.ongoing, decide_eq_true_eq]
  by_cases h : s.agent = s.head <;> by_cases k : s.reading = r.sense <;>
    simp [h,k,and_assoc]


/-! ## The competing replacement route -/

def Root.compareMiddle : Root → Bool
  | .purify | .sacrifice | .cook | .study => true
  | _ => false

def Site.input (head : Nat) : Site → B045.Site
  | .first => .agrees head (.first false)
  | .address => .agrees head (.first true)
  | .accusative => .agrees head .accusative
  | .link rel target => .linked rel target

def Site.licenses : Site → Bool
  | .first => false
  | .address | .accusative => true
  | .link rel target => (rel == .sign || rel == .cause) && target == .action

def replacement (r : Root) (s : Scene) : List Affix :=
  if r.compareMiddle ∧ s.denotes = .agent ∧ s.agent = s.head then
    match B045.presentAt s.event s.now .atmane s.agent (s.site.input s.head) with
    | some (.replaced a) => [a]
    | _ => []
  else []

def Substitute (r : Root) (s : Scene) : Prop :=
  Active s ∧ r.compareMiddle ∧ s.site.licenses

instance (r : Root) (s : Scene) : Decidable (Substitute r s) := by
  unfold Substitute; infer_instance

theorem site_eq (x : Site) (i : Nat) :
    (x.input i).trigger i = x.licenses := by
  cases x <;> simp [Site.input, B045.Site.trigger, B045.Nominal.nonFirst, Site.licenses]

-- coverage: 3.2.124 | replacement_eq | Accusative agreement under the supplied middle analysis requires the same agent and head.
-- coverage: 3.2.125 | replacement_eq | Address licenses the middle substitute in first-case agreement.
-- coverage: 3.2.126 | replacement_eq | In the same-subject link, only a sign or cause directed to an action licenses śānac.
theorem replacement_eq (r : Root) (s : Scene) :
    replacement r s = if Substitute r s then [.sanac] else [] := by
  unfold replacement Substitute Active
  by_cases h : s.agent = s.head
  · simp only [h,B045.presentAt,B045.ordinaryPresent,B045.replaceLat, site_eq]
    by_cases hr : r.compareMiddle <;> by_cases hd : s.denotes = .agent <;>
      by_cases ht : s.event.start ≤ s.now ∧ s.now < s.event.finish <;>
      cases hs : s.site.licenses <;>
      simp [B045.Event.ongoing,hr,hd,ht,B045.replaceLat,site_eq,hs,B045.participle]
  · simp [h]

def grants (r : Root) (s : Scene) := direct r s ++ replacement r s

theorem grants_eq (r : Root) (s : Scene) :
    grants r s =
      (if Special r s then [r.direct] else []) ++ (if Substitute r s then [.sanac] else []) := by
  rw [grants,direct_eq,replacement_eq]

theorem two_iff (r : Root) (s : Scene) :
    (grants r s).length = 2 ↔ Special r s ∧ Substitute r s := by
  rw [grants_eq]
  by_cases h : Special r s <;> by_cases g : Substitute r s <;> simp [h,g]

/-! ## A test independent of the overt ending

Only the sat limb of the prohibition of a genitive compound is tested,
with all other head restrictions absent. This is a test on a proposed
head, without claiming that a genitive dependent is available.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
-/

def headForm : Affix → B022.Form
  | .satr => .satr
  | .sanac => .sanac
  | .sanan | .canas => .otherKrt

def barred (a : Affix) (stem : String) (head : Nat) : Bool :=
  B022.headRestriction {stem,referent := head,form := headForm a,sense := .agent}

-- connects: Panini.Batch.B045 | Panini.Batch.B022 | barred_iff | The sat designation from the original suffix precisely predicts this head restriction, independently of stem spelling.
-- coverage: 3.2.127 | barred_iff | Direct śatṛ and replacement śānac are sat. Ordinary direct śānan and cānaś are not.
-- coverage: 2.2.11 | barred_iff | The sat limb of the genitive compound prohibition distinguishes these four agent suffixes.
theorem barred_iff (a : Affix) (stem : String) (head : Nat) :
    barred a stem head = a.sat ∧ (a.sat = true ↔ a = .satr ∨ a = .sanac) := by
  cases a <;> simp [barred, B022.headRestriction, headForm, B045.Affix.sat]


/-! ## Present bases

Supply the root already graded for śap, including pav from pūṅ and
the pre-thematic causative sequences bhūṣay and dhāray. B035's bhvādi
branch supplies the ordinary śap behavior on the resulting bases.
This is not a classification of the underlying causative roots.
For the two
adādi forms we assume śap-luk, retaining dviṣ and exposing iṅ directly.
SLP1 is used for these sequences. Handle iyaṅ before the participial
vowel and then join the two adjacent i vowels in adhi + iy. For suñ
test the class sign first, before the glide operation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

def verbal : Affix → B063.Affix
  | .satr => .otherVerbal "śatṛ" ['ś','ṛ']
  | .sanac => .otherVerbal "śānac" ['ś','c']
  | .sanan => .otherVerbal "śānan" ['ś','n']
  | .canas => .otherVerbal "cānaś" ['c','ś']

def first : Affix → Char
  | .satr => 'a'
  | _ => 'A'

def Root.thematic : Root → String
  | .purify => "pav"
  | .sacrifice => "yaj"
  | .adorn => "BUzay"
  | .carry => "vah"
  | .cook => "pac"
  | .sustain => "DAray"
  | .deserve => "arh"
  | _ => ""

def studyBase (a : Affix) : String :=
  let iy := (B154.glide .root [] 'i' (first a) []).dropLast
  match iy with
  | 'i' :: rest => String.mk (B128.homogeneous ['a','D'] .i .short .i .short rest)
  | _ => ""

def front (r : Root) (a : Affix) : List String :=
  if .sarvadhatuka ∉ B063.classes .ordinary (verbal a) then []
  else match r with
    | .study => [studyBase a]
    | .hate => ["dviz"]
    | .press =>
      (B035.vikarana .svadi "su" none .ordinary (.sarva .kartari)).flatMap fun st =>
        if st.sign = .shnu then
          (B155.verbalU .shnu st.left .sarvadhatuka [first a]).map String.mk
        else []
    | _ => (B035.vikarana .bhvadi r.thematic none .ordinary
          (.sarva .kartari)).map B035.Stage.join

def Root.expected : Root → String
  | .purify => "pava" | .sacrifice => "yaja"
  | .adorn => "BUzaya" | .carry => "vaha" | .cook => "paca"
  | .study => "aDIy" | .sustain => "DAraya" | .hate => "dviz"
  | .press => "sunv" | .deserve => "arha"

-- connects: Panini.Batch.B035 | Panini.Batch.B155 | fronts | An actual śnu stage of suñ feeds the cluster and vowel tests for sunv.
-- connects: Panini.Batch.B154 | Panini.Batch.B128 | fronts | Iyaṅ supplies the second i for the long vowel in adhīy.
-- coverage: 3.4.113 | fronts | Śatṛ, śānac, śānan and cānaś each supply a ś marker for the sārvadhātuka test.
-- coverage: 3.1.73 | fronts | For suñ select śnu instead of śap at the designated agentive site.
-- coverage: 6.4.77 | fronts | Adhi plus iṅ exposes iy before the vowel of either participial ending.
-- coverage: 6.4.87 | fronts | The śnu in sunu has no preceding cluster, giving sunv before the vowel.
theorem fronts (r : Root) (a : Affix) :
    B063.classes .ordinary (verbal a) = [.sarvadhatuka] ∧
    front r a = [r.expected] := by
  cases r <;> cases a <;> exact ⟨rfl,rfl⟩

/-! ## Inflection of the masculine in the two direct rows

For singular address the a-final form loses s. With śatṛ use the
ordinary non-abhyasta strong and weak forms of these masculine stems.
The only word-edge cluster operation needed after su-lopa is loss of t
in nt. The nominative also serves for dual and plural address.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.82.htm
-/

inductive Row where
  | nom | address | acc
  deriving DecidableEq, Repr

def Site.row : Site → Row
  | .address => .address
  | .accusative => .acc
  | _ => .nom

def slot (c : Row) (n : Count) : B163.Ending :=
  match c, n with
  | .acc,.sg => .am
  | .acc,.du => .auT
  | .acc,.pl => .shas
  | _,.sg => .su
  | _,.du => .au
  | _,.pl => .jas

def sounds (c : Row) (n : Count) : List Sound :=
  match c, n with
  | .acc,.sg => [.a,.m]
  | .acc,.du => [.au]
  | .acc,.pl => [.a,.s]
  | _,_ => Possessor.ending n .t

def activeForm (c : Row) (n : Count) (body : B163.Stem) : List String :=
  let raw := body.map Possessor.translate ++ (sounds c n).map B186.Phone.basic
  Paradigm.pause (String.join ((B186.padaLopa raw).map Possessor.display))

def satrForms (c : Row) (n : Count) (xs : B163.Stem) : List String :=
  let theme := if B163.endsInA xs then B163.Theme.shap else .other
  (B163.satr xs theme false false (slot c n)).flatMap fun f => activeForm c n f.body

/-- Examine the actual material up to the n of āna for ṇatva. -/
def ana (xs : B163.Stem) : String :=
  let p := B169.participial (Nasal.spell xs).toList "āna".toList
  let pre := String.mk (p.1 ++ p.2.take 1)
  pre ++ (if Retroflex.nasalAfter pre = 'R' then "ṇ" else "n") ++ String.mk (p.2.drop 2)

def aForms (c : Row) (n : Count) (stem : String) : List String :=
  (Retroflex.base? stem).toList.flatMap fun b =>
    if c = .address ∧ n = .sg then
      if B126.vocativeResidue true (.p .a) (.p .s) [] = [] then [stem] else []
    else Paradigm.forms b .masc (if c = .acc then .acc else .nom) n

def inflect (r : Root) (a : Affix) (c : Row) (n : Count) : List String :=
  ((front r a).filterMap Phonemes.readSLP?).flatMap fun xs =>
    if a = .satr then satrForms c n xs else aForms c n (ana xs)

/-- The explicit comparison table uses the stem up to the participial
a for śatṛ, and the part before the last a for the āna group. -/
def Root.left : Root → String
  | .purify => "pavamān" | .sacrifice => "yajamān" | .adorn => "bhūṣayamāṇ"
  | .carry => "vahamān" | .cook => "pacamān"
  | .study => "adhīy" | .sustain => "dhāray" | .hate => "dviṣ"
  | .press => "sunv" | .deserve => "arh"

def atEnd : Row → Count → String
  | .acc,.sg => "antam"
  | .acc,.pl => "ataḥ"
  | _,.sg => "an"
  | _,.du => "antau"
  | _,.pl => "antaḥ"

def aEnd : Row → Count → String
  | .acc,.sg => "am"
  | .acc,.pl => "ān"
  | .address,.sg => "a"
  | .nom,.sg => "aḥ"
  | _,.du => "au"
  | _,.pl => "āḥ"

def directWord (r : Root) (c : Row) (n : Count) : String :=
  r.left ++ (if r.direct = .satr then atEnd c n else aEnd c n)

/-- The middle table is used only under the compareMiddle hypothesis. -/
def middleWord (r : Root) (c : Row) (n : Count) : String :=
  (if r = .study then "adhīyān" else r.left) ++ aEnd c n

-- connects: Panini.Batch.B163 | Panini.Derivation.Possessor | direct_cells | Śatṛ receives num at the strong endings, then uses the consonant-ending contact of the earlier nominative model.
-- connects: Panini.Batch.B169 | Panini.Grammar.Paradigm | direct_cells | The inserted m feeds the actual āna stem to address, nominative and accusative inflection.
-- coverage: 7.1.70 | direct_cells | Direct non-abhyasta śatṛ has n in these masculine strong cases and lacks n before plural śas.
-- coverage: 6.1.68 | direct_cells | The remaining s of su disappears after the final t in the śatṛ singular.
-- coverage: 8.2.23 | direct_cells | Once su is gone, final nt gives n, as in dviṣan and sunvan.
-- coverage: 7.2.82 | direct_cells | After thematic a, direct śānan and cānaś both receive muk.
theorem direct_cells (r : Root) (c : Row) (n : Count) :
    inflect r r.direct c n = [directWord r c n] := by
  cases r <;> cases c <;> cases n <;> rfl

-- connects: Panini.Batch.B045 | Panini.Batch.B126 | middle_cells | The address extension reaches a different singular from the ordinary nominative śānac form.
-- coverage: 6.1.69 | middle_cells | Singular address leaves the bare a-final masculine participle.
theorem middle_cells (r : Root) (c : Row) (n : Count) (hr : r.compareMiddle = true) :
    inflect r .sanac c n = [middleWord r c n] := by
  cases r <;> first | contradiction | cases c <;> cases n <;> rfl


/-! ## What an observation can tell us -/

def results (r : Root) (s : Scene) (n : Count) : List (Affix × String) :=
  (grants r s).flatMap fun a => (inflect r a s.site.row n).map (a,·)

def words (r : Root) (s : Scene) (n : Count) := (results r s n).map Prod.snd

-- connects: Panini.Batch.B046 | Panini.Batch.B163 | results_eq | The timing and role of a proposed agent determine whether its masculine inflection appears in the list.
-- connects: Panini.Batch.B045 | Panini.Batch.B169 | results_eq | The same head and event feed the direct test and the middle replacement, preserving both histories through inflection.
theorem results_eq (r : Root) (s : Scene) (n : Count) :
    results r s n =
      (if Special r s then [(r.direct,directWord r s.site.row n)] else []) ++
      (if Substitute r s then [(.sanac,middleWord r s.site.row n)] else []) := by
  rw [results,grants_eq,List.flatMap_append]
  congr 1
  · split <;> simp [direct_cells]
  · split
    · rename_i h
      simp [middle_cells _ _ _ h.2.1]
    · rfl

theorem word_iff (r : Root) (s : Scene) (n : Count) (w : String) :
    w ∈ words r s n ↔
      Special r s ∧ w = directWord r s.site.row n ∨
      Substitute r s ∧ w = middleWord r s.site.row n := by
  by_cases h : Special r s <;> by_cases k : Substitute r s <;>
    simp [words,results_eq,h,k]

theorem same_spelling (r : Root) (c : Row) (n : Count) (h : r.compareMiddle = true) :
    directWord r c n = middleWord r c n ↔ r ≠ .study := by
  cases r <;> first | contradiction | cases c <;> cases n <;> decide

/-- Raw multiplicity is intentional. Only the study example among the
four comparisons distinguishes the concurrent routes by form. -/
theorem repeated_iff (r : Root) (s : Scene) (n : Count) :
    ¬(words r s n).Nodup ↔ Special r s ∧ Substitute r s ∧ r ≠ .study := by
  by_cases h : Special r s <;> by_cases k : Substitute r s
  · simp [words,results_eq,h,k, same_spelling _ _ _ k.2.1]
  all_goals simp [words,results_eq,h,k]

/-- With an independently supplied head-restriction observation, keep
only the derivations that predict its value. -/
def recover (r : Root) (s : Scene) (n : Count) (w : String) (restriction : Bool) :
    List Affix :=
  (results r s n).filterMap fun (a,y) =>
    if y = w ∧ barred a y s.head = restriction then some a else none

-- connects: Panini.Batch.B022 | Panini.Batch.B045 | recover_iff | A word and the observed sat restriction jointly filter the suffix licenses. The input does not need to specify the history.
theorem recover_iff (r : Root) (s : Scene) (n : Count) (w : String)
    (restriction : Bool) (a : Affix) :
    a ∈ recover r s n w restriction ↔
      a.sat = restriction ∧
      ((Special r s ∧ a = r.direct ∧ w = directWord r s.site.row n) ∨
       (Substitute r s ∧ a = .sanac ∧ w = middleWord r s.site.row n)) := by
  have mem (b : Affix) (word : String) : (b,word) ∈ results r s n ↔
      (Special r s ∧ b = r.direct ∧ word = directWord r s.site.row n) ∨
      (Substitute r s ∧ b = .sanac ∧ word = middleWord r s.site.row n) := by
    by_cases h : Special r s <;> by_cases k : Substitute r s <;>
      simp [results_eq,h,k]
  rw [← mem, recover,List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,y⟩,hb,ha⟩
    change (if y = w ∧ barred b y s.head = restriction then some b else none) = some a at ha
    split at ha
    · rename_i h
      obtain ⟨rfl,h⟩ := h
      cases ha
      exact ⟨(barred_iff ..).1.symm.trans h,hb⟩
    · contradiction
  · rintro ⟨h,hm⟩
    exact ⟨(a,w),hm,by simp [(barred_iff a w s.head).1,h]⟩

private theorem distinguishes (r : Root) (c d : Row) (n : Count)
    (h : r.compareMiddle = true)
    (form : directWord r c n = middleWord r d n)
    (same : r.direct.sat = Affix.sanac.sat) : False := by
  have hr : r = .study := by cases r <;> first | rfl | contradiction
  subst r
  have separate : directWord .study c n ≠ middleWord .study d n := by
    cases c <;> cases d <;> cases n <;> decide
  exact separate form

-- connects: Panini.Batch.B022 | Panini.Grammar.Paradigm | unique_recovery | A shared spelling and the same genitive-head restriction cannot come from distinct original suffixes here.
theorem unique_recovery (r : Root) (s t : Scene) (n : Count) (w : String)
    (restriction : Bool) {a b : Affix}
    (ha : a ∈ recover r s n w restriction) (hb : b ∈ recover r t n w restriction) :
    a = b := by
  obtain ⟨ha,ha'⟩ := (recover_iff ..).mp ha
  obtain ⟨hb,hb'⟩ := (recover_iff ..).mp hb
  rcases ha' with ⟨_,rfl,hw⟩ | ⟨hk,rfl,hw⟩ <;>
    rcases hb' with ⟨_,rfl,hv⟩ | ⟨hl,rfl,hv⟩
  · rfl
  · exact (distinguishes r _ _ _ hl.2.1 (hw.symm.trans hv) (ha.trans hb.symm)).elim
  · exact (distinguishes r _ _ _ hk.2.1 (hv.symm.trans hw) (hb.trans ha.symm)).elim
  · rfl


/-- Read number on words in this inventory. Both masculine families
have -au in the dual. The weak and strong śatṛ plurals end in -taḥ,
while the āna plurals end in -āḥ or -ān. No recognition claim is made
on strings outside the image of words. -/
def readNumber (w : String) : Count :=
  match w.toList.reverse with
  | 'u' :: 'a' :: _ => .du
  | 'ḥ' :: 'a' :: 't' :: _ | 'ḥ' :: 'ā' :: _ | 'n' :: 'ā' :: _ => .pl
  | _ => .sg

private theorem direct_number (r : Root) (c : Row) (n : Count) :
    readNumber (directWord r c n) = n := by
  cases r <;> cases c <;> cases n <;> rfl

private theorem middle_number (r : Root) (c : Row) (n : Count)
    (hr : r.compareMiddle = true) :
    readNumber (middleWord r c n) = n := by
  cases r <;> first | contradiction | cases c <;> cases n <;> rfl

theorem number_of_word {r : Root} {s : Scene} {n : Count} {w : String}
    (h : w ∈ words r s n) : readNumber w = n := by
  rcases (word_iff ..).mp h with ⟨_,rfl⟩ | ⟨hm,rfl⟩
  · exact direct_number ..
  · exact middle_number _ _ _ hm.2.1

/-- The same form always gives the same number, even across the two
histories, different cases, different roots and different contexts. -/
theorem same_number {r q : Root} {s t : Scene} {n m : Count} {w : String}
    (h : w ∈ words r s n) (k : w ∈ words q t m) : n = m :=
  (number_of_word h).symm.trans (number_of_word k)

def inferAffix (r : Root) (s : Scene) (w : String) (restriction : Bool) :=
  recover r s (readNumber w) w restriction

theorem infer_iff (r : Root) (s : Scene) (w : String) (restriction : Bool) (a : Affix) :
    a ∈ inferAffix r s w restriction ↔ ∃ n, a ∈ recover r s n w restriction := by
  constructor
  · exact fun h => ⟨readNumber w,h⟩
  · rintro ⟨n,h⟩
    have hw : w ∈ words r s n := by
      apply (word_iff ..).mpr
      rcases ((recover_iff ..).mp h).2 with ⟨hh,_,hw⟩ | ⟨hh,_,hw⟩
      · exact .inl ⟨hh,hw⟩
      · exact .inr ⟨hh,hw⟩
    rwa [inferAffix, number_of_word hw]

/-- Two scenes can explain the same observations. Even then the root,
word and head restriction determine a unique suffix whenever licensed.
Neither the number nor the syntactic site needs to be observed. -/
theorem identifies {r : Root} {s t : Scene} {w : String} {restriction : Bool}
    {a b : Affix} (ha : a ∈ inferAffix r s w restriction)
    (hb : b ∈ inferAffix r t w restriction) : a = b :=
  unique_recovery r s t (readNumber w) w restriction ha hb

/-- In contrast, the endings need not identify the syntactic site.
All three rows coincide in the dual for every direct proposal. -/
theorem direct_dual (r : Root) (s t : Scene) (hs : Special r s) (ht : Special r t) :
    directWord r .nom .du ∈ words r s .du ∧ directWord r .nom .du ∈ words r t .du := by
  have eq (c : Row) : directWord r .nom .du = directWord r c .du := by cases c <;> rfl
  exact ⟨(word_iff ..).mpr (.inl ⟨hs,eq _⟩),(word_iff ..).mpr (.inl ⟨ht,eq _⟩)⟩

/-! ## The case of a separate object

This is distinct from the compound test. Take the four object readings
below, each with a single unexpressed object role. The Kāśikā on 3.2.128
includes direct śānan and cānaś in the prohibition by the tṛn pratyāhāra.
Use B027's tṛn case behavior for this purpose only. Neither suffix is
identified with tṛn. Add the optional object genitive with dviṣ + śatṛ,
an exception explicitly outside B027's scope. The object is singular,
independently of the agent. Each word is given before external sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.128.htm
-/

inductive ObjectUse where
  | soma | rice | recitation | thief
  deriving DecidableEq, Repr

def ObjectUse.root : ObjectUse → Root
  | .soma => .purify
  | .rice => .cook
  | .recitation => .study
  | .thief => .hate

def ObjectUse.base : ObjectUse → String
  | .soma => "som" | .rice => "odan" | .recitation => "pārāyaṇ" | .thief => "caur"

def ObjectUse.gender : ObjectUse → Paradigm.Gender
  | .recitation => .neuter
  | _ => .masc

def objectCases (o : ObjectUse) (a : Affix) (i : Nat) : List B027.Vibhakti :=
  let h : B027.Head := match a with
    | .satr => .satr
    | .sanac => .sanac
    | .sanan | .canas => .trn
  B027.markKrt h ⟨i,.object⟩ [] ++ (if o = .thief ∧ a = .satr then [.gen] else [])

def objectForms (o : ObjectUse) (a : Affix) (i : Nat) : List String :=
  (objectCases o a i).flatMap fun c =>
    match c with
    | .gen => Paradigm.forms o.base o.gender .gen .sg
    | .acc => Paradigm.forms o.base o.gender .acc .sg
    | _ => []

-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | object_forms | Kāraka case and the dviṣ exception feed short-a inflection on four supplied singular objects.
-- coverage: 2.3.69 | object_forms | The object keeps its accusative with all four agent suffixes, with a second genitive for the selected dviṣ + śatṛ reading only.
theorem object_forms (o : ObjectUse) (a : Affix) (i : Nat) :
    objectForms o a i =
      [o.base ++ "am"] ++ (if o = .thief ∧ a = .satr then ["caurasya"] else []) := by
  cases o <;> cases a <;> rfl

def phrases (o : ObjectUse) (s : Scene) (n : Count) (i : Nat) : List (String × String) :=
  (results o.root s n).flatMap fun (a,y) => (objectForms o a i).map (·, y)

private theorem genitive (o : ObjectUse) (a : Affix) (i : Nat) :
    "caurasya" ∈ objectForms o a i ↔ o = .thief ∧ a = .satr := by
  rw [object_forms]
  cases o <;> cases a <;> decide

-- connects: Panini.Batch.B045 | Panini.Batch.B027 | thief_genitive | An optional genitive caurasya in the output identifies an enemy reading licensed as a present agent and predicts the associated participle.
-- coverage: 3.2.131 | thief_genitive | A successful genitive thief object recovers the direct dviṣ agent analysis including the enemy condition.
theorem thief_genitive (o : ObjectUse) (s : Scene) (n : Count) (i : Nat) (w : String) :
    ("caurasya",w) ∈ phrases o s n i ↔
      o = .thief ∧ Special .hate s ∧ w = directWord .hate s.site.row n := by
  have pair : ("caurasya",w) ∈ phrases o s n i ↔
      o = .thief ∧ (.satr,w) ∈ results .hate s n := by
    constructor
    · intro h
      obtain ⟨⟨a,y⟩,ha,hy⟩ := List.mem_flatMap.mp h
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp hy
      change (z,y) = ("caurasya",w) at eq
      cases eq
      obtain ⟨rfl,rfl⟩ := (genitive ..).mp hz
      exact ⟨rfl,ha⟩
    · rintro ⟨rfl,h⟩
      exact List.mem_flatMap.mpr ⟨(.satr,w),h,List.mem_map.mpr
        ⟨"caurasya",(genitive ..).mpr ⟨rfl,rfl⟩,rfl⟩⟩
  have hn : ¬ Substitute .hate s := by simp [Substitute,Root.compareMiddle]
  rw [pair, results_eq]
  by_cases h : Special .hate s <;> simp [h,hn,Root.direct]


/-! ## Matched examples and exclusions -/

private def here : Scene := {event := ⟨2,7⟩, now := 2, agent := 4, head := 4}
private def linked : Scene := {here with site := .link .cause .action}
private def cooking : Scene := {here with site := .accusative, reading := .capacity}

example :
    words .purify here .sg = ["pavamānaḥ"] ∧
    words .sacrifice {here with site := .address} .sg = ["yajamāna","yajamāna"] ∧
    words .sacrifice {here with site := .accusative, now := 7} .pl = [] ∧
    words .purify {linked with denotes := .object} .sg = [] ∧
    words .purify {linked with head := 5} .du = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example :
    words .adorn {here with reading := .disposition} .pl = ["bhūṣayamāṇāḥ"] ∧
    words .carry {here with reading := .stageOfLife} .sg = ["vahamānaḥ"] ∧
    words .carry {here with reading := .disposition} .sg = [] ∧
    words .cook here .sg = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    words .purify here .du = ["pavamānau"] ∧
    words .purify {here with site := .accusative} .du = ["pavamānau","pavamānau"] ∧
    inferAffix .purify {here with site := .accusative} "pavamānau" true = [.sanac] ∧
    inferAffix .purify here "pavamānau" true = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example (i : Nat) :
    phrases .rice cooking .sg i = [("odanam","pacamānam"),("odanam","pacamānam")] ∧
    recover .cook cooking .sg "pacamānam" false = [.canas] ∧
    recover .cook cooking .sg "pacamānam" true = [.sanac] ∧
    recover .cook {cooking with reading := .occurrence} .sg "pacamānam" false = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    words .study linked .sg = ["adhīyan","adhīyānaḥ"] ∧
    words .study {linked with arduous := true} .sg = ["adhīyānaḥ"] ∧
    words .study {linked with site := .link .sign .quality, arduous := true} .sg = [] ∧
    words .study {linked with site := .link .coordination .action, arduous := true} .sg = [] ∧
    words .sustain here .sg = ["dhārayan"] ∧
    words .sustain {here with arduous := true} .sg = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example (i : Nat) :
    phrases .thief {here with enemy := true} .sg i =
      [("cauram","dviṣan"),("caurasya","dviṣan")] ∧
    phrases .thief here .sg i = [] ∧
    words .hate {here with enemy := true} .du = ["dviṣantau"] ∧
    words .hate {here with enemy := true, site := .accusative} .pl = ["dviṣataḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example :
    words .press {here with sponsor := some 4, ritual := true} .pl = ["sunvantaḥ"] ∧
    words .press {here with sponsor := some 3, ritual := true} .pl = [] ∧
    words .press {here with sponsor := some 4} .pl = [] ∧
    words .deserve {here with praise := true} .sg = ["arhan"] ∧
    words .deserve here .sg = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.ParticipleChoice
