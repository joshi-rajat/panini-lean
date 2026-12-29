import Panini.Batch.B035
import Panini.Batch.B036
import Panini.Batch.B152
import Panini.Batch.B153
import Panini.Batch.B156
import Panini.Batch.B197
import Panini.Grammar.Perfect

/-!
# Class signs in three active cells

An entry is a supplied lexical analysis in kartari parasmaipada. We retain
the class sign separately from its sounds and carry each reading to an
unaccented isolated word. Slots are laṭ tip, laṭ tas and loṭ hi (no tāt).
Any preverbs are outside the string. For takṣ the Boolean contrasts thinning
with an ordinary non-thinning use, as in the contrast with saṃ-takṣ.
The Vedic switch adds just the analyses of 3.1.84 and the example of 3.1.85.
Other Vedic licenses, including the option to keep hi after u discussed
under 6.4.106, are outside this model. Vedic outputs are predictions under
these conditions, without a claim of attestation for each combination.

Kāśikā on the individual choices and their outputs
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.75.htm
https://sanskritvidya.com/panini/3/1/76
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.85.htm
-/

namespace Panini.Derivation.ClassSigns
open Panini.Batch

inductive Slot where
  | tip | tas | hi
  deriving DecidableEq, Repr

def Slot.tin : Slot → B061.Ending
  | .tip => B061.basic .parasmai .praSg
  | .tas => B061.basic .parasmai .praDu
  | .hi => B061.secondary true .madSg

def Slot.ending (s : Slot) : B156.Ending :=
  ⟨s.tin.text.toList.headD ' ', String.mk s.tin.text.toList.tail,
    if s.tin.pit then .plain else .ngit, true⟩

def Slot.grade (s : Slot) : B175.Affix :=
  { kind := .sarvaTin, first := s.ending.initial, rest := s.ending.rest.toList,
    pit := s.tin.pit }

def Slot.context (s : Slot) (vedic : Bool) : B036.Environment :=
  ⟨true, true, vedic, match s with
    | .tip => .presentThirdSingularTip
    | .tas => .other
    | .hi => .hi, false⟩

-- connects: Panini.Batch.B061 | Panini.Batch.B156 | ending_agreement | The personal ending survives into the strong or weak environment, including loṭ hi.
-- connects: Panini.Batch.B156 | Panini.Batch.B175 | ending_agreement | Both gates read the same strength for tip, tas and hi.
theorem ending_agreement (s : Slot) :
    s.ending.text = s.tin.text ∧ s.ending.weak = s.grade.ngit ∧
    (s.grade.openGrade = true ↔ s = .tip) ∧ (s.ending.isHi = true ↔ s = .hi) := by
  cases s <;> decide

inductive Paired where
  | stambh | stumbh | skambh | skumbh | sku
  deriving DecidableEq, Repr

def Paired.name : Paired → String
  | .stambh => "stambh" | .stumbh => "stumbh"
  | .skambh => "skambh" | .skumbh => "skumbh" | .sku => "sku"

inductive Entry where
  | aks | taks (thinning : Bool) | tud | bhid | tan | kr | dhinv | krnv
  | kri | mus | paired (p : Paired)
  deriving DecidableEq, Repr

/-- Dhinv and kṛṇv already bear the nasal augment, as in B035. -/
def Entry.lexeme : Entry → B035.Gana × String × B035.Sense
  | .aks => (.bhvadi, "akṣ", .ordinary)
  | .taks thin => (.bhvadi, "takṣ", if thin then .makingThin else .ordinary)
  | .tud => (.tudadi, "tud", .ordinary)
  | .bhid => (.rudhadi, "bhid", .ordinary)
  | .tan => (.tanadi, "tan", .ordinary)
  | .kr => (.tanadi, "kṛ", .ordinary)
  | .dhinv => (.bhvadi, "dhinv", .ordinary)
  | .krnv => (.bhvadi, "kṛṇv", .ordinary)
  | .kri => (.kryadi, "krī", .ordinary)
  | .mus => (.kryadi, "muṣ", .ordinary)
  -- Project just the śnā analysis when comparing with the ordinary
  -- classifier. The paired branch below has independent lexical authority.
  | .paired p => (.kryadi, p.name, .ordinary)

/-- IAST to SLP1 on this lexicon. -/
def encode : List Char → List Char
  | [] => []
  | 'b' :: 'h' :: cs => 'B' :: encode cs
  | 'd' :: 'h' :: cs => 'D' :: encode cs
  | c :: cs => (match c with
    | 'ṛ' => 'f' | 'ṇ' => 'R' | 'ṣ' => 'z' | 'ī' => 'I' | 'ā' => 'A'
    | c => c) :: encode cs

def spell (cs : List Char) : String :=
  String.join (cs.map fun
    | 'B' => "bh" | 'D' => "dh" | 'f' => "ṛ" | 'R' => "ṇ" | 'z' => "ṣ"
    | 'I' => "ī" | 'A' => "ā" | c => String.singleton c)

def Entry.ordinary (x : Entry) : List B035.Stage :=
  let (g, root, meaning) := x.lexeme
  B035.vikarana g root none meaning (.sarva .kartari)

/-- The two additional śnā readings both keep śnā as their original sign. -/
inductive Change where
  | same | sanac | sayac
  deriving DecidableEq, Repr

structure Choice where
  stage : B035.Stage
  change : Change := .same
  deriving DecidableEq, Repr

def refineSign (s : Slot) (vedic : Bool) (st : B035.Stage) : List Choice :=
  if st.sign = .shna then
    (B036.imperative vedic (s.context vedic).ending (encode st.left) .sna).map fun
      | .sanac => ⟨st, .sanac⟩
      | .sayac => ⟨st, .sayac⟩
      | _ => ⟨st, .same⟩
  else [⟨st, .same⟩]

def stages (x : Entry) (s : Slot) (vedic : Bool) : List B035.Stage :=
  match x with
  | .paired p =>
    (B036.pairedMarkers (s.context vedic) (encode p.name.toList)).map fun m =>
      B035.suffixed p.name (if m = .snu then .shnu else .shna)
  | .bhid =>
    x.ordinary ++ (if .sap ∈ B036.bhidPresent (s.context vedic) then
      [B035.suffixed x.lexeme.2.1 .shap] else [])
  | _ => x.ordinary

def choices (x : Entry) (s : Slot) (vedic : Bool) : List Choice :=
  (stages x s vedic).flatMap (refineSign s vedic)

def pairedTag (c : Choice) : B036.Marker :=
  match c.change with
  | .sanac => .sanac
  | .sayac => .sayac
  | .same => if c.stage.sign = .shnu then .snu else .sna

-- coverage: 3.1.82 | paired_agreement | Exactly the five named entries recover the two class choices at every slot in this paired domain.
-- connects: Panini.Batch.B035 | Panini.Batch.B036 | paired_agreement | Carry the original class sign through the śnā substitutions and recover the independent paired marker analysis.
theorem paired_agreement (p : Paired) (s : Slot) (v : Bool) :
    (stages (.paired p) s v).map B035.Stage.sign = [.shnu, .shna] ∧
    (choices (.paired p) s v).map pairedTag =
      B036.pairedDerivation (s.context v) (encode p.name.toList) := by
  cases p <;> cases s <;> cases v <;> decide

/-!
Two different grade decisions can occur inside one word. The root sees
the class sign. A final u on the resulting aṅga sees the following tiṅ.
We use ordinary affix designations throughout, even when the selection
of a sign is extended by the Vedic switch.

Kāśikā on the two sites and the intervening edits
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.106.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
-/

def marks : B035.Affix → List Char
  | .u => [] | .yak => ['k'] | .shap => ['ś','p'] | .shnam => ['ś','m']
  | .shyan => ['ś','n'] | _ => ['ś']

def gradeContext (a : B035.Affix) : B175.Affix :=
  let cl := B063.classes .ordinary (.otherVerbal (B035.body a) (marks a))
  let cs := encode (B035.body a).toList
  { kind := if .sarvadhatuka ∈ cl then .sarvaOther else .ardha
    first := cs.headD ' ', rest := cs.tail
    pit := (marks a).contains 'p', mark := if (marks a).contains 'k' then .kit else .free }

-- coverage: 3.4.113 | class_grade | The śit class signs are sārvadhātuka, but only śap is pit in this inventory.
-- coverage: 3.4.114 | class_grade | The plain u sign is ārdhadhātuka and allows root guṇa.
-- connects: Panini.Batch.B063 | Panini.Batch.B175 | class_grade | Ordinary affix class and p marking determine the two open grade environments.
theorem class_grade (a : B035.Affix) :
    ((gradeContext a).sarva = true ↔ 'ś' ∈ marks a) ∧
    ((gradeContext a).openGrade = true ↔ a = .shap ∨ a = .u) := by
  cases a <;> decide

/-- The spellings with mbh in 3.1.82 enter the n-loss routine at the
earlier dental-n stage. The normalization is local to these four roots. -/
def beforeNasalLoss (cs : List Char) : List Char :=
  if cs ∈ B036.fiveRoots then cs.map (fun c => if c = 'm' then 'n' else c)
  else cs

def nasalBases (cs : List Char) (a : B035.Affix) : List String :=
  let mark : B152.Mark := if (gradeContext a).ngit then .ngit else .neither
  B152.stems (String.mk (beforeNasalLoss cs)) (.other (gradeContext a).first mark)

/-- The two a substitutions of 3.1.80 are visible to the grade test.
Deletion must not expose a new short penultimate to the same test. -/
def uBase (cs : List Char) : String :=
  String.mk (B153.loseA (B175.regular cs .simple (gradeContext .u)))

def build (c : Choice) : List B156.Stem :=
  let left := encode c.stage.left
  let a := c.stage.sign
  match a with
  | .shap | .sha =>
    let b := B175.regular left .simple (gradeContext a)
    [.root "" (String.mk b ++ B035.body a)]
  | .shnam => [.snam (String.mk left) (String.mk (encode c.stage.right))]
  | .u => [.uAffix (uBase left)]
  | .shnu => (nasalBases left a).map (fun b => .uAffix (b ++ "n"))
  | .shna => (nasalBases left a).map fun b =>
    match c.change with
    | .same => .sna b
    | .sanac => .root "" (b ++ "Ana")
    | .sayac => .root "" (b ++ "Aya")
  | _ => []

/-- The only final oral stop before another stop here is d of bhid.
After a nasal the first of two homorganic stops can disappear. Compare
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.65.htm
We omit independent optional doubling. -/
def dContact (cs : List Char) (right : Sound) (rest : List Char) :
    List (List Char) :=
  let stop := B200.before .dental true false right
  match cs with
  | 'n' :: xs => (B200.clusterChoices .n stop right).map fun cluster =>
      xs.reverse ++ cluster.map B175.code ++ rest
  | _ => [cs.reverse ++ [B175.code stop, B175.code right] ++ rest]

def dental (base ending : String) : List (List Char) :=
  match base.toList.reverse, ending.toList with
  | 'd' :: cs, 't' :: xs => dContact cs .t xs
  | 'd' :: cs, 'D' :: xs => dContact cs .dh xs
  | _, _ => [base.toList ++ ending.toList]

def retroflex (cs : List Char) : List Char :=
  cs.foldl (fun left c => left ++ [if c = 'n' then B197.inPada left else c]) []

def finish (s : Slot) (b : B156.Stem) : List String :=
  let ending := B156.suffix b s.ending false
  (B156.stems b s.ending false).flatMap fun base =>
    let strong := match b with
      | .uAffix _ => String.mk (B175.regular base.toList .simple s.grade)
      | _ => base
    (dental strong ending).filterMap fun joined =>
      Grammar.Perfect.atPause (spell (retroflex joined)).toList

structure Reading where
  choice : Choice
  word : String
  deriving DecidableEq, Repr

def readings (x : Entry) (s : Slot) (vedic : Bool := false) : List Reading :=
  (choices x s vedic).flatMap fun c =>
    ((build c).flatMap (finish s)).map (fun w => ⟨c, w⟩)

def words (x : Entry) (s : Slot) (vedic : Bool := false) : List String :=
  (readings x s vedic).map Reading.word

def choicesFor (x : Entry) (s : Slot) (v : Bool) (w : String) : List Choice :=
  ((readings x s v).filter (fun r => r.word == w)).map Reading.choice

/-- A recovered analysis has a selected sign, a stem computed from that
sign and an actual realization at the requested ending, in both directions. -/
theorem recover (x : Entry) (s : Slot) (v : Bool) (w : String) (c : Choice) :
    c ∈ choicesFor x s v w ↔
      c ∈ choices x s v ∧ ∃ stem ∈ build c, w ∈ finish s stem := by
  simp [choicesFor, readings, List.mem_flatMap, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨chosen, hc, text, ⟨stem, hb, hf⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨hc, stem, hb, hf⟩
  · rintro ⟨hc, stem, hb, hf⟩
    exact ⟨⟨c,w⟩, ⟨⟨c,hc,w,⟨stem,hb,hf⟩,rfl⟩,rfl⟩,rfl⟩

-- coverage: 3.1.78 | bhid_cells | Interposed śnam in bhid keeps a with tip and loses a before tas and hi.
-- coverage: 3.1.85 | bhid_cells | In this Vedic extension bhedati alternates with bhinatti only in the sampled laṭ tip environment.
-- coverage: 8.4.65 | bhid_cells | Optional homorganic stop loss in the weak dental clusters of bhid after n.
-- connects: Panini.Batch.B035 | Panini.Batch.B036 | bhid_cells | Ordinary infix analysis plus the restricted Vedic substitution.
-- connects: Panini.Batch.B156 | Panini.Batch.B200 | bhid_cells | Weak śnam creates n before the two dental stops and permits an additional spelling.
theorem bhid_cells (s : Slot) (v : Bool) :
    words .bhid s v = match s with
      | .tip => if v then ["bhinatti", "bhedati"] else ["bhinatti"]
      | .tas => ["bhinttaḥ", "bhintaḥ"]
      | .hi => ["bhinddhi", "bhindhi"] := by
  cases s <;> cases v <;> decide

theorem bhedati_iff (s : Slot) (v : Bool) :
    "bhedati" ∈ words .bhid s v ↔ s = .tip ∧ v = true := by
  rw [bhid_cells]
  cases s <;> cases v <;> decide

-- coverage: 3.1.77 | tud_grade | The unmarked sound a of śa gives tudati, whereas changing its identity to śap would yield guṇa.
-- connects: Panini.Batch.B035 | Panini.Batch.B175 | tud_grade | Identical markerless material does not license the same grade.
theorem tud_grade (s : Slot) :
    B035.body .sha = B035.body .shap ∧
    B175.regular "tud".toList .simple (gradeContext .shap) = "tod".toList ∧
    (choices .tud s false).map (fun c => c.stage.sign) = [.sha] ∧
    words .tud s = [match s with | .tip => "tudati" | .tas => "tudataḥ" | .hi => "tuda"] := by
  cases s <;> decide

-- coverage: 3.1.79 | tan_kr | Tan and kṛ select u, with kar in the strong cell and kur in the two weak cells.
-- connects: Panini.Batch.B156 | Panini.Batch.B175 | tan_kr | The root and the u suffix have different grade sites, followed by the kar to kur adjustment in weak cells.
theorem tan_kr (s : Slot) :
    uBase (encode "kṛ".toList) = "kar" ∧
    words .tan s = [match s with | .tip => "tanoti" | .tas => "tanutaḥ" | .hi => "tanu"] ∧
    words .kr s = [match s with | .tip => "karoti" | .tas => "kurutaḥ" | .hi => "kuru"] := by
  cases s <;> decide

-- coverage: 3.1.80 | augmented | The two substituted bases protect their upadhā from guṇa while u still alternates with o.
-- coverage: 6.4.48 | augmented | Lose the substituted short a once before u in dhina and kṛṇa.
-- connects: Panini.Batch.B035 | Panini.Batch.B153 | augmented | The v to a stage feeds the ārdhadhātuka deletion and survives as a grade condition.
-- connects: Panini.Batch.B153 | Panini.Batch.B175 | augmented | Moving the deletion before the grade test would yield the wrong root in each of the two examples.
theorem augmented (s : Slot) (second : Bool) :
    let x := if second then Entry.krnv else .dhinv
    let input := if second then "kṛṇa" else "dhina"
    let cs := encode input.toList
    x.ordinary = [B035.suffixed input .u] ∧
    uBase cs = String.mk (B153.loseA cs) ∧
    uBase cs ≠ String.mk (B175.regular (B153.loseA cs) .simple (gradeContext .u)) ∧
    words x s = [(if second then "kṛṇ" else "dhin") ++
      (match s with | .tip => "oti" | .tas => "utaḥ" | .hi => "u")] := by
  cases s <;> cases second <;> decide

/-- Compare the two optional-śnu entries by factoring out the initial t. -/
def aksForms (s : Slot) : List String :=
  match s with
  | .tip => ["akṣṇoti", "akṣati"]
  | .tas => ["akṣṇutaḥ", "akṣataḥ"]
  | .hi => ["akṣṇuhi", "akṣa"]

-- coverage: 3.1.75 | optional_nu | Both akṣ choices survive retroflexion and the three inflectional contexts.
-- coverage: 3.1.76 | optional_nu | Takṣ preserves both patterns only with the thinning analysis.
-- coverage: 6.4.106 | optional_nu | The pre-u consonant cluster preserves hi in the śnu forms of akṣ and takṣ.
-- connects: Panini.Batch.B035 | Panini.Batch.B197 | optional_nu | Only the śnu branch introduces n after ṣ for retroflexion.
theorem optional_nu (s : Slot) (thin : Bool) :
    words .aks s = aksForms s ∧
    words (.taks thin) s =
      (if thin then aksForms s else (aksForms s).tail).map ("t" ++ ·) := by
  cases s <;> cases thin <;> decide

def taksSenses (s : Slot) (w : String) : List Bool :=
  [true, false].filter fun thin => (words (.taks thin) s).contains w

/-- Distinct underlying senses can share a word. Only the less general
class sign recovers a unique sense without a supplied context. -/
theorem recover_taks (s : Slot) (w : String) :
    let nu := match s with | .tip => "takṣṇoti" | .tas => "takṣṇutaḥ" | .hi => "takṣṇuhi"
    let a := match s with | .tip => "takṣati" | .tas => "takṣataḥ" | .hi => "takṣa"
    taksSenses s w = if w = nu then [true] else if w = a then [true, false] else [] := by
  have h (b : Bool) := (optional_nu s b).2
  cases s <;> simp [taksSenses, h, aksForms, List.filter_cons, List.contains_iff_mem] <;>
    (split <;> rename_i hx
     · rcases hx with rfl | rfl <;> decide
     · simp only [not_or] at hx
       simp [hx.1, hx.2, Ne.symm hx.1, Ne.symm hx.2])

-- coverage: 3.1.81 | kryadi_cells | Krī and muṣ select śnā, with the consonant-final imperative branching off before the weak vowel edit.
-- coverage: 3.1.83 | kryadi_cells | Contrast muṣāṇa with krīṇīhi, muṣṇāti and muṣṇītaḥ across both restrictions.
-- coverage: 6.4.113 | kryadi_cells | Weak śnā gives ī before tas or retained hi as distinct from śānac.
-- connects: Panini.Batch.B036 | Panini.Batch.B156 | kryadi_cells | The pre-hi substitution preempts ordinary śnā weakening but does not apply after a vowel.
theorem kryadi_cells (s : Slot) (v : Bool) :
    words .kri s v = [match s with | .tip => "krīṇāti" | .tas => "krīṇītaḥ" | .hi => "krīṇīhi"] ∧
    words .mus s v = match s with
      | .tip => ["muṣṇāti"]
      | .tas => ["muṣṇītaḥ"]
      | .hi => if v then ["muṣāṇa", "muṣāya"] else ["muṣāṇa"] := by
  cases s <;> cases v <;> decide

def Paired.reduced : Paired → String
  | .stambh => "stabh" | .stumbh => "stubh" | .skambh => "skabh"
  | .skumbh => "skubh" | .sku => "sku"

-- coverage: 6.4.24 | paired_nasal | The first four paired roots lose the penultimate nasal before each of their two ṅit class signs. Sku is unchanged.
-- connects: Panini.Batch.B152 | Panini.Batch.B175 | paired_nasal | Effective ṅit from either apit class sign licenses deletion at the normalized root.
theorem paired_nasal (p : Paired) (a : B035.Affix) (h : a = .shnu ∨ a = .shna) :
    nasalBases (encode p.name.toList) a =
      [String.mk (encode p.reduced.toList)] := by
  rcases h with rfl | rfl <;> cases p <;> decide

def Paired.tails (p : Paired) (s : Slot) (v : Bool) : List String :=
  match s with
  | .tip => ["noti", "nāti"]
  | .tas => ["nutaḥ", "nītaḥ"]
  | .hi => if p = .sku then ["nu", "nīhi"]
    else if v then ["nuhi", "āna", "āya"] else ["nuhi", "āna"]

-- coverage: 3.1.82 | paired_cells | All five roots distinguish the śnu and śnā outcomes, including the vowel-final control sku.
-- coverage: 3.1.84 | paired_cells | Vedic śāyac adds a third form just for consonant-final paired imperatives in this domain.
-- connects: Panini.Batch.B036 | Panini.Batch.B152 | paired_cells | Recover both sign families on the independently specified post-deletion roots.
-- connects: Panini.Batch.B036 | Panini.Batch.B156 | paired_cells | Hi remains after cluster plus u, drops after śānac or śāyac, and distinguishes both branches of sku.
theorem paired_cells (p : Paired) (s : Slot) (v : Bool) :
    words (.paired p) s v = (p.tails s v).map (p.reduced ++ ·) := by
  cases p <;> cases s <;> cases v <;> decide

theorem paired_third_iff (p : Paired) (s : Slot) (v : Bool) :
    (words (.paired p) s v).length = 3 ↔ s = .hi ∧ p ≠ .sku ∧ v = true := by
  rw [paired_cells, List.length_map]
  cases p <;> cases s <;> cases v <;> decide

/-!
The extra dental spelling is a second realization of the same choice.
Counting spellings as choices would overcount the weak forms of bhid.
-/

-- connects: Panini.Batch.B036 | Panini.Batch.B200 | choice_preservation | Every selected class analysis reaches a word. Only the weak bhid branches yield a second dental spelling.
theorem choice_preservation (x : Entry) (s : Slot) (v : Bool) :
    (readings x s v).map Reading.choice =
      (if x = .bhid ∧ s ≠ .tip then choices x s v ++ choices x s v else choices x s v) ∧
    (words x s v).Nodup := by
  cases x <;> cases s <;> cases v
  all_goals try rename_i thin; cases thin
  all_goals decide +kernel

/-- No selected analysis is silently lost to the restricted spelling
and pause adapters. Every selected analysis can be recovered. -/
theorem realised_iff (x : Entry) (s : Slot) (v : Bool) (c : Choice) :
    c ∈ choices x s v ↔ ∃ w, c ∈ choicesFor x s v w := by
  have h : c ∈ (readings x s v).map Reading.choice ↔ c ∈ choices x s v := by
    rw [(choice_preservation x s v).1]
    split <;> simp
  rw [← h]
  simp only [List.mem_map, choicesFor, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨r, hr, hc⟩
    exact ⟨r.word, r, ⟨hr, rfl⟩, hc⟩
  · rintro ⟨_, r, ⟨hr, _⟩, hc⟩
    exact ⟨r, hr, hc⟩

example : taksSenses .tip "takṣati" = [true,false] ∧
    taksSenses .tip "takṣṇoti" = [true] ∧ taksSenses .tip "takṣṇutaḥ" = [] := by decide

example : choicesFor .tud .tip false "todati" = [] ∧
    choicesFor .bhid .tip false "bhedati" = [] ∧
    choicesFor .krnv .tip false "karṇoti" = [] ∧
    choicesFor (.paired .sku) .hi true "skuāya" = [] := by decide

end Panini.Derivation.ClassSigns
