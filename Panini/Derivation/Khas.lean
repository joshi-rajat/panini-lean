import Panini.Batch.B040
import Panini.Batch.B041
import Panini.Batch.B147
import Panini.Batch.B186
import Panini.Batch.B192
import Panini.Batch.B200

/-!
# Upapadas before khaś, from selection through the nasal junction

Readings and forms follow the Kāśikā, especially 3.2.25–37, 6.3.66–67,
8.2.23, 8.3.23 and 8.4.58–59.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.27.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/

Assume the parsed relation, upapada stem after ordinary sup deletion,
verbal analysis and the lexical senses of B040–041. In particular hṛ
means carrying, nakha with pac denotes heating and the sūrya example
negates seeing. We follow B041's reading of the three fixed compounds
in 3.2.37. The supplied right allomorphs include paśya and mad without
śyan. We model only the junction, with the left member a pada for the
late operations. We display stem variants before inflection and accent.
Here l̐ represents a nasalized lateral, separate from the following l.
The spelling conventions differ from texts writing anusvāra throughout.

The analysis dictionary below delimits the realized sample. In particular
it restricts the open object class at causative ej and the Vedic controls.
For the latter the combining forms pathi and havir are supplied.
No claim of excluding other affixes or other upapadas is made.
-/

namespace Panini.Derivation.Khas

open Panini.Batch

inductive Verb where
  | hr | grah | bhr | van | san | raksh | math
  | ej | dhma | dhet | ruj | vah | lih | pac | tud | drs | tap | mad
  deriving DecidableEq, Repr

structure Entry where
  left : String
  verb : Verb
  relation : B041.Reading := .object
  base : B040.Base := .simple
  deriving DecidableEq

structure Context where
  animal : Bool := false
  vedic : Bool := false
  deriving DecidableEq, Repr

def Verb.early : Verb → Option B040.Root
  | .hr => some .hr | .grah => some .grah | .bhr => some .bhr
  | .van => some .van | .san => some .san | .raksh => some .raksh | .math => some .math
  | .ej => some .ej | .dhma => some .dhma | .dhet => some .dhet
  | .ruj => some .ruj | .vah => some .vah
  | _ => none

def Verb.late : Verb → Option B041.Root
  | .lih => some .lih | .pac => some .pac | .tud => some .tud
  | .drs => some .drs | .tap => some .tap | .mad => some .mad | .dhma => some .dhma
  | _ => none

def earlyContext (x : Entry) (c : Context) : B040.Context :=
  { role := if x.relation = .object then .object else .adjunct
    agent := if c.animal then .otherAnimal else .other
    vedic := c.vedic, base := x.base }

def early (x : Entry) (c : Context) : Option B040.Affix :=
  x.verb.early.bind fun r => B040.select r x.left (earlyContext x c)

def late (x : Entry) : Bool :=
  x.base == .simple && x.verb.late.any fun r =>
    (B041.select x.left r x.relation .bare).contains .khash

/-- Only dhmā occurs in both inventories. The object and fixed locus
constructions never license the same analysis twice. -/
-- connects: Panini.Batch.B040 | Panini.Batch.B041 | disjoint | For all left members and relations the two khaś grants have disjoint analyses, including the shared dhmā.
theorem disjoint (x : Entry) (c : Context) (h : late x = true) : early x c = none := by
  obtain ⟨u, v, q, b⟩ := x
  cases v <;> simp [late, Verb.late, early, Verb.early] at h ⊢
  obtain ⟨rfl, h⟩ := h
  cases q <;> simp [B041.select, B041.ordinary] at h
  all_goals simp [B040.select, B040.simple, earlyContext, B040.license]

def select (x : Entry) (c : Context) : Option B040.Affix :=
  if late x then some .khas else early x c

theorem select_iff (x : Entry) (c : Context) :
    select x c = some .khas ↔ early x c = some .khas ∨ late x = true := by
  cases h : late x <;> simp [select, h]

/-! ## The local sound window

Only the seven onsets used in the khaś dictionary. In each of the
two sound inventories, dh is a single onset. -/

inductive Onset where
  | e | u | dh | t | p | m | l
  deriving DecidableEq, Repr

def Onset.phone : Onset → B192.Phone
  | .e => .vowel .e | .u => .vowel .u
  | .dh => .stop .dental .voicedAsp | .t => .stop .dental .tenuis
  | .p => .stop .labial .tenuis | .m => .nasal .labial | .l => .l

def Onset.sound : Onset → Sound
  | .e => .e | .u => .u | .dh => .dh | .t => .t | .p => .p | .m => .m | .l => .l

def onset (text : String) : Option Onset :=
  match text.toList with
  | 'e' :: _ => some .e | 'u' :: _ => some .u | 'd' :: 'h' :: _ => some .dh
  | 't' :: _ => some .t | 'p' :: _ => some .p | 'm' :: _ => some .m
  | 'l' :: _ => some .l | _ => none

def showNasal : B200.Segment → Option String
  | .anusvara => some "ṃ" | .bare .n => some "n" | .bare .m => some "m"
  | .nasalGlide .l => some "l̐"
  | _ => none

def nasals (j : Onset) (xs ys : B192.Sounds := []) : List String :=
  (B192.nasals B192.ordinary xs .labial j.phone ys).flatMap fun n =>
    match n with
    | .nasal .labial => ["m"]
    | .anusvara => (B200.parasavarna .anusvara j.sound true).filterMap showNasal
    | _ => []

-- coverage: 8.3.23 | junction_cases | At an ordinary boundary final m survives before the two vowels and becomes anusvāra before the five consonants prior to optional assimilation.
-- coverage: 8.4.59 | junction_cases | The five consonantal onsets give the anusvāra and homorganic branches irrespective of the remaining material.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | junction_cases | Carry the ordinary final m decision through optional assimilation at all seven onsets.
theorem junction_cases (j : Onset) (xs ys : B192.Sounds) :
    nasals j xs ys = match j with
      | .e | .u => ["m"]
      | .dh | .t => ["ṃ", "n"]
      | .p | .m => ["ṃ", "m"]
      | .l => ["ṃ", "l̐"] := by
  cases j <;> simp [nasals, Onset.phone, B192.nasals, B192.ordinary, B192.hal,
    B192.hOptions] <;> rfl

theorem branching_iff (j : Onset) (xs ys : B192.Sounds) :
    (nasals j xs ys).length = 2 ↔ B192.hal j.phone = true := by
  rw [junction_cases]
  cases j <;> decide

/-! ## First-member calculation

Conversion is limited to the letters in the sample. The cluster operation
sees just the two final consonants in arums. The following lemma checks
that shortening that window commutes with carrying any prefix through it.
-/

def encodeLetters : List Char → List Char
  | [] => []
  | 'k' :: 'h' :: cs => 'K' :: encodeLetters cs
  | 'b' :: 'h' :: cs => 'B' :: encodeLetters cs
  | 'd' :: 'h' :: cs => 'D' :: encodeLetters cs
  | 't' :: 'h' :: cs => 'T' :: encodeLetters cs
  | c :: cs =>
    let letter := match c with
      | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ṅ' => 'N' | 'ṇ' => 'R'
      | 'ṭ' => 'w' | 'ḍ' => 'q' | 'ś' => 'S' | 'ṣ' => 'z'
      | c => c
    letter :: encodeLetters cs

def encode (s : String) : String := String.mk (encodeLetters s.toList)

def decodeLeft (cs : List Char) : String :=
  String.join (cs.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'N' => "ṅ" | 'R' => "ṇ"
    | 'w' => "ṭ" | 'q' => "ḍ" | 'S' => "ś" | 'z' => "ṣ"
    | 'K' => "kh" | 'B' => "bh" | 'D' => "dh" | 'T' => "th" | c => String.singleton c)

def cluster : B186.Form := [.basic .m, .basic .s]

-- coverage: 8.2.23 | ms_window | Deletion of final s after mum in the visible ms cluster commutes with any preceding material.
theorem ms_window (xs : B186.Form) :
    B186.padaLopa (xs ++ cluster) = xs ++ B186.padaLopa cluster ∧
    B186.padaLopa cluster = [.basic .m] := by
  constructor
  · exact (B186.final_loss_iff xs (.basic .m) (.basic .s)).mpr (by decide)
  · rfl

/-- Return the material preceding the exposed m, if present. -/
def expose (x : String) : Option String :=
  match x.toList.reverse with
  | 'm' :: rest => some (decodeLeft rest.reverse)
  | 's' :: 'm' :: rest =>
    if B186.padaLopa cluster = [.basic .m] then some (decodeLeft rest.reverse) else none
  | _ => none

def join (first right : String) : List String := Id.run do
  let some left := expose first | return []
  let some j := onset right | return []
  return (nasals j).map (fun n => left ++ n ++ right)

def right (v : Verb) : Option String :=
  match v with
  | .ej => some "ejaya"
  | .dhma => some "dhama"
  | .dhet => some "dhaya"
  | .ruj => some "udruja"
  | .vah => some "udvaha"
  | _ => v.late.map fun r => B041.verbalBase r .khash ++ B041.ending .khash

def material (x : Entry) : String :=
  if x.relation = .negatedVerb then "a" ++ x.left else x.left

def firstMembers (x : Entry) (y : String) : List String :=
  B147.khit (encode (material x)) (encode y) false

def combine (x : Entry) : List String :=
  (right x.verb).toList.flatMap fun y =>
    (firstMembers x y).flatMap fun z => join z y

theorem combine_iff (x : Entry) (w : String) :
    w ∈ combine x ↔
      ∃ y, right x.verb = some y ∧ ∃ z ∈ firstMembers x y,
        ∃ u, expose z = some u ∧ ∃ j, onset y = some j ∧
          ∃ n ∈ nasals j, u ++ n ++ y = w := by
  simp only [combine, List.mem_flatMap, Option.mem_toList]
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  cases he : expose z <;> cases ho : onset y <;> simp [join, he, ho, Id.run]

/-- Only exemplified Vedic first members are realized. The other in
and aṇ controls use the earlier renderer, without the khit operation. -/
def control (x : Entry) (c : Context) : List String :=
  match x.verb with
  | .van => if x.left = "kṣatra" then [x.left ++ "vani"] else []
  | .san => if x.left = "go" then [x.left ++ "sani"] else []
  | .raksh => if x.left = "pathi" then [x.left ++ "rakṣi"] else []
  | .math => if x.left = "havis" then ["havir" ++ "mathi"] else []
  | _ => (x.verb.early.bind fun r => B040.stem r x.left (earlyContext x c)).toList

abbrev Outcome := B040.Affix × String

def derive (x : Entry) (c : Context := {}) : List Outcome :=
  match select x c with
  | some .khas => (combine x).map (.khas, ·)
  | some .inAff => (control x c).map (.inAff, ·)
  | some .an => (control x c).map (.an, ·)
  | _ => []

def forms (x : Entry) (c : Context := {}) : List String :=
  (derive x c).map Prod.snd

-- connects: Panini.Batch.B040 | Panini.Batch.B147 | khas_iff | The selection gate is necessary in addition to successful formation at the khit boundary.
-- connects: Panini.Batch.B041 | Panini.Batch.B147 | khas_iff | Both inventories feed the same first-member computation, preserving all successful variants.
theorem khas_iff (x : Entry) (c : Context) (w : String) :
    (.khas, w) ∈ derive x c ↔ (early x c = some .khas ∨ late x) ∧ w ∈ combine x := by
  rw [← select_iff]
  cases hs : select x c with
  | none => simp [derive, hs]
  | some a => cases a <;> simp [derive, hs]

def obj (u : String) (v : Verb) (b : B040.Base := .simple) : Entry :=
  { left := u, verb := v, base := b }

def fixed (u : String) (v : Verb) (q : B041.Reading) : Entry :=
  { left := u, verb := v, relation := q }

-- coverage: 3.2.29 | dhma_iff | At dhmā distinguish nāsikā from stana in every represented relation and base.
-- coverage: 3.2.30 | dhma_iff | At dhmā the nāḍī and muṣṭi grants require the object reading.
-- coverage: 3.2.37 | dhma_iff | Pāṇi with the stipulated locus reading is the sole nonobject grant at dhmā across the two inventories.
-- connects: Panini.Batch.B040 | Panini.Batch.B041 | dhma_iff | Characterize the complete joint selection test at the shared verb for an arbitrary upapada.
theorem dhma_iff (u : String) (q : B041.Reading) (b : B040.Base) (c : Context) :
    select ⟨u, .dhma, q, b⟩ c = some .khas ↔
      b = .simple ∧ ((q = .object ∧ u ∈ ["nāsikā", "nāḍī", "muṣṭi"]) ∨
        (q = .locusOfSubject ∧ u = "pāṇi")) := by
  rw [select_iff]
  cases b <;> simp [early, earlyContext, Verb.early, B040.select, B040.simple, B040.license,
    late, Verb.late]
  cases q <;> simp [B041.select, B041.ordinary]
  case object =>
    by_cases h₁ : u = "nāsikā" <;> by_cases h₂ : u = "nāḍī" <;> simp [h₁, h₂]
  case locusOfSubject =>
    rw [← beq_iff_eq]
    cases u == "pāṇi" <;> decide
  all_goals exact List.not_mem_nil

-- coverage: 3.2.25 | carrier | The animal condition switches the stem grade as well as the affix on both carrying objects in either register.
theorem carrier (u : String) (hu : u ∈ ["dṛti", "nātha"]) (c : Context) :
    derive (obj u .hr) c =
      (if c.animal then [(.inAff, u ++ "hari")] else [(.an, u ++ "hāra")]) := by
  obtain ⟨a, v⟩ := c
  simp at hu
  rcases hu with rfl | rfl <;> cases a <;> rfl

-- coverage: 3.2.26 | lexical_mum | The stipulated m of ātmambhari and e of phalegrahi occur with in. Ordinary khit processing of ātman would leave the n.
-- connects: Panini.Batch.B040 | Panini.Batch.B147 | lexical_mum | The special first member of ātmambhari cannot be inferred by applying the ordinary khit operation to the lexical stem.
theorem lexical_mum (c : Context) :
    derive (obj "ātman" .bhr) c = [(.inAff, "ātmambhari")] ∧
    derive (obj "phala" .grah) c = [(.inAff, "phalegrahi")] ∧
    B147.khit "Atman" "Bari" false = ["Atman"] := ⟨rfl, rfl, rfl⟩

-- coverage: 3.2.27 | vedic_controls | Supply four exemplified Vedic stems at the in gate and reject them in ordinary use within the selected rules.
theorem vedic_controls (c : Context) :
    ([obj "kṣatra" .van, obj "go" .san, obj "pathi" .raksh, obj "havis" .math].flatMap
      fun x => forms x c) =
      (if c.vedic then ["kṣatravani", "gosani", "pathirakṣi", "havirmathi"] else []) := by
  obtain ⟨a, v⟩ := c
  cases v <;> rfl

/-! ## Comparing the sound calculation with both previous renderers -/

def earlier : List Entry :=
  [obj "jana" .ej .causative, obj "aṅga" .ej .causative,
   obj "nāsikā" .dhma, obj "nāsikā" .dhet, obj "stana" .dhet,
   obj "nāḍī" .dhma, obj "nāḍī" .dhet, obj "muṣṭi" .dhma, obj "muṣṭi" .dhet,
   obj "kūla" .ruj .ud, obj "kūla" .vah .ud]

def later : List Entry :=
  [obj "vaha" .lih, obj "abhra" .lih, obj "prastha" .pac, obj "droṇa" .pac,
   obj "khārī" .pac, obj "mita" .pac, obj "nakha" .pac, obj "vidhu" .tud,
   obj "arus" .tud, fixed "sūrya" .drs .negatedVerb, obj "lalāṭa" .tap,
   fixed "ugra" .drs .manner, fixed "irā" .mad .byInstrument,
   fixed "pāṇi" .dhma .locusOfSubject]

def dictionary := earlier ++ later

def reference (x : Entry) : List String :=
  (x.verb.early.bind fun r => B040.stem r x.left (earlyContext x {})).toList ++
  (if x.base = .simple then
    x.verb.late.toList.flatMap fun r =>
      (B041.derive x.left r x.relation .bare).filterMap fun p =>
        if p.1 = .khash then some p.2 else none
   else [])

/-- The two context features matter for the preceding in controls.
Neither alters the accepted khaś sample. -/
theorem dictionary_stable (x : Entry) (hx : x ∈ dictionary) (c : Context) :
    select x c = some .khas ∧ derive x c = derive x {} := by
  simp only [dictionary, earlier, later, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  repeat' first | subst x | (rcases hx with hx | hx) | exact ⟨rfl, rfl⟩

private def confirmed (x : Entry) : Bool :=
  match reference x with
  | [w] => (forms x).contains w
  | _ => false

private theorem confirmed_all : dictionary.all confirmed = true := by
  change (earlier ++ later).all confirmed = true
  rw [List.all_append, Bool.and_eq_true]
  constructor <;> decide

-- connects: Panini.Batch.B040 | Panini.Batch.B041 | agreement | All 25 analyzed khaś entries have exactly one comparison spelling across the earlier two renderers and the new calculation retains that spelling.
-- connects: Panini.Batch.B147 | Panini.Batch.B200 | agreement | Compare the selected shortened and augmented first members after optional assimilation with the lexical reference spellings.
theorem agreement (x : Entry) (hx : x ∈ dictionary) (c : Context) :
    ∃ w, reference x = [w] ∧ (.khas, w) ∈ derive x c := by
  have h := List.all_eq_true.mp confirmed_all x hx
  unfold confirmed at h
  split at h
  · rename_i w hw
    refine ⟨w, hw, ?_⟩
    have hs := (dictionary_stable x hx {}).1
    rw [(dictionary_stable x hx c).2]
    simp [forms, derive, hs] at h ⊢
    exact h
  · contradiction

def surfaces : List String := dictionary.flatMap fun x => forms x

-- coverage: 3.2.28 | early_forms | Khaś after causative ej with jana and aṅga exposes m before e.
-- coverage: 3.2.29 | early_forms | Render the three nāsikā and stana pairings with both boundary variants.
-- coverage: 3.2.30 | early_forms | At nāḍī and muṣṭi both roots take the dental alternatives after the shortened or short i.
-- coverage: 3.2.31 | early_forms | The ud of ruj and vah preserves m following kūla.
theorem early_forms :
    (earlier.flatMap fun x => forms x) =
    ["janamejaya", "aṅgamejaya", "nāsikaṃdhama", "nāsikandhama", "nāsikaṃdhaya",
     "nāsikandhaya", "stanaṃdhaya", "stanandhaya", "nāḍiṃdhama", "nāḍindhama",
     "nāḍiṃdhaya", "nāḍindhaya", "muṣṭiṃdhama", "muṣṭindhama",
     "muṣṭiṃdhaya", "muṣṭindhaya", "kūlamudruja", "kūlamudvaha"] := by rfl

-- coverage: 3.2.32 | late_forms | Vaha and abhra with lih reach anusvāra or nasalized lateral in the boundary model.
-- coverage: 3.2.33 | late_forms | Three measures with pac include the shortened ī of khārī before the two labial outputs.
-- coverage: 3.2.34 | late_forms | The same computation reaches the two additional pac objects outside the measure list.
-- coverage: 3.2.35 | late_forms | Vidhu and arus converge on the dental choice after loss of s in arums.
-- coverage: 3.2.36 | late_forms | Retain the negation of seeing the sun and the object construction with forehead heating through both late branches.
-- coverage: 3.2.37 | late_forms | Carry the three stipulated nonordinary constructions through their labial and dental junctions.
theorem late_forms :
    (later.flatMap fun x => forms x) =
    ["vahaṃliha", "vahal̐liha", "abhraṃliha", "abhral̐liha",
     "prasthaṃpaca", "prasthampaca", "droṇaṃpaca", "droṇampaca",
     "khāriṃpaca", "khārimpaca", "mitaṃpaca", "mitampaca", "nakhaṃpaca", "nakhampaca",
     "vidhuṃtuda", "vidhuntuda", "aruṃtuda", "aruntuda", "asūryaṃpaśya",
     "asūryampaśya", "lalāṭaṃtapa", "lalāṭantapa", "ugraṃpaśya", "ugrampaśya",
     "iraṃmada", "irammada", "pāṇiṃdhama", "pāṇindhama"] := by rfl

theorem surfaces_distinct : surfaces.Nodup ∧ surfaces.length = 46 := by
  unfold surfaces dictionary
  rw [List.flatMap_append, early_forms, late_forms]
  decide

/-! ## Recovering the analysis

The input to this inverse is a khaś stem. The dictionary is finite.
Animal status and register, which are immaterial to this part of the
calculation, are deliberately absent from its output. -/

def parse (w : String) : List Entry := dictionary.filter fun x => w ∈ forms x

theorem parse_iff (w : String) (x : Entry) (c : Context) :
    x ∈ parse w ↔ x ∈ dictionary ∧ (.khas, w) ∈ derive x c := by
  simp only [parse, List.mem_filter, decide_eq_true_eq]
  apply and_congr_right
  intro hx
  rw [(dictionary_stable x hx c).2]
  simp [forms, derive, (dictionary_stable x hx {}).1]

/-- Disjoint images of the dictionary entries imply the filtered list
has at most one cell. This uses distinctness *after* spelling. -/
theorem parse_unique (w : String) (x : Entry) (c : Context) :
    parse w = [x] ↔ x ∈ dictionary ∧ (.khas, w) ∈ derive x c := by
  rw [← parse_iff w x c]
  have hn : (dictionary.flatMap (fun y => forms y)).Pairwise (· ≠ ·) := surfaces_distinct.1
  have hp := (List.pairwise_flatMap.mp hn).2.filter (fun y => decide (w ∈ forms y))
  change List.Pairwise (fun a b => ∀ u ∈ forms a, ∀ v ∈ forms b, u ≠ v) (parse w) at hp
  have hw (a : Entry) (ha : a ∈ parse w) : w ∈ forms a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  cases he : parse w with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp [eq_comm]
    | cons b tail =>
      rw [he] at hp hw
      have hab := List.rel_of_pairwise_cons hp (a' := b) (by simp)
      exact (hab w (hw a (by simp)) w (hw b (by simp)) rfl).elim

theorem parse_rejects (w : String) : parse w = [] ↔ w ∉ surfaces := by
  simp [parse, surfaces, List.filter_eq_nil_iff]

-- coverage: 6.3.66 | shortened_inverse | Nāḍī and khārī shorten before mum. The inverse recovers the long vowels and rejects their unshortened spellings.
-- coverage: 6.3.67 | shortened_inverse | The augmented arums window exposes m after s loss. Both variants recover the stem arus.
-- connects: Panini.Batch.B147 | Panini.Batch.B186 | shortened_inverse | The exceptional placement of mum before s feeds the consonant group deletion prior to the two dental outcomes.
theorem shortened_inverse :
    firstMembers (obj "nāḍī" .dhma) "dhama" = ["nAqim"] ∧
    firstMembers (obj "khārī" .pac) "paca" = ["KArim"] ∧
    firstMembers (obj "arus" .tud) "tuda" = ["arums"] ∧
    expose "arums" = some "aru" ∧
    parse "nāḍindhama" = [obj "nāḍī" .dhma] ∧
    parse "khāriṃpaca" = [obj "khārī" .pac] ∧
    parse "aruṃtuda" = [obj "arus" .tud] ∧
    parse "aruntuda" = [obj "arus" .tud] ∧
    parse "nāḍīndhama" = [] ∧ parse "khārīṃpaca" = [] ∧ parse "arumstuda" = [] := by
  simp only [parse_unique _ _ {}, parse_rejects]
  unfold surfaces dictionary
  rw [List.flatMap_append, early_forms, late_forms]
  decide

/-- Combining the sounds alone overgenerates. The identical nominal
material must go through the right verbal and relational analysis. -/
theorem rejected_crossings :
    combine (obj "stana" .dhma) = ["stanaṃdhama", "stanandhama"] ∧
    derive (obj "stana" .dhma) = [] ∧
    derive (obj "jana" .ej) = [] ∧ derive (obj "kūla" .ruj) = [] ∧
    derive (obj "sūrya" .drs) = [] ∧ derive (obj "pāṇi" .dhma) = [] ∧
    derive (obj "irā" .mad) = [] ∧ derive (obj "ugra" .drs) = [] ∧
    derive (fixed "nāsikā" .dhma .locusOfSubject) = [] := by decide

theorem relation_recovered :
    parse "pāṇindhama" = [fixed "pāṇi" .dhma .locusOfSubject] ∧
    parse "nāsikaṃdhama" = [obj "nāsikā" .dhma] ∧
    parse "asūryampaśya" = [fixed "sūrya" .drs .negatedVerb] ∧
    parse "ugraṃpaśya" = [fixed "ugra" .drs .manner] ∧
    parse "irammada" = [fixed "irā" .mad .byInstrument] ∧
    parse "kūlamudvaha" = [obj "kūla" .vah .ud] ∧
    parse "janamejaya" = [obj "jana" .ej .causative] := by
  simp only [parse_unique _ _ {}]
  decide

end Panini.Derivation.Khas
