import Panini.Batch.B008
import Panini.Batch.B023
import Panini.Batch.B031
import Panini.Batch.B059
import Panini.Batch.B060
import Panini.Batch.B127
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B185
import Panini.Batch.B187
import Panini.Batch.B199
import Panini.Grammar.Paradigm

/-!
# Objects, instruments and a single ṇamul prescription, 3.4.29–39

Following the Kāśikā, a distributive reading needs all encountered
objects. We retain the knowing and obtaining senses of vid, omitting the
additional deliberative gloss. Yāvat takes the acquisition sense alone. Rain amount
belongs to the whole combination, whereas the deletion in pūr is
local to the verbal part. From kaṣ onward the following predicate
repeats the specified root (46). Under 37 we follow the reading that
even injurious bare han has the earlier obligatory compound and the
same-root requirement, despite potential overlap with 48.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.20.htm
* https://www.premabase.com/laghu-siddhanta-kaumudi/p36/s0885/index.html

B059 supplies the lexical and semantic constraints. Only the presence
of a path enters affix selection. Independent computation of its
spelling uses markers, grades and the yāvat junction. We compare
against B059's supplied spellings. The left input is an IAST combining
form. Appropriate agent identity and a compatible relation between
the actions are assumed. For causative pūr, knop and vart the base is
supplied after the causative operations including ṇi loss. We omit
other derivations including ktvā, accent and external sandhi.
-/

namespace Panini.Derivation.NamulObjects

open Panini.Batch

inductive Root where
  | see | know | obtain | live | fill | wet | scrape | grind | strike | make | grasp | turn
  deriving Repr, DecidableEq

def Root.verb : Root → B059.Verb
  | .see => .drs | .know => .vidKnow | .obtain => .vidObtain | .live => .jiv
  | .fill => .puray | .wet => .knopay | .scrape => .kas | .grind => .pis
  | .strike => .han | .make => .kr | .grasp => .grah | .turn => .vartay

inductive Frame where
  | allTargets (seen selected : List Nat)
  | extent | object | rain | instrument
  deriving Repr, DecidableEq

def Frame.slot : Frame → B059.Slot
  | .extent => .extent | .instrument => .instrument | _ => .object

def Frame.sense : Frame → B059.Reading
  | .allTargets xs ys => .distribution xs ys
  | .rain => .rainMeasure
  | _ => .ordinary

/-- Candidate positions, before the lexical and following-root tests. -/
def location : Frame → Root → Option Nat
  | .allTargets .., .see | .allTargets .., .know | .allTargets .., .obtain => some 29
  | .extent, .obtain | .extent, .live => some 30
  | .object, .fill => some 31
  | .rain, .fill => some 32
  | .rain, .wet => some 33
  | .object, .scrape => some 34
  | .object, .grind => some 35
  | .object, .strike | .object, .make | .object, .grasp => some 36
  | .instrument, .strike => some 37
  | .instrument, .grind => some 38
  | .instrument, .turn | .instrument, .grasp => some 39
  | _, _ => none

abbrev Next := Option B059.Verb

def observed (f : Frame) (w : String) (r : Root) (n : Next) : List String :=
  B059.forms w f.slot r.verb n f.sense

/-- Count affix prescriptions, not their surface realizations. -/
def endings (f : Frame) (w : String) (r : Root) (n : Next) : List B023.Ending :=
  if (observed f w r n).isEmpty then [] else [.namul]

def compound (f : Frame) (w : String) (r : Root) (n : Next) : Option (B023.Kind × B023.Force) :=
  (location f r).bind fun i =>
    B023.analyze (.upapada (.indecl i (endings f w r n) .namul))

/-! ## The verbal member -/

/-- The u in ṇamul is a pronunciation vowel, omitted on entry. -/
def citation : List B008.Phone :=
  [.c (.stop .retroflex .nasal), B008.oral .a, .c (.stop .labial .nasal), .c .l]

def markers := (B008.analyse (.affix false false) citation).flatMap B008.Piece.lost

def nit := markers.contains (.c (.stop .retroflex .nasal))

def residue := (B008.surface (.affix false false) citation).filterMap fun
  | .v .a _ _ => some 'a'
  | .c (.stop .labial .nasal) => some 'm'
  | _ => none

-- coverage: 1.3.7 | affix | Initial ṇ in ṇamul is an indicatory retroflex.
-- coverage: 1.3.3 | affix | The final l is a marker while the internal m survives.
-- coverage: 1.3.9 | affix | After marker removal the overt affix is am.
theorem affix :
    markers = [.c (.stop .retroflex .nasal), .c .l] ∧
    nit = true ∧ residue = ['a', 'm'] := by decide

def Root.base : Root → String
  | .see => "dfS" | .know | .obtain => "vid" | .live => "jIv"
  | .fill => "pUr" | .wet => "knop" | .scrape => "kaz" | .grind => "piz"
  | .strike => "han" | .make => "kf" | .grasp => "grah" | .turn => "vart"

def grade (r : Root) : List Char :=
  let b := r.base.toList
  let v := B170.strengthen (.ordinary (if nit then .nit else .plain)) b
  if v = b then B175.regular b .simple {kind := .ardha, first := residue.headD 'a'}
  else v

/-- Use the direct verbal ṇ condition for han in 7.3.32 and 54.
B172 supplies the substitution operation, with ṇamul added locally. -/
def base (r : Root) : List Char :=
  if r = .strike ∧ nit then
    let tail := (B172.perform (grade r) (.substitute 't')).tail
    B173.initials r.base (String.mk (tail ++ residue)) ['R'] none ++ tail
  else grade r

def iast (xs : List Char) : String := String.mk <| xs.flatMap fun
  | 'A' => ['ā'] | 'I' => ['ī'] | 'U' => ['ū']
  | 'G' => ['g','h'] | 'S' => ['ś'] | 'z' => ['ṣ']
  | c => [c]

def member (r : Root) (short : Bool := false) : String :=
  let stem := if r = .fill ∧ short then (base r).filter (· != 'U') else base r
  iast (stem ++ residue)

-- connects: Panini.Batch.B008 | Panini.Batch.B170 | grades | The deleted retroflex marker supplies the strong grade condition on kṛ, kaṣ and grah.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | grades | The marked grade leaves dṛś, vid and piṣ to receive guṇa.
-- coverage: 7.2.115 | grades | Final ṛ of kṛ gives ār in kāram.
-- coverage: 7.2.116 | grades | The short penultimate a lengthens in kāṣam and grāham.
-- coverage: 7.3.86 | grades | Light ṛ and i grade in darśam, vedam and peṣam, whereas long ī persists in jīvam.
theorem grades :
    member .make = "kāram" ∧ member .scrape = "kāṣam" ∧ member .grasp = "grāham" ∧
    member .see = "darśam" ∧ member .know = "vedam" ∧ member .obtain = "vedam" ∧
    member .grind = "peṣam" ∧ member .live = "jīvam" := by decide

-- connects: Panini.Batch.B172 | Panini.Batch.B173 | strike | After final n becomes t the marker still causes initial gh.
-- coverage: 7.3.32 | strike | The direct ṇamul path of han uses final t.
-- coverage: 7.3.54 | strike | The same marker supplies gh before the remaining ātam.
theorem strike :
    grade .strike = "hAn".toList ∧ base .strike = "GAt".toList ∧
    member .strike = "ghātam" := by decide

/-- The final t is voiced. Before j the two adjacent stops agree
in palatal place. Yāvat is the only extent cue in the lexicon. -/
def extentLeft (r : Root) : String :=
  let final := (B187.wordVoice {padaEnd := true} ⟨[], 't', (base r)⟩).last
  let consonant :=
    if final = 'd' ∧ (base r).head? = some 'j' then
      B175.code (B199.contact .word .dental (.stop .third) .palatal (.stop .third)).1
    else final
  "yāva" ++ String.singleton consonant

-- connects: Panini.Batch.B187 | Panini.Batch.B199 | extent_join | Voicing and subsequent place assimilation distinguish yāvad- from yāvaj-.
-- coverage: 8.2.39 | extent_join | The t of yāvat voices before v or j at the compound boundary.
-- coverage: 8.4.40 | extent_join | The voiced dental assimilates to the j of jīv.
theorem extent_join :
    extentLeft .obtain ++ member .obtain = "yāvadvedam" ∧
    extentLeft .live ++ member .live = "yāvajjīvam" := by decide


/-! ## Structural output -/

theorem no_location (f : Frame) (w : String) (r : Root) (n : Next)
    (h : location f r = none) : observed f w r n = [] := by
  cases f <;> cases r <;> first | rfl | contradiction

theorem early (f : Frame) (r : Root) : (location f r).getD 0 < 47 := by
  cases f <;> cases r <;> simp [location]

-- connects: Panini.Batch.B023 | Panini.Batch.B059 | compound_iff | Only the single ṇamul prescription enters the upapada decision, including the two-output rainfall case.
-- coverage: 2.2.20 | compound_iff | Each available construction in 29–39 has a required tatpuruṣa, outside the option beginning at 47.
theorem compound_iff (f : Frame) (w : String) (r : Root) (n : Next) :
    compound f w r n =
      if (observed f w r n).isEmpty then none else some (.tatpurusa, .required) := by
  unfold compound
  have he := early f r
  cases h : location f r with
  | none => simp [no_location f w r n h]
  | some i =>
    rw [h] at he
    change i < 47 at he
    cases ho : (observed f w r n).isEmpty <;>
      simp [B023.analyze, B023.license, B023.upapadaForce, B023.separatelyNamed,
        endings, ho, Nat.not_le.mpr he]

/-- Left inputs are combining stems. The case token records an
internal sup, never an overt ending of this compound. Extent yāvat
has its own supplied indeclinable analysis. -/
def left (f : Frame) (w : String) (r : Root) (num : B031.Num) : String :=
  if f = .extent then extentLeft r else
  let c : B031.Case := if f = .instrument then .ins else .acc
  w ++ String.join ((B031.internal .inPratipadika (.sup c num)).visible "sup")

inductive Variant where
  | full | shortened
  deriving Repr, DecidableEq

def variants (f : Frame) (r : Root) : List Variant :=
  if f = .rain ∧ r = .fill then [.full, .shortened] else [.full]

def derive (f : Frame) (w : String) (r : Root) (n : Next)
    (num : B031.Num := .sg) : List String :=
  if compound f w r n = some (.tatpurusa, .required) then
    (variants f r).map fun v => left f w r num ++ member r (v == .shortened)
  else []

-- connects: Panini.Batch.B023 | Panini.Batch.B031 | render | Required upapada composition suppresses the supplied internal case token for every number.
-- coverage: 2.4.71 | render | The internal object or instrument sup leaves no overt residue in any selected output.
theorem render (f : Frame) (w : String) (r : Root) (n : Next) (num : B031.Num) :
    derive f w r n num =
      if (observed f w r n).isEmpty then [] else
      (variants f r).map fun v =>
        (if f = .extent then extentLeft r else w) ++ member r (v == .shortened) := by
  rw [derive, compound_iff]
  cases h : (observed f w r n).isEmpty <;>
    simp [left, B031.internal, B031.Action.visible, String.join]

-- connects: Panini.Batch.B059 | Panini.Batch.B170 | agreement | Independent grade and boundary calculations reproduce the batch's lexical outputs over arbitrary combining forms and predicate tests.
-- connects: Panini.Batch.B059 | Panini.Batch.B023 | agreement | The number of affixes licensed for the head and the number of generated spellings can differ.
theorem agreement (f : Frame) (w : String) (r : Root) (n : Next) (num : B031.Num) :
    derive f w r n num = B059.forms w f.slot r.verb n f.sense := by
  rw [render]
  cases f <;> cases r <;>
    simp [observed, B059.forms, Frame.slot, Frame.sense, Root.verb,
      B059.pairedBase, B059.independent, B059.rainForms, B059.joinForm, variants,
      String.append_assoc] <;> try rfl
  all_goals repeat' first | rfl | (split <;> simp_all [String.append_assoc])
  all_goals first
    | exact ⟨rfl,rfl⟩
    | rename_i _ _ heq _; rw [← heq.2]; rfl


/-! ## Semantic and lexical constraints -/

-- coverage: 3.4.29 | all_objects | Both vid senses and dṛś have a distributive compound exactly for a nonempty domain whose members all participate in the main action.
theorem all_objects (w : String) (xs ys : List Nat) (r : Root) (n : Next) :
    derive (.allTargets xs ys) w r n ≠ [] ↔
      r ∈ [Root.see, .know, .obtain] ∧ xs ≠ [] ∧ ∀ x ∈ xs, x ∈ ys := by
  rw [agreement, ← B059.coversAll_iff]
  cases r <;> simp [B059.forms, Frame.slot, Frame.sense, Root.verb,
    B059.pairedBase, B059.independent]

-- coverage: 3.4.30 | extent | Extent requires yāvat with vid in the acquisition sense or with jīv, irrespective of repetition.
theorem extent (w : String) (r : Root) (n : Next) :
    derive .extent w r n ≠ [] ↔ w = "yāvat" ∧ (r = .obtain ∨ r = .live) := by
  rw [agreement]
  cases r <;> simp [B059.forms, Frame.slot, Frame.sense, Root.verb,
    B059.pairedBase, B059.independent]

-- connects: Panini.Batch.B059 | Panini.Batch.B023 | rain_pair | Two forms do not give two licenses or two compounding options.
-- coverage: 3.4.32 | rain_pair | Every supplied rain-measuring object is preserved in full while the verbal ū alone can disappear.
theorem rain_pair (w : String) (n : Next) (num : B031.Num) :
    endings .rain w .fill n = [.namul] ∧
    compound .rain w .fill n = some (.tatpurusa, .required) ∧
    derive .rain w .fill n num = [w ++ "pūram", w ++ "pram"] := by
  rw [compound_iff, agreement]
  exact ⟨rfl, rfl, B059.rainfall w n⟩

-- coverage: 3.4.31 | ordinary_fill | In the non-measuring object frame only carma and udara permit filling and only with pūr.
-- coverage: 3.4.33 | ordinary_fill | Under rain measurement wetting selects the three cloth terms with no shortened variant.
theorem ordinary_fill (w : String) (n : Next) :
    derive .object w .fill n = (if w ∈ ["carma", "udara"] then [w ++ "pūram"] else []) ∧
    derive .rain w .wet n =
      (if w ∈ ["cela", "vastra", "vasana"] then [w ++ "knopam"] else []) ∧
    derive .object w .wet n = [] := by
  simp [agreement, B059.forms, Frame.slot, Frame.sense, Root.verb,
    B059.pairedBase, B059.independent, B059.joinForm, String.append_assoc]

def hide : String :=
  "carma" ++ String.mk ((B185.nLopa ⟨[], .n⟩ true true .other).map B175.code)

-- connects: Panini.Batch.B185 | Panini.Batch.B059 | hide_measure | The exposed edge of carman supplies the combining form required in the ordinary filling example.
-- coverage: 8.2.7 | hide_measure | Final n is lost in the carman member of carmapūram.
theorem hide_measure :
    hide = "carma" ∧ derive .object hide .fill none = ["carmapūram"] ∧
    derive .object "carman" .fill none = [] ∧
    derive .rain "mūṣikābila" .fill none =
      ["mūṣikābilapūram", "mūṣikābilapram"] := by decide

def matchedRoots : List Root := [.scrape, .grind, .strike, .make, .grasp, .turn]

-- coverage: 3.4.46 | repetition | In the six kaṣādi roots a lexical license and exactly matching subsequent predicate are jointly necessary and sufficient.
theorem repetition (f : Frame) (w : String) (r : Root) (n : Next)
    (hr : r ∈ matchedRoots) :
    derive f w r n ≠ [] ↔
      (B059.pairedBase w f.slot r.verb f.sense).isSome ∧ n = some r.verb := by
  have hi : B059.independent w f.slot r.verb f.sense = [] := by
    simp [matchedRoots] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> cases f <;> rfl
  rw [agreement, B059.forms]
  cases B059.pairedBase w f.slot r.verb f.sense <;> simp [hi]

def pairs : List (String × Root) :=
  (B008.assign ["samūla", "akṛta", "jīva"] [Root.strike, .make, .grasp]).getD []

-- connects: Panini.Batch.B008 | Panini.Batch.B059 | ordered | Pointwise assignment of the three object words predicts the accepted bases and rejects the crossed pairs.
-- coverage: 1.3.10 | ordered | The ordered triple at 3.4.36 is a zip of equal lists.
-- coverage: 3.4.36 | ordered | Samūla, akṛta and jīva pair respectively with han, kṛ and grah, each requiring its own continuation.
theorem ordered (w : String) (r : Root) (n : Next) (h : r ∈ [Root.strike, .make, .grasp]) :
    derive .object w r n ≠ [] ↔ (w,r) ∈ pairs ∧ n = some r.verb := by
  have hp : pairs = [("samūla", .strike), ("akṛta", .make), ("jīva", .grasp)] := rfl
  have hm : r ∈ matchedRoots := by
    simp at h
    rcases h with rfl | rfl | rfl <;> decide
  rw [repetition _ _ _ _ hm, hp]
  simp at h
  rcases h with rfl | rfl | rfl <;>
    simp [B059.pairedBase, Frame.slot, Frame.sense, Root.verb]

-- coverage: 3.4.34 | role_contrasts | Scraping takes nimūla or samūla as object only.
-- coverage: 3.4.35 | role_contrasts | Grinding with object qualifiers requires one of three dry forms.
-- coverage: 3.4.38 | role_contrasts | The moistening words uda and taila instead need the instrument analysis.
-- coverage: 3.4.39 | role_contrasts | Both vartay and grah take the three hand synonyms under instrumental analysis.
theorem role_contrasts (w : String) (n : Next) :
    (derive .object w .scrape n ≠ [] ↔ w ∈ ["nimūla", "samūla"] ∧ n = some .kas) ∧
    derive .instrument w .scrape n = [] ∧
    (derive .object w .grind n ≠ [] ↔ w ∈ ["śuṣka", "cūrṇa", "rūkṣa"] ∧ n = some .pis) ∧
    (derive .instrument w .grind n ≠ [] ↔ w ∈ ["uda", "taila"] ∧ n = some .pis) ∧
    (derive .instrument w .turn n ≠ [] ↔ w ∈ ["hasta", "kara", "pāṇi"] ∧ n = some .vartay) ∧
    (derive .instrument w .grasp n ≠ [] ↔ w ∈ ["hasta", "kara", "pāṇi"] ∧ n = some .grah) := by
  rw [repetition _ _ _ _ (by decide), repetition _ _ _ _ (by decide),
    repetition _ _ _ _ (by decide), repetition _ _ _ _ (by decide),
    repetition _ _ _ _ (by decide)]
  simp [agreement, Frame.slot, Frame.sense, Root.verb, B059.forms,
    B059.pairedBase, B059.independent]


/-! ## Overlap of 37 with the injury reading in 48

For one stick instrument, bare han follows 37 even when the patient
is a living being and is shared. The prefixed upa-han construction
instead illustrates 48 before another predicate (kālayati in the
commentary). The second option here retains a separate instrumental.
The spellings in this comparison are supplied *before* external
sandhi, including between the two independent words.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.21.htm
-/

structure Strike where
  upa : Bool
  harms : Bool
  earlier : Option Nat
  later : Option Nat
  next : Next
  deriving Repr

def Strike.site (s : Strike) : B060.Nominal :=
  {form := .inst, role := .instrument, root := .han,
   preverb := if s.upa then .upa else .bare,
   harmsLiving := s.harms, patient := s.earlier, nextPatient := s.later}

def injury (s : Strike) : Bool :=
  (B060.reasons s.site).contains .injury

def Strike.plan (s : Strike) : Option (B023.Kind × B023.Force) :=
  if !s.upa then compound .instrument "daṇḍa" .strike s.next
  else
    let options := if injury s && s.next.isSome then [B023.Ending.namul] else []
    B023.analyze (.upapada (.indecl 48 options .namul))

-- connects: Panini.Batch.B060 | Panini.Batch.B023 | injury_option | A matching instrumental injury analysis leads to the optional upapada construction for prefixed han.
-- connects: Panini.Batch.B059 | Panini.Batch.B060 | injury_option | Bare han stays in the earlier compulsory compound class even when both grounds are available.
-- coverage: 3.4.37 | injury_option | Instrumental bare han requires a repeated predicate and obligatory compounding even in the overlap.
-- coverage: 3.4.48 | injury_option | The prefixed stick example requires harm and the very same identified patient, with a predicate supplied.
-- coverage: 2.2.21 | injury_option | Optionality occurs only on the later route in this comparison.
theorem injury_option (s : Strike) :
    (s.plan = some (.tatpurusa, .required) ↔ s.upa = false ∧ s.next = some .han) ∧
    (s.plan = some (.tatpurusa, .optional) ↔ s.upa ∧ s.next.isSome ∧ s.harms ∧
      ∃ i, s.earlier = some i ∧ s.later = some i) := by
  have hi : injury s = true ↔ s.harms ∧ ∃ i, s.earlier = some i ∧ s.later = some i := by
    simp only [injury, List.contains_iff_mem, B060.injury_iff, Strike.site, true_and]
  rw [← hi]
  unfold Strike.plan
  cases hp : s.upa
  · rw [compound_iff]
    simp [observed, B059.forms, Frame.slot, Frame.sense, Root.verb,
      B059.pairedBase, B059.independent]
  · cases injury s <;> cases s.next <;> simp [B023.analyze, B023.license,
      B023.upapadaForce, B023.separatelyNamed]

def striking (s : Strike) : List (List String) :=
  match s.plan with
  | some (.tatpurusa, .required) => (derive .instrument "daṇḍa" .strike s.next).map List.singleton
  | some (.tatpurusa, .optional) =>
    let closed := B127.realize "daṇḍ" (.internal .short) (.plain .u) ("pa" ++ member .strike)
    (closed.map List.singleton) ++
      [[Grammar.Paradigm.form "daṇḍ" .masc .instr .sg, "upa" ++ member .strike]]
  | _ => []

-- connects: Panini.Batch.B127 | Panini.Grammar.Paradigm | shared_patient | The closed branch merges a with u, the free branch realizes the instrumental of daṇḍa.
-- coverage: 6.1.87 | shared_patient | The internal junction of daṇḍa and upa yields daṇḍopaghātam.
theorem shared_patient (i : Nat) :
    let s : Strike := ⟨false, true, some i, some i, some .han⟩
    injury s = true ∧ striking s = [["daṇḍaghātam"]] ∧
    striking {s with next := some (.other "kālayati")} = [] ∧
    striking {s with upa := true, next := some (.other "kālayati")} =
      [["daṇḍopaghātam"], ["daṇḍena", "upaghātam"]] ∧
    striking {s with upa := true, later := some (i+1)} = [] := by
  have h : ∀ (up : Bool) (n : Next) (x y : Nat),
      injury ⟨up, true, some x, some y, n⟩ = decide (x = y) := by
    intro up n x y
    apply Bool.eq_iff_iff.mpr
    simp [injury, B060.injury_iff, Strike.site, eq_comm]
  simp only [striking, Strike.plan, h, Nat.self_eq_add_right, Nat.succ_ne_zero,
    decide_false, decide_true, true_and]
  exact ⟨rfl, rfl, rfl, rfl⟩


/-! ## Reverse analysis, given the combining form and the frame -/

def roots : List Root :=
  [.see, .know, .obtain, .live, .fill, .wet, .scrape, .grind, .strike, .make, .grasp, .turn]

def analyse (f : Frame) (w : String) (n : Next) (out : String) : List Root :=
  roots.filter fun r => (derive f w r n).contains out

theorem analyse_iff (f : Frame) (w : String) (r : Root) (n : Next) (out : String)
    (num : B031.Num) :
    r ∈ analyse f w n out ↔ out ∈ derive f w r n num := by
  have h : r ∈ roots := by cases r <;> decide
  simp [analyse, h, agreement]

/-- The two lexical readings of vid share a root spelling. The
shortened rainfall member is included in the same spelling class
as its full variant. -/
def lemma : Root → Root
  | .obtain => .know
  | r => r

def identify (x : String) : Option Root :=
  roots.find? fun r => member r == x || member r true == x

theorem identify_member (r : Root) (b : Bool) :
    identify (member r b) = some (lemma r) := by
  cases r <;> cases b <;> decide

theorem split_member {f : Frame} (h : f ≠ .extent) {w out : String}
    {n : Next} {r : Root} (hm : r ∈ analyse f w n out) :
    ∃ b, out = w ++ member r b := by
  rw [analyse_iff _ _ _ _ _ .sg, render] at hm
  split at hm
  · contradiction
  · obtain ⟨v, _, he⟩ := List.mem_map.mp hm
    exact ⟨v == .shortened, by simpa [h] using he.symm⟩

theorem extent_analysis (w : String) (n : Next) (out : String) :
    analyse .extent w n out =
      if w ≠ "yāvat" then [] else
      if out = "yāvadvedam" then [.obtain] else
      if out = "yāvajjīvam" then [.live] else [] := by
  simp [analyse, roots, List.filter_cons, agreement, B059.forms, Frame.slot, Frame.sense,
    Root.verb, B059.pairedBase, B059.independent, B059.joinForm]
  repeat' first | rfl | (split <;> simp_all)

theorem homographs {f : Frame} {w out : String} {n : Next} {r s : Root}
    (hr : r ∈ analyse f w n out) (hs : s ∈ analyse f w n out)
    (hne : r ≠ s) :
    (r = .know ∧ s = .obtain) ∨ (r = .obtain ∧ s = .know) := by
  by_cases h : f = .extent
  · subst f
    rw [extent_analysis] at hr hs
    repeat' first | contradiction | (split at hr <;> simp_all)
  · obtain ⟨b, hb⟩ := split_member h hr
    obtain ⟨c, hc⟩ := split_member h hs
    have he : member r b = member s c :=
      String.ext (List.append_cancel_left (as := w.data) (congrArg String.data (hb.symm.trans hc)))
    have eq := congrArg identify he
    rw [identify_member, identify_member, Option.some.injEq] at eq
    cases r <;> cases s <;> simp_all [lemma]

theorem ambiguous_iff (f : Frame) (w : String) (n : Next) (out : String) :
    (∃ r ∈ analyse f w n out, ∃ s ∈ analyse f w n out, r ≠ s) ↔
      (∃ xs ys, f = .allTargets xs ys ∧ xs ≠ [] ∧ ∀ x ∈ xs, x ∈ ys) ∧
      out = w ++ "vedam" := by
  have key : Root.know ∈ analyse f w n out ↔
      (∃ xs ys, f = .allTargets xs ys ∧ xs ≠ [] ∧ ∀ x ∈ xs, x ∈ ys) ∧
      out = w ++ "vedam" := by
    rw [analyse_iff _ _ _ _ _ .sg, agreement]
    cases f <;> simp [B059.forms, Frame.slot, Frame.sense, Root.verb,
      B059.pairedBase, B059.independent, B059.joinForm, String.append_assoc,
      ← B059.coversAll_iff, List.mem_ite_nil_right, and_assoc]
  constructor
  · rintro ⟨r,hr,s,hs,hne⟩
    rcases homographs hr hs hne with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact key.mp hr
    · exact key.mp hs
  · intro h
    have hk := key.mpr h
    obtain ⟨⟨xs, ys, rfl, _⟩, _⟩ := h
    refine ⟨.know, hk, .obtain, ?_, by decide⟩
    rw [analyse_iff _ _ _ _ _ .sg, agreement] at hk ⊢
    exact hk

theorem concrete :
    analyse (.allTargets [1,2] [2,1]) "brāhmaṇa" none "brāhmaṇavedam" = [.know, .obtain] ∧
    analyse (.allTargets [1,2] [2]) "brāhmaṇa" none "brāhmaṇavedam" = [] ∧
    analyse .extent "yāvat" none "yāvadvedam" = [.obtain] ∧
    analyse .object "samūla" (some .han) "samūlaghātam" = [.strike] ∧
    analyse .object "samūla" (some .kas) "samūlaghātam" = [] ∧
    analyse .instrument "pāṇi" (some .grah) "pāṇigrāham" = [.grasp] ∧
    analyse .rain "sītā" none "sītāpram" = [.fill] ∧
    analyse .rain "sītā" none "sītāpūram" = [.fill] := by decide

end Panini.Derivation.NamulObjects
