import Panini.Batch.B034
import Panini.Batch.B035
import Panini.Batch.B036
import Panini.Batch.B154
import Panini.Batch.B156
import Panini.Batch.B172
import Panini.Batch.B174
import Panini.Batch.B187
import Panini.Batch.B200

/-!
# How many forms survive a choice of cli replacement?

Compare the Kāśikā at 3.1.53–63, 3.1.66, 3.1.87, 3.1.89 and 7.3.73.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.62.htm

These are selected third-person cells with the pada already licensed.
We read pad as 'go' with ud, jan as 'arise', and puṣ as the divādi root.
The first part compares kartari cells. The second contrasts three readings
of the same ta input, testing the relation of 3.1.63 to the inherited
operations of 3.1.87–89. We apply the general alternative of 7.3.73 also
to the non-ciṇ branch for duh. The commentary at 3.1.63 itself illustrates
that branch with adugdha. The extra adhukṣata is a prediction of combining
the rules, also exemplified as a middle form at 7.3.73.

SLP1 inside the word, IAST on output. The aorist augment, choice of cli
replacement, ta-luk after ciṇ and several local sound changes are computed.
We supply the indicated stem allomorphs, the residues of the endings and
some fused junctions, including those of sic. No accent or external sandhi.
The number of outputs refers to these analyses and the supplied phonology.
-/

namespace Panini.Derivation.AoristOverrides

open Panini.Batch
open B034 (Register Lakara Ending Stem Substitute)

def transliterate (s : String) : String :=
  String.join (s.toList.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'E' => "ai"
    | 'B' => "bh" | 'D' => "dh" | 'S' => "ś" | 'z' => "ṣ" | 'w' => "ṭ"
    | c => String.singleton c)

/-- The upasarga is outside the augment. The empty body has no output. -/
def finish (v : Register) (prefixText body : String) : Option String :=
  match body.toList with
  | [] => none
  | h :: t =>
    let reg := if v = .vedic then B154.Register.vedic else .ordinary
    some (prefixText ++ transliterate (String.mk (B154.augment reg false .lun h t).1))

/-- Feed the marked affix to the lengthening test. For budh, bhid and duh
the laghūpadhā position is supplied, for kṛ the vṛddhi allomorph is supplied. -/
def cinGrades : Stem → List String
  | .pad => B172.forms "pad" .ciR
  | .jan => B172.forms "jan" .ciR
  | .dip => ["dIp"]
  | .pur => ["pUr"]
  | .tay => ["tAy"]
  | .pyay => ["pyAy"]
  | .budh => ["b" ++ B174.guna 'u' ++ "D"]
  | .bhid => ["B" ++ B174.guna 'i' ++ "d"]
  | .kr => ["kAr"]
  | .plain [.d, .u, .h] false => ["d" ++ B174.guna 'u' ++ "h"]
  | _ => []

def cinTa (grades : List String) : List String :=
  grades.flatMap fun g => B156.derive (.cin g) ⟨'t', "a", .ngit, true⟩

-- coverage: 6.4.104 | cinTa_eq | For every supplied list of grades the ta of the middle singular is lost and each ciṇ vowel survives in order.
theorem cinTa_eq (grades : List String) :
    cinTa grades = grades.map (· ++ "i") := by
  induction grades with
  | nil => rfl
  | cons g gs ih =>
    have he : B156.derive (.cin g) ⟨'t', "a", .ngit, true⟩ = [g ++ "i"] := by
      simpa using B156.cinLuk g ""
    change B156.derive (.cin g) ⟨'t', "a", .ngit, true⟩ ++ cinTa gs = _
    rw [he, ih]
    rfl

/-! The joints below are restricted to the segments encountered here.
For the retained ksa branch we supply the marker-stripped sa and the ṣ
of the resulting kṣ. For ta with no intervening segment we let B187
determine the final consonant and the aspiration of the dental. -/

def joint : List Char → Option String
  | [d, u, 'G', 's', 'a', 't', 'a'] =>
    if B200.before .velar true true .s = .k then some (String.mk [d, u] ++ "kzata")
    else none
  | [d, u, 'G', 'D', 'a'] =>
    if B200.before .velar true true .dh = .g then some (String.mk [d, u] ++ "gDa")
    else none
  | [b, u, 'D', 'D', 'a'] =>
    if B200.before .dental true true .dh = .d then some (String.mk [b, u] ++ "dDa")
    else none
  | [b, i, 'd', 't', 'a'] =>
    if B200.before .dental true false .t = .t then some (String.mk [b, i] ++ "tta")
    else none
  | _ => none

def atDental (root : String) (left : String) (last : Char) (residue : String) :
    List String :=
  (B187.forms (B187.verb root) ⟨left.toList, last, (residue ++ "ta").toList⟩).filterMap joint

def duhBodies : List String :=
  (B174.ksa "duh" ⟨.atmane, "ta"⟩).flatMap fun k =>
    atDental "duh" "du" 'h' (if k = "ksa" then "sa" else "")

-- coverage: 7.3.73 | twoJoints | In the ta branch the two ksa residues of duh lead to distinct middle bodies.
-- connects: Panini.Batch.B174 | Panini.Batch.B187 | twoJoints | Optional loss of ksa exposes the h of duh to a dental in one branch and to s in the other.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | twoJoints | Test the resulting velar and dental clusters against the stop assimilations in the selected joints.
theorem twoJoints :
    duhBodies = ["Dukzata", "dugDa"] ∧
    atDental "buD" "bu" 'D' "" = ["budDa"] ∧
    atDental "Bid" "Bi" 'd' "" = ["Bitta"] := by decide

/-! ## The ordinary agent calculation

The function is partial in the linguistic sense. Missing cells return
the empty list. The sample below identifies a domain of totality. -/

def angStem : Stem → Option String
  | .lip => some "lip"
  | .sic => some "sic"
  | .hve => some "hv"
  | .pus => some "puz"
  | .dyut => some "dyut"
  | .gam => some "gam"
  | .sr => some ("s" ++ B174.guna 'ṛ')
  | .sas => some "Siz"
  | .bhid => some "Bid"
  | .svi => some "Sv"
  | .kr => some ("k" ++ B174.guna 'ṛ')
  | _ => none

def sicBody : Stem → Ending → List String
  | .lip, .ta => ["lipta"]
  | .sic, .ta => ["sikta"]
  | .hve, .ta => ["hvAsta"]
  | .bhid, .ta => atDental "Bid" "Bi" 'd' ""
  | .bhid, .tip => ["BEtsIt"]
  | .svi, .tip => ["SvayIt"]
  | .kr, .tip => ["kArzIt"]
  | .kr, .ta => ["kfta"]
  | .pad, .atam => ["patsAtAm"]
  | .pad, .jha => ["patsata"]
  | .budh, .ta => atDental "buD" "bu" 'D' ""
  | .dip, .ta => ["dIpizwa"]
  | .jan, .ta => ["janizwa"]
  | .pur, .ta => ["pUrizwa"]
  | .tay, .ta => ["tAyizwa"]
  | .pyay, .ta => ["pyAyizwa"]
  | _, _ => []

def duh : Stem := .plain [.d, .u, .h] false

def bodies (s : Stem) (a : Substitute) (e : Ending) : List String :=
  match a, e with
  | .ang, .tip => (angStem s).toList.map (· ++ "at")
  | .ang, .ta => (angStem s).toList.map (· ++ "ata")
  | .cang, .tip => if s = .svi then ["SiSviy" ++ "at"] else []
  | .sic, _ => sicBody s e
  | .cin, .ta => cinTa (cinGrades s)
  | .ksa, .ta => if s = duh then duhBodies else []
  | _, _ => []

abbrev Outcome := Substitute × String

def spell (v : Register) (s : Stem) (e : Ending) (a : Substitute) : List Outcome :=
  ((bodies s a e).filterMap (finish v (if s = .pad then "ud" else ""))).map (a, ·)

def actor (s : Stem) (v : Register) (e : Ending) (l : Lakara := .lung) : List Outcome :=
  (B034.derive s v l e).flatMap fun f => spell v f.stem f.ending f.infixSlot

-- coverage: 3.1.43 | actor_iff | In the three-lakāra model every emitted word has a luṅ frame with the original root and ending and an eligible substitute.
-- connects: Panini.Batch.B034 | Panini.Batch.B154 | actor_iff | Characterize the completed forms by the luṅ frame and successful augmentation of a body for that frame.
theorem actor_iff (s : Stem) (v : Register) (e : Ending) (l : Lakara)
    (a : Substitute) (word : String) :
    (a, word) ∈ actor s v e l ↔
      l = .lung ∧ a ∈ B034.choices s v e ∧
      ∃ body ∈ bodies s a e, finish v (if s = .pad then "ud" else "") body = some word := by
  rw [actor, List.mem_flatMap]
  constructor
  · rintro ⟨⟨t, b, d⟩, hf, hw⟩
    obtain ⟨hl, rfl, rfl, hb⟩ := (B034.insertedFrame ..).mp hf
    simp only [spell, List.mem_map, List.mem_filterMap, Prod.mk.injEq] at hw
    obtain ⟨_, h, rfl, rfl⟩ := hw
    exact ⟨hl, hb, h⟩
  · rintro ⟨hl, ha, hw⟩
    exact ⟨⟨s, a, e⟩, (B034.insertedFrame ..).mpr ⟨hl, rfl, rfl, ha⟩,
      List.mem_map.mpr ⟨word, List.mem_filterMap.mpr hw, rfl⟩⟩

def words (s : Stem) (v : Register) (e : Ending) : List String :=
  (actor s v e).map Prod.snd

-- coverage: 3.1.53 | padaSwitch | Compare the sole aṅ forms of lip and sic before tip with their two middle forms.
-- coverage: 3.1.54 | padaSwitch | Lip, sic and hve all retain the sic alternative in the third singular middle.
-- coverage: 3.1.57 | padaSwitch | The ir-it bhid reverses the distribution of optionality across the two third singular endings.
theorem padaSwitch :
    words .lip .ordinary .tip = ["alipat"] ∧
    words .sic .ordinary .tip = ["asicat"] ∧
    words .lip .ordinary .ta = ["alipata", "alipta"] ∧
    words .sic .ordinary .ta = ["asicata", "asikta"] ∧
    words .hve .ordinary .ta = ["ahvata", "ahvāsta"] ∧
    words .bhid .ordinary .tip = ["abhidat", "abhaitsīt"] ∧
    words .bhid .ordinary .ta = ["abhitta"] := by decide

-- coverage: 3.1.55 | angControls | One named member of each of the three groups is carried through the parasmaipada singular.
-- coverage: 3.1.56 | angControls | Compute aṅ forms for sṛ and śās in the same singular.
-- coverage: 3.1.58 | angControls | Retain three distinct forms for śvi including the supplied reduplicated allomorph in the caṅ branch.
-- coverage: 3.1.59 | angControls | Changing register at kṛ before tip replaces ordinary sic by aṅ and changes the completed form.
theorem angControls :
    ([Stem.pus, .dyut, .gam, .sr, .sas].map fun s => words s .ordinary .tip) =
      [["apuṣat"], ["adyutat"], ["agamat"], ["asarat"], ["aśiṣat"]] ∧
    actor .svi .ordinary .tip =
      [(.ang, "aśvat"), (.cang, "aśiśviyat"), (.sic, "aśvayīt")] ∧
    actor .kr .ordinary .tip = [(.sic, "akārṣīt")] ∧
    actor .kr .vedic .tip = [(.ang, "akarat")] := by decide

-- coverage: 3.1.60 | padAndJan | In ud plus pad the ciṇ singular contrasts with both non-singular middle sic forms.
-- coverage: 3.1.61 | padAndJan | All six sampled roots have two third singular middle forms, including short a in ajani.
-- coverage: 7.3.35 | padAndJan | The ciṇ path retains the short penult of jan while lengthening that of pad.
-- connects: Panini.Batch.B172 | Panini.Batch.B156 | padAndJan | The upadhā decision feeds ciṇ with loss of ta at both jan and pad.
-- connects: Panini.Batch.B034 | Panini.Batch.B172 | padAndJan | Resolve the middle alternatives before selecting the input to the ciṇ grading test.
theorem padAndJan :
    ([Ending.ta, .atam, .jha].map fun e => words .pad .ordinary e) =
      [["udapādi"], ["udapatsātām"], ["udapatsata"]] ∧
    ([Stem.dip, .jan, .budh, .pur, .tay, .pyay].map fun s => words s .ordinary .ta) =
      [["adīpi", "adīpiṣṭa"], ["ajani", "ajaniṣṭa"], ["abodhi", "abuddha"],
       ["apūri", "apūriṣṭa"], ["atāyi", "atāyiṣṭa"], ["apyāyi", "apyāyiṣṭa"]] := by
  decide

/-- Restrict to ordinary agent cells where each cli choice should yield one
form. Duh will break this property, while still retaining its choice. -/
def sample : List (Stem × Ending) :=
  [(.lip, .tip), (.sic, .tip), (.pus, .tip), (.dyut, .tip), (.gam, .tip),
   (.sr, .tip), (.sas, .tip), (.bhid, .tip), (.svi, .tip), (.kr, .tip),
   (.lip, .ta), (.sic, .ta), (.hve, .ta), (.bhid, .ta), (.kr, .ta),
   (.pad, .ta), (.pad, .atam), (.pad, .jha), (.dip, .ta), (.jan, .ta),
   (.budh, .ta), (.pur, .ta), (.tay, .ta), (.pyay, .ta)]

theorem sample_preserves (p : Stem × Ending) (hp : p ∈ sample) :
    (actor p.1 .ordinary p.2).map Prod.fst = B034.choices p.1 .ordinary p.2 := by
  simp only [sample, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' first | subst p | (rcases hp with hp | hp) | rfl

theorem sample_total (p : Stem × Ending) (hp : p ∈ sample) :
    words p.1 .ordinary p.2 ≠ [] := by
  intro h
  have hempty : actor p.1 .ordinary p.2 = [] := List.map_eq_nil_iff.mp h
  have hc := sample_preserves p hp
  rw [hempty] at hc
  exact B034.choicesNonempty _ _ _ hc.symm

/-! ## Reinterpreting ta

The comparison is required only for karma-kartṛ. Bhid and duh share
the comparison records and operation test of B036. For kṛ, absent from
that vocabulary, we use the same former-patient and equal-event condition.
As there, this is a strict proxy for similarity. The caller supplies
semantically appropriate events. A block of the inherited operation for
duh still leaves a licensed comparison and its own 3.1.63 choice.
-/

inductive Root where
  | kr | bhid | duh
  deriving Repr, DecidableEq

def Root.stem : Root → Stem
  | .kr => .kr
  | .bhid => .bhid
  | .duh => AoristOverrides.duh

def Root.name : Root → String
  | .kr => "kṛ"
  | .bhid => "bhid"
  | .duh => "duh"

inductive Reading where
  | agent | passive | self
  deriving Repr, DecidableEq

def matching (c : B036.Comparison) : Prop :=
  c.priorRole = .patient ∧ c.prior = c.now

def licensed (r : Root) (c : B036.Comparison) : Bool :=
  match r with
  | .kr => c.priorRole == .patient && c.prior == c.now
  | .bhid => (B036.operations .bhid c .aoristThirdSingular false).isSome
  | .duh => (B036.operations .duh c .aoristThirdSingular false).isSome

-- coverage: 3.1.87 | licensed_iff | In the three-root comparison model, license the self reading exactly on former patients with matching events.
theorem licensed_iff (r : Root) (c : B036.Comparison) :
    licensed r c = true ↔ matching c := by
  cases r <;> simp [licensed, matching, B036.operations, B036.transfer, B036.blocked,
    B036.easternPair]

/-- A non-ciṇ option returns to the ordinary kartari calculation for this
restricted set of three roots, all of which lack an agent ciṇ in B034. -/
def realize (r : Root) : B035.CliChoice → List Outcome
  | .cin => spell .ordinary r.stem .ta .cin
  | .other => actor r.stem .ordinary .ta

def alternatives (r : Root) (u : B035.PastUse) : List Outcome :=
  (B035.cli r.name .ordinary (.lungTa u)).flatMap (realize r)

def read (r : Root) (c : B036.Comparison) : Reading → List Outcome
  | .agent => actor r.stem .ordinary .ta
  | .passive => alternatives r .karma
  | .self => if licensed r c then alternatives r .karmaKartari else []

def forms (r : Root) (c : B036.Comparison) (q : Reading) : List String :=
  (read r c q).map Prod.snd

-- coverage: 3.1.66 | passive_only | For these three roots the ordinary passive calculation always emits just the ciṇ form.
theorem passive_only (r : Root) (c : B036.Comparison) :
    read r c .passive = [(.cin, match r with
      | .kr => "akāri" | .bhid => "abhedi" | .duh => "adohi")] := by
  cases r <;> rfl

-- coverage: 3.1.62 | self_decomposition | For a licensed comparison the vowel-final kṛ adds the ordinary alternative to the passive form. Bhid alone among the three adds none.
-- coverage: 3.1.63 | self_decomposition | Duh adds both non-ciṇ words of the ordinary ta calculation despite being consonant-final.
-- connects: Panini.Batch.B034 | Panini.Batch.B035 | self_decomposition | Resolve the abstract other choice by the ordinary luṅ ta frame for kṛ and duh.
-- connects: Panini.Batch.B035 | Panini.Batch.B036 | self_decomposition | An appropriate comparison is required before combining passive forms with the independent alternatives.
theorem self_decomposition (r : Root) (c : B036.Comparison) (hc : matching c) :
    read r c .self = read r c .passive ++
      (if B035.endsAc r.name ∨ r = .duh then read r c .agent else []) := by
  simp only [read, if_pos ((licensed_iff r c).mpr hc)]
  cases r <;> rfl

theorem self_rejected (r : Root) (c : B036.Comparison) (hc : ¬ matching c) :
    read r c .self = [] := by
  rw [read, if_neg (mt (licensed_iff r c).mp hc)]

-- coverage: 3.1.89 | blocked_yet_three | The inherited marker for duh is blocked precisely on the comparisons where its separate grant plus optional ksa loss yields three words.
-- connects: Panini.Batch.B036 | Panini.Batch.B174 | blocked_yet_three | Separate transfer eligibility from ksa retention in the completed three-form paradigm of duh.
theorem blocked_yet_three (c : B036.Comparison) :
    B036.operations .duh c .aoristThirdSingular false = some (none, .atmane) ↔
    read .duh c .self = [(.cin, "adohi"), (.ksa, "adhukṣata"), (.ksa, "adugdha")] := by
  have hop : B036.operations .duh c .aoristThirdSingular false = some (none, .atmane) ↔
      matching c := by
    simp [matching, B036.operations, B036.transfer, B036.blocked]
  rw [hop]
  by_cases hc : matching c
  · rw [self_decomposition .duh c hc]
    exact iff_of_true hc rfl
  · rw [self_rejected .duh c hc]
    simp [hc]

/-! ## What can the word tell us about the reading? -/

def readings (r : Root) (c : B036.Comparison) (w : String) : List Reading :=
  [Reading.agent, .passive, .self].filter fun q => w ∈ forms r c q

theorem readings_iff (r : Root) (c : B036.Comparison) (w : String) (q : Reading) :
    q ∈ readings r c w ↔ w ∈ forms r c q := by
  cases q <;> simp [readings]

theorem self_iff (r : Root) (c : B036.Comparison) (w : String) :
    .self ∈ readings r c w ↔
      matching c ∧ (.passive ∈ readings r c w ∨
        (r ≠ .bhid ∧ .agent ∈ readings r c w)) := by
  simp only [readings_iff, forms]
  by_cases hc : matching c
  · rw [self_decomposition r c hc, List.map_append, List.mem_append]
    have ho : (B035.endsAc r.name = true ∨ r = .duh) ↔ r ≠ .bhid := by
      cases r <;> decide
    simp only [hc, true_and, ho]
    by_cases hr : r = .bhid <;> simp [hr]
  · simp [self_rejected r c hc, hc]

theorem agent_passive_disjoint (r : Root) (c : B036.Comparison) (w : String)
    (h : .agent ∈ readings r c w) : .passive ∉ readings r c w := by
  simp only [readings_iff, forms, passive_only] at *
  cases r
  · change w ∈ ["akṛta"] at h
    simp at h
    subst w
    decide
  · change w ∈ ["abhitta"] at h
    simp at h
    subst w
    decide
  · change w ∈ ["adhukṣata", "adugdha"] at h
    simp at h
    rcases h with rfl | rfl <;> decide

/-- A successful self-analysis always competes with exactly one of the
other two readings. No isolated output identifies the self use. -/
theorem self_ambiguous (r : Root) (c : B036.Comparison) (w : String)
    (h : .self ∈ readings r c w) :
    (.agent ∈ readings r c w ↔ .passive ∉ readings r c w) ∧
    (.agent ∈ readings r c w ∨ .passive ∈ readings r c w) := by
  have h' := ((self_iff r c w).mp h).2
  refine ⟨⟨agent_passive_disjoint r c w, fun hp => (h'.resolve_left hp).2⟩, ?_⟩
  exact h'.elim Or.inr (fun ha => Or.inl ha.2)

/-- By contrast the *whole set* of distinct forms for a valid comparison
has size one, two or three according to the root. -/
theorem self_counts (r : Root) (c : B036.Comparison) (hc : matching c) :
    (forms r c .self).Nodup ∧
    (forms r c .self).length = (match r with | .bhid => 1 | .kr => 2 | .duh => 3) := by
  unfold forms
  rw [self_decomposition r c hc]
  cases r <;> simp only [read] <;> decide

example (n : Nat) :
    let c : B036.Comparison := ⟨.patient, ⟨n, .flow⟩, ⟨n, .flow⟩, none⟩
    readings .duh c "adugdha" = [.agent, .self] ∧
    readings .duh c "adohi" = [.passive, .self] ∧
    readings .duh c "adohita" = [] := by
  dsimp only
  simp only [readings, forms, read, licensed, B036.operations, B036.transfer,
    beq_self_eq_true, Bool.and_self, if_true, B036.blocked]
  decide

example (n : Nat) :
    let c : B036.Comparison := ⟨.patient, ⟨n, .split⟩, ⟨n, .bend⟩, none⟩
    readings .bhid c "abhedi" = [.passive] ∧ readings .bhid c "abhitta" = [.agent] := by
  dsimp only
  have hn : ¬ matching ⟨.patient, ⟨n, .split⟩, ⟨n, .bend⟩, none⟩ := by simp [matching]
  simp only [readings, forms, read, if_neg (mt (licensed_iff .bhid _).mp hn)]
  decide

end Panini.Derivation.AoristOverrides
