import Std

/-!
# Local kṛt licensing in Aṣṭādhyāyī 3.2.72–91

Sources: Kāśikāvṛtti ad 3.2.72–91, in particular the counterexamples at
78–81, the distinction between the two roots man at 82, the supplementary
censure condition at 86 and the treatment of su at 89.
https://sa.wikisource.org/wiki/काशिकावृत्तिः/तृतीयोध्यायः
For the examples in 75 and the analysis of man see also the Nyāsa at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.75.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.82.htm

These are three local questions about the same finite inventory of roots.
The first computes initial candidates before subsequent restrictions on kvip.
The second evaluates one intended sense at a time. The third selects the
specific past construction within 85–91. The three results are never
unioned into a claim of global acceptability. Upapada stems, semantic
roles, reference and the intended reading are inputs, not parsed from text.
Negative results concern only the indicated fragment. No accent, inflection,
general sandhi, later exceptions or full conflict resolution are modeled.
-/

namespace Panini.Batch.B043

inductive Register where
  | mantra | brahmana | bhasa
  deriving DecidableEq, Repr

inductive Root where
  | yaj | sthaa | daa | paa | shr | i | jan | rish
  | bhuj | krush | shii | khaad | man4 | man8 | han | kr | su | ci
  deriving DecidableEq, Repr

/-- Normalized root forms. Here pā is 'drink', su is 'press', ci is 'pile'.
The distinct gaṇas of man have the same citation form. -/
def Root.form : Root → String
  | .yaj => "yaj" | .sthaa => "sthā" | .daa => "dā" | .paa => "pā"
  | .shr => "śṛ" | .i => "i" | .jan => "jan" | .rish => "riṣ"
  | .bhuj => "bhuj" | .krush => "kruś" | .shii => "śī" | .khaad => "khād"
  | .man4 | .man8 => "man"
  | .han => "han" | .kr => "kṛ" | .su => "su" | .ci => "ci"

inductive Role where
  | agent | object | instrument | other
  deriving DecidableEq, Repr

inductive Denotation where
  | kind | particular
  deriving DecidableEq, Repr

inductive Companion where
  | bare
  | preverb (word : String)
  | nominal (word : String) (role : Role) (denotes : Denotation)
  deriving DecidableEq, Repr

inductive Affix where
  | nvin | vic | manin | kvanip | vanip | kvip | ka | nini | khash
  deriving DecidableEq, Repr

/-! ## 72–77. The register changes at 73. The Kāśikā ends the Vedic
restriction at 75. Its dṛśyante motivates a bounded set of observations
there, not free combination of any of the four affixes with every root. -/

def yajSpecial (g : Register) (u : Companion) : List Affix :=
  if u = .preverb "ava" ∧ g = .mantra then [.nvin]
  else if u = .preverb "upa" ∧ g ≠ .bhasa then [.vic] else []

/-- The selected analyses of suśarman, prātaritvan, vijāvan and reḍ asi.
Prātar is entered as an indeclinable nominal companion. -/
def observed (r : Root) (u : Companion) : List Affix :=
  if r = .shr ∧ u = .preverb "su" then [.manin]
  else if r = .i ∧ u = .nominal "prātar" .other .particular then [.kvanip]
  else if r = .jan ∧ u = .preverb "vi" then [.vanip]
  else if r = .rish ∧ u = .bare then [.vic] else []

def longA (r : Root) : Prop := r.form.toList.getLast? = some 'ā'

instance (r : Root) : Decidable (longA r) := by unfold longA; infer_instance

def specific (g : Register) (r : Root) (u : Companion) : List Affix :=
  if r = .yaj then yajSpecial g u
  else if g ≠ .bhasa ∧ longA r ∧ u ≠ .bare then [.manin, .kvanip, .vanip, .vic]
  else observed r u

/-- 76 supplies a default candidate even without a companion. In 77
the two alternatives for sthā are recorded once each, including kvip. -/
def initial (g : Register) (r : Root) (u : Companion) : List Affix :=
  specific g r u ++ (if r = .sthaa ∧ u ≠ .bare then [.ka] else []) ++ [.kvip]

-- coverage: 3.2.72 | avaYaj | Among initial yaj candidates ṇvin requires precisely ava in a mantra.
theorem avaYaj (g : Register) (u : Companion) :
    Affix.nvin ∈ initial g .yaj u ↔ u = .preverb "ava" ∧ g = .mantra := by
  by_cases ha : u = .preverb "ava"
  · subst u
    cases g <;> decide
  by_cases hu : u = .preverb "upa"
  · subst u
    cases g <;> decide
  simp [initial, specific, yajSpecial, ha, hu]

-- coverage: 3.2.73 | upaYaj | The vic candidate with upa and yaj extends to Brāhmaṇa prose but excludes bhāṣā.
theorem upaYaj (g : Register) (u : Companion) :
    Affix.vic ∈ initial g .yaj u ↔
      u = .preverb "upa" ∧ (g = .mantra ∨ g = .brahmana) := by
  by_cases ha : u = .preverb "ava"
  · subst u
    cases g <;> decide
  by_cases hu : u = .preverb "upa"
  · subst u
    cases g <;> decide
  simp [initial, specific, yajSpecial, ha, hu]

theorem longA_iff (r : Root) : longA r ↔ r = .sthaa ∨ r = .daa ∨ r = .paa := by
  cases r <;> decide

-- coverage: 3.2.74 | fourForLongA | Vedic long-ā roots with a companion retain vic alongside the other three candidates.
theorem fourForLongA (g : Register) (r : Root) (u : Companion)
    (hg : g ≠ .bhasa) (hr : longA r) (hu : u ≠ .bare) :
    specific g r u = [.manin, .kvanip, .vanip, .vic] := by
  have h : r ≠ .yaj := by
    intro e
    subst r
    exact (by decide : ¬ longA .yaj) hr
  simp [specific, h, hg, hr, hu]

-- coverage: 3.2.75 | witnessedExtensions | Four attested non-ā combinations include a bare root and exclude a swapped preverb.
theorem witnessedExtensions (g : Register) :
    specific g .shr (.preverb "su") = [.manin] ∧
    specific g .i (.nominal "prātar" .other .particular) = [.kvanip] ∧
    specific g .jan (.preverb "vi") = [.vanip] ∧
    specific g .rish .bare = [.vic] ∧
    specific g .jan (.preverb "su") = [] := by
  cases g <;> decide

-- coverage: 3.2.76 | defaultKvip | For every represented root and register the initial list includes kvip even without a companion.
theorem defaultKvip (g : Register) (r : Root) (u : Companion) :
    Affix.kvip ∈ initial g r u ∧ Affix.kvip ∈ initial g r .bare := by
  simp [initial]

private theorem noSpecificKa (g : Register) (r : Root) (u : Companion) :
    Affix.ka ∉ specific g r u := by
  unfold specific yajSpecial observed
  repeat' first | split | simp

-- coverage: 3.2.77 | kaAndKvip | Among the initial candidates ka accompanies kvip exactly for sthā with a companion.
theorem kaAndKvip (g : Register) (r : Root) (u : Companion) :
    (Affix.ka ∈ initial g r u ∧ Affix.kvip ∈ initial g r u) ↔
      r = .sthaa ∧ u ≠ .bare := by
  by_cases h : r = .sthaa ∧ u ≠ .bare <;> simp [initial, noSpecificKa, h]

/-! ## 78–83. In these readings a preverb alone no longer suffices.
Disposition and repeated action are separate senses. For the comparison
the role belongs to the standard of comparison. A restriction is understood
of the entire construction. A judgment's two indices identify the thinker
and the person to whom the property expressed by the nominal is ascribed.
-/

inductive Authority where
  | scripture | personal
  deriving DecidableEq, Repr

inductive Reading where
  | singleAct | disposition | comparison | repetition
  | restriction (source : Authority)
  | judgment (thinker target : Nat)
  deriving DecidableEq, Repr

def drinks : List String := ["kaṣāya", "kṣīra", "sauvīra"]

/-- A small positive sample for bahulam at 81. Failure here does not
prohibit additional examples outside the Kāśikā sample. -/
def semantic (r : Root) (u : Companion) (sense : Reading) : List Affix :=
  match u with
  | .bare | .preverb _ => []
  | .nominal w role d =>
    match sense with
    | .singleAct => []
    | .disposition => if d = .particular then [.nini] else []
    | .comparison => if role = .agent then [.nini] else []
    | .restriction source => if source = .scripture then [.nini] else []
    | .repetition =>
      if r = .paa ∧ role = .object ∧ w ∈ drinks then [.nini] else []
    | .judgment i j =>
      if r = .man4 then
        if i = j then [.nini, .khash] else [.nini]
      else []

theorem requiresNominal (r : Root) (sense : Reading) (p : String) :
    semantic r .bare sense = [] ∧ semantic r (.preverb p) sense = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 3.2.78 | dispositionIff | Habitual ṇini requires a non-kind nominal and fails for a single act.
theorem dispositionIff (r : Root) (w : String) (k : Role) (d : Denotation) :
    (semantic r (.nominal w k d) .disposition = [.nini] ↔ d ≠ .kind) ∧
    semantic r (.nominal w k d) .singleAct = [] := by
  cases d <;> simp [semantic]

-- coverage: 3.2.79 | comparisonIff | A comparison licenses ṇini only for an agent standard, including a kind term.
theorem comparisonIff (r : Root) (w : String) (k : Role) (d : Denotation) :
    semantic r (.nominal w k d) .comparison = [.nini] ↔ k = .agent := by
  cases k <;> simp [semantic]

-- coverage: 3.2.80 | vowIff | In the restricted-action reading a scriptural prescription licenses ṇini across both denotations.
theorem vowIff (r : Root) (w : String) (k : Role) (d : Denotation) (a : Authority) :
    semantic r (.nominal w k d) (.restriction a) = [.nini] ↔ a = .scripture := by
  cases a <;> simp [semantic]

-- coverage: 3.2.81 | repeatedDrinking | Selected repeated drinking objects license ṇini, while repeated kulmāṣa eating fails.
theorem repeatedDrinking (d : Denotation) (w : String) :
    (semantic .paa (.nominal w .object d) .repetition = [.nini] ↔ w ∈ drinks) ∧
    semantic .khaad (.nominal "kulmāṣa" .object d) .repetition = [] := by
  by_cases h : w ∈ drinks <;> simp [semantic, h]

-- coverage: 3.2.82 | judgmentRoot | In judgments with a nominal, ṇini tracks manyate, excluding the homonymous manute.
theorem judgmentRoot (r : Root) (w : String) (k : Role) (d : Denotation) (i j : Nat) :
    Affix.nini ∈ semantic r (.nominal w k d) (.judgment i j) ↔ r = .man4 := by
  by_cases hr : r = .man4 <;> by_cases he : i = j <;> simp [semantic, hr, he]

-- coverage: 3.2.83 | selfAssessment | Khaś accompanies ṇini precisely for a self-directed judgment with manyate.
theorem selfAssessment (r : Root) (w : String) (k : Role) (d : Denotation) (i j : Nat) :
    semantic r (.nominal w k d) (.judgment i j) = [.nini, .khash] ↔
      r = .man4 ∧ i = j := by
  by_cases hr : r = .man4 <;> by_cases he : i = j <;> simp [semantic, hr, he]

/-- The same class noun uṣṭra can be the agent standard of a simile.
Neither an assertion of habit nor a literal single cry yields this license. -/
theorem camelContrast :
    let camel := Companion.nominal "uṣṭra" .agent .kind
    semantic .krush camel .disposition = [] ∧
    semantic .krush camel .comparison = [.nini] ∧
    semantic .krush camel .singleAct = [] ∧
    semantic .bhuj (.nominal "apūpa" .object .kind) .comparison = [] := by
  decide

theorem manHomonyms :
    Root.man4.form = Root.man8.form ∧
    semantic .man4 (.nominal "paṇḍita" .object .particular) (.judgment 1 2) = [.nini] ∧
    semantic .man8 (.nominal "paṇḍita" .object .particular) (.judgment 1 1) = [] := by
  decide

/-! ## 84–91. Past agent compounds

The time is that of the verbal event. Censure in the han construction
follows the Kāśikā's supplementary condition at 86. The special object
set takes precedence over this general case. At 88 we record the attested
additional Vedic opportunity for kvip with the two parent terms. The
alternative in -ghāta is outside the set of affixes selected here.

Stems are intermediate concatenations with the first member already in
compound form (e.g. brahma and karma). The two strengthened bases yāj and
ghāt are supplied as allomorphs. For the short vowel roots among the four
kvip outputs the t augment is computed, following the Kāśikā on 6.1.71
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
-/

inductive Time where
  | past | present | future
  deriving DecidableEq, Repr

inductive Assessment where
  | censured | neutral
  deriving DecidableEq, Repr

/-- A result only of 85–91. A variant records a positive branch without
requiring that branch. A gap leaves the rest of the grammar open. -/
inductive Offer where
  | gap
  | selected (suffix : Affix) (stem : String)
  | variant (suffix : Affix) (stem : String)
  deriving DecidableEq, Repr

def kvipMember (r : Root) : String :=
  if r.form.toList.getLast? ∈ [some 'i', some 'u', some 'ṛ'] then r.form ++ "t"
  else r.form

theorem kvipMembers :
    kvipMember .han = "han" ∧ kvipMember .kr = "kṛt" ∧
    kvipMember .su = "sut" ∧ kvipMember .ci = "cit" := by
  decide

def hanObjects : List String := ["brahma", "bhrūṇa", "vṛtra"]
def parents : List String := ["mātṛ", "pitṛ"]
def krObjects : List String := ["karma", "pāpa", "mantra", "puṇya"]

def hanOffer (g : Register) (a : Assessment) (w : String) : Offer :=
  if w ∈ hanObjects then .selected .kvip (w ++ kvipMember .han)
  else if g ≠ .bhasa ∧ w ∈ parents then .variant .kvip (w ++ kvipMember .han)
  else if a = .censured then .selected .nini (w ++ "ghāt" ++ "in")
  else .gap

def pastCore (g : Register) (a : Assessment) : Root → Companion → Offer
  | .yaj, .nominal w .instrument _ => .selected .nini (w ++ "yāj" ++ "in")
  | .han, .nominal w .object _ => hanOffer g a w
  | .kr, .preverb p =>
      if p = "su" then .selected .kvip (p ++ kvipMember .kr) else .gap
  | .kr, .nominal w .object _ =>
      if w ∈ krObjects then .selected .kvip (w ++ kvipMember .kr) else .gap
  | .su, .nominal w .object _ =>
      if w = "soma" then .selected .kvip (w ++ kvipMember .su) else .gap
  | .ci, .nominal w .object _ =>
      if w = "agni" then .selected .kvip (w ++ kvipMember .ci) else .gap
  | _, _ => .gap

def pastOffer (t : Time) (g : Register) (a : Assessment) (r : Root) (u : Companion) :
    Offer := if t = .past then pastCore g a r u else .gap

-- coverage: 3.2.84 | pastScope | Every positive result of 85–91, including variants, requires a past event and a companion.
theorem pastScope (t : Time) (g : Register) (a : Assessment) (r : Root) (u : Companion)
    (h : pastOffer t g a r u ≠ .gap) : t = .past ∧ u ≠ .bare := by
  have ht : t = .past := by
    cases t <;> simp [pastOffer] at h ⊢
  refine ⟨ht, ?_⟩
  intro hu
  subst u
  cases r <;> simp [pastOffer, ht, pastCore] at h

-- coverage: 3.2.85 | instrumentalYaj | The yājin stem with a nominal requires an instrument and a past event.
theorem instrumentalYaj (t : Time) (g : Register) (a : Assessment) (w : String)
    (k : Role) (d : Denotation) :
    pastOffer t g a .yaj (.nominal w k d) = .selected .nini (w ++ "yājin") ↔
      t = .past ∧ k = .instrument := by
  cases t <;> cases k <;> simp [pastOffer, pastCore, String.append_assoc]

-- coverage: 3.2.86 | censuredHan | Outside the two special object sets the past han construction yields ghātin exactly under censure.
theorem censuredHan (t : Time) (g : Register) (a : Assessment) (w : String)
    (d : Denotation) (ho : w ∉ hanObjects) (hp : w ∉ parents) :
    pastOffer t g a .han (.nominal w .object d) = .selected .nini (w ++ "ghātin") ↔
      t = .past ∧ a = .censured := by
  cases t <;> cases a <;> simp [pastOffer, pastCore, hanOffer, ho, hp, String.append_assoc]

-- coverage: 3.2.87 | exceptionalHan | Past han selects kvip in preference to ṇini for precisely the three named object stems.
theorem exceptionalHan (t : Time) (g : Register) (a : Assessment) (w : String)
    (d : Denotation) :
    pastOffer t g a .han (.nominal w .object d) = .selected .kvip (w ++ "han") ↔
      t = .past ∧ w ∈ hanObjects := by
  by_cases ho : w ∈ hanObjects
  · simp [pastOffer, pastCore, hanOffer, ho, kvipMembers.1]
  · cases t <;> cases a <;> simp [pastOffer, pastCore, hanOffer, ho]
    all_goals split <;> simp

-- coverage: 3.2.88 | vedicHan | The two attested parent objects add a kvip variant only in Vedic past contexts.
theorem vedicHan (t : Time) (g : Register) (a : Assessment) (w : String)
    (d : Denotation) (h : w ∈ parents) :
    pastOffer t g a .han (.nominal w .object d) = .variant .kvip (w ++ "han") ↔
      t = .past ∧ g ≠ .bhasa := by
  have ho : w ∉ hanObjects := by
    simp [parents] at h
    rcases h with h | h <;> subst w <;> decide
  cases t <;> cases g <;> cases a <;>
    simp [pastOffer, pastCore, hanOffer, ho, h, kvipMembers.1]

-- coverage: 3.2.89 | krCompanions | In this past construction su is a prefix while the four nominal companions must be objects.
theorem krCompanions (t : Time) (g : Register) (a : Assessment) (w p : String)
    (k : Role) (d : Denotation) :
    (pastOffer t g a .kr (.nominal w k d) = .selected .kvip (w ++ "kṛt") ↔
      t = .past ∧ k = .object ∧ w ∈ krObjects) ∧
    (pastOffer t g a .kr (.preverb p) = .selected .kvip "sukṛt" ↔
      t = .past ∧ p = "su") := by
  constructor
  · by_cases h : w ∈ krObjects <;> cases t <;> cases k <;>
      simp [pastOffer, pastCore, h, kvipMembers.2.1]
  · by_cases h : p = "su" <;> cases t <;>
      simp [pastOffer, pastCore, h, kvipMembers.2.1]

-- coverage: 3.2.90 | somaPress | For suñ the somasut stem requires soma as object and a past event.
theorem somaPress (t : Time) (g : Register) (a : Assessment) (w : String)
    (k : Role) (d : Denotation) :
    pastOffer t g a .su (.nominal w k d) = .selected .kvip "somasut" ↔
      t = .past ∧ k = .object ∧ w = "soma" := by
  by_cases h : w = "soma" <;> cases t <;> cases k <;>
    simp [pastOffer, pastCore, h, kvipMembers.2.2.1]

-- coverage: 3.2.91 | firePile | For ci the agnicit agent stem requires agni as object and a past event.
theorem firePile (t : Time) (g : Register) (a : Assessment) (w : String)
    (k : Role) (d : Denotation) :
    pastOffer t g a .ci (.nominal w k d) = .selected .kvip "agnicit" ↔
      t = .past ∧ k = .object ∧ w = "agni" := by
  by_cases h : w = "agni" <;> cases t <;> cases k <;>
    simp [pastOffer, pastCore, h, kvipMembers.2.2.2]

/-- Censure can license ghātin, but it cannot override the three named
objects. In the neutral thief example the general license is absent. -/
theorem hanExamples :
    pastOffer .past .bhasa .censured .han (.nominal "mātula" .object .particular) =
      .selected .nini "mātulaghātin" ∧
    pastOffer .past .bhasa .neutral .han (.nominal "caura" .object .particular) =
      .gap ∧
    pastOffer .past .bhasa .censured .han (.nominal "brahma" .object .particular) =
      .selected .kvip "brahmahan" ∧
    pastOffer .past .mantra .censured .han (.nominal "mātṛ" .object .particular) =
      .variant .kvip "mātṛhan" ∧
    pastOffer .past .bhasa .censured .han (.nominal "vṛtra" .instrument .particular) =
      .gap := by
  decide

/-- The Kāśikā explicitly gives śāstrakṛt outside the five words of 89.
The default candidate survives as an independent source of kvip. -/
theorem shastraContrast :
    let u := Companion.nominal "śāstra" .object .particular
    Affix.kvip ∈ initial .bhasa .kr u ∧
    pastOffer .past .bhasa .neutral .kr u = .gap ∧
    "śāstra" ++ kvipMember .kr = "śāstrakṛt" ∧
    pastOffer .past .bhasa .neutral .kr (.preverb "su") = .selected .kvip "sukṛt" ∧
    pastOffer .past .bhasa .neutral .kr (.nominal "su" .object .particular) = .gap := by
  decide

end Panini.Batch.B043
