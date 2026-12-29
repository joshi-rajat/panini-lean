import Panini.Batch.B008
import Panini.Batch.B046
import Panini.Batch.B047
import Panini.Batch.B048
import Panini.Batch.B064
import Panini.Batch.B126
import Panini.Batch.B128
import Panini.Batch.B158
import Panini.Batch.B165
import Panini.Grammar.Phonemes

/-!
# Characteristic agents and the two histories of -vara

We align the agent readings in three consecutive passages. An object
construed as an agent in B047 is not part of this ordinary-agent slice.
The analysis supplies the root, register and meaning. A proposal is a
local one. General tṛn, for example, is not assumed freely interchangeable
with a more specific proposal. We trace the prohibitions on inherited
yuc and then query just the two suffixes with overt material vara.
Neither query settles competition with other families.

The morphological sample uses eleven lexical analyses from the Kāśikā.
SLP1 is used for sound operations, IAST for the root keys and results.
The intensive of yā is supplied at the stage yā-yā after losses. The
original glosses of roots are not inferred from strings.
We calculate an unaccented stem before inflection and the local feminine
suffix test for an unsubordinated regular short-a stem. Lexical exceptions,
spouse senses and later feminine rules are outside that test.

Kāśikā on 3.2.134–135, 148–153, 163–164 and 175–176, especially the
p marker and the nipātana of gatvara and the examples with feminine ī.
The project numbering is used throughout.
* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.175.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.176.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

namespace Panini.Derivation.AgentNoun

open Batch Grammar Integration

abbrev Context := B048.Context

/-- B046 presupposes an agent. Restrict to that role at entry. -/
def first (c : Context) (vedic : Bool) : B046.Use :=
  {present := c.time == .present, vedic := vedic, habit := c.pred == .habit,
   duty := c.pred == .characteristic, skill := c.pred == .proficiency}

def early (c : Context) (vedic : Bool) (b : B046.Base) : List B046.Affix :=
  if c.role = .agent then B046.shortlist (first c vedic) b else []

/-- All non-agent controls are sent to the out-of-scope patient branch.
No identification of a semantic instrument with a patient is intended. -/
def middle (c : Context) (vedic : Bool) : B047.Context :=
  {present := c.time == .present, vedic := vedic,
   role := if c.role = .agent then .agent else .patient,
   reading := match c.pred with
     | .habit => .habit | .characteristic => .characteristic
     | .proficiency => .skill | .occasion => .episode}

-- coverage: 3.2.134 | shared_scope | Habit, characteristic function and skill in present ordinary agents agree across the three local models.
-- coverage: 3.2.135 | shared_scope | The general tṛn proposal detects the same context independently of root and register.
-- connects: Panini.Batch.B046 | Panini.Batch.B047 | shared_scope | The general proposal agrees exactly with the next passage's temporal, role and reading filter.
-- connects: Panini.Batch.B047 | Panini.Batch.B048 | shared_scope | Translated ordinary-agent licensing agrees with characteristicAgent on all times, roles, readings and both registers.
theorem shared_scope (c : Context) (vedic : Bool) (b : B046.Base) :
    (.trn ∈ early c vedic b ↔ B047.inScope (middle c vedic) = true) ∧
    B047.inScope (middle c vedic) = B048.characteristicAgent c := by
  have e : (.trn ∈ early c vedic b ↔ c.role = .agent ∧
        (first c vedic).present = true ∧ (first c vedic).characteristic = true) := by
    by_cases h : c.role = .agent
    · simp [early, h, B046.membership, B046.retain, B046.proposes, B046.localTest]
    · simp [early, h]
  rw [e]
  obtain ⟨t,r,p⟩ := c
  cases t <;> cases r <;> cases p <;> cases vedic <;> decide

/-- The input here is a simple root spelling, or a B046 key whose last
sound really is the last sound at the veto stage. No veto test on an
unanalysed affix string is intended. -/
def inheritedYuc (c : Context) (vedic : Bool) (b : B046.Base) : Bool :=
  let candidates := if .yuc ∈ early c vedic b then [B047.Krt.yuc] else []
  (B047.screen b.root candidates).contains .yuc

def Unblocked (b : B046.Base) : Prop :=
  ¬(b.matches ["kṛ"] [.alam] = true ∧ b.sense = .ornament) ∧
  B047.ends b.root "y" = false ∧ b.root ∉ ["sūd", "dīp", "dīkṣ"]

-- coverage: 3.2.148 | yuc_iff | Intransitive motion or sound enters the screen through yucTest.
-- coverage: 3.2.149 | yuc_iff | The initial-consonant and anudātta-marker proposal is subjected to both later vetoes.
-- coverage: 3.2.150 | yuc_iff | The named ju group and intensive entries remain independent grounds in the screened proposal.
-- coverage: 3.2.151 | yuc_iff | Anger and adornment feed the proposal, subject to the special alaṃ-kṛ priority.
-- coverage: 3.2.152 | yuc_iff | A final y excludes an otherwise eligible yuc.
-- coverage: 3.2.153 | yuc_iff | The three named roots lose the inherited yuc even when eligible in the earlier passage.
-- connects: Panini.Batch.B046 | Panini.Batch.B047 | yuc_iff | The full earlier shortlist, with its local priority, feeds both exclusions in the next passage.
theorem yuc_iff (c : Context) (vedic : Bool) (b : B046.Base) :
    inheritedYuc c vedic b = true ↔
      B048.characteristicAgent c = true ∧ B046.yucTest b = true ∧ Unblocked b := by
  have link : (.yuc ∈ early c vedic b) ↔ .trn ∈ early c vedic b ∧
      B046.yucTest b = true ∧ ¬(b.matches ["kṛ"] [.alam] = true ∧ b.sense = .ornament) := by
    by_cases h : c.role = .agent
    · cases m : b.matches ["kṛ"] [.alam] <;> simp [m, early, h, B046.membership, B046.retain, B046.proposes, B046.localTest, and_assoc]
    · simp [early, h]
  have scope := shared_scope c vedic b
  rw [scope.1, scope.2] at link
  cases m : b.matches ["kṛ"] [.alam] <;> simp [m, inheritedYuc, B047.screening, B047.veto, link, Unblocked, and_assoc]

/-- The named ju group can supply yuc independently of motion and
transitivity. The negative controls actually had an earlier candidate. -/
theorem yuc_controls :
    let c : Context := ⟨.present, .agent, .habit⟩
    inheritedYuc c false {root := "cal", sense := .movement} = true ∧
    inheritedYuc c false {root := "cal", sense := .movement, transitive := true} = false ∧
    inheritedYuc c false {root := "pad", transitive := true} = true ∧
    .yuc ∈ early c false {root := "knūy", sense := .sound} ∧
    inheritedYuc c false {root := "knūy", sense := .sound} = false ∧
    .yuc ∈ early c false {root := "dīp", anudattaIt := true} ∧
    inheritedYuc c false {root := "dīp", anudattaIt := true} = false ∧
    B047.derive (middle c false) (B047.simple "dīp") .ra = some "dīpra" ∧
    inheritedYuc c false {root := "kṛ", pre := [.alam], sense := .ornament} = false := by
  decide +kernel

/-! ## Select the two -vara histories -/

inductive Kind where
  | kvarap | varac
  deriving DecidableEq, Repr

def projected (b : B048.Base) : B047.Base :=
  {text := b.root, pre := b.prior, stage := if b.yang then .yang else .primary}

/-- A query on a supplied base. B048 uses a lexical key independent
of the preverb in its varac branch. Rendering below is confined to
the explicitly represented lexical pairs. -/
def select (c : Context) (vedic : Bool) (b : B048.Base) : List Kind :=
  (if (B047.derive (middle c vedic) (projected b) .kvarap).isSome then [Kind.kvarap] else []) ++
  (if B048.Affix.varac ∈ B048.agentAffixes c b then [.varac] else [])

def reference : Context := ⟨.present, .agent, .habit⟩

private theorem kvarap_context (c : Context) (vedic : Bool) (b : B047.Base) :
    B047.derive (middle c vedic) b .kvarap =
      if B048.characteristicAgent c then B047.derive B047.usual b .kvarap else none := by
  obtain ⟨t,r,p⟩ := c
  cases t <;> cases r <;> cases p <;> rfl

private theorem agent_context (c : Context) (b : B048.Base) :
    B048.agentAffixes c b =
      if B048.characteristicAgent c then B048.agentAffixes reference b else [] := by
  cases h : B048.characteristicAgent c <;> simp only [B048.agentAffixes, h] <;> rfl

-- connects: Panini.Batch.B047 | Panini.Batch.B048 | select_context | Both kinds of -vara are invariant under changes within the admitted characteristic readings and vanish outside them.
theorem select_context (c : Context) (vedic : Bool) (b : B048.Base) :
    select c vedic b =
      if B048.characteristicAgent c then select reference false b else [] := by
  unfold select
  rw [kvarap_context c, agent_context c]
  cases B048.characteristicAgent c <;> rfl

inductive Entry where
  | i | nash | ji | sr | gam
  | stha | ish | bhas | pis | vikas | yaya
  deriving DecidableEq, Repr

def Entry.base : Entry → B048.Base
  | .i => {root := "i"}
  | .nash => {root := "naś"}
  | .ji => {root := "ji"}
  | .sr => {root := "sṛ"}
  | .gam => {root := "gam"}
  | .stha => {root := "sthā"}
  | .ish => {root := "īś"}
  | .bhas => {root := "bhās"}
  | .pis => {root := "pis"}
  | .vikas => {root := "kas", prior := "vi"}
  | .yaya => {root := "yā", yang := true}

def Entry.kind : Entry → Kind
  | .i | .nash | .ji | .sr | .gam => .kvarap
  | _ => .varac

def Entry.earlyBase (e : Entry) : B046.Base :=
  {root := e.base.root, pre := if e = .vikas then [.vi] else [],
   form := if e.base.yang then .yan else .simple}


-- coverage: 3.2.163 | entry_selection | The simple i, naś, ji and sṛ bases choose only kvarap among the two suffixes.
-- coverage: 3.2.164 | entry_selection | Gam belongs to the same technical class in this two-suffix query.
-- coverage: 3.2.175 | entry_selection | The five selected simple lexical bases, including vi plus kas, choose varac.
-- coverage: 3.2.176 | entry_selection | The intensive of yā joins the varac group.
-- connects: Panini.Batch.B046 | Panini.Batch.B048 | entry_selection | The earlier general agent context predicts exactly when a specialized -vara history is available on the eleven bases.
theorem entry_selection (c : Context) (vedic : Bool) (e : Entry) :
    select c vedic e.base =
      if B046.Affix.trn ∈ early c vedic e.earlyBase then [e.kind] else [] := by
  obtain ⟨h, g⟩ := shared_scope c vedic e.earlyBase
  rw [g] at h
  rw [select_context]
  have active : select reference false e.base = [e.kind] := by cases e <;> decide +kernel
  by_cases yes : B048.characteristicAgent c = true
  · rw [if_pos yes, if_pos (h.mpr yes), active]
  · rw [if_neg yes, if_neg (mt h.mp yes)]

/-! ## Reconstruct the affixes and check their boundary effects -/

def taught : Kind → List B008.Phone
  | .kvarap =>
    [.c (.stop .velar .voiceless), .c .v, B008.oral .a, .c .r, B008.oral .a,
      .c (.stop .labial .voiceless)]
  | .varac => [.c .v, B008.oral .a, .c .r, B008.oral .a, .c (.stop .palatal .voiceless)]

def translate? : B008.Phone → Option Sound
  | .c (.stop .velar .voiceless) => some .k
  | .c (.stop .labial .voiceless) => some .p
  | .c (.stop .palatal .voiceless) => some .c
  | .c .v => some .v
  | .c .r => some .r
  | .v .a _ false => some .a
  | _ => none

def parsed? (k : Kind) : Option B126.Affix := do
  let pieces := B008.analyse (.affix false false) (taught k)
  let markers ← (pieces.flatMap B008.Piece.lost).mapM translate?
  let body ← (pieces.flatMap B008.Piece.overt).mapM translate?
  return ⟨.krt, markers, body.map B126.Phone.p⟩

def vara : B126.Form := [.p .v, .p .a, .p .r, .p .a]

def Kind.markers : Kind → List Sound
  | .kvarap => [.k, .p]
  | .varac => [.c]

-- coverage: 1.3.3 | parsed_eq | The two original final consonants p and c are distinct markers.
-- coverage: 1.3.8 | parsed_eq | Kvarap loses initial k under the non-taddhita analysis.
-- coverage: 1.3.9 | parsed_eq | Both derivations leave the same vara after marker loss.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | parsed_eq | Marker loss preserves the two different technical descriptions for the augment test.
theorem parsed_eq (k : Kind) : parsed? k = some ⟨.krt, k.markers, vara⟩ := by
  cases k <;> decide

-- coverage: 6.1.71 | boundary_iff | Of these two homophonous suffixes only kvarap gives tuk, and exactly when the current final phone is short.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | boundary_iff | A marker erased from the pronounced suffix still controls the preceding root.
theorem boundary_iff {k : Kind} {a : B126.Affix} (ha : parsed? k = some a)
    (pre : B126.Form) (x : B126.Phone) :
    B126.beforeKrt pre x a = pre ++ [x, .p .t] ↔ x.short = true ∧ k = .kvarap := by
  rw [parsed_eq] at ha
  cases ha
  rw [B126.krt_tuk_iff]
  cases k <;> simp [Kind.markers]

def Entry.slp : Entry → String
  | .i => "i" | .nash => "naS" | .ji => "ji" | .sr => "sf" | .gam => "gam"
  | .stha => "sTA" | .ish => "IS" | .bhas => "BAs" | .pis => "pis"
  | .vikas => "kas" | .yaya => "yA"

theorem lexical_keys (e : Entry) : Phonemes.slpToIAST? e.slp = some e.base.root := by
  cases e <;> decide +kernel

/-- Input to the final shortness test. B047's i → e operation handles
the upadhā of pis locally by setting aside s. The intensive base is
supplied after reduplication and losses. -/
def prepare (e : Entry) : String :=
  match e with
  | .gam => B047.clip e.slp
  | .pis => B047.grade (B047.clip e.slp) false ++ "s"
  | .yaya => e.slp ++ e.slp
  | _ => e.base.prior ++ e.slp

def left? (e : Entry) (a : B126.Affix) : Option B126.Form := do
  let ps ← Phonemes.readSLP? (prepare e)
  match (ps.map Phonemes.to126).reverse with
  | [] => none
  | x :: xs => return B126.beforeKrt xs.reverse x a

def spell (xs : B126.Form) : String := Nasal.spell (xs.map Phonemes.from126)

def slot (e : Entry) : Kind → List String
  | .kvarap => [B047.residue .kvarap]
  | .varac => B165.slot {form := e.slp, preverb := e.base.prior} .varac

-- coverage: 7.2.8 | slot_agrees | The vaŚ-initial varac receives no intervening iṭ and its residue coincides with the local kvarap residue.
-- connects: Panini.Batch.B047 | Panini.Batch.B165 | slot_agrees | Agreement on the visible suffix across distinct technical histories.
theorem slot_agrees (e : Entry) (k : Kind) : slot e k = [spell vara] := by cases k <;> rfl

/-- This checks the marker-based rendering against the independently
specified suffix slot. The caller controls lexical licensing. -/
def render? (e : Entry) (k : Kind) : Option String := do
  let aff ← parsed? k
  let left ← left? e aff
  guard (spell aff.body ∈ slot e k)
  return spell (left ++ aff.body)

def Entry.stem : Entry → String
  | .i => "itvara" | .nash => "naśvara" | .ji => "jitvara" | .sr => "sṛtvara"
  | .gam => "gatvara" | .stha => "sthāvara" | .ish => "īśvara" | .bhas => "bhāsvara"
  | .pis => "pesvara" | .vikas => "vikasvara" | .yaya => "yāyāvara"

-- connects: Panini.Batch.B126 | Panini.Grammar.Phonemes | stem_eq | Each boundary is computed in the shortness-test alphabet and converted back to the expected IAST stem.
theorem stem_eq (e : Entry) : render? e e.kind = some e.stem := by
  cases e <;> decide +kernel

-- coverage: 3.2.164 | kvarap_agrees | Clipping the nasal of gam before the short-vowel test reproduces gatvara.
-- connects: Panini.Batch.B047 | Panini.Batch.B126 | kvarap_agrees | The legacy left-side calculation and the independently computed marker-mediated augment give the same five stems.
theorem kvarap_agrees (e : Entry) (h : e.kind = .kvarap) :
    render? e e.kind = B047.derive B047.usual (projected e.base) .kvarap := by
  rw [stem_eq]
  cases e <;> first | contradiction | decide +kernel

/-! ## Following the history through a feminine suffix

We compute only the ordinary feminine test on this adjective or agent
stem, assuming bha when ī follows. For instance the Bālamanoramā on
3.2.175 distinguishes the spouse reading of īśvarī. That separate
reading with ṅīṣ is outside this derivation. The two feminine suffixes
enter their junctions with their post-marker vowels supplied.
-/

def Kind.name : Kind → String
  | .kvarap => "kvarap"
  | .varac => "varac"

def route (s : String) (k : Kind) : B064.Route :=
  B064.aChoice false .general .ordinary {stem := s, suffixName := k.name}

/-- Work in SLP1. Input includes the last a. -/
def extend? (xs : List Char) : B064.Route → Option String
  | .ngip => Phonemes.slpToIAST? (String.mk (B158.aiEdit .feminineI xs ++ ['I']))
  | .tap =>
    match xs.reverse with
    | 'a' :: pre => Phonemes.slpToIAST? (String.mk (B128.homogeneous pre.reverse .a .short .a .long []))
    | _ => none
  | _ => none

-- coverage: 6.4.148 | feminine_junction | The final short a is deleted before feminine ī in the ordinary bha domain.
-- coverage: 6.1.101 | feminine_junction | The ṭāp branch coalesces the boundary a and ā to long ā.
-- connects: Panini.Batch.B158 | Panini.Batch.B128 | feminine_junction | On one short-a input the feminine suffix route selects between two different boundary operations.
theorem feminine_junction (pre : List Char) :
    extend? (pre ++ ['a']) .ngip = Phonemes.slpToIAST? (String.mk (pre ++ ['I'])) ∧
    extend? (pre ++ ['a']) .tap = Phonemes.slpToIAST? (String.mk (pre ++ ['A'])) := by
  have h := (B158.ai_loss pre 'a' (by decide) .other).2.1
  simp [extend?, h, B128.homogeneous, B128.vocalic]

structure Result where
  kind : Kind
  stem : String
  feminine : B064.Route
  extended : String
  deriving DecidableEq, Repr

def finish? (e : Entry) (k : Kind) : Option Result := do
  let stem ← render? e k
  let aff ← parsed? k
  let left ← left? e aff
  let chars := Phonemes.slp ((left ++ aff.body).map Phonemes.from126)
  let r := route stem k
  let ext ← extend? chars.data r
  return ⟨k, stem, r, ext⟩

def derive (c : Context) (vedic : Bool) (e : Entry) : List Result :=
  (select c vedic e.base).filterMap (finish? e)

def Entry.expected (e : Entry) : Result :=
  match e.kind with
  | .kvarap => ⟨.kvarap, e.stem, .ngip, B047.clip e.stem ++ "ī"⟩
  | .varac => ⟨.varac, e.stem, .tap, B047.clip e.stem ++ "ā"⟩

-- coverage: 4.1.4 | finish_eq | The ordinary short-a default gives ṭāp on the varac side within the local test.
-- coverage: 4.1.15 | finish_eq | All five kvarap derivatives retain the named-suffix trigger for ṅīp.
-- connects: Panini.Batch.B064 | Panini.Batch.B126 | finish_eq | Distinct suffix identities survive both their shared residue and the boundary calculation through feminine selection.
-- connects: Panini.Batch.B064 | Panini.Batch.B158 | finish_eq | The inherited kvarap identity selects the route that removes a before feminine ī.
theorem finish_eq (e : Entry) : finish? e e.kind = some e.expected := by
  cases e <;> decide +kernel

-- connects: Panini.Batch.B048 | Panini.Batch.B064 | derive_eq | The semantic scope of the agent affixes governs the whole output, including its downstream feminine suffix.
theorem derive_eq (c : Context) (vedic : Bool) (e : Entry) :
    derive c vedic e = if B048.characteristicAgent c then [e.expected] else [] := by
  rw [derive, entry_selection]
  obtain ⟨h,g⟩ := shared_scope c vedic e.earlyBase
  rw [g] at h
  by_cases yes : B048.characteristicAgent c = true
  · rw [if_pos (h.mpr yes), if_pos yes, List.filterMap_cons, finish_eq]
    rfl
  · rw [if_neg (mt h.mp yes), if_neg yes]
    rfl

/-- A restricted observation hides the root itself. We give
the listener both the suffix body and the presence of the augment. -/
def boundaryView (e : Entry) : Option (String × Bool) := do
  let a ← parsed? e.kind
  let left ← left? e a
  return (spell a.body, decide ((prepare e).length < left.length))

/-- Even the absence of tuk together with the audible suffix cannot
replace history. Naś and īś are both consonant-final. -/
theorem history_needed :
    ¬ ∃ guess : Option (String × Bool) → B064.Route, ∀ e,
      (derive reference false e).map Result.feminine = [guess (boundaryView e)] := by
  rintro ⟨guess,h⟩
  have same : boundaryView .nash = boundaryView .ish := by decide +kernel
  have a := h .nash
  have b := h .ish
  rw [same] at a
  rw [derive_eq] at a b
  have impossible := a.trans b.symm
  exact (by decide : [B064.Route.ngip] ≠ [.tap]) impossible

/-! ## Inverse over the selected lexicon -/

def entries : List Entry :=
  [.i, .nash, .ji, .sr, .gam, .stha, .ish, .bhas, .pis, .vikas, .yaya]

def matchesForm (s : String) (r : Result) : Bool := s == r.stem || s == r.extended

/-- A single reference context suffices to build the whole index.
Any actual reading is checked separately by the equivalence below. -/
def analyze (s : String) : List Entry :=
  entries.filter fun e => (derive reference false e).any (matchesForm s)

private theorem analyze_eq (s : String) :
    analyze s = entries.filter fun e => matchesForm s e.expected := by
  simp [analyze, derive_eq, reference, B048.characteristicAgent]

theorem analyze_iff (s : String) (e : Entry) (c : Context) (vedic : Bool) :
    (∃ r ∈ derive c vedic e, s = r.stem ∨ s = r.extended) ↔
    B048.characteristicAgent c = true ∧ e ∈ analyze s := by
  have hel : e ∈ entries := by cases e <;> decide
  rw [derive_eq, analyze_eq]
  cases B048.characteristicAgent c <;> simp [hel, matchesForm]

/-- Giving the root portion as well as the ending repairs the loss
in history_needed on this lexicon, without specifying which of the
two stem forms the listener heard. -/
theorem analyze_exact (e : Entry) :
    analyze e.expected.stem = [e] ∧ analyze e.expected.extended = [e] := by
  rw [analyze_eq, analyze_eq]
  cases e <;> decide +kernel

theorem recover_entry {c : Context} {vedic : Bool} {e : Entry} {r : Result}
    (h : r ∈ derive c vedic e) :
    analyze r.stem = [e] ∧ analyze r.extended = [e] := by
  rw [derive_eq] at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact analyze_exact e
  · contradiction

/-- A complete stem identifies the lexical source here, but observing
either stem does not select between habit, duty and skill. -/
theorem context_iff (c d : Context) (v w : Bool) (e : Entry) :
    derive c v e = derive d w e ↔ B048.characteristicAgent c = B048.characteristicAgent d := by
  rw [derive_eq, derive_eq]
  cases B048.characteristicAgent c <;> cases B048.characteristicAgent d <;> simp

theorem agent_examples :
    derive reference false .gam = [⟨.kvarap, "gatvara", .ngip, "gatvarī"⟩] ∧
    derive ⟨.present, .agent, .proficiency⟩ false .nash =
      [⟨.kvarap, "naśvara", .ngip, "naśvarī"⟩] ∧
    derive ⟨.present, .agent, .characteristic⟩ false .stha =
      [⟨.varac, "sthāvara", .tap, "sthāvarā"⟩] ∧
    derive reference false .bhas = [⟨.varac, "bhāsvara", .tap, "bhāsvarā"⟩] := by
  simp only [derive_eq]
  decide +kernel

/-- A successful -vara query does not remove proposals from other
families. The independent bhāsura and kvip tests remain positive. -/
theorem bhas_overlap :
    B047.derive (middle reference false) (projected Entry.bhas.base) .ghurac = some "bhāsura" ∧
    B048.Affix.kvip ∈ B048.agentAffixes reference Entry.bhas.base ∧
    select reference false Entry.bhas.base = [.varac] := by decide +kernel

theorem rejection_examples :
    derive ⟨.present, .agent, .occasion⟩ false .gam = [] ∧
    derive ⟨.present, .patient, .habit⟩ true .stha = [] ∧
    derive ⟨.past, .agent, .habit⟩ false .yaya = [] ∧
    select reference false {root := "yā"} = [] ∧
    select reference false {root := "sthā", yang := true} = [] ∧
    select reference false {root := "ju"} = [] ∧
    analyze "gamvara" = [] ∧ analyze "naśtvara" = [] ∧ analyze "itvarā" = [] := by
  simp only [derive_eq, analyze_eq]
  decide +kernel

end Panini.Derivation.AgentNoun
