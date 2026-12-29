import Panini.Grammar.Scheduler
import Panini.Grammar.Phonemes
import Panini.Batch.B151
import Panini.Batch.B154
import Panini.Batch.B162
import Panini.Batch.B164
import Panini.Batch.B176
import Panini.Batch.B197

/-!
# One designation per branch and a test of competing priorities

Three distinctions matter here. An optional designation offers alternatives
within one rule. Ghi is evaluated in the residue after a nadī branch has
been passed over. Finally, two operations on *different* operands can
change which designation and which ending are subsequently available.

The Kāśikā on 1.4.1–9 treats 1.4.2 as a rule for conflicts of equal
strength and excludes ordinary exceptions from that test. We explicitly
compare raw serial order, target side and local blocking. No unrestricted
use of raw serial order is attributed to the traditional account.
The right-side experiment concerns only a stem and its adjacent ending.
On a single operand the side alone cannot order two proposals. It is not
a reconstruction of the rest of Rajpopat's conflict-resolution theory.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.2.htm
* R. Rajpopat, The Evolution of Conflict-Resolution Tools in the Pāṇinian
  Tradition, esp. pp. 44–46, on 7.1.54 versus 7.1.97.
  https://edizionicafoscari.unive.it/media/pdf/article/bhasha/2023/1/art-10.30687-bhasha-2785-5953-2023-01-002_IGAwo6K.pdf#page=14
* https://www.repository.cam.ac.uk/items/50535a1c-f264-40bd-9198-08693d3ac325
-/

namespace Panini.Derivation.DesignationConflict

open Batch Grammar Integration Catalog
open B013 (Nominal Setting Sup Declension Force)
open Scheduler (Candidate Policy resolve)

/-! ## Compiling the two designation stages

The result of a proposal is its force in the current stage. No proposal
means the designation is unavailable. All proposals concern the same
nominal operand. Within these nested exceptions only, resolving by catalog
order is checked against B013's independent predicates. -/

inductive Provision where
  | longFem | exclude | beforeAm | beforeNgit | shortRest | simplePati | vedicPati
  deriving DecidableEq, Repr

def Provision.ref (r : Provision) : Ref :=
  ⟨1, 4, match r with
    | .longFem => 3 | .exclude => 4 | .beforeAm => 5 | .beforeNgit => 6
    | .shortRest => 7 | .simplePati => 8 | .vedicPati => 9⟩

def Provision.force : Provision → Force
  | .longFem | .shortRest => .obligatory
  | .exclude | .simplePati => .blocked
  | .beforeAm | .beforeNgit | .vedicPati => .optional

def Provision.proposal (r : Provision) : Candidate Force :=
  ⟨r.ref, by cases r <;> decide, 0, r.force, none⟩

def nadiRules (n : Nominal) (s : Sup) : List Provision :=
  match B013.iuFinal n.head with
  | .long =>
    if n.gender = .fixedFem then
      [.longFem] ++
        (if n.iyuv = true ∧ n.head ≠ "strī" then
          [.exclude] ++
            (if s = .genPl then [.beforeAm] else []) ++
            (if s.ngit then [.beforeNgit] else [])
         else [])
    else []
  | .short => if n.gender ≠ .other ∧ s.ngit then [.beforeNgit] else []
  | .other => []

def ghiRules (n : Nominal) (c : Setting) : List Provision :=
  if B013.iuFinal n.head = .short ∧ n.head ≠ "sakhi" then
    [.shortRest] ++
      (if n.head = "pati" ∧ n.preceding = [] then
         [.simplePati] ++ (if c.vedic ∧ c.governsGenitive then [.vedicPati] else [])
       else [])
  else []

def strengths (p : Policy) (ps : List Provision) : List Force :=
  if ps.isEmpty then [.blocked] else resolve p (ps.map Provision.proposal)

-- coverage: 1.4.3 | nadi_exact | The long feminine proposal is restricted to inherent feminine gender and the ī or ū ending.
-- coverage: 1.4.4 | nadi_exact | The iyaṅ/uvaṅ exclusion overrides the ordinary proposal, with the specified exception for strī.
-- coverage: 1.4.5 | nadi_exact | The optional ām provision outranks the exclusion on an eligible long feminine.
-- coverage: 1.4.6 | nadi_exact | The four ṅit singulars reopen excluded long feminines and license short feminine alternatives.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B013 | nadi_exact | Compute the nadī force by resolving the actual overlapping catalog entries.
theorem nadi_exact (n : Nominal) (s : Sup) :
    strengths .later (nadiRules n s) = [B013.nadi n s] := by
  unfold nadiRules B013.nadi
  cases B013.iuFinal n.head
  · simp only
    split <;> rfl
  · by_cases fem : n.gender = .fixedFem
    · by_cases exc : n.iyuv = true ∧ n.head ≠ "strī"
      · simp only [fem, exc, not_true_eq_false, if_true, if_false, ne_eq]
        cases s <;> rfl
      · simp only [fem, exc, ne_eq, not_true_eq_false, if_false, if_true]
        rfl
    · simp only [fem, ne_eq, not_false_eq_true, if_false, if_true]
      rfl
  · rfl

-- coverage: 1.4.7 | ghi_exact | A short i/u host other than sakhi receives the regular residual proposal.
-- coverage: 1.4.8 | ghi_exact | The restriction on simple pati preempts the regular proposal and leaves final pati in a compound unaffected.
-- coverage: 1.4.9 | ghi_exact | Only the two Vedic and genitive conditions together reopen simple pati.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B013 | ghi_exact | The ordered prohibitions and licences return a unique residual force for every supplied analysis.
theorem ghi_exact (n : Nominal) (c : Setting) :
    strengths .later (ghiRules n c) = [B013.residualGhi n c] := by
  unfold ghiRules B013.residualGhi
  by_cases h : B013.iuFinal n.head = .short ∧ n.head ≠ "sakhi"
  · have ok : ¬ (B013.iuFinal n.head ≠ .short ∨ n.head = "sakhi") := by simp [h.1, h.2]
    rw [if_pos h, if_neg ok]
    split
    · split <;> rfl
    · rfl
  · have bad : B013.iuFinal n.head ≠ .short ∨ n.head = "sakhi" := by
      by_cases eq : B013.iuFinal n.head = .short
      · exact .inr (by simpa [eq] using h)
      · exact .inl eq
    rw [if_neg h, if_pos bad]
    rfl

def classify (n : Nominal) (s : Sup) (c : Setting := {}) : List Declension :=
  let residue := (strengths .later (ghiRules n c)).flatMap fun f =>
    B013.branch f .ghi [.neither]
  (strengths .later (nadiRules n s)).flatMap fun f =>
    B013.branch f .nadi residue

-- coverage: 1.4.1 | designation_exact | Each branch has at most one of nadī and ghi. Offering both readings does not combine the designations in a single derivation.
theorem designation_exact (n : Nominal) (s : Sup) (c : Setting) :
    classify n s c = B013.alternatives n s c := by
  simp [classify, ghi_exact, nadi_exact, B013.alternatives]

theorem residual_iff (n : Nominal) (s : Sup) (c : Setting) :
    .ghi ∈ classify n s c ↔
      B013.nadi n s ≠ .obligatory ∧ B013.residualGhi n c ≠ .blocked := by
  rw [designation_exact, B013.alternatives]
  cases B013.nadi n s <;> cases B013.residualGhi n c <;> decide

/-- Overlaps on one nominal target. A score that tests only the target side
gives all these same-side candidates equal scores. These are unresolved
forces, *not* additional sanctioned declensions. -/
def bhru : Nominal := {head := "bhrū", gender := .fixedFem, iyuv := true}

theorem side_alone :
    strengths .strength (nadiRules bhru .genPl) = [.obligatory, .blocked, .optional] ∧
    strengths .later (nadiRules bhru .genPl) = [.optional] ∧
    strengths .strength (ghiRules (B013.pati []) {}) = [.obligatory, .blocked] ∧
    strengths .later (ghiRules (B013.pati []) {}) = [.blocked] := by decide

/-! ## Observable effects in the locative and dative

Only ordinary short i/u feminine stems outside the lexical exceptions
are sent to the first comparison. B176 orders the two analyses differently.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.119.htm
-/

def shortFem (base : String) (v : B176.IU) : Nominal :=
  {head := base ++ v.short, gender := .fixedFem}

def shortEdit (base : String) (v : B176.IU) : Declension → Option B176.Form
  | .nadi => some (B176.nadiForm base v.short .loc)
  | .ghi => some (B176.ghiForm base v .loc)
  | .neither => none

def locatives (base : String) (v : B176.IU) : Option (List String) :=
  ((classify (shortFem base v) .locSg).filterMap (shortEdit base v)).mapM B176.joinLocative

theorem short_choices (base : String) (v : B176.IU)
    (sak : base ++ v.short ≠ "sakhi") (pat : base ++ v.short ≠ "pati") :
    classify (shortFem base v) .locSg = [.nadi, .ghi] := by
  have hv : B013.iuFinal (base ++ v.short) = .short := by
    cases v <;> simp [B013.iuFinal, B176.IU.short, String.toList]
  rw [designation_exact]
  simp [B013.alternatives, B013.nadi, shortFem, hv, B013.residualGhi, sak, pat,
    B013.Sup.ngit, B013.branch]

-- coverage: 7.3.117 | short_locative | The nadī branch of a short feminine i/u has locative ām with āṭ while the ghi alternative gives au.
-- connects: Panini.Batch.B013 | Panini.Batch.B176 | short_locative | Independent designation and affix computations produce exactly the two locatives in reversed enumeration order.
theorem short_locative (base : String) (v : B176.IU)
    (sak : base ++ v.short ≠ "sakhi") (pat : base ++ v.short ≠ "pati") :
    locatives base v = (B176.locatives (.short base v .fem)).map List.reverse := by
  rw [locatives, short_choices _ _ sak pat]
  cases v <;> rfl

/-- An intentionally mistaken flattening. Letting the later ghi proposal
compete before the nadī option is exercised drops a legitimate locative. -/
def flatShort (base : String) (v : B176.IU) : Option (List String) :=
  let n := shortFem base v
  let rs := nadiRules n .locSg ++ ghiRules n {}
  let ds := resolve .later (rs.map fun r =>
    (⟨r.ref, r.proposal.checked, 0, if r = .shortRest then .ghi else .nadi,
      none⟩ : Candidate Declension))
  (ds.filterMap (shortEdit base v)).mapM B176.joinLocative

theorem flattened_loses_reading :
    flatShort "mat" .i = some ["matau"] ∧
    locatives "mat" .i = some ["matyām", "matau"] ∧
    flatShort "dhen" .u = some ["dhenau"] ∧
    locatives "dhen" .u = some ["dhenvām", "dhenau"] := by decide

/-- The last vowel in an edited pati stem is e with ghi and i without it.
In both cases the following dative begins with e. -/
def patiJoin (f : B176.Form) : Option String :=
  if f.ending ≠ "e" then none else do
    let x ← if f.last = "e" then some Sound.e else if f.last = "i" then some Sound.i else none
    let pre := (B126.beforeVowel (.p x)).map Phonemes.from126
    return f.base ++ Nasal.spell pre ++ f.ending

def patiDat (prior : List String) (c : Setting) : List (Option String) :=
  (classify (B013.pati prior) .datSg c).flatMap fun d =>
    let edits := match d with
      | .ghi => B176.oblique (.short (String.join prior ++ "pat") .i .masc) .dat
      | .neither => B176.oblique .pati .dat
      | .nadi => []
    edits.map patiJoin

-- coverage: 1.4.8 | compound_pati | The masculine compound-final pati receives ghi and actual guṇa in the dative for every supplied nonempty prior member list.
-- connects: Panini.Batch.B013 | Panini.Batch.B176 | compound_pati | Compound membership feeds the dative edit before unaltered preceding material is joined.
theorem compound_pati (prior : List String) (h : prior ≠ []) (c : Setting) :
    patiDat prior c = [some (String.join prior ++ "pat" ++ "ay" ++ "e")] := by
  cases prior with
  | nil => contradiction
  | cons x rest => rfl

-- coverage: 1.4.9 | two_datives | The two Vedic genitive-associated dative readings of simple pati are pataye and patye. Only patye otherwise.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | two_datives | The different final vowels feed ay and y respectively before the same dative e.
theorem two_datives (c : Setting) :
    patiDat [] c = if c.vedic ∧ c.governsGenitive then
      [some "pataye", some "patye"] else [some "patye"] := by
  obtain ⟨v, g⟩ := c
  cases v <;> cases g <;> decide

/-! ## Genitive plural, from designation through nuṭ

The following engine is used on the named stems below. They are ordinary
non-pronominal inputs, in classical speech. For the nominal iyaṅ/uvaṅ test,
check authorization before a hypothetical vowel, *before* nuṭ is selected.
On the actual bare ām branch we apply that test at the resulting junction.
For a prefixed n we lengthen and then test retroflexion in the single pada.
We do not infer the gender, root status or morphology of arbitrary words.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.97.htm
-/

abbrev Word := List Char

def nominal? (w : Word) (g : B013.Gender) : Option Nominal := do
  let name ← Phonemes.slpToIAST? (String.mk w)
  let last ← w.getLast?
  return {head := name, gender := g, iyuv := B154.authorized .nominal w.dropLast last 'A'}

def labels (w : Word) (g : B013.Gender) : List Declension :=
  (nominal? w g).toList.flatMap fun n => classify n .genPl

def divided (w : Word) (g : B013.Gender) : List (Word × Word) :=
  (labels w g).flatMap fun d =>
    let f : B162.Formation := if d = .nadi then .nadi else .basic
    B162.amStep .speech .genPlural .ordinary f w

def finish (pair : Word × Word) : List Word :=
  let (w, affix) := pair
  match affix with
  | 'n' :: rest =>
    (B151.noun .ordinary .nAm (String.mk w)).map fun s =>
      s.toList ++ B197.inPada s.toList :: rest
  | 'A' :: rest =>
    match w.getLast? with
    | some last => [B154.glide .nominal w.dropLast last 'A' rest]
    | none => []
  | _ => []

def genitives (w : Word) (g : B013.Gender) : List (Option String) :=
  ((divided w g).flatMap finish).map (fun out => Phonemes.slpToIAST? (String.mk out))

-- coverage: 1.4.4 | bhru_stri | Both hosts support the glide test but only strī keeps mandatory nadī in this comparison.
-- coverage: 1.4.5 | bhru_stri | The two genitive-plural analyses of bhrū yield both bhrūṇām and bhruvām.
-- coverage: 7.1.54 | bhru_stri | On long bhrū, the optional nadī label alone determines whether genitive ām takes nuṭ.
-- connects: Panini.Batch.B154 | Panini.Batch.B162 | bhru_stri | Only the branch without nuṭ exposes the vowel that actually licenses uvaṅ.
theorem bhru_stri :
    labels "BrU".toList .fixedFem = [.nadi, .neither] ∧
    divided "BrU".toList .fixedFem = [("BrU".toList, "nAm".toList), ("BrU".toList, B162.am)] ∧
    genitives "BrU".toList .fixedFem = [some "bhrūṇām", some "bhruvām"] ∧
    labels "strI".toList .fixedFem = [.nadi] ∧
    genitives "strI".toList .fixedFem = [some "strīṇām"] := by decide

/-! ## Kroṣṭu and a right-side operation

Consider masculine kroṣṭu before a sup ending. The onset for 7.1.97 is
initially that of the *unaugmented* ending. We calculate the competing
nuṭ proposal independently from the designation and B162. When comparing
blocking, reevaluate the other operation after the actual change, not the
identity branch of an optional transfer. The right priority uses only
the target operand. The blocking priority uses only loss of applicability.

The 7.1.97 commentary gives priority to nuṭ. Its genitive plural has
dental n. We compute the outcome of first allowing the stem transfer
as a counterfactual, including rechecking nuṭ on short ṛ and the subsequent
lengthening and ṣṭ versus ṝ environments for ṇatva. -/

inductive Move where
  | nut | transfer
  deriving DecidableEq, Repr

open Move

abbrev Weighting := Move → Nat

def genPl : B164.Slot := ⟨.gen, .pl⟩

def agent : Word := B164.replaceLast B164.krostu ['f']

structure Junction where
  stem : Word
  ending : Word
  deriving DecidableEq, Repr

/-- Only genitive plural needs the full suffix here. Elsewhere the
original onset suffices for the comparison. -/
def start (e : B164.Slot) : Junction :=
  ⟨B164.krostu, if e.v = .gen ∧ e.n = .pl then B162.am else [e.onset]⟩

def enabled (e : B164.Slot) (j : Junction) : Move → Bool
  | .nut =>
    decide (e.v = .gen ∧ e.n = .pl ∧ j.ending = B162.am ∧
      (j.stem, 'n' :: j.ending) ∈ divided j.stem .other)
  | .transfer =>
    decide (j.stem = B164.krostu) && e.instrumentalOn && j.ending.head?.any B164.vowel

def change (j : Junction) : Move → Junction
  | .nut => {j with ending := 'n' :: j.ending}
  | .transfer => {j with stem := B164.replaceLast j.stem ['f']}

def available (e : B164.Slot) : List Move := [nut, transfer].filter (enabled e (start e))

-- coverage: 7.1.97 | overlap_iff | Among all 24 masculine case and number slots, only genitive plural initially offers both nuṭ and the optional vowel-conditioned transfer.
-- connects: Panini.Batch.B162 | Panini.Batch.B164 | overlap_iff | Compute the initial conflict before the effective n-onset baked into B164's genitive-plural decision.
theorem overlap_iff (e : B164.Slot) :
    available e = [nut, transfer] ↔ e.v = .gen ∧ e.n = .pl := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

def blocks (e : B164.Slot) (x y : Move) : Bool :=
  let j := start e
  enabled e j x && enabled e j y && !enabled e (change j x) y

-- coverage: 1.4.7 | asymmetric | The transfer loses the original ghi designation but short ṛ still licenses nuṭ. Prefixing n removes the vowel condition of transfer.
theorem asymmetric :
    labels B164.krostu .other = [.ghi] ∧ labels agent .other = [.neither] ∧
    enabled genPl (change (start genPl) transfer) nut = true ∧
    enabled genPl (change (start genPl) nut) transfer = false ∧
    blocks genPl nut transfer = true ∧ blocks genPl transfer nut = false := by decide

def bySide : Weighting
  | .nut => 1
  | .transfer => 0

def byBlocking (e : B164.Slot) : Weighting
  | .nut => if blocks e nut transfer then 1 else 0
  | .transfer => if blocks e transfer nut then 1 else 0

def ballot (w : Weighting) : Move → Candidate Word
  | .nut => ⟨⟨7, 1, 54⟩, by decide, w nut, B164.krostu, none⟩
  | .transfer => ⟨⟨7, 1, 97⟩, by decide, w transfer, B164.krostu, some agent⟩

/-- All maximal proposals are retained in a tie. A winning optional
transfer includes the untransferred form first, matching B164. Strong
endings are handled independently by 7.1.95. -/
def stems (p : Policy) (w : Weighting) (e : B164.Slot) : List Word :=
  if e.strong && !e.address then [agent] else
    match available e with
    | [] => [B164.krostu]
    | [x] => (ballot w x).outputs
    | xs => resolve p (xs.map (ballot w))

theorem other_slots (p : Policy) (w : Weighting) (e : B164.Slot)
    (h : ¬(e.v = .gen ∧ e.n = .pl)) :
    stems p w e = B164.jackal .masc e := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> first | rfl | exact (h ⟨rfl, rfl⟩).elim

def key (p : Policy) (w : Weighting) (r : Move) := Scheduler.score p (ballot w r)

theorem paired (p : Policy) (w : Weighting) :
    stems p w genPl =
      if key p w transfer < key p w nut then [B164.krostu]
      else if key p w nut < key p w transfer then [B164.krostu, agent]
      else [B164.krostu, B164.krostu, agent] := by
  change resolve p [ballot w nut, ballot w transfer] = _
  simp only [key, resolve, Scheduler.winners, List.filter_cons, List.filter_nil,
    List.all_cons, List.all_nil, Bool.and_eq_true, decide_eq_true_eq, Nat.le_refl,
    true_and, and_true]
  repeat' split
  all_goals first | rfl | omega

-- coverage: 1.4.2 | agreement_iff | With the two explicit proposals and preserved optionality, agreement with the full B164 masculine table forces strict priority for nuṭ.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B164 | agreement_iff | Exactly one strict score comparison characterizes agreement across all slots of the independent kroṣṭu model.
theorem agreement_iff (p : Policy) (w : Weighting) :
    (∀ e, stems p w e = B164.jackal .masc e) ↔ key p w transfer < key p w nut := by
  constructor
  · intro h
    have eq := h genPl
    rw [paired] at eq
    change _ = [B164.krostu] at eq
    split at eq
    · assumption
    · split at eq <;> have imposs := congrArg List.length eq <;> simp at imposs
  · intro greater e
    by_cases h : e.v = .gen ∧ e.n = .pl
    · have he : e = genPl := by
        obtain ⟨v, n⟩ := e
        change v = .gen ∧ n = .pl at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      rw [he, paired, if_pos greater]
      rfl
    · exact other_slots _ _ _ h

def finalWords (p : Policy) (w : Weighting) : List (Option String) :=
  (stems p w genPl).flatMap fun base => genitives base .other

-- coverage: 6.4.3 | jackal_words | The two possible short vowels lengthen before nām. Only the counterfactual ṝ branch triggers ṇ at the selected locus.
-- connects: Panini.Batch.B151 | Panini.Batch.B197 | jackal_words | Lengthening feeds two different outcomes for the internal dental nasal after kroṣṭū and kroṣṭṝ.
theorem jackal_words :
    genitives B164.krostu .other = [some "kroṣṭūnām"] ∧
    genitives agent .other = [some "kroṣṭṝṇām"] := by decide

/-- Even without observing multiplicities, the extra form is diagnostic. -/
theorem extra_iff (p : Policy) (w : Weighting) :
    some "kroṣṭṝṇām" ∈ finalWords p w ↔ key p w nut ≤ key p w transfer := by
  rw [finalWords, paired]
  split
  · rename_i lt
    simp [jackal_words.1, Nat.not_le.mpr lt]
  · rename_i le
    split <;> simp [jackal_words.1, jackal_words.2, Nat.le_of_not_gt le]

theorem observations_iff (p : Policy) (w : Weighting) :
    finalWords p w = [some "kroṣṭūnām"] ↔
      ∀ e, stems p w e = B164.jackal .masc e := by
  constructor
  · intro h
    rw [agreement_iff, ← Nat.not_le, ← extra_iff, h]
    decide
  · intro h
    rw [finalWords, h genPl]
    change genitives B164.krostu .other ++ [] = _
    exact (List.append_nil _).trans jackal_words.1

/-- The two successful rankings agree pointwise on the paradigm, even
though their decision procedures use different information. -/
theorem policies (e : B164.Slot) :
    stems .strength bySide e = B164.jackal .masc e ∧
    stems .strength (byBlocking e) e = B164.jackal .masc e := by
  refine ⟨(agreement_iff _ _).mpr (by decide) e, ?_⟩
  by_cases h : e.v = .gen ∧ e.n = .pl
  · obtain ⟨v, n⟩ := e
    change v = .gen ∧ n = .pl at h
    rcases h with ⟨rfl, rfl⟩
    exact (agreement_iff .strength (byBlocking genPl)).mpr (by decide) _
  · exact other_slots _ _ _ h

-- coverage: 1.4.2 | separate_policies | Raw later order overgenerates on the optional transfer. Target side and blocking both retain just the attested genitive plural.
-- connects: Panini.Grammar.Scheduler | Panini.Batch.B162 | separate_policies | Compare catalog order with two independent reasons to prefer the suffix operation after actual nuṭ eligibility checks.
theorem separate_policies :
    finalWords .later bySide = [some "kroṣṭūnām", some "kroṣṭṝṇām"] ∧
    finalWords .strength bySide = [some "kroṣṭūnām"] ∧
    finalWords .strength (byBlocking genPl) = [some "kroṣṭūnām"] ∧
    finalWords .strength (fun _ => 0) =
      [some "kroṣṭūnām", some "kroṣṭūnām", some "kroṣṭṝṇām"] := by
  simp only [finalWords, paired]
  have serial : key .later bySide nut < key .later bySide transfer := by decide
  have side : key .strength bySide transfer < key .strength bySide nut := by decide
  have localBlock : key .strength (byBlocking genPl) transfer <
      key .strength (byBlocking genPl) nut := by decide
  have tie : key .strength (fun _ => 0) transfer = key .strength (fun _ => 0) nut := rfl
  simp [serial, Nat.not_lt.mpr (Nat.le_of_lt serial), side, localBlock, tie,
    jackal_words.1, jackal_words.2]

/-! ## How much do these observations identify?

Compare the genitive with the short-a benchmarks from Conflict. At bhyas
the stem is the target of both changes. At bhis all three operations
disable one another in that subsystem. The blocking test gives one point
for disabling every rival. For two rivals this reduces to the binary
comparison above. Ties are either retained or broken by later citation.

For comparison, measure narrowness only on the specified inputs, as in
Conflict.scopeFirst. This deliberately restricted test is sensitive to
what the sample includes. On all masculine kroṣṭu slots, nuṭ has a
properly smaller domain. This is not a global exception claim: 7.1.54
also has applications to numerous *other* stems. -/

def operand : Conflict.Priority
  | .replace => 1
  | _ => 0

def disableScore (s : Conflict.State) (r : Conflict.Rule) : Nat :=
  if (Conflict.candidates s).all fun q =>
      q == r || !(Conflict.enabled (Conflict.effect s r) q) then 1 else 0

theorem all_block (s : Conflict.State) (r : Conflict.Rule)
    (h : r ∈ Conflict.candidates s) : disableScore s r = 1 := by
  unfold disableScore
  apply if_pos
  rw [List.all_eq_true]
  intro q _
  have absent : q ∉ Conflict.candidates (Conflict.effect s r) := by
    rw [Conflict.terminal_after_one _ _ h]
    simp
  have listed : q ∈ Conflict.rules := by cases q <;> decide
  simp [Conflict.candidates, listed] at absent
  simp [absent]

def slots : List B164.Slot :=
  ([.nom, .acc, .ins, .dat, .abl, .gen, .loc, .voc] : List B164.Vibhakti).flatMap fun v =>
    ([.sg, .du, .pl] : List B164.Vacana).map (B164.Slot.mk v)

def narrower (x y : Move) : Bool :=
  (slots.all fun e => !(enabled e (start e) x) || enabled e (start e) y) &&
    (slots.any fun e => enabled e (start e) y && !(enabled e (start e) x))

def byScope : Weighting
  | .nut => if narrower nut transfer then 1 else 0
  | .transfer => if narrower transfer nut then 1 else 0

theorem sampled_scope (m : Move) :
    byScope m = bySide m ∧
    (∀ e, enabled e (start e) nut = true → enabled e (start e) transfer = true) ∧
    (∃ e, enabled e (start e) transfer = true ∧ enabled e (start e) nut = false) := by
  refine ⟨by cases m <;> decide, ?_, ⟨⟨.ins, .sg⟩, by decide⟩⟩
  rintro ⟨v, n⟩
  cases v <;> cases n <;> decide

/-- Columns refer to the *unique* local outcomes expected before bhyas,
before bhis, and on the genitive plural respectively. A tie is not a unique
prediction. Use independently computed weights at the respective inputs. -/
def tests (p : Policy) (score : Conflict.State → Conflict.Priority) (w : Weighting) :
    Bool × Bool × Bool :=
  let got (e : Conflict.Ending) :=
    let s := Conflict.start e
    Scheduler.schedule p (score s) s
  (decide (got .bhyas = [⟨.e, .bhyas⟩]),
   decide (got .bhis = [⟨.a, .ais⟩]),
   decide (stems p w genPl = B164.jackal .masc genPl))

-- coverage: 1.4.2 | comparison | Separate raw later, isolated side and blocking tests on three conflicts while exhibiting two indistinguishable successful hypotheses.
-- connects: Panini.Conflict | Panini.Batch.B164 | comparison | Adjacent stem and ending operations at bhis and bhyas impose different tests from the asymmetric genitive interaction.
theorem comparison :
    tests .later (fun _ => operand) bySide = (true, false, false) ∧
    tests .strength (fun _ => operand) bySide = (false, true, true) ∧
    tests .strengthThenLater disableScore (byBlocking genPl) = (true, false, true) ∧
    tests .strengthThenLater (fun _ => operand) bySide = (true, true, true) ∧
    tests .strengthThenLater (fun _ => Conflict.scopeFirst) byScope =
      (true, true, true) := by decide

/-- Even allowing every state of the earlier subsystem and every masculine
slot, the two successful models remain observationally equivalent here. -/
theorem still_indistinguishable (s : Conflict.State) (e : B164.Slot) :
    Scheduler.schedule .strengthThenLater operand s =
      Scheduler.schedule .strengthThenLater Conflict.scopeFirst s ∧
    stems .strengthThenLater bySide e = stems .strengthThenLater byScope e := by
  constructor
  · rw [Scheduler.schedule_exact, Scheduler.schedule_exact]
    apply Conflict.fitting_agree <;> rw [Conflict.priority_iff] <;> decide
  · rw [show byScope = bySide from funext (fun m => (sampled_scope m).1)]

end Panini.Derivation.DesignationConflict
