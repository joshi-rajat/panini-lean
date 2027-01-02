import Panini.Certified.CompoundClass
import Panini.Certified.CompoundScope
import Panini.Certified.CaseCompounds

/-!
# Which two-word analyses survive at compound entry?

This is a search for all the local justifications of a proposed reading.
The indices in the result are zero-based positions in 2.1, as in
`CompoundScope.Position.one`. Two temporal rules can justify one result.
The fixed grants give no free reading of *their own*. We impose no
priority between independent grants.

Use the Kāśikā readings and IAST keys of Certified.CompoundClass and
Certified.CompoundScope, in particular their notes on 2.1.2, 10, 17–18,
21, 26, 28–29 and 48. In 18 the reversed ṣaṣṭhī-tatpuruṣa retains
the heading of the genitive construction (2.2.8, as in Whole.Nested).
The other compound has the changed first stem. Check the two original
lexical entries for the restriction on further compounding, before
either reordering or replacement. A free result retains the original
supports. If they occur consecutively in that order after the given
prefix, we can also ask for the shared vocative accent domain.
A successful domain request does not turn the phrase into a compound.

Inputs supply analysed dependencies, semantic properties, case slots,
lexical readings of each whole member and any casting event. The one
unit index names the pair's reading for use alongside other terms in
the span. The dependency edge is still required, including in 2.1.10.
Accent requests presuppose distinct occurrences in the supplied span.
No surface spelling, case assignment, sentence order or pitch computation.
For a dvigu we use the separate co-predication interface of
Certified.CaseCompounds 2.1.51–52 and carry other designations forward
under 2.1.23. A numeral in a river construction alone cannot supply that
derivational history.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.47.htm
-/

namespace Panini.Whole.CompoundEntry
open Batch Certified
open B018 (Word)
open CompoundClass
open CompoundScope (Term Head)

structure Reading where
  referent : Nat := 0
  ground : Nat := 0
  focus : CompoundScope.Focus := .other
  finalAffix : Option String := none
  disparaging : Bool := false
  additional : List String := []

structure Input where
  a : Analysis
  left : Reading := {}
  right : Reading := {}
  unit : Nat := 0
  earlier : List Term := []
  addressed : Bool := false
  play : CompoundScope.Game := .other
  reference : Bool := false
  faces : List Bool := []
  cardinal : Option Nat := none
  prior : List Head := []

structure Proposal where
  form : Result
  marks : List Head := []
  domain : Option (List Word × Word) := none

def asTerm (w : Word) (r : Reading) (u : Nat) (fs : List Feature) : Term :=
  ⟨w,u,r.referent,r.ground,fs.contains .indeclinable⟩

def cast (x : Input) : CompoundScope.Cast :=
  let p : CompoundScope.Pair :=
    ⟨asTerm x.a.x x.left x.unit x.a.left, asTerm x.a.y x.right x.unit x.a.right⟩
  ⟨⟨p,.compound .avyayibhava p.members⟩,x.play,x.reference,x.faces,x.cardinal⟩

/-! ## Local alternatives, with all their sources -/

abbrev Index := Fin 72

def cite (i : Index) (test : Bool) : List Index := if test then [i] else []

private theorem cite_iff (n i : Index) (b : Bool) :
    n ∈ cite i b ↔ n = i ∧ b = true := by cases b <;> simp [cite]

def adverbial (q : Query) :=
  cite 13 (run .freeAv (landmark ["abhi","prati"] .facing) q) ++
  cite 14 (run .freeAv (landmark ["anu"] .proximity) q) ++
  cite 15 (run .freeAv (landmark ["anu"] .lengthwise) q) ++
  cite 18 (run .freeAv lineage q) ++
  cite 19 (run .freeAv collect q)

def dependent (q : Query) :=
  cite 24 (run .freeTat reflexive q) ++
  cite 26 (run .freeTat partly q) ++
  cite 27 (run .freeTat temporal q) ++
  cite 28 (run .freeTat whole q) ++
  cite 32 (run .freeTat hyperbole q) ++
  cite 33 (run .freeTat (food .anna .seasonFood) q) ++
  cite 34 (run .freeTat (food .bhaksya .mixIngredient) q) ++
  cite 36 (run .freeTat fear q)

def sources (x : Input) (r : Result) :=
  let q : Query := ⟨x.a,r⟩
  adverbial q ++ dependent q ++ cite 17 (site q) ++
  cite 20 (run .fixedAv riverName q) ++ cite 25 (run .fixedTat bed q) ++
  cite 9 (B018.linked x.a.links x.a.x x.a.y && CompoundScope.gaming (cast x) &&
    r == .joined .avyayibhava x.a.x x.a.y)

def Adverbial (a : Analysis) (n : Index) : Prop :=
  (n = 13 ∧ landmarkSpec (fun s => s = "abhi" ∨ s = "prati") .facing a) ∨
  (n = 14 ∧ landmarkSpec (· = "anu") .proximity a) ∨
  (n = 15 ∧ landmarkSpec (· = "anu") .lengthwise a) ∨
  (n = 18 ∧ lineageSpec a) ∨ (n = 19 ∧ collectSpec a)

def Dependent (a : Analysis) (n : Index) : Prop :=
  (n = 24 ∧ reflexiveSpec a) ∨ (n = 26 ∧ partlySpec a) ∨
  (n = 27 ∧ temporalSpec a) ∨ (n = 28 ∧ wholeSpec a) ∨
  (n = 32 ∧ hyperboleSpec a) ∨ (n = 33 ∧ seasonSpec a) ∨
  (n = 34 ∧ mixSpec a) ∨ (n = 36 ∧ fearSpec a)

def EitherForm (a : Analysis) (k : B019.Kind) (r : Result) :=
  r = .free a.x a.y ∨ r = .joined k a.x a.y

def Bank (a : Analysis) (r : Result) : Prop :=
  triplet a.y 5 ∧ ∃ e, ((a.x.stem = "pāra" ∧ e = "pāre") ∨
    (a.x.stem = "madhya" ∧ e = "madhye")) ∧
    (r = .free a.x a.y ∨ r = .joined .tatpurusa a.y a.x ∨
     r = .joined .avyayibhava {a.x with stem := e} a.y)

def Grounds (x : Input) (r : Result) (n : Index) : Prop :=
  supported x.a ∧
    ((Adverbial x.a n ∧ EitherForm x.a .avyayibhava r) ∨
     (Dependent x.a n ∧ EitherForm x.a .tatpurusa r) ∨
     (n = 17 ∧ Bank x.a r) ∨
     (n = 20 ∧ nameSpec x.a ∧ r = .joined .avyayibhava x.a.x x.a.y) ∨
     (n = 25 ∧ bedSpec x.a ∧ r = .joined .tatpurusa x.a.x x.a.y) ∨
     (n = 9 ∧ CompoundScope.gamingSpec (cast x) ∧
       r = .joined .avyayibhava x.a.x x.a.y))

private theorem group (n i : Index) (p : Pattern) (s : Analysis → Prop) (q : Query) :
    (n = i ∧ spec p s q) ↔
      (n = i ∧ s q.use) ∧ (supported q.use ∧ outcome p q) := by
  simp only [spec, and_assoc, and_left_comm, and_comm]

private theorem adverbial_iff (n : Index) (a : Analysis) (r : Result) :
    n ∈ adverbial ⟨a,r⟩ ↔ supported a ∧ Adverbial a n ∧ EitherForm a .avyayibhava r := by
  have h : outcome .freeAv ⟨a,r⟩ ↔ EitherForm a .avyayibhava r := by
    cases r <;> simp [outcome, EitherForm, and_assoc, and_left_comm, and_comm]
  simp only [adverbial, List.mem_append, cite_iff, exactFacing.iff_spec,
    exactProximity.iff_spec, exactExtent.iff_spec, exactLineage.iff_spec,
    exactCollect.iff_spec, group, ← or_and_right, h, Adverbial, or_assoc]
  exact and_left_comm

private theorem dependent_iff (n : Index) (a : Analysis) (r : Result) :
    n ∈ dependent ⟨a,r⟩ ↔ supported a ∧ Dependent a n ∧ EitherForm a .tatpurusa r := by
  have h : outcome .freeTat ⟨a,r⟩ ↔ EitherForm a .tatpurusa r := by
    cases r <;> simp [outcome, EitherForm, and_assoc, and_left_comm, and_comm]
  simp only [dependent, List.mem_append, cite_iff, exactReflexive.iff_spec,
    exactPartly.iff_spec, exactTemporal.iff_spec, exactThroughout.iff_spec,
    exactHyperbole.iff_spec, exactSeason.iff_spec, exactMixture.iff_spec, exactFear.iff_spec,
    group, ← or_and_right, h, Dependent, or_assoc]
  exact and_left_comm

private theorem play_iff (x : Input) :
    (B018.linked x.a.links x.a.x x.a.y && CompoundScope.gaming (cast x)) = true ↔
      supported x.a ∧ CompoundScope.gamingSpec (cast x) := by
  rw [Bool.and_eq_true, CompoundScope.exactGaming.iff_spec]
  have link : B018.linked x.a.links x.a.x x.a.y = true ↔
      x.a.x.token ≠ x.a.y.token ∧
      ((x.a.y.token,x.a.x.token) ∈ x.a.links ∨ (x.a.x.token,x.a.y.token) ∈ x.a.links) := by
    simp [B018.linked, or_comm]
  rw [link]
  constructor
  · rintro ⟨⟨hd,he⟩,hg⟩
    have ht := hg.2.2.2.2.2.2.2.2.1
    exact ⟨⟨hd,he,ht.2.2.1,ht.2.2.2⟩,hg⟩
  · exact fun ⟨h,g⟩ => ⟨⟨h.1,h.2.1⟩,g⟩

theorem sources_iff (x : Input) (r : Result) (n : Index) :
    n ∈ sources x r ↔ Grounds x r n := by
  have av : outcome .fixedAv ⟨x.a,r⟩ ↔ r = .joined .avyayibhava x.a.x x.a.y := by
    cases r <;> simp [outcome, and_assoc, and_left_comm, and_comm]
  have tat : outcome .fixedTat ⟨x.a,r⟩ ↔ r = .joined .tatpurusa x.a.x x.a.y := by
    cases r <;> simp [outcome, and_assoc, and_left_comm, and_comm]
  have bank : siteSpec ⟨x.a,r⟩ ↔ supported x.a ∧ Bank x.a r := Iff.rfl
  have move (i : Index) (P : Prop) :
      (n = i ∧ supported x.a ∧ P) ↔ supported x.a ∧ n = i ∧ P := and_left_comm
  have game (b : Bool) :
      (B018.linked x.a.links x.a.x x.a.y && CompoundScope.gaming (cast x) && b) = true ↔
      supported x.a ∧ CompoundScope.gamingSpec (cast x) ∧ b = true := by
    rw [Bool.and_eq_true, play_iff, and_assoc]
  simp only [sources, List.mem_append, adverbial_iff, dependent_iff, cite_iff,
    exactBank.iff_spec, bank, exactRiverName.iff_spec, exactReproach.iff_spec, spec,
    av, tat, game, beq_iff_eq, Grounds, or_assoc, move, ← and_or_left]

/-! ## Embedding and the two readings of the free result -/

def lexical (w : Word) (d : Reading) (h : Head) : CompoundScope.Lexical :=
  ⟨w.token,w.stem,d.focus,d.finalAffix,d.disparaging,d.additional,⟨w.token,w.stem,h,false⟩⟩

def closed (w : Word) (d : Reading) :=
  CompoundScope.standingCows (lexical w d .avyayibhava) ||
  CompoundScope.bowl (lexical w d .tatpurusa)

def Closed (w : Word) (d : Reading) : Prop :=
  ((w.stem ∈ CompoundScope.times ∧ d.focus = .time) ∨
   (w.stem ∈ CompoundScope.firstReadings ∧ d.focus = .firstMeaning) ∨
   (d.finalAffix = some "ic" ∧ d.focus = .reciprocal)) ∨
  (d.disparaging = true ∧ (w.stem ∈ CompoundScope.reproaches ∨ w.stem ∈ d.additional))

theorem closed_iff (w : Word) (d : Reading) : closed w d = true ↔ Closed w d := by
  simp [closed, CompoundScope.exactStanding.iff_spec, CompoundScope.exactBowl.iff_spec,
    CompoundScope.standingSpec, CompoundScope.bowlSpec, CompoundScope.fixedAs, lexical, Closed]

def OpenPair (x : Input) := ¬ Closed x.a.x x.left ∧ ¬ Closed x.a.y x.right

def accent (x : Input) (u v : Word) : Option (List Word × Word) → Bool
  | none => true
  | some d => CompoundScope.accentRun
      ⟨x.earlier,asTerm u x.left x.unit x.a.left,asTerm v x.right x.unit x.a.right,
        x.addressed,.accent,d⟩

def Domain (x : Input) (u v : Word) (d : Option (List Word × Word)) : Prop :=
  d = none ∨ (d = some (x.earlier.map Term.word ++ [u,v],v) ∧
    x.addressed = true ∧ triplet v 0 ∧ (∃ i, u.ending = .sup i) ∧
    .indeclinable ∉ x.a.left ∧
    ∀ t ∈ x.earlier, (∃ i, t.word.ending = .sup i) ∧ t.indeclinable = false ∧
      t.unitId = x.unit ∧ t.referent = x.left.referent ∧ t.ground ≠ x.left.ground)

private theorem accent_iff (x : Input) (u v : Word) (d : Option (List Word × Word)) :
    accent x u v d = true ↔ Domain x u v d := by
  cases d with
  | none => simp [accent,Domain]
  | some d =>
    rw [accent,CompoundScope.exactAddress.iff_spec]
    simp only [CompoundScope.Governs, Domain, asTerm, CompoundScope.Subanta, triplet,
      CompoundScope.HasCase, Option.some.injEq, reduceCtorEq, false_or, true_and,
      Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    simp only [and_assoc,and_comm,and_left_comm]

/-- At the bank, the origin of a *choice* and the rule governing the
reversed genitive constituent differ. -/
def tatOrigin (i : Index) : CompoundScope.Position :=
  if i = 17 then .two 7 else .one i

def mark (n : Index) (k : B019.Kind) (ws : List Word) (prior after : List Head) : Bool :=
  let q : CompoundScope.Attribution :=
    ⟨.one n,.combine ws,prior ++ [.samasa],ws,after⟩
  match k with
  | .avyayibhava => CompoundScope.annotate 5 22 .avyayibhava q
  | .tatpurusa => CompoundScope.annotate 22 95 .tatpurusa {q with source := tatOrigin n}
  | .dvigu => false

def Marked (n : Index) (k : B019.Kind) (prior after : List Head) : Prop :=
  match k with
  | .avyayibhava => (6 ≤ n.val + 1 ∧ n.val + 1 ≤ 21) ∧ after = prior ++ [.samasa,.avyayibhava]
  | .tatpurusa => (n = 17 ∨ 23 ≤ n.val + 1) ∧ after = prior ++ [.samasa,.tatpurusa]
  | .dvigu => False

private theorem mark_iff (n : Index) (k : B019.Kind) (ws : List Word) (prior after : List Head) :
    mark n k ws prior after = true ↔ Marked n k prior after := by
  have rev (h : Head) : after.reverse = h :: .samasa :: prior.reverse ↔
      after = prior ++ [.samasa,h] := by
    constructor
    · intro he
      simpa using congrArg List.reverse he
    · rintro rfl
      simp
  cases k with
  | avyayibhava =>
    simp [mark,CompoundScope.exactAvyaya.iff_spec,CompoundScope.avyayaScope,
      CompoundScope.Assigned,rev,Marked]
  | tatpurusa =>
    by_cases hn : n = 17
    · simp [mark,CompoundScope.exactTat.iff_spec,CompoundScope.tatScope,
        CompoundScope.Assigned,rev,Marked,tatOrigin,hn]
      exact fun _ => by decide
    · simp [mark,CompoundScope.exactTat.iff_spec,CompoundScope.tatScope,
        CompoundScope.Assigned,rev,Marked,tatOrigin,hn]
  | dvigu => simp [mark,Marked]

def survives (x : Input) (p : Proposal) (n : Index) : Bool :=
  match p.form with
  | .free u v => p.marks.isEmpty && accent x u v p.domain
  | .joined k u v =>
    !closed x.a.x x.left && !closed x.a.y x.right && p.domain.isNone &&
      mark n k [u,v] x.prior p.marks

def licenses (x : Input) (p : Proposal) : List Index :=
  (sources x p.form).filter (survives x p)

def Licensed (x : Input) (p : Proposal) (n : Index) : Prop :=
  Grounds x p.form n ∧
    match p.form with
    | .free u v => p.marks = [] ∧ Domain x u v p.domain
    | .joined k _ _ => OpenPair x ∧ p.domain = none ∧ Marked n k x.prior p.marks

-- connects: Panini.Certified.CompoundClass | Panini.Certified.CompoundScope | licenses_iff | Whole-member closure blocks embedding at either original slot, while a licensed free reading keeps the two words available for a vocative accent domain.
theorem licenses_iff (x : Input) (p : Proposal) (n : Index) :
    n ∈ licenses x p ↔ Licensed x p n := by
  rw [licenses, List.mem_filter, sources_iff, Licensed]
  apply and_congr_right'
  cases h : p.form <;> simp [survives, h, accent_iff, mark_iff, Bool.eq_false_iff, ne_eq, closed_iff, OpenPair, and_assoc]

/-- A lexical veto kills every joined option, including the two
different formations of 2.1.18. No source or class escapes it. -/
theorem veto (x : Input) (k : B019.Kind) (u v : Word) (ms : List Head)
    (h : Closed x.a.x x.left ∨ Closed x.a.y x.right) :
    licenses x ⟨.joined k u v,ms,none⟩ = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n hn
  have permitted : OpenPair x := ((licenses_iff _ _ _).mp hn).2.1
  exact h.elim permitted.1 permitted.2

/-- Precisely the free grants survive as separate unmarked supports,
even with a closed entry. The two fixed readings and the game vanish. -/
theorem phrase_iff (x : Input) (n : Index) :
    n ∈ licenses x ⟨.free x.a.x x.a.y,[],none⟩ ↔
    supported x.a ∧ (Adverbial x.a n ∨ Dependent x.a n ∨
      (n = 17 ∧ triplet x.a.y 5 ∧ (x.a.x.stem = "pāra" ∨ x.a.x.stem = "madhya"))) := by
  rw [licenses_iff]
  simp [Licensed,Grounds,EitherForm,Domain,Bank,exists_or]

/-! ## Independent collective dvigu test on the same two supports

Use the shared-object branch of 2.1.51 only for the aggregate reading.
Only the chosen joined order is queried here. The upstream test (52)
asks for its two projected labels. From that evidence, seed the dvigu
designation and test the entire, potentially much larger, set in 23.
No comparison of priority with the river grant is attempted.
-/

private def caseOf (w : Word) : B020.Case :=
  match (B018.nominalRow w).map Fin.val with
  | some 1 => .acc
  | some 2 => .ins
  | some 3 => .dat
  | some 4 => .abl
  | some 5 => .gen
  | some 6 => .loc
  | _ => .nom  -- non-nominals are separately rejected by related

def member (t : Term) (fs : List Feature) : CaseCompounds.Member :=
  { key := t.word.stem, unitId := t.unitId, object := t.referent, ground := t.ground
    vibhakti := caseOf t.word, senses := if fs.contains .numeral then [.numeral] else [] }

def aggregate (x : Input) : CaseCompounds.Designation :=
  let a := x.a
  let first := member (asTerm a.x x.left x.unit a.left) a.left
  let last := member (asTerm a.y x.right x.unit a.right) a.right
  let context : CaseCompounds.Context :=
    {purpose := if a.sense == .aggregate then .collective else .ordinary}
  ⟨.extension,⟨first,last,context,.tatpurusa .left .right⟩,[.tatpurusa,.dvigu]⟩

def CoPredicated (x : Input) :=
  x.left.referent = x.right.referent ∧ x.left.ground ≠ x.right.ground

private theorem aggregate_iff (x : Input) :
    CaseCompounds.classify (aggregate x) = true ↔
      CoPredicated x ∧ .numeral ∈ x.a.left ∧ x.a.sense = .aggregate := by
  rw [CaseCompounds.exactDvigu.iff_spec]
  simp [CaseCompounds.Dvigu,aggregate,CaseCompounds.Query.get]
  have h : (CaseCompounds.InFrame .shared
      (member (asTerm x.a.x x.left x.unit x.a.left) x.a.left)
      (member (asTerm x.a.y x.right x.unit x.a.right) x.a.right)) ↔ CoPredicated x := by
    simp [CaseCompounds.InFrame,member,asTerm,CoPredicated,eq_comm (a := x.right.referent)]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,_,hf,hn,hp⟩
    rw [h] at hf
    simp [member] at hn
    exact ⟨hf,hn,hp⟩
  · rintro ⟨hf,hn,hp⟩
    refine ⟨.left,.right,⟨rfl,rfl⟩,by decide,rfl,h.mpr hf,?_,?_⟩
    · simp [CaseCompounds.Query.get,member,hn]
    · simp [hp]

def counted (x : Input) (other : List String) (after : List Label) : Bool :=
  let old := other.map Label.other
  let prior := if CaseCompounds.classify (aggregate x) then .dvigu :: old else old
  related x.a && !closed x.a.x x.left && !closed x.a.y x.right && addClass ⟨prior,after⟩

def FullSet (other : List String) (after : List Label) :=
  ∀ k : Label, k ∈ after ↔ k = .tatpurusa ∨ k = .dvigu ∨ ∃ s ∈ other, k = .other s

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.CompoundClass | counted_iff | Derive the collective dvigu from actual shared predication and check that the tatpuruṣa extension preserves every distinct prior designation.
theorem counted_iff (x : Input) (other : List String) (after : List Label) :
    counted x other after = true ↔
      supported x.a ∧ OpenPair x ∧ CoPredicated x ∧ .numeral ∈ x.a.left ∧
        x.a.sense = .aggregate ∧ FullSet other after := by
  have ext : ∀ k : Label, k ∈ other.map Label.other ↔ ∃ s ∈ other, k = .other s := by
    intro k
    simp [eq_comm]
  by_cases h : CaseCompounds.classify (aggregate x) = true
  · have ⟨hc,hn,ha⟩ := (aggregate_iff _).mp h
    simp [counted, related_iff, Bool.eq_false_iff, ne_eq, closed_iff, OpenPair,
      exactDvigu.iff_spec, classSpec, h, hc, hn, ha, FullSet, ext, or_comm,
      or_left_comm, or_assoc, and_assoc]
  · have no := mt (aggregate_iff x).mpr h
    simp [counted, h, exactDvigu.iff_spec, classSpec]
    exact fun _ _ hc hn ha _ => no ⟨hc,hn,ha⟩

/-- Invert the numerical river grant. With the same words and
reading, precisely co-predication and the full label set remain to be
checked for the independently proposed collective dvigu. -/
theorem river_comparison (x : Input) (other : List String) (after : List Label)
    (h : 19 ∈ licenses x ⟨.joined .avyayibhava x.a.x x.a.y,
      x.prior ++ [.samasa,.avyayibhava],none⟩) :
    counted x other after = true ↔ CoPredicated x ∧ FullSet other after := by
  have hg := (licenses_iff _ _ _).mp h
  have ho : OpenPair x := hg.2.1
  have hs := hg.1.1
  have hc : collectSpec x.a := by
    have hf := hg.1.2
    simp [Adverbial,Dependent] at hf
    exact hf.1
  rw [counted_iff]
  simp [hs,ho,hc.1,hc.2.2]

/-! ## Examples

Keys, cases and readings follow the witnesses in the two local
certificates. Variations of temporal coverage, address, inner
lexical status and co-predication are controlled tests of the
interface, with no claim of attestation for the varied sentences.
-/

private def pair (a b : String) (i j : B018.Sup) : Analysis :=
  {x := ⟨1,a,.sup i⟩, y := ⟨2,b,.sup j⟩, links := [(2,1)]}

private def free (x : Input) : Proposal := {form := .free x.a.x x.a.y}

private def av (x : Input) : Proposal :=
  {form := .joined .avyayibhava x.a.x x.a.y, marks := x.prior ++ [.samasa,.avyayibhava]}

private def tat (x : Input) : Proposal :=
  {form := .joined .tatpurusa x.a.x x.a.y, marks := x.prior ++ [.samasa,.tatpurusa]}

private def bank : Input := {a := pair "pāra" "gaṅgā" 0 15}

example :
    licenses bank {av bank with
      form := .joined .avyayibhava {bank.a.x with stem := "pāre"} bank.a.y} = [17] ∧
    licenses bank {tat bank with form := .joined .tatpurusa bank.a.y bank.a.x} = [17] ∧
    licenses bank (free bank) = [17] ∧ licenses bank (tat bank) = [] ∧
    licenses bank (av bank) = [] := by decide +kernel

private def time (segments : List Bool) : Input :=
  {a := {pair "māsa" "pramita" 3 0 with
    left := [.time], lastForm := .kta, intervals := segments}}

example :
    licenses (time [true,true]) (tat (time [true,true])) = [27,28] ∧
    licenses (time [true,false]) (tat (time [true,false])) = [27] ∧
    licenses (time []) (free (time [])) = [27] := by decide +kernel

private def address : Input :=
  {a := pair "vṛka" "bhīta" 14 0, addressed := true}

example :
    licenses address {free address with
      domain := some ([address.a.x,address.a.y],address.a.y)} = [36] ∧
    licenses address {free address with
      domain := some ([address.a.x,address.a.y],address.a.x)} = [] ∧
    licenses address {tat address with
      domain := some ([address.a.x,address.a.y],address.a.y)} = [] := by decide +kernel

private def enclosed (derisive : Bool) : Input :=
  {a := pair "pātresamita" "bhaya" 12 0, left := {disparaging := derisive}}

example :
    licenses (enclosed true) (tat (enclosed true)) = [] ∧
    licenses (enclosed false) (tat (enclosed false)) = [36] ∧
    licenses (enclosed true) (free (enclosed true)) = [36] := by decide +kernel

private def sticks (sides : List Bool) : Input :=
  {a := {pair "dvi" "pari" 7 0 with left := [.numeral], right := [.indeclinable]},
   play := .sticks, faces := sides, cardinal := some 2, prior := [.other "old"]}

example :
    let x := sticks [true,false,true,false,false]
    licenses x (av x) = [9] ∧ licenses x (free x) = [] ∧
    licenses x {av x with marks := [.samasa,.avyayibhava]} = [] ∧
    licenses (sticks [true,true,true,true,true]) (av x) = [] := by decide +kernel

private def river : Input :=
  {a := {pair "sapta" "gaṅgā" 2 2 with
    left := [.numeral], right := [.river], sense := .aggregate},
   left := {ground := 1}, right := {ground := 2}}

example :
    licenses river (av river) = [19] ∧ licenses river (free river) = [19] ∧
    counted river ["samāsa"] [.dvigu,.other "samāsa",.tatpurusa] = true ∧
    counted river ["samāsa"] [.tatpurusa,.dvigu] = false ∧
    counted {river with right := river.left} [] [.tatpurusa,.dvigu] = false :=
  by decide +kernel

private def name : Input :=
  {a := {pair "unmatta" "gaṅgā" 0 0 with
    right := [.river], sense := .externalReferent, isName := true}}

private def bedUse : Input :=
  {a := {pair "khaṭvā" "ārūḍha" 3 0 with lastForm := .kta, sense := .reproach}}

example :
    licenses name (av name) = [20] ∧ licenses name (free name) = [] ∧
    licenses bedUse (tat bedUse) = [25] ∧ licenses bedUse (free bedUse) = [] ∧
    licenses {name with a := {name.a with links := []}} (av name) = [] := by decide +kernel

end Panini.Whole.CompoundEntry
