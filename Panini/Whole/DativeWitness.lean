import Panini.Derivation.DativeContrasts
import Panini.Whole.Cases
import Panini.Certified.VowelStrength
import Panini.Certified.Declension
import Panini.Certified.Sandhi

/-!
# From an affected part to its bearer and the instrumental singular

Kāśikā, 2.3.20, under yenāṅgavikāraḥ, second and third examples
*pādena khañjaḥ*, *pāṇinā kuṇṭhaḥ*. The final objection contrasts
*akṣi kāṇam asya*, where the defect is predicated of the eye itself.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/

DativeContrasts.linked_obliques agrees about pādena. Its case computation
can also be used for pāṇi, but its short-a inflector expressly excludes
this stem. We lift its single reading to a graph of alternative analyses,
then dispatch the SAME ṭā on the two masculine lexemes. A lexical analysis
is keyed by nominal ID, the attribution and its part/owner pairs must all
belong to a single edge. The part must differ from its bearer. We read
only an independent nominal identifying bodily impairment. This is not
the allocation or blessing construction.

Kāśikā under 1.4.7 (short i/u residue), 7.3.120 (nā, agninā, the
non-feminine condition), 7.1.12 (ṭā to ina after a), and 6.1.87
(a + i to e). For the identity of āṅ and ṭā see also the Laghu at
7.3.120, numbered 119 in the unsplit reckoning.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm

Only the dependent word is produced. Simple classical stems, cardinal
singular, no compound, accent or external junction. No claim to inflect
akṣi or the predicates. A rejected sign reading does not decide the case
under another analysis. The ambiguous target and mislinked examples
below are controlled predictions, not further quotations.
-/

namespace Panini.Whole.DativeWitness

open Batch Certified
open B063 (Case)
open CaseAssignment (Graph Related)
open CaseOptions (Evidence)
open Derivation.DativeContrasts (Frame Noun Reading rows_eq predict classify fits Outcome)

inductive Part where
  | foot | hand
  deriving DecidableEq, Repr

def Part.stem : Part → String
  | .foot => "pāda"
  | .hand => "pāṇi"

def Part.noun (l : Part) : Noun := ⟨l.stem,.masc⟩

abbrev Context := Graph Evidence

structure Input where
  signs : Context
  lexicon : List (Nat × Part)
  count : Nat

/-- The target is the nominal being analysed. An edge can point elsewhere.
A part/owner fact is relevant only if its first coordinate is that nominal. -/
def frame (t dest : Nat) : Frame := ⟨0,t,dest,[]⟩

def reading (t : Nat) (e : Evidence) (pair : Nat × Nat) : Reading :=
  .limb pair.2 e.bearer (pair.1 == t)

def onEdge (l : Part) (t dest : Nat) (e : Evidence) (pair : Nat × Nat) (c : Case) :=
  (Derivation.DativeContrasts.rows (frame t dest) l.noun (reading t e pair) .singular).contains c

theorem edge_iff (l : Part) (t dest : Nat) (e : Evidence) (pair : Nat × Nat) (c : Case) :
    onEdge l t dest e pair c = true ↔
      t = dest ∧ pair = (t,e.bearer) ∧ t ≠ e.bearer ∧ c = .instr := by
  obtain ⟨p,o⟩ := pair
  rw [onEdge,List.contains_iff_mem,rows_eq]
  by_cases a : t = dest
  · subst dest
    by_cases b : p = t <;> by_cases u : o = e.bearer <;> by_cases v : t = e.bearer <;>
      simp [predict,frame,reading,fits,classify,b,u,v,Outcome.cases]
  · simp [predict,frame,a,Outcome.cases]

def trial (g : Context) (l : Part) (c : Case) :=
  g.links.any fun ed =>
    ed.1.independent && ed.1.observed == .bodilyImpairment &&
      ed.1.alteredParts.any fun pair => onEdge l g.target ed.2 ed.1 pair c

def Identifies (g : Context) :=
  ∃ e, (e,g.target) ∈ g.links ∧ g.target ≠ e.bearer ∧ e.independent = true ∧
    e.observed = .bodilyImpairment ∧ (g.target,e.bearer) ∈ e.alteredParts

theorem trial_iff (g : Context) (l : Part) (c : Case) :
    trial g l c = true ↔ Identifies g ∧ c = .instr := by
  simp only [trial,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,edge_iff]
  constructor
  · rintro ⟨⟨e,d⟩,he,⟨hi,ho⟩,p,hp,hd,eq,hn,hc⟩
    change g.target = d at hd
    subst d
    subst p
    exact ⟨⟨e,he,hn,hi,ho,hp⟩,hc⟩
  · rintro ⟨⟨e,he,hn,hi,ho,hp⟩,hc⟩
    exact ⟨(e,g.target),he,⟨hi,ho⟩,(g.target,e.bearer),hp,rfl,rfl,hn,hc⟩

/-- The independent certificate presupposes real part/whole facts.
Remove self-links at the queried target to enforce that input convention
even when supplied an ill-formed pair (t,t). -/
def distinctBearers (g : Context) : Context :=
  ⟨g.target,g.links.filter fun ed => g.target != ed.1.bearer⟩

-- connects: Panini.Derivation.DativeContrasts | Panini.Certified.CaseOptions | graph_agreement | Expanding actual part and owner pairs into single limb readings agrees with the graph certificate on every canonical singular citation after excluding self-links.
theorem graph_agreement (g : Context) (l : Part) (c : Case) :
    trial g l c = CaseOptions.impairment (Cases.canonical (distinctBearers g) .sg c) := by
  rw [Bool.eq_iff_iff,trial_iff,CaseOptions.exactImpairment.iff_spec,
    CaseOptions.impairmentSpec,Cases.reads_iff]
  simp [Identifies,Related,Cases.canonical,distinctBearers,and_assoc]

def selectRow (g : Context) (l : Part) :=
  (Cases.allCases.filter (trial g l)).head?

theorem selected (g : Context) (l : Part) :
    selectRow g l = if trial g l .instr then some Case.instr else none := by
  have miss (c : Case) (h : c ≠ .instr) : trial g l c = false := by
    rw [← Bool.not_eq_true,trial_iff]
    simp [h]
  cases a : trial g l .instr <;>
    simp [selectRow,Cases.allCases,miss .nom (by decide),miss .acc (by decide),
      miss .dat (by decide),miss .abl (by decide),miss .gen (by decide),
      miss .loc (by decide),a]

structure Port where
  part : Part
  row : Case
  citation : String
  deriving DecidableEq, Repr

def affix (x : Input) (l : Part) : Option Port := do
  let c ← selectRow x.signs l
  let name := Nominal.notationOf (Nominal.recorded c .sg)
  guard (x.lexicon.contains (x.signs.target,l))
  guard (Nominal.acceptsNumber c x.count .sg)
  guard (Feminines.inflect ⟨.stem,l.stem,c,.sg,l.stem,name⟩)
  return ⟨l,c,name⟩

def Eligible (x : Input) (l : Part) :=
  Identifies x.signs ∧ (x.signs.target,l) ∈ x.lexicon ∧ x.count = 1

def attached (l : Part) : Port := ⟨l,.instr,"ṭā"⟩

-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | affix_iff | The selected case, counted singular and matching lexical token supply a live technical ending for either stem.
theorem affix_iff (x : Input) (l : Part) (p : Port) :
    affix x l = some p ↔ Eligible x l ∧ p = attached l := by
  have key : Nominal.notationOf (Nominal.recorded .instr .sg) = "ṭā" :=
    (Nominal.recitations .instr .sg).2.1
  have ok : Feminines.inflect ⟨.stem,l.stem,.instr,.sg,l.stem,"ṭā"⟩ = true :=
    (Feminines.exactSup.iff_spec _).mpr ⟨by simp [Feminines.Nominal],rfl⟩
  by_cases h : Identifies x.signs
  · have pass := (trial_iff x.signs l .instr).mpr ⟨h,rfl⟩
    by_cases lex : (x.signs.target,l) ∈ x.lexicon <;> by_cases n : x.count = 1 <;>
      simp [affix,selected,pass,key,ok,guard,Nominal.number_iff,Nominal.Numbered,
        Eligible,h,List.contains_iff_mem,attached,n,lex,eq_comm (a := p)] <;>
      exact (show (none : Option Port) ≠ some p by simp)
  · have fail : trial x.signs l .instr = false := by
      simp [← Bool.not_eq_true,trial_iff,h]
    simp [affix,selected,fail,Eligible,h]

def first : Pass Input Part Port where
  accepts x := ∃ l, Eligible x l
  allows x l p := Eligible x l ∧ p = attached l
  run x := [Part.foot,.hand].filterMap fun l => (affix x l).map (l,·)
  checked x l p := by
    have all (k : Part) : k ∈ [Part.foot,.hand] := by cases k <;> decide
    simp only [List.mem_filterMap,all,true_and,Option.map_eq_some',affix_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,⟨h,rfl⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨l,_,⟨h,rfl⟩,rfl,rfl⟩
  progress _ := ⟨fun ⟨l,h⟩ => ⟨l,_,h,rfl⟩,fun ⟨l,_,h,_⟩ => ⟨l,h⟩⟩

/-! The ending proposals are computed independently from the same stem
and citation. An ina proposal exposes a + i, a nā proposal does not. -/

def ghi (l : Part) :=
  Bases.submit Bases.residue [.grantGhi]
    {key := l.stem,next := .sup (Nominal.cellIndex .instr .sg),propose := .grantGhi}

theorem ghi_iff (l : Part) : ghi l = true ↔ l = .hand := by
  rw [ghi,Bases.exactResidue.iff_spec]
  simp [Bases.ghiSpec,Bases.residual,← (Bases.endings l.stem).2]
  cases l <;> decide

def ina (l : Part) :=
  Declension.ShortA.run .triple ⟨l.stem.data,none,.ins,.sg,.replace "ina"⟩

def longNa (l : Part) :=
  VowelStrength.instrumental
    {last := if l.stem.data.getLast? == some 'i' then .i else .a,
     ending := .sg .ta, right := [.a], proposed := VowelStrength.replace .naLong,
     classOfStem := if ghi l then .ghi else .neither}

-- connects: Panini.Certified.Declension | Panini.Certified.VowelStrength | exclusive | For the live instrumental singular, short a and the independently established ghi designation select complementary substitutions.
theorem exclusive (l : Part) :
    (ina l = true ↔ l = .foot) ∧ (longNa l = true ↔ l = .hand) := by
  constructor
  · rw [ina,Declension.orderedObliques.iff_spec,Declension.ShortA.triple]
    simp only [Declension.ShortA.short,← List.getLast?_eq_some_iff]
    cases l <;> simp [Part.stem]
  · rw [longNa,VowelStrength.exactInstrumental.iff_spec]
    cases l <;> simp [VowelStrength.instrumentalSpec,VowelStrength.Ghi,
      VowelStrength.ShortIU,VowelStrength.Optionally,VowelStrength.replace,
      ghi_iff,Part.stem]

inductive Change where
  | ina | naLong
  deriving DecidableEq, Repr

def change (l : Part) : Change := if l = .foot then .ina else .naLong

def expected : Part → String
  | .foot => "pādena"
  | .hand => "pāṇinā"

def contact : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.basic .i,true,[Sandhi.basic .e]⟩

def finish (p : Port) : Option (Change × String) :=
  if p.row == .instr && p.citation == "ṭā" then
    if ina p.part && Sandhi.basicGuna contact then
      some (.ina,String.mk p.part.stem.data.dropLast ++ "e" ++ "na")
    else if longNa p.part then some (.naLong,p.part.stem ++ "nā")
    else none
  else none

-- connects: Panini.Certified.Declension | Panini.Certified.Sandhi | finish_eq | Only the ina path consumes a stem vowel by guṇa, retaining the tail na.
theorem finish_eq (l : Part) :
    finish (attached l) = some (change l,expected l) := by
  have join : Sandhi.basicGuna contact = true := by
    rw [Sandhi.exactGuna.iff_spec]
    exact ⟨rfl,rfl,.i,rfl,List.mem_cons_self⟩
  obtain ⟨a,b⟩ := exclusive l
  simp only [finish,attached,beq_self_eq_true,Bool.and_eq_true,join,a,b]
  cases l <;> rfl

def terminal : Pass Port Change String where
  accepts p := p = attached p.part
  allows p e w := p = attached p.part ∧ e = change p.part ∧ w = expected p.part
  run p := (finish p).toList
  checked p e w := by
    by_cases h : p = attached p.part
    · have a : finish p = some (change p.part,expected p.part) :=
        (congrArg finish h).trans (finish_eq p.part)
      simp only [a,Option.toList_some,List.mem_singleton,Prod.mk.injEq]
      exact ⟨fun x => ⟨h,x⟩,fun x => x.2⟩
    · have fail : finish p = none := by
        unfold finish
        split
        · rename_i a
          simp only [Bool.and_eq_true,beq_iff_eq] at a
          exact (h (by cases p; simp_all [attached])).elim
        · rfl
      simp [fail,h]
  progress p := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem safe : first.Feeds terminal := by
  rintro _ _ _ ⟨_,rfl⟩
  rfl

def grammar := first.chain terminal safe

-- connects: Panini.Derivation.DativeContrasts | Panini.Certified.VowelStrength | complete | Recover the queried impaired part, genuine ṭā and the stem-dependent change from every output, including the i-stem absent from the earlier paradigm.
theorem complete (x : Input) (l : Part) (p : Port) (e : Change) (w : String) :
    ((l,p,e),w) ∈ grammar.run x ↔
      Eligible x l ∧ p = attached l ∧ e = change l ∧ w = expected l := by
  rw [Pass.checked]
  change (Eligible x l ∧ p = attached l) ∧
    (p = attached p.part ∧ e = change p.part ∧ w = expected p.part) ↔ _
  constructor
  · rintro ⟨⟨h,rfl⟩,_,he,hw⟩
    exact ⟨h,rfl,he,hw⟩
  · rintro ⟨h,rfl,he,hw⟩
    exact ⟨⟨h,rfl⟩,rfl,he,hw⟩

theorem readback (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Identifies x.signs ∧ x.count = 1 ∧
      (((x.signs.target,.foot) ∈ x.lexicon ∧ w = "pādena") ∨
       ((x.signs.target,.hand) ∈ x.lexicon ∧ w = "pāṇinā")) := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,complete]
  constructor
  · rintro ⟨l,p,e,z,⟨⟨h,k,m⟩,_,_,rfl⟩,rfl⟩
    cases l
    · exact ⟨h,m,.inl ⟨k,rfl⟩⟩
    · exact ⟨h,m,.inr ⟨k,rfl⟩⟩
  · rintro ⟨h,m,⟨k,rfl⟩|⟨k,rfl⟩⟩
    · exact ⟨.foot,_,_,_,⟨⟨h,k,m⟩,rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨.hand,_,_,_,⟨⟨h,k,m⟩,rfl,rfl,rfl⟩,rfl⟩

/-- Given the spelling of one of the two attestations, the inverse
recovers the lexical analysis of this target and the independently
checked instrumental citation, with no cross-pairing of edges. -/
-- connects: Panini.Certified.CaseOptions | Panini.Whole.Attachment | recover_iff | The sign certificate at the selected technical singular and the indexed lexical analysis are necessary and sufficient for the corresponding surface word.
theorem recover_iff (x : Input) (l : Part) :
    expected l ∈ grammar.outputs x ↔
      CaseOptions.impairment (Cases.canonical (distinctBearers x.signs) .sg .instr) = true ∧
      Nominal.acceptsNumber .instr x.count .sg = true ∧ (x.signs.target,l) ∈ x.lexicon := by
  rw [readback,← graph_agreement x.signs l .instr,trial_iff,Nominal.number_iff]
  cases l <;> simp [expected,Nominal.Numbered]

theorem progress (x : Input) :
    grammar.run x ≠ [] ↔ ∃ l, Eligible x l := (grammar.productive x).symm

/-- The two passes are acyclic. All potentially unbounded searches are
structural on finite links, altered pairs and lexicon lists. Duplicate
witnesses cannot add histories, since only two stem keys are tested. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  cases a : affix x .foot with
  | none =>
    cases b : affix x .hand with
    | none => simp [Pass.outputs,first,a,b]
    | some p =>
      obtain ⟨_,rfl⟩ := (affix_iff x .hand p).mp b
      simp [Pass.outputs,first,terminal,a,b,finish_eq]
  | some p =>
    obtain ⟨_,rfl⟩ := (affix_iff x .foot p).mp a
    cases b : affix x .hand with
    | none => simp [Pass.outputs,first,terminal,a,b,finish_eq]
    | some q =>
      obtain ⟨_,rfl⟩ := (affix_iff x .hand q).mp b
      simp [Pass.outputs,first,terminal,a,b,finish_eq]

def single (l : Part) (t d o s : Nat) : Input :=
  ⟨⟨t,[(⟨.bodilyImpairment,s,[(t,o)],true⟩,d)]⟩,[(t,l)],1⟩

theorem single_iff (l : Part) (t d o s : Nat) :
    expected l ∈ grammar.outputs (single l t d o s) ↔ t = d ∧ o = s ∧ t ≠ s := by
  cases l <;> simp [readback,single,Identifies,expected,and_assoc] <;>
    exact fun _ => ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩

/-- For every proposed link, not only the example IDs, the short-a
case agrees with the original generation. The short-i rejection in the
old spelling component is independent of whether the reading holds. -/
theorem earlier (t d o s : Nat) :
    ("pādena" ∈ grammar.outputs (single .foot t d o s) ↔
      ((.instr,.sg),"pādena") ∈ Derivation.DativeContrasts.forms (frame t d)
        Part.foot.noun (.limb o s true) 1) ∧
    Derivation.DativeContrasts.forms (frame t d) Part.hand.noun (.limb o s true) 1 = [] := by
  constructor
  · change expected .foot ∈ _ ↔ _
    rw [single_iff,Derivation.DativeContrasts.realized_iff _ _ _ _
      (b := "pād") (by decide)]
    have form : "pādena" ∈ Grammar.Paradigm.forms "pād" .masc .instr .sg := by decide
    have one : Integration.NumberCase.number? 1 = some .sg := rfl
    by_cases a : t = d
    · subst d
      by_cases b : o = s <;> by_cases z : t = s <;>
        simp [frame,predict,fits,classify,Outcome.cases,b,z,one,Part.noun,form]
    · simp [frame,predict,Outcome.cases,a]
  · rfl

theorem attestations :
    grammar.outputs (single .foot 4 4 9 9) = ["pādena"] ∧
    grammar.outputs (single .hand 4 4 9 9) = ["pāṇinā"] := ⟨rfl,rfl⟩

def alternatives (s : Nat) : Input :=
  ⟨⟨4,[(⟨.bodilyImpairment,9,[(4,9)],true⟩,4),
        (⟨.event,9,[(4,9)],true⟩,4)]⟩,[(4,.foot),(s,.hand),(4,.foot)],1⟩

theorem predictions :
    grammar.outputs (alternatives 4) = ["pādena","pāṇinā"] ∧
    grammar.outputs (alternatives 8) = ["pādena"] := ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs (single .hand 4 4 9 4) = [] ∧
    grammar.outputs (single .hand 4 8 9 9) = [] ∧
    grammar.outputs (single .foot 4 4 4 4) = [] ∧
    grammar.outputs {single .hand 4 4 9 9 with count := 2} = [] ∧
    grammar.outputs ⟨⟨4,[(⟨.bodilyImpairment,9,[(4,8)],true⟩,4),
      (⟨.bodilyImpairment,8,[(4,9)],true⟩,4)]⟩,[(4,.hand)],1⟩ = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DativeWitness
