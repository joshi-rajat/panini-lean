import Panini.Derivation.KrtCases
import Panini.Whole.Capacity
import Panini.Whole.LongStem
import Panini.Whole.FinalLoss

/-!
# Which allocation endings reach a plural of vanaspati?

Kāśikāvṛtti ad 2.3.62, second pair, after the two candramas examples
and before bahulagrahaṇaṃ kim. Attested in the commentary, in order,
"godhā kālakā dārvāghāṭas te vanaspatīnām" and "te vanaspatibhyaḥ".
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.62.htm

Check just that pair. KrtCases.allocation_exact gives technical bhyas
and ām in the Vedic frame. Its ordinary dative alone is a prediction.
The register variants of the Vedic frame inherit the same observation,
without a claim about separate textual witnesses. We use the recipient
analysis of B027. Supply this allocation frame, the lexical stem, an
analysed role occurrence, prior expressions and exhaustive incidence
facts for the individually construed recipients. IDs are illustrative.
The three things assigned do not count as evidence of three recipients.

This extends the earlier citation result to an i-stem outside the two
short-a paradigms of Whole.Citation. In contrast to LongStem, no ṛ-stem,
residual relation or numeral replacement enters here. Keep a live suP.
Ignore pitch, internal formation of the compound, external junctions,
other allocation frames and substitutions specific to other passages.
An empty output rejects this particular analysis only.

Kāśikā on number of the relevant role, the unexpressed recipient and
the two separate occurrences of bhyas
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm

Kāśikā on short i (agnīnām), the explicit ordering of nuṭ before
lengthening at 6.4.3, and final s through ru to visarga at pause
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

namespace Panini.Whole.RecipientWitness

open Batch Certified Integration
open CaseAssignment (Argument Slot Unexpressed)
open B063 (Case Count)
open B027 (Register)
open B163 (Stem Phone)

def tree : Stem :=
  [.listed .v,.listed .a,.listed .n,.listed .a,.listed .s,
   .listed .p,.listed .a,.listed .t,.listed .i]

structure Input where
  reg : Register
  stem : Stem
  arg : Argument
  members : List (Slot × Nat)

/-- The plural criterion is extensional in the incidence facts. -/
def Several (x : Input) :=
  ∃ a b c, (x.arg.target,a) ∈ x.members ∧ (x.arg.target,b) ∈ x.members ∧
    (x.arg.target,c) ∈ x.members ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def people (x : Input) :=
  Unknown.unique ((x.members.filter fun p => p.1 == x.arg.target).map Prod.snd)

theorem member (x : Input) (a : Nat) :
    a ∈ people x ↔ (x.arg.target,a) ∈ x.members := by
  simp [people,List.mem_map,Prod.exists]

-- connects: Panini.Whole.Unknown | Panini.Whole.Capacity | plural | Distinct IDs at the actual argument slot are necessary and sufficient for the plural.
theorem plural (x : Input) : 3 ≤ (people x).length ↔ Several x := by
  simp only [Several,← member]
  constructor
  · have nd : (people x).Nodup := Unknown.nodup _
    generalize people x = ys at *
    intro h
    match ys with
    | [] | [_] | [_,_] => simp at h
    | a::b::c::rest =>
      simp only [List.nodup_cons,List.mem_cons,not_or] at nd
      exact ⟨a,b,c,by simp,by simp,by simp,nd.1.1,nd.1.2.1,nd.2.1.1⟩
  · rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
    have nd : [a,b,c].Nodup := by simp [ab,ac,bc]
    apply Capacity.bound_by_cover nd
    intro d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl <;> assumption

def Domain (x : Input) :=
  x.stem = tree ∧ Several x ∧ Unexpressed x.arg ∧ x.arg.target.role = .recipient

/-- Verify the dative basis even when the eventual expression is genitive. -/
def eligible (x : Input) :=
  x.stem == tree && Nominal.acceptsNumber .dat (people x).length .pl &&
  CaseAssignment.assign [.recipient] .dat (Cases.canonical x.arg .pl .dat)

theorem eligible_iff (x : Input) : eligible x = true ↔ Domain x := by
  simp only [eligible,Bool.and_eq_true,beq_iff_eq,Nominal.number_iff,Nominal.Numbered,
    plural,CaseAssignment.exactRecipient.iff_spec,CaseAssignment.recipientSpec,
    Cases.reads_iff,and_true,Domain,and_assoc]
  rfl

abbrev Cell := Case × Count

structure Contact where
  reg : Register
  stem : Stem
  pos : Fin 21
  sup : String
  deriving DecidableEq

def fourth (r : Register) : Contact := ⟨r,tree,11,"bhyas"⟩
def sixth (r : Register) : Contact := ⟨r,tree,17,"ām"⟩

/-- Recover the actual cell from the technical name, excluding the source
reading even though it has the very same plural ending as the recipient. -/
def unpack (r : Register) (s : Stem) (a : String) : List (Cell × Contact) :=
  ((B063.readSup a).filter fun p => p.1 == .dat || p.1 == .gen).map fun p =>
    (p,⟨r,s,Nominal.cellIndex p.1 p.2,a⟩)

def select (x : Input) :=
  if eligible x then
    (Derivation.KrtCases.allocation x.reg .godhaGroup).flatMap (unpack x.reg x.stem)
  else []

def Selected (x : Input) (p : Cell) (z : Contact) :=
  Domain x ∧ ((p = (.dat,.pl) ∧ z = fourth x.reg) ∨
    (x.reg ≠ .ordinary ∧ p = (.gen,.pl) ∧ z = sixth x.reg))

-- connects: Panini.Derivation.KrtCases | Panini.Whole.Attachment | selection | Only after checking the recipient count do the emitted citations yield the dative and optional genitive suP positions.
theorem selection (x : Input) :
    select x = if eligible x then
      [((.dat,.pl),fourth x.reg)] ++
        (if x.reg = .ordinary then [] else [((.gen,.pl),sixth x.reg)])
      else [] := by
  unfold select
  split
  · rename_i h
    rw [((eligible_iff x).mp h).1,Derivation.KrtCases.allocation_exact]
    cases x.reg <;> rfl
  · rfl

theorem selected_iff (x : Input) (p : Cell) (z : Contact) :
    (p,z) ∈ select x ↔ Selected x p z := by
  rw [selection]
  by_cases h : x.reg = .ordinary <;> simp [h,Selected,List.mem_ite_nil_right,eligible_iff]

def issue : Pass Input Cell Contact where
  accepts := Domain
  allows := Selected
  run := select
  checked := selected_iff
  progress x := by
    constructor
    · exact fun h => ⟨_,_,h,.inl ⟨rfl,rfl⟩⟩
    · exact fun ⟨_,_,h,_⟩ => h

/-! The lexical input remains in the phone inventory. Only the length
query uses SLP1. The technical ending remains in IAST throughout. -/

def insert (z : Contact) :=
  Augments.basicRun {
    slot := LongStem.slot (z.pos,z.sup)
    body := z.stem
    reg := if z.reg = .ordinary then .ordinary else .vedic
    result := [.listed .n,.aa,.listed .m] }

def extended (s : Stem) : Stem := s.dropLast ++ [.ii]

def question (z : Contact) (augmented : Bool) : StemLength.Nominal :=
  {stem := ⟨z.stem.dropLast.map Strong.slp,
            Strong.slp (z.stem.getLast?.getD (.listed .a)),[],
            (extended z.stem).map Strong.slp⟩
   ending := if augmented then .nam else if z.sup = "ām" then .bareAm else .other
   vedic := z.reg != .ordinary}

-- connects: Panini.Whole.LongStem | Panini.Certified.Augments | insertion | The short i enables nuṭ precisely on a live genitive plural with matching index and citation.
theorem insertion (z : Contact) (h : z.stem = tree) :
    insert z = true ↔ z.pos = 17 ∧ z.sup = "ām" := by
  have short : Augments.Hrasva tree :=
    ⟨tree.dropLast,.i,rfl,by decide⟩
  have id : LongStem.idx = 17 := by decide
  have am : B063.sup .gen .pl = "ām" := rfl
  simp [insert,Augments.exactBasicNut.iff_spec,Augments.BasicNut,Augments.GenPl,
    h,short,LongStem.slot,id,B063.readSupIff,am,eq_comm (a := "ām")]

theorem quantity (z : Contact) (h : z.stem = tree) (b : Bool) :
    StemLength.namRun (question z b) = true ↔ b = true := by
  rw [StemLength.exactNam.iff_spec]
  have good : StemLength.Lengthened (question z b).stem := by
    unfold question
    rw [h]
    exact ⟨'I',.inr (.inl ⟨rfl,rfl⟩),rfl⟩
  rw [StemLength.Nam,and_iff_left good,
    and_iff_left (show (question z b).stem.right = [] from rfl)]
  cases b <;> by_cases k : z.sup = "ām" <;> simp [question,k]

-- connects: Panini.Certified.Augments | Panini.Certified.StemLength | ordering | The bare ending gives no lengthening. On this same stem the live, augmented occurrence gives it exactly when the genitive plural was issued.
theorem ordering (z : Contact) (h : z.stem = tree) :
    StemLength.namRun (question z false) = false ∧
      (StemLength.namRun (question z (insert z)) = true ↔ z.pos = 17 ∧ z.sup = "ām") := by
  exact ⟨by simpa using (quantity z h false), (quantity z h _).trans (insertion z h)⟩

structure Step where
  nasal : Bool
  lengthened : Bool
  beforePause : String
  deriving DecidableEq

def realize (z : Contact) : Step :=
  let b := insert z
  let g := StemLength.namRun (question z b)
  let s := if g then extended z.stem else z.stem
  ⟨b,g,Nasal.spell s ++ (if b then "n" else "") ++ z.sup⟩

def dative : Step := ⟨false,false,"vanaspatibhyas"⟩
def genitive : Step := ⟨true,true,"vanaspatīnām"⟩

theorem realized (r : Register) :
    realize (fourth r) = dative ∧ realize (sixth r) = genitive := by
  have neg : insert (fourth r) = false := by
    simpa [fourth] using insertion (fourth r) rfl
  have pos := (insertion (sixth r) rfl).mpr ⟨rfl,rfl⟩
  constructor
  · simp only [realize,neg,(ordering (fourth r) rfl).1]
    rfl
  · simp only [realize,pos,(quantity (sixth r) rfl true).mpr rfl]
    rfl

def Ready (z : Contact) := z = fourth z.reg ∨ z = sixth z.reg

def Finishes (z : Contact) (t : Step) (w : String) :=
  ((z = fourth z.reg ∧ t = dative) ∨ (z = sixth z.reg ∧ t = genitive)) ∧
    FinalLoss.Paused t.beforePause w

def finish (z : Contact) : List (Step × String) :=
  if z = fourth z.reg ∨ z = sixth z.reg then
    let t := realize z
    [(t,FinalLoss.pause t.beforePause)]
  else []

theorem finish_iff (z : Contact) (t : Step) (w : String) :
    (t,w) ∈ finish z ↔ Finishes z t w := by
  have neq (r : Register) : fourth r ≠ sixth r := by
    intro h
    have e : (11 : Fin 21) = 17 := congrArg Contact.pos h
    contradiction
  rw [finish,Finishes,FinalLoss.pause_iff]
  split
  · rename_i h
    rcases h with h | h
    · have a : realize z = dative := h ▸ (realized z.reg).1
      have b : z ≠ sixth z.reg := fun k => neq _ (h.symm.trans k)
      simp only [a,List.mem_singleton,Prod.mk.injEq,b,false_and,or_false,
        and_iff_right h]
      exact and_congr_right fun ht => by rw [ht]
    · have a : realize z = genitive := h ▸ (realized z.reg).2
      have b : z ≠ fourth z.reg := fun k => neq _ (k.symm.trans h)
      simp only [a,List.mem_singleton,Prod.mk.injEq,b,false_and,false_or,
        and_iff_right h]
      exact and_congr_right fun ht => by rw [ht]
  · rename_i h
    simp [not_or.mp h, (not_or.mp h).1, (not_or.mp h).2]

def spelling : Pass Contact Step String where
  accepts := Ready
  allows := Finishes
  run := finish
  checked := finish_iff
  progress z := by
    simp only [Finishes,FinalLoss.pause_iff,Ready]
    constructor
    · rintro (h|h)
      · exact ⟨_,_,.inl ⟨h,rfl⟩,rfl⟩
      · exact ⟨_,_,.inr ⟨h,rfl⟩,rfl⟩
    · rintro ⟨_,_,⟨h,_⟩|⟨h,_⟩,_⟩
      · exact .inl h
      · exact .inr h

theorem safe : issue.Feeds spelling := by
  rintro x p z ⟨_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩
  · exact .inl rfl
  · exact .inr rfl

def grammar := issue.chain spelling safe

-- connects: Panini.Derivation.KrtCases | Panini.Whole.FinalLoss | sound_complete | Every licensed allocation history reaches exactly its indicated pause word, with tagged ru on the dative branch.
theorem sound_complete (x : Input) (p : Cell) (z : Contact) (t : Step) (w : String) :
    ((p,z,t),w) ∈ grammar.run x ↔ Selected x p z ∧ Finishes z t w :=
  grammar.checked ..

theorem continues {x : Input} {p : Cell} {z : Contact} (h : (p,z) ∈ select x) :
    ∃ t w, ((p,z,t),w) ∈ grammar.run x :=
  issue.continues spelling safe h

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-- All scans traverse finite lists. There are two acyclic passes,
at most two citations and exactly one continuation of each chosen cell. -/
theorem words (x : Input) :
    grammar.outputs x = if eligible x then
      (if x.reg = .ordinary then ["vanaspatibhyaḥ"]
       else ["vanaspatibhyaḥ","vanaspatīnām"]) else [] := by
  rw [grammar,Pass.outputs_chain]
  change ((select x).map Prod.snd).flatMap spelling.outputs = _
  rw [selection]
  have d (r : Register) : spelling.outputs (fourth r) = ["vanaspatibhyaḥ"] := by
    change (finish _).map Prod.snd = _
    have ok : Ready (fourth r) := .inl rfl
    unfold Ready at ok
    rw [finish,if_pos ok,(realized r).1]
    rfl
  have g (r : Register) : spelling.outputs (sixth r) = ["vanaspatīnām"] := by
    change (finish _).map Prod.snd = _
    have ok : Ready (sixth r) := .inr rfl
    unfold Ready at ok
    rw [finish,if_pos ok,(realized r).2]
    rfl
  split <;> by_cases h : x.reg = .ordinary <;> simp [h,d,g]

theorem readback (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      (w = "vanaspatibhyaḥ" ∨ x.reg ≠ .ordinary ∧ w = "vanaspatīnām") := by
  rw [words]
  by_cases h : x.reg = .ordinary <;> simp [h,List.mem_ite_nil_right,eligible_iff]

theorem bound (x : Input) : (grammar.run x).length ≤ 2 ∧ (grammar.outputs x).Nodup := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,words]
  split <;> try split
  all_goals decide

theorem no_ablative (x : Input) (z : Contact) (t : Step) (w : String) :
    (.abl,.pl) ∈ B063.readSup "bhyas" ∧
    (((.abl,.pl),z,t),w) ∉ grammar.run x := by
  exact ⟨by decide,fun h => by
    have a := ((sound_complete ..).mp h).1
    simp [Selected] at a⟩

def recipient (event : Nat) : Slot := ⟨event,2,.recipient⟩

def sample : Input :=
  ⟨.mantra,tree,⟨recipient 1,[]⟩,
    [(recipient 1,4),(recipient 1,6),(recipient 1,6),(recipient 1,8)]⟩

/-- Agreement with the two commentarial spellings, in generator order.
Ordinary usage here is the comparison predicted by the earlier model. -/
theorem witness :
    grammar.outputs sample = ["vanaspatibhyaḥ","vanaspatīnām"] ∧
    grammar.outputs {sample with reg := .ordinary} = ["vanaspatibhyaḥ"] := by
  rw [words,words]
  decide

/-- Moving one incidence to another predicate leaves only two distinct
recipients. Repeated mentions cannot recover that third participant. -/
theorem controls :
    grammar.outputs {sample with members :=
      [(recipient 1,4),(recipient 1,6),(recipient 1,6),(recipient 2,8)]} = [] ∧
    grammar.outputs {sample with arg := ⟨recipient 1,[⟨recipient 1,some .krt⟩]⟩} = [] ∧
    grammar.outputs {sample with stem := extended tree} = [] ∧
    "vanaspatinām" ∉ grammar.outputs sample := by
  simp only [words]
  decide

end Panini.Whole.RecipientWitness
