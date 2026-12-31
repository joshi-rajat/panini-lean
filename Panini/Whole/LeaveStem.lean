import Panini.Whole.GhuScope
import Panini.Whole.WeakGrade
import Panini.Whole.MoodAugment
import Panini.Certified.FinalAlternations

/-!
# One directive, two moods, and the last vowel of hāk

Ordinary unprefixed agentive parasmaipada of juhotyādi hāk in the
giving-up sense. This lexical analysis, the force of the directive and
the participants are supplied. For prathama and madhyama, singular
and dual, the same counted controller licenses both loṭ and potential
liṅ. Exclude hāṅ, benediction, first person, plural, competing mood or
voice grounds, tātaṅ, Vedic readings, accent and pause sandhi.

The output is the concatenated SLP1 interval. Final s remains s.
In particular jahyAs is the prediction before the pause change.
GhuScope dealt with dā/dhā before hi. MoodAugment's hṛ/smṛ have
thematic śap in the potential. Here ślu exposes the actual y-initial
ending directly to the copied stem. No stem allomorph, weak marker,
hi flag or mood choice is requested as input.

* Kāśikā on the two prescriptions for the six directive senses
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.161.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.162.htm
* The inherited dual forms, u, and specifically the newly apit hi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.85.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.86.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* The ṅit force of yāsuṭ is on liṅ. The nonfinal s of the augment
  and the s inserted before t disappear. Final s is protected.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.103.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.107.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
* Śap, ślu, first occurrence, palatalization and deaspiration
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.75.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.10.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.54.htm
* Nyāsa on 116 puts reduplication before the vowel changes and
  distinguishes the two roots. Bālamanoramā gives jahitām and
  jahītām. Kāśikā 117 gives jahāhi, jahihi, jahīhi. Kāśikā 118
  gives jahyāt and jahyātām. Bālamanoramā makes 118 an exception
  to 116. The other combinations below are structural predictions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.116.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.117.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.118.htm
-/

namespace Panini.Whole.LeaveStem
open Batch Certified Grammar
open WeakGrade (Slot)
open StemElisions (Affix Text Long Weak)
open Directive (Speech)
open AgreementEndings (Augmented)

inductive Mode where | lot | ling
  deriving DecidableEq

def seat (x : Speech) :=
  (Personal.controller x.actor x.associate).bind WeakGrade.decode

def Fits (x : Speech) (k : Slot) :=
  Agreement.CertifiedChoice x.actor x.associate .parasmai k.raw

theorem seat_iff (x : Speech) (k : Slot) : seat x = some k ↔ Fits x k := by
  rw [Fits,Agreement.controls,and_iff_left (show k.raw =
    Agreement.make .parasmai k.raw.person k.raw.number from rfl)]
  change seat x = some k ↔ Personal.controller x.actor x.associate = some k.origin
  unfold seat
  cases Personal.controller x.actor x.associate with
  | none => simp
  | some a =>
    rcases a with ⟨p,n⟩
    rcases k with ⟨r,d⟩
    cases p <;> cases n <;> cases r <;> cases d <;> decide

def licensed (x : Speech) : Mode → Bool
  | .lot => Mood.run .direct Mood.directives (Mood.single .lot) (Directive.query x .lot)
  | .ling => Mood.run .direct Mood.directives (Mood.single .ling) (Directive.query x .ling)

def Force (x : Speech) := Mood.Directive (Directive.query x .lot)

theorem licensed_iff (x : Speech) (m : Mode) : licensed x m = true ↔ Force x := by
  cases m <;> simp only [licensed,Mood.exactDirectiveLot.iff_spec,
    Mood.exactDirectiveLing.iff_spec,Mood.DirectiveLot,Mood.DirectiveLing,
    Mood.Verb,Directive.query,Force,Mood.Directive,true_or,true_and,and_true]

def Domain (x : Speech) := x.metrical = false ∧ Force x ∧ ∃ k, Fits x k

abbrev Position := Slot × Mode

def assign (x : Speech) : List (Agreement.Ending × Position) :=
  if x.metrical then [] else
    (seat x).toList.flatMap fun k =>
      ([Mode.lot,.ling].filter (licensed x)).map fun m => (k.raw,k,m)

def Assigned (x : Speech) (a : Agreement.Ending) (p : Position) :=
  x.metrical = false ∧ Force x ∧ Fits x p.1 ∧ a = p.1.raw

-- connects: Panini.Whole.Agreement | Panini.Certified.Mood | assign_iff | Both prescriptions share the pronoun and cardinality tests on the original parasmaipada citation.
theorem assign_iff (x : Speech) (a : Agreement.Ending) (p : Position) :
    (a,p) ∈ assign x ↔ Assigned x a p := by
  rcases p with ⟨k,m⟩
  have both : m = .lot ∨ m = .ling := by cases m <;> simp
  cases h : x.metrical <;>
    simp [assign,Assigned,h,seat_iff,licensed_iff,both,eq_comm (a := a),
      and_assoc,and_comm,and_left_comm]

def start : Pass Speech Agreement.Ending Position where
  accepts := Domain
  allows := Assigned
  run := assign
  checked := assign_iff
  progress x := by
    constructor
    · rintro ⟨a,b,k,c⟩
      exact ⟨k.raw,(k,.lot),a,b,c,rfl⟩
    · rintro ⟨_,⟨k,_⟩,a,b,c,_⟩
      exact ⟨a,b,k,c⟩

/-! The loṭ edge. Distinguish a substitution of the whole ending
from an edit of its final i. Only the former cancels p here. -/

def cell (k : Slot) : AgreementEndings.Cell :=
  {Origin.cell k.origin .parasmai with mode := .lot}

def order (k : Slot) := B062.imperative .ordinary .para (cell k).person (cell k).number

def high (k : Slot) := AgreementEndings.test (AgreementEndings.markActions .hi)
  ⟨cell k,order k⟩

def label (k : Slot) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lot,MoodAugment.address k.origin),
   markers := if (order k).pit then ['p'] else [],out := [.sarvadhatuka]}

def transfer (k : Slot) : Retention.Request :=
  {left := [],suffix := .other,result := .asNg,pada := some .parasmai,
   front := if high k then .ordinary .h else WeakGrade.initial (order k).body,
   markers := if (order k).pit then [.p] else [],
   classes := if Absolutives.assigns (label k) .sarvadhatuka then [.sarvadhatuka] else []}

def checkOrder (k : Slot) :=
  Absolutives.assigns (label k) .sarvadhatuka &&
  (high k || AgreementEndings.editRun .toU ⟨cell k,(order k).body⟩ ||
    AgreementEndings.sharedRun .analogy ⟨cell k,(order k).body⟩)

def ordered (k : Slot) (hi ng : Bool) : Affix :=
  {tag := if hi then .hi else .other,series := .sarva,
   sounds := (order k).body.map WeakGrade.code,
   marks := if ng then ['N'] else (label k).markers}

def commands (k : Slot) :=
  if checkOrder k then [ordered k (high k) (Retention.fromClass (transfer k))] else []

def Command (k : Slot) (e : Affix) :=
  let h := AgreementEndings.markSpec .hi ⟨cell k,order k⟩
  Absolutives.SarvaSpec (label k) ∧
  (h ∨ AgreementEndings.editSpec .toU ⟨cell k,(order k).body⟩ ∨
    AgreementEndings.sharedSpec .analogy ⟨cell k,(order k).body⟩) ∧
  ∃ hi ng : Bool, (hi = true ↔ h) ∧ (ng = true ↔ Retention.classSpec (transfer k)) ∧
    e = ordered k hi ng

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Retention | command_iff | The actual loṭ substitute supplies the pit test. A tu derived from tip and a hi derived from sip disagree on it.
theorem command_iff (k : Slot) (e : Affix) : e ∈ commands k ↔ Command k e := by
  have flag (b c : Bool) : (b = true ↔ c = true) ↔ b = c := by cases b <;> cases c <;> decide
  simp only [Command,← Absolutives.exactSarva.iff_spec,← AgreementEndings.exactHi.iff_spec,
    ← AgreementEndings.exactU.iff_spec,← AgreementEndings.exactAnalogy.iff_spec,
    ← Retention.exactClass.iff_spec,flag,exists_eq_left,← or_assoc]
  rw [commands]
  simp only [high,checkOrder,Bool.and_eq_true,Bool.or_eq_true,
    List.mem_ite_nil_right,List.mem_singleton,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact fun h => ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h

/-! Potential liṅ. Keep the live phonemes and the marking obtained
from the augment. There is no dummy bhvādi root in this transfer. -/

def scan (c : B063.Class) (u : Augmented) : AugmentChoices.Deletion :=
  let s := u.1.map WeakGrade.code
  ⟨if c = .sarvadhatuka then .sarva else .ardha,.ling,
   s.dropLast,s.getLast?.getD ' ',B168.deleteS s⟩

def modal (u : Augmented) (body : Text) : Affix :=
  {series := .sarva,sounds := body,
   marks := match u.2.2 with | some .ng => ['N'] | some .k => ['k'] | none => []}

def proposals (k : Slot) :=
  let a := k.origin
  let c := MoodAugment.classify .potential a
  if MoodAugment.changed .potential a && c == .sarvadhatuka then
    ((MoodAugment.insertions .potential a).filter fun u =>
      AugmentChoices.deleteRun (scan c u)).map fun u => modal u (scan c u).out
  else []

/-- The individual dental must have its own suṭ. The final s in the
second singular has no such site. The letters after the scan are
specified by a stripping relation, without evaluating deleteS. -/
def Interior (k : Slot) :=
  let a := k.origin
  AgreementEndings.innerSpec .insertS
    ⟨MoodAugment.cell .potential a,B062.sut (MoodAugment.base a)⟩ ∨
    (B062.Sound.t ∉ MoodAugment.base a ∧ B062.sut (MoodAugment.base a) = MoodAugment.base a)

theorem interior (k : Slot) : Interior k := by
  unfold Interior
  dsimp only
  rw [MoodAugment.sut_iff]
  rcases k with ⟨r,n⟩
  cases r <;> cases n <;> decide

def Reduced (u : Augmented) (w : Text) :=
  ∃ l z v, u.1.map WeakGrade.code = l ++ [z] ∧
    AugmentChoices.Strip l v ∧ w = v ++ [z]

theorem scan_iff (k : Slot) (u : Augmented) (h : MoodAugment.Inserted .potential k.origin u)
    (e : Affix) :
    (AugmentChoices.deleteRun (scan .sarvadhatuka u) = true ∧
      e = modal u (scan .sarvadhatuka u).out) ↔
    ∃ w, Reduced u w ∧ e = modal u w := by
  have nonempty : u.1.map WeakGrade.code ≠ [] := by
    rw [← MoodAugment.insertions_iff,MoodAugment.insertions_eq,List.mem_singleton] at h
    subst u
    exact List.cons_ne_nil _ _
  rw [AugmentChoices.exactDelete.iff_spec]
  constructor
  · rintro ⟨⟨_,_,v,b,q⟩,rfl⟩
    refine ⟨_,⟨_,_,v,?_,b,q⟩,rfl⟩
    rcases List.eq_nil_or_concat (u.1.map WeakGrade.code) with n | ⟨r,z,f⟩
    · exact (nonempty n).elim
    · simp [scan,f]
  · rintro ⟨w,⟨l,z,v,f,s,rfl⟩,rfl⟩
    have out : (scan .sarvadhatuka u).out = v ++ [z] := by
      simp [scan,f,B168.deleteS,s.sound]
    refine ⟨⟨rfl,rfl,v,?_,?_⟩,by rw [out]⟩
    · simpa [scan,f] using s
    · rw [out]
      simp [scan,f]

def Potential (k : Slot) (e : Affix) :=
  MoodAugment.Secondary .potential k.origin ∧
  MoodAugment.Effective .potential k.origin .sarvadhatuka ∧ Interior k ∧
  ∃ u, MoodAugment.Inserted .potential k.origin u ∧
    ∃ w, Reduced u w ∧ e = modal u w

-- connects: Panini.Whole.MoodAugment | Panini.Certified.AugmentChoices | potential_iff | The actual augmented secondary body, including suṭ when present, is scanned for internal s before its exposed y is read.
theorem potential_iff (k : Slot) (e : Affix) : e ∈ proposals k ↔ Potential k e := by
  simp only [proposals,Bool.and_eq_true,beq_iff_eq,Potential,interior,true_and,
    ← MoodAugment.changed_iff,← MoodAugment.class_iff]
  split
  · rename_i h
    simp only [h.1,h.2,true_and,List.mem_map,List.mem_filter,MoodAugment.insertions_iff,
      and_assoc,eq_comm (b := e)]
    exact exists_congr fun u => and_congr_right fun hu => scan_iff k u hu e
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun ⟨a,b,_⟩ => h ⟨a,b⟩

def edges (p : Position) := match p.2 with
  | .lot => commands p.1
  | .ling => proposals p.1

def Issued (p : Position) (e : Affix) := match p.2 with
  | .lot => Command p.1 e
  | .ling => Potential p.1 e

theorem edges_iff (p : Position) (e : Affix) : e ∈ edges p ↔ Issued p e := by
  rcases p with ⟨k,m⟩
  cases m
  · exact command_iff k e
  · exact potential_iff k e

theorem finite_edge (p : Position) (e : Affix) (h : Issued p e) : e.series = .sarva := by
  rcases p with ⟨k,m⟩
  cases m with
  | lot =>
    change Command k e at h
    obtain ⟨_,_,_,_,_,_,rfl⟩ := h
    rfl
  | ling =>
    change Potential k e at h
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := h
    rfl

/-! Ślu has to be licensed at the actual finite edge. Use the
abhyāsa span to replace h only on the left of the doubled root. -/

def seed (e : Affix) : PastStems.Input :=
  {root := .lex "hāk",gana := .hu,current := none,
   next := if e.tag = .hi then .hi else .other (String.mk e.sounds),
   sarva := e.series == .sarva}

def theme (e : Affix) : RootChanges.Theme :=
  ⟨if (seed e).gana = .hu then .juhotyadi else .other,
   if (PastStems.trial (seed e) .sap).out.slot = .sap then .sap else .other,.slu⟩

def copyable (e : Affix) :=
  PastStems.run PastStems.sap (PastStems.trial (seed e) .sap) &&
    RootChanges.sapBy .slu (theme e)

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | copyable_iff | Only a granted śap can undergo ślu and expose this ending to hāk.
theorem copyable_iff (e : Affix) : copyable e = true ↔ e.series = .sarva := by
  have g : PastStems.Gives (PastStems.trial (seed e) .sap) .sap :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have t : RootChanges.huSpec (theme e) :=
    (RootChanges.exactHu.iff_spec _).mp rfl
  rw [copyable,Bool.and_eq_true,PastStems.exactSap.iff_spec,RootChanges.exactHu.iff_spec,
    and_iff_left t,PastStems.Sap,and_iff_left g]
  change PastStems.Stem (seed e) ↔ _
  simp [PastStems.Stem,PastStems.Vacant,PastStems.Agent,seed]

def root : B123.Host := .one ⟨[.h],.aa,[]⟩

abbrev History := CopyStem.Trace × B126.Form

def palate (r : History) : RepeatedBase.Site :=
  let copy := r.1.2.2.2
  {trigger := r.1.2.1.why,root := "hāk",focus := copy.head?.getD (.p .a),
   rest := copy.tail,out := .p .jh :: copy.tail}

def palatalize (r : History) : Option GhuScope.Shape :=
  if RepeatedBase.toPalatal (palate r) then
    let n := r.1.2.2.2.length
    GhuScope.splitAt n ((palate r).out ++ r.2.drop n)
  else none

def stems (e : Affix) :=
  if copyable e then
    (CopyStem.pipeline.run (GhuScope.shlu,.root 0 root)).filterMap palatalize
  else []

def raw : GhuScope.Shape := ⟨['J','a'],['h'],'A'⟩

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | exposed | Palatalization consumes the actual reduced first occurrence and preserves the radical h and long ā.
theorem exposed (e : Affix) (h : e.series = .sarva) : stems e = [raw] := by
  have ok : CopyStem.Licensed GhuScope.shlu := .inr ⟨rfl,.inr (.inl rfl)⟩
  have pal : RepeatedBase.PalatalSpec (palate (CopyStem.witness GhuScope.shlu root)) :=
    (RepeatedBase.exactPalatal.iff_spec _).mp rfl
  rw [stems,if_pos ((copyable_iff e).mpr h),CopyStem.progress _ _ _ ok]
  have eq : palatalize (CopyStem.witness GhuScope.shlu root) = some raw := by
    rw [palatalize,if_pos ((RepeatedBase.exactPalatal.iff_spec _).mpr pal)]
    rfl
  rw [List.filterMap_cons,eq]
  rfl

/-! At this point no person or mood information reaches the priority
test. It reads the letter, marker history and hi identity of the edge.
A y onset is itself consonantal, so 116 can still propose both lengths.
The more specific rule takes all of them away. -/

def site (b : GhuScope.Shape) (e : Affix) (t : Text) : Long :=
  {root := .jahati,left := b.copy ++ b.rest,last := b.last,abhyasta := !b.copy.isEmpty,
   following := e,out := b.copy ++ b.rest ++ t}

def deletion (e : Affix) (b : GhuScope.Shape) :=
  StemElisions.runFinal StemElisions.leaveY [[]] (site b e [])

def third (e : Affix) (b : GhuScope.Shape) :=
  StemElisions.runFinal StemElisions.leaveHi [['i'],['I'],['A']] (site b e ['A'])

def alternate (e : Affix) (b : GhuScope.Shape) :=
  StemElisions.runFinal (StemElisions.particular .jahati 'A') [['i'],['I']] (site b e ['i'])

def endings (e : Affix) (b : GhuScope.Shape) : List Text :=
  if deletion e b then [[]]
  else if third e b then [['i'],['I'],['A']]
  else if alternate e b then [['i'],['I']]
  else [[b.last]]

def Y (e : Affix) := Weak e ∧ ∃ xs, e.sounds = 'y' :: xs
def MarkedHal (e : Affix) := Weak e ∧ StemElisions.Consonant e

def Vowel (e : Affix) (t : Text) :=
  (Y e ∧ t = []) ∨
  (¬Y e ∧ ((MarkedHal e ∧ (t = ['i'] ∨ t = ['I'] ∨ (e.tag = .hi ∧ t = ['A']))) ∨
    (¬MarkedHal e ∧ t = ['A'])))

theorem candidates (e : Affix) :
    (deletion e raw = true ↔ Y e) ∧
    (third e raw = true ↔ MarkedHal e ∧ e.tag = .hi) ∧
    (alternate e raw = true ↔ MarkedHal e) := by
  simp [deletion,third,alternate,StemElisions.exactLeaveY.iff_spec,
    StemElisions.exactLeaveHi.iff_spec,StemElisions.exactLeave.iff_spec,
    StemElisions.LeaveY,StemElisions.LeaveHi,StemElisions.Leave,
    StemElisions.TwoI,StemElisions.MarkedHal,MarkedHal,site,raw,Y]

theorem priority (e : Affix) (t : Text) : t ∈ endings e raw ↔ Vowel e t := by
  obtain ⟨y,a,i⟩ := candidates e
  by_cases hy : Y e
  · simp [endings,y,Vowel,hy]
  · by_cases hi : MarkedHal e
    · by_cases h : e.tag = .hi <;> simp [endings,y,a,i,Vowel,hy,hi,h]
    · simp [endings,y,a,i,Vowel,hy,hi,show raw.last = 'A' from rfl]

/-- Every admitted potential edge both triggers 116 and overrides it.
The contrast is with a real competitor, not an unmarked suffix. -/
-- connects: Panini.Whole.MoodAugment | Panini.Certified.StemElisions | override | The augmented ending still starts with y after the internal s scan, precluding both i lengths.
theorem override (k : Slot) (e : Affix) (h : Potential k e) :
    alternate e raw = true ∧ endings e raw = [[]] := by
  have both : Y e ∧ MarkedHal e := by
    obtain ⟨_,_,_,u,hu,w,hw,rfl⟩ := h
    have eq : w = (scan .sarvadhatuka u).out := by
      obtain ⟨l,z,v,f,s,rfl⟩ := hw
      simp [scan,f,B168.deleteS,s.sound]
    subst w
    rw [← MoodAugment.insertions_iff,MoodAugment.insertions_eq,List.mem_singleton] at hu
    subst u
    rcases k with ⟨r,n⟩
    cases r <;> cases n <;>
      exact ⟨⟨⟨rfl,.inr (.head _)⟩,_,rfl⟩,⟨rfl,.inr (.head _)⟩,
        'y',_,rfl,Or.inr (Or.inr (.head _))⟩
  exact ⟨(candidates e).2.2.mpr both.2,by rw [endings,if_pos ((candidates e).1.mpr both.1)]⟩

/-! The late copy change is confined to the left occurrence. -/

def finishWord (b : GhuScope.Shape) (t : Text) (e : Affix) : String :=
  let word := b.copy ++ b.rest ++ t ++ e.sounds
  let test : FinalAlternations.Copy := ⟨!b.copy.isEmpty,.jh,.j⟩
  if word.head? == some 'J' && FinalAlternations.copyRun test then
    String.mk ('j' :: word.tail)
  else String.mk word

def spell (t : Text) (e : Affix) := String.mk (['j','a','h'] ++ t ++ e.sounds)

theorem pronounced (t : Text) (e : Affix) : finishWord raw t e = spell t e := by
  have h : FinalAlternations.CopySpec ⟨true,.jh,.j⟩ :=
    (FinalAlternations.exactCopy.iff_spec _).mp rfl
  have g := (FinalAlternations.exactCopy.iff_spec _).mpr h
  unfold finishWord
  dsimp only
  rw [show (!raw.copy.isEmpty) = true from rfl,g]
  rfl

abbrev Record := Affix × Text

def write (p : Position) : List (Record × String) :=
  (edges p).flatMap fun e =>
    (stems e).flatMap fun b =>
      (endings e b).map fun t => ((e,t),finishWord b t e)

def Reading (p : Position) (r : Record) (w : String) :=
  Issued p r.1 ∧ Vowel r.1 r.2 ∧ w = spell r.2 r.1

-- connects: Panini.Certified.StemElisions | Panini.Certified.FinalAlternations | write_iff | The surviving vowel of the same copied stem is read before reducing the copied jh to j in the emitted word.
theorem write_iff (p : Position) (r : Record) (w : String) :
    (r,w) ∈ write p ↔ Reading p r w := by
  rcases r with ⟨e,t⟩
  simp only [write,List.mem_flatMap,List.mem_map,Prod.mk.injEq,edges_iff,Reading]
  constructor
  · rintro ⟨e,g,b,h,t,m,⟨rfl,rfl⟩,rfl⟩
    rw [exposed e (finite_edge p e g),List.mem_singleton] at h
    subst b
    exact ⟨g,(priority ..).mp m,pronounced ..⟩
  · rintro ⟨g,m,rfl⟩
    exact ⟨e,g,raw,by rw [exposed e (finite_edge p e g)]; exact .head _,
      t,(priority ..).mpr m,⟨rfl,rfl⟩,pronounced ..⟩

theorem not_stuck (p : Position) : (write p).isEmpty = false := by
  rcases p with ⟨⟨r,n⟩,m⟩
  cases m <;> cases r <;> cases n <;> rfl

def finish : Pass Position Record String where
  accepts _ := True
  allows := Reading
  run := write
  checked := write_iff
  progress p := by
    have h := not_stuck p
    cases g : write p with
    | nil => rw [g] at h; contradiction
    | cons r rest =>
      exact iff_of_true trivial ⟨r.1,r.2,(write_iff ..).mp (g ▸ List.mem_cons_self)⟩

theorem feeds : start.Feeds finish := fun _ _ _ _ => trivial

def grammar := start.chain finish feeds

def Derives (x : Speech) (w : String) :=
  x.metrical = false ∧ Force x ∧
  ∃ k m e t, Fits x k ∧ Issued (k,m) e ∧ Vowel e t ∧ w = spell t e

-- connects: Panini.Certified.Mood | Panini.Certified.StemElisions | sound_complete | From the single directive and counted controller to both moods and the priority at their actual edges, with the citation and mood hidden from the output.
-- connects: Panini.Whole.CopyStem | Panini.Whole.MoodAugment | sound_complete | Ślu exposes the y of the reduced active secondary ending directly to the copied hāk stem.
theorem sound_complete (x : Speech) (w : String) :
    w ∈ grammar.outputs x ↔ Derives x w := by
  rw [grammar,Pass.realizes]
  change (∃ z : Agreement.Ending × Position × Record,
    Assigned x z.1 z.2.1 ∧ Reading z.2.1 z.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨_,⟨k,m⟩,e,t⟩,⟨a,b,c,_⟩,d,f,g⟩
    exact ⟨a,b,k,m,e,t,c,d,f,g⟩
  · rintro ⟨a,b,k,m,e,t,c,d,f,g⟩
    exact ⟨⟨k.raw,(k,m),e,t⟩,⟨a,b,c,rfl⟩,d,f,g⟩

theorem progress (x : Speech) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [Pass.realizes]
  exact (grammar.progress x).trans ⟨fun ⟨t,w,h⟩ => ⟨w,t,h⟩,fun ⟨w,t,h⟩ => ⟨t,w,h⟩⟩

theorem continues {x : Speech} {a : Agreement.Ending} {p : Position}
    (h : (a,p) ∈ assign x) : ∃ r w, ((a,p,r),w) ∈ grammar.run x :=
  Pass.continues start finish feeds h

theorem inventory (x : Speech) (k : Slot) (h : x.metrical = false)
    (d : Force x) (c : Fits x k) :
    grammar.outputs x = finish.outputs (k,.lot) ++ finish.outputs (k,.ling) := by
  rw [grammar,Pass.outputs_chain]
  have g : start.outputs x = [(k,.lot),(k,.ling)] := by
    have l := (licensed_iff x .lot).mpr d
    have y := (licensed_iff x .ling).mpr d
    simp [start,Pass.outputs,assign,h,(seat_iff x k).mpr c,l,y]
  rw [g,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]

/-- One optional controller, two finite ending assemblies, a single
copy pass and at most three loṭ length choices plus one liṅ word. -/
theorem bound (x : Speech) : (grammar.outputs x).length ≤ 4 := by
  by_cases h : Domain x
  · obtain ⟨h,d,k,c⟩ := h
    rw [inventory x k h d c]
    rcases k with ⟨r,n⟩
    cases r <;> cases n <;> decide
  · have e : grammar.outputs x = [] := by
      cases g : grammar.outputs x with
      | nil => rfl
      | cons w ws => exact (h ((progress x).mpr ⟨w,by rw [g]; exact .head _⟩)).elim
    rw [e]
    decide

def sample (n : Nat) (a : Option B018.Associate := none) : Speech :=
  ⟨5,.injunction,⟨7,n⟩,a,false⟩

def you (id : Nat) : Option B018.Associate := some ⟨.yusmad,id,.understood⟩

theorem contrast :
    grammar.outputs (sample 1 (you 7)) = ["jahihi","jahIhi","jahAhi","jahyAs"] ∧
    grammar.outputs (sample 2 (you 7)) = ["jahitam","jahItam","jahyAtam"] ∧
    grammar.outputs (sample 1) = ["jahAtu","jahyAt"] ∧
    grammar.outputs (sample 2) = ["jahitAm","jahItAm","jahyAtAm"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs (sample 1 (you 8)) = grammar.outputs (sample 1) ∧
    grammar.outputs (sample 0) = [] ∧
    grammar.outputs (sample 3) = [] ∧
    grammar.outputs (sample 1 (some ⟨.asmad,7,.spoken⟩)) = [] ∧
    grammar.outputs {sample 1 with force := .disbelief} = [] ∧
    grammar.outputs {sample 1 with metrical := true} = [] ∧
    "jahyA" ∉ grammar.outputs (sample 1 (you 7)) ∧
    "jahAtAm" ∉ grammar.outputs (sample 2) ∧
    "jahiyAt" ∉ grammar.outputs (sample 1) ∧
    "jahIyAt" ∉ grammar.outputs (sample 1) ∧
    "jahitu" ∉ grammar.outputs (sample 1) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [contrast.1,contrast.2.2.1,contrast.2.2.2]
  decide

end Panini.Whole.LeaveStem
