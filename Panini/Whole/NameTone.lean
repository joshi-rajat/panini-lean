import Panini.Whole.Appetite
import Panini.Whole.FinalKap
import Panini.Certified.FirstAccent
import Panini.Certified.PitchExceptions

/-!
# Counting acts in an externally headed compound

The Kāśikā on 6.2.162 gives going and eating, all three demonstratives,
idam-prathama through tad-tṛtīya, yad-prathama as a control and the
distinction between counting acts and counting things. The Nyāsa identifies
the derivatives under 5.2.48, lists tīya specifically, gives the deictics'
final lexical accent and explicitly treats 162 as an exception to 6.2.1.
Its discussion of idam-prathama-ka places the peak *before* ka.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.162.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.1.htm

Kāśikā on dvi and tri, Nyāsa on the identity of tīya, Bālamanoramā on
the contraction after samprasāraṇa. Use the project and Kāśikā numbering
where a site's navigation differs by one.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm

Scope. One selected predication of possession, with a genitive link to
the external referent. The ordered nominal slots have already been parsed.
Each earlier record represents one distinct occurrence in the comparison
series for its owner and subject. The supplied list is complete before
the present occurrence. For things the owner may be the group being
ranked. Rank one uses lexical prathama. Ranks two and three require a
separate inner numeral case and interpretation. The lexical realizations
of admitted tīya stems include the cited contraction in tṛtīya. There
is no attempt to derive that contraction here. Appetite used this inner
affix for text learning. Here it licenses the right member and its pitch.

Ordinary non-name, non-feminine members, no independent samāsānta before
5.4.141 and no other accent competitor in this reading. Joined branch
only. Excludes qualitative primacy, other numeral bases, non-counting
uses, external inflection, sandhi and dependent tones. Output is a
segmented SLP1 analysis and primary vowel tier. Extensions of the cited
contrast to other eligible pairs are predictions.
-/

namespace Panini.Whole.NameTone

open Certified
open Batch.B132 (Tone Pattern acute)

inductive First where
  | idam | etad | tad | yad
  deriving DecidableEq

inductive Subject where
  | journey | meal | thing
  deriving DecidableEq

inductive Rank where
  | first | second | third
  deriving DecidableEq

inductive Tail where
  | plain | ka
  deriving DecidableEq

structure Slot where
  id : Nat
  ref : Nat
  inflection : Option Batch.B023.Vibhakti := some .nom

abbrev Inner := Batch.B063.Case × Numerals.Completion

structure Input where
  first : First
  subject : Subject
  owner : Nat
  left : Slot
  right : Slot
  earlier : List (Nat × Subject) := []
  inner : Option Inner := none
  prior : Coordination.Record := []

def key : First → String
  | .idam => "idam"
  | .etad => "etad"
  | .tad => "tad"
  | .yad => "yad"

def head : Rank → String
  | .first => "praTama"
  | .second => "dvi" ++ "tIya"
  | .third => "tf" ++ "tIya"

def marked : Rank → PitchExceptions.Formation
  | .first => .other
  | .second | .third => .ordinal

/-- Only an actual genitive count-completion analysis can license the
second or third rank. The two outer nominatives are checked separately. -/
def Source (i : Input) (r : Rank) : Prop :=
  let n := i.earlier.count (i.owner,i.subject)
  (n = 0 ∧ i.inner = none ∧ r = .first) ∨
  (i.inner = some (.gen,.completesCount) ∧
    ((n = 1 ∧ r = .second) ∨ (n = 2 ∧ r = .third)))

def prepare (i : Input) : Option Rank :=
  match (i.earlier.filter (· == (i.owner,i.subject))).length, i.inner with
  | 0, none => some .first
  | 1, some (c,m) =>
    if Appetite.innerPlan "dvi" c m = some .tiya then some .second else none
  | 2, some (c,m) =>
    if Appetite.innerPlan "tri" c m = some .tiya then some .third else none
  | _, _ => none

theorem prepare_iff (i : Input) (r : Rank) : prepare i = some r ↔ Source i r := by
  simp only [prepare,Source,← List.countP_eq_length_filter,← List.count_eq_countP]
  generalize i.earlier.count (i.owner,i.subject) = n
  rcases n with _|_|_|n <;> rcases i.inner with _|⟨c,m⟩ <;>
    simp [Appetite.inner_iff,eq_comm (a := r)]
  all_goals split <;> simp_all [and_assoc,eq_comm]

theorem unique_rank (i : Input) (r s : Rank) (hr : Source i r) (hs : Source i s) :
    r = s :=
  Option.some.inj (((prepare_iff ..).mpr hr).symm.trans ((prepare_iff ..).mpr hs))

def pair (i : Input) (r : Rank) : FinalKap.Input :=
  {left := (⟨i.left.id,key i.first,i.left.inflection⟩,i.left.ref),
   right := (⟨i.right.id,head r,i.right.inflection⟩,i.right.ref),
   target := i.owner,links := [(i.left.ref,i.owner,.gen)],prior := i.prior}

def Joined (i : Input) :=
  i.left.ref ≠ i.owner ∧ i.left.inflection = some .nom ∧
  i.right.inflection = some .nom ∧ i.right.ref = i.left.ref ∧
  i.left.id ≠ i.right.id ∧ Coordination.Residual i.prior [i.left.id,i.right.id]

theorem joined_iff (i : Input) (r : Rank) : FinalKap.Valid (pair i r) ↔ Joined i := by
  simp [FinalKap.Valid,FinalKap.group,pair,CompoundLimits.Group.ids,
    CompoundLimits.Internal,CompoundLimits.OtherCase,Joined,and_assoc,and_left_comm,and_comm]

/-- Query the generated history for the entire joined result. -/
def proposal (j : FinalKap.Input) : Tail → CompoundTails.Output
  | .ka => FinalKap.appended j
  | .plain => CompoundTails.retain (FinalKap.frame j)

def survives (i : Input) (r : Rank) (k : Tail) :=
  let j := pair i r
  (FinalKap.enumerate j).contains (.suffix .residual,proposal j k)

set_option maxHeartbeats 800000 in
theorem survives_iff (i : Input) (r : Rank) (k : Tail) :
    survives i r k = true ↔ Joined i := by
  rw [← joined_iff i r]
  simp only [survives,List.contains_iff_mem]
  constructor
  · intro h
    exact ((FinalKap.complete ..).mp h).1
  · intro h
    have available : FinalKap.Entitled (pair i r) .residual := by
      apply (FinalKap.offer_iff ..).mp
      unfold pair
      cases i.first <;> cases r <;> rfl
    have both := (FinalKap.residual_iff (pair i r)).mpr
      ⟨h,available.1,available.2.1,available.2.2.1,available.2.2.2,rfl,rfl⟩
    cases k
    · exact both.2
    · exact both.1

/-! The tests use the actual vowels of the generated members. The
specification below instead uses the lexical number of syllables. -/

def form (d : First) (s : Subject) (r : Rank) (k : Tail) : PitchExceptions.Form :=
  {left := key d,right := head r,kind := .bahu,formation := marked r,
   count := if s == .thing then .things else .acts,
   ending := if k == .ka then .kap else .none}

def before : First → Nat
  | .idam | .etad => 1
  | .tad | .yad => 0

def extra : Tail → Nat
  | .plain => 0
  | .ka => 1

def Moves (d : First) (s : Subject) : Prop :=
  d ≠ .yad ∧ (s = .journey ∨ s = .meal)

instance (d : First) (s : Subject) : Decidable (Moves d s) := by
  unfold Moves
  infer_instance

/-- In both positions ka is low. The two sites are three vowels apart. -/
def expected (d : First) (s : Subject) (k : Tail) :=
  if Moves d s then acute (before d + 3) (extra k)
  else acute (before d) (3 + extra k)

def lastMember (f : PitchExceptions.Form) : Pattern :=
  acute (PitchExceptions.stem f - 1) (Batch.B143.vowels f.ending.sound)

def proposalHigh (d : First) (s : Subject) (r : Rank) (k : Tail) :=
  let f := form d s r k
  PitchExceptions.orderActs ⟨f,lastMember f⟩

theorem high_iff (d : First) (s : Subject) (r : Rank) (k : Tail) :
    proposalHigh d s r k = true ↔ Moves d s := by
  have eligible : (key d = "idam" ∨ key d = "etad" ∨ key d = "tad") ↔ d ≠ .yad := by
    cases d <;> decide
  have ordinal : head r = "praTama" ∨ marked r = .ordinal := by cases r <;> decide
  have count : (form d s r k).count = .acts ↔ s = .journey ∨ s = .meal := by
    cases s <;> simp [form]
  have hit : PitchExceptions.EndMember ⟨form d s r k,lastMember (form d s r k)⟩ := by
    have mid : PitchExceptions.middle (form d s r k) = 3 := by cases r <;> rfl
    unfold PitchExceptions.EndMember PitchExceptions.High
    simp only [PitchExceptions.total,PitchExceptions.stem,mid,lastMember]
    simp [PitchExceptions.stem,mid,Nat.add_sub_cancel_left]
  simp only [proposalHigh,PitchExceptions.exactCount.iff_spec,PitchExceptions.OrderActs,
    hit,count,true_and,and_true]
  change (_ = _ ∧ (key d = "idam" ∨ key d = "etad" ∨ key d = "tad") ∧
    (head r = "praTama" ∨ marked r = .ordinal) ∧ _) ↔ _
  simp only [eligible,ordinal,true_and,Moves]
  exact and_iff_right rfl

def liftTone : Tone → Option Batch.B134.Pitch
  | .low => none
  | .udatta => some .udatta
  | .svarita => some .svarita

def leftPitch (d : First) := acute (before d) 0

def rightLength (r : Rank) (k : Tail) :=
  Batch.B143.vowels (head r) + Batch.B143.vowels (if k == .ka then "ka" else "")

def kept (d : First) (r : Rank) (k : Tail) :=
  leftPitch d ++ Batch.B132.lows (rightLength r k)

def fallback (d : First) (r : Rank) (k : Tail) :=
  FirstAccent.run FirstAccent.possessive .retain
    ⟨{first := key d,second := head r,kind := .bahuvrihi},
      (leftPitch d).map liftTone,rightLength r k,(kept d r k).map liftTone⟩

theorem fallback_ok (d : First) (r : Rank) (k : Tail) :
    fallback d r k = true := by
  apply (FirstAccent.exactPossessive.iff_spec _).mpr
  refine ⟨rfl,⟨.udatta,?_⟩,?_⟩
  · change some Batch.B134.Pitch.udatta ∈ (leftPitch d).map liftTone
    cases d <;> decide
  · refine ⟨List.replicate (rightLength r k) none,(FirstAccent.low_iff ..).mpr rfl,?_⟩
    simp [kept,Batch.B132.lows,liftTone]

def accent (d : First) (s : Subject) (r : Rank) (k : Tail) : Option Pattern :=
  if proposalHigh d s r k then some (lastMember (form d s r k))
  else if fallback d r k then some (kept d r k) else none

-- connects: Panini.Certified.PitchExceptions | Panini.Certified.FirstAccent | priority | An eligible act count displaces the licensed first accent. Otherwise the original first accent survives, including with kap.
theorem priority (d : First) (s : Subject) (r : Rank) (k : Tail) :
    accent d s r k = some (expected d s k) := by
  have a : lastMember (form d s r k) = acute (before d + 3) (extra k) := by
    cases d <;> cases r <;> cases k <;> rfl
  have b : kept d r k = acute (before d) (3 + extra k) := by
    cases d <;> cases r <;> cases k <;> rfl
  by_cases h : Moves d s <;> simp [accent,high_iff,fallback_ok,expected,a,b,h]

abbrev Output := String × Tail × Pattern

def branch (i : Input) (r : Rank) (k : Tail) : List (Rank × Output) :=
  if survives i r k then
    (accent i.first i.subject r k).toList.map fun p => (r,head r,k,p)
  else []

def run (i : Input) : List (Rank × Output) :=
  (prepare i).toList.flatMap fun r => branch i r .ka ++ branch i r .plain

def Evidence (i : Input) (r : Rank) (o : Output) :=
  Source i r ∧ Joined i ∧ o.1 = head r ∧ o.2.2 = expected i.first i.subject o.2.1

def Domain (i : Input) := Joined i ∧ ∃ r, Source i r

theorem branch_iff (i : Input) (r : Rank) (k : Tail) (t : Rank) (o : Output) :
    (t,o) ∈ branch i r k ↔
      Joined i ∧ t = r ∧ o = (head r,k,expected i.first i.subject k) := by
  by_cases j : Joined i <;> simp [branch,survives_iff,j,priority]

-- connects: Panini.Whole.Appetite | Panini.Certified.PitchExceptions | sound_complete | Derive lexical prathama or an actual tīya ordinal from the count, then place the primary pitch on the selected member of the joined compound.
-- connects: Panini.Whole.FinalKap | Panini.Certified.FirstAccent | sound_complete | Only licensed compound endings can carry the retained contour when the exception fails.
theorem sound_complete (i : Input) (r : Rank) (o : Output) :
    (r,o) ∈ run i ↔ Evidence i r o := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,prepare_iff,
    List.mem_append,branch_iff]
  constructor
  · rintro ⟨t,h,⟨j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩⟩ <;> exact ⟨h,j,rfl,rfl⟩
  · obtain ⟨w,k,p⟩ := o
    change (Source i r ∧ Joined i ∧ w = head r ∧ p = expected i.first i.subject k) → _
    rintro ⟨h,j,rfl,rfl⟩
    refine ⟨r,h,?_⟩
    cases k
    · exact .inr ⟨j,rfl,rfl⟩
    · exact .inl ⟨j,rfl,rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ r o, Evidence i r o := by
  constructor
  · rintro ⟨j,r,s⟩
    exact ⟨r,(head r,.plain,expected i.first i.subject .plain),s,j,rfl,rfl⟩
  · rintro ⟨r,_,s,j,_⟩
    exact ⟨j,r,s⟩

def grammar : Pass Input Rank Output := ⟨Domain,Evidence,run,sound_complete,progress⟩

theorem productive (i : Input) : run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

/-- No earlier choice is lost and no extra contour slips past either
priority test. Both paths expose the same right stem. -/
theorem continues (i : Input) (r : Rank) (h : Source i r) (v : Joined i) :
    run i = [(r,head r,.ka,expected i.first i.subject .ka),
             (r,head r,.plain,expected i.first i.subject .plain)] := by
  simp [run,(prepare_iff ..).mpr h,branch,survives_iff,v,priority]

/-- Structural filtering of the finite record list, one inner plan,
two bounded compound-history queries and one pitch decision per ending. -/
theorem bounded (i : Input) : (run i).length ≤ 2 := by
  by_cases d : Domain i
  · obtain ⟨v,r,h⟩ := d
    rw [continues i r h v]
    exact Nat.le_refl 2
  · have empty : run i = [] := by
      apply Classical.byContradiction
      intro h
      exact d ((productive i).mp h)
    simp [empty]

/-- Reading the peak alone recovers the semantic exception, independently
of whether ka was chosen. Indices here are zero-based. -/
theorem readback (i : Input) (o : Output) (h : o ∈ grammar.outputs i) :
    o.2.2.idxOf .udatta = before i.first + 3 ↔ Moves i.first i.subject := by
  obtain ⟨r,e⟩ := (grammar.realizes i o).mp h
  have pitch : o.2.2 = expected i.first i.subject o.2.1 := e.2.2.2
  rw [pitch,expected]
  split <;> rename_i m
  · rw [(Batch.B132.one_peak ..).2.1]
    exact iff_of_true rfl m
  · rw [(Batch.B132.one_peak ..).2.1]
    exact iff_of_false (by omega) m

private def trip : Input :=
  {first := .idam, subject := .journey,owner := 8,
   left := ⟨1,4,some .nom⟩,right := ⟨2,4,some .nom⟩}

private def twice : Input :=
  {trip with
    earlier := [(8,.meal),(7,.journey),(8,.journey)],
    inner := some (.gen,.completesCount)}

/-- Kāśikā's idam-prathama and idam-prathama-ka. In a count of
things the high returns to the second vowel of idam. -/
theorem contrast :
    grammar.outputs trip =
      [("praTama",.ka,acute 4 1),("praTama",.plain,acute 4 0)] ∧
    grammar.outputs {trip with subject := .thing} =
      [("praTama",.ka,acute 1 4),("praTama",.plain,acute 1 3)] ∧
    grammar.outputs {trip with first := .yad} =
      [("praTama",.ka,acute 0 4),("praTama",.plain,acute 0 3)] := by
  decide +kernel

/-- Only one earlier journey has this owner. The unextended forms
occur in the commentary, the corresponding ka variants are predicted. -/
theorem witness :
    grammar.outputs twice =
      [("dvitIya",.ka,acute 4 1),("dvitIya",.plain,acute 4 0)] ∧
    grammar.outputs {twice with first := .tad,earlier := (8,.journey) :: twice.earlier} =
      [("tftIya",.ka,acute 3 1),("tftIya",.plain,acute 3 0)] := by
  decide +kernel

theorem controls :
    run {twice with inner := some (.acc,.completesCount)} = [] ∧
    run {twice with inner := some (.gen,.physicalFilling)} = [] ∧
    run {twice with right.ref := 3} = [] ∧
    run {twice with prior := [(.tatpurusa,[1,2])]} = [] ∧
    ("dvitIya",.ka,acute 5 0) ∉ grammar.outputs twice ∧
    ("dvitIya",.plain,acute 1 3) ∉ grammar.outputs twice := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Panini.Whole.NameTone
