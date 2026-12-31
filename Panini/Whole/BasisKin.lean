import Panini.Certified.Opening
import Panini.Whole.StopChange

/-!
# Recover the nasal of vañc from the articulation of the resulting stop

StopChange.finish uses an enumerated Homorganic relation. Here the same
post-7.3 stop drives a search through all 42 distinct sound representatives.
Keep the fixed nasal pronunciation and compare oral place and internal
effort, excluding mixed vowel-consonant pairs. No optional nasal variants
are required before these two stops. Anusvāra itself is the input to
8.4.58, outside the inventory of proposed oral representatives.

Kāśikā on nasal production, the two oral features and the mixed exclusion
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.10.htm
Kāśikā and Nyāsa on internal anusvāra taking the following class
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
Siddhāntakaumudī 2879 on 7.3.63 contrasts vañcyam and vaṅkyaṃ kāṣṭham.
https://www.premabase.com/siddhanta-kaumudi/p66/textbook/index.html

As in StopChange, return uninflected stems for unprefixed motion or
bending. Event, argument links and obligations are supplied. The anīyar
and obligation cases are predictions. No generalization to other roots,
word-final optionality, accent or doubling.
-/

namespace Panini.Whole.BasisKin

open Certified Initial StopChange
open Batch.B200 (Segment)

def akin (following candidate : Sound) :=
  sameArticulation following candidate && !Opening.excluded (following,candidate)

def fits (following candidate : Sound) := anunasika (channel candidate false) && akin following candidate

def Evidence (following candidate : Sound) :=
  channel candidate false = .both ∧ place following = place candidate ∧ effort following = effort candidate ∧
    ¬Opening.mixed (following,candidate)

theorem fits_iff (following candidate : Sound) : fits following candidate = true ↔ Evidence following candidate := by
  simp [fits,akin,sameArticulation,Evidence,Opening.exactNasal.iff_spec,
    ← Bool.not_eq_true,Opening.exactMixed.iff_spec,and_assoc]

private theorem row (following candidate : Sound) :
    Evidence following candidate ↔ channel candidate false = .both ∧ candidate ∈ Opening.members false following := by
  have kin : Opening.comparable (false,following,candidate) = true ↔ candidate ∈ Opening.members false following :=
    Opening.exactKin.iff_spec _
  rw [← kin]
  simp [Evidence,← Opening.exactMixed.iff_spec,Opening.excluded,
    Opening.comparable,savarna,sameArticulation,and_assoc]

def scan (z : Stop) : List Sound :=
  if medial z == .anusvara then sounds.dropLast.filter (fits z.sound) else []

-- connects: Panini.Certified.Opening | Panini.Whole.StopChange | scan_iff | Intersect the oral relatives of the post-substitution stop with the fixed nasals to recover precisely the internal replacements.
theorem scan_iff (z : Stop) (candidate : Sound) :
    candidate ∈ scan z ↔ Segment.bare candidate ∈ nasals z := by
  have fixed : channel candidate false = .both ↔
      candidate ∈ [Sound.«ñ»,.m,.«ṅ»,.«ṇ»,.n] := by
    rw [← Opening.exactNasal.iff_spec]
    simp [anunasika_sound_iff]
  rw [nasals_iff]
  simp only [scan,medial_eq,beq_self_eq_true,if_true,List.mem_filter,
    mem_sounds_dropLast,true_and,fits_iff,row,fixed]
  cases z <;> simp [Stop.sound,Opening.members,Homorganic] <;>
    cases candidate <;> simp

/-- Membership also determines the list here. Filtering a duplicate-free
inventory cannot introduce extra copies of the selected nasal. -/
theorem recovered (z : Stop) : (scan z).map Segment.bare = nasals z := by
  have nd : (scan z).Nodup := by
    simp only [scan,medial_eq,beq_self_eq_true,if_true]
    exact sounds_drop_last_nodup.filter _
  obtain ⟨candidate,hn⟩ : ∃ candidate, nasals z = [Segment.bare candidate] := by
    cases z
    · exact ⟨.«ñ»,rfl⟩
    · exact ⟨.«ṅ»,rfl⟩
  have unique (unit : Sound) : unit ∈ scan z ↔ unit = candidate := by simp [scan_iff,hn]
  have hit := (unique candidate).mpr rfl
  rw [hn]
  cases h : scan z with
  | nil => simp [h] at hit
  | cons unit us =>
    have hu := (unique unit).mp (by simp [h])
    subst unit
    rw [h,List.nodup_cons] at nd
    have empty : us = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro other hv
      have eq := (unique other).mp (by simp [h,hv])
      exact nd.1 (eq ▸ hv)
    rw [empty]
    rfl

def emit (j : Junction) :=
  (scan j.finalStop).map fun candidate => (j.affix,spell j (.bare candidate))

/-- Reuse the two upstream passes without consulting the old nasal table. -/
def run (x : Frame) :=
  (select.outputs x).flatMap fun m => (substitute.outputs m).flatMap emit

theorem transfer (x : Frame) : run x = derive x := by
  have e : emit = finish.outputs := by
    funext j
    simp [emit,Pass.outputs,finish,← recovered,List.map_map,Function.comp_def]
  have middle : realize.outputs = fun m => (substitute.outputs m).flatMap finish.outputs :=
    funext (Pass.outputs_chain substitute finish feeds)
  rw [run,e,derive,pipeline,Pass.outputs_chain,middle]

-- connects: Panini.Certified.Opening | Panini.Whole.StopChange | sound_complete | Carry the articulation search after the motion and necessity vetoes through to the complete ending and stem criterion.
theorem sound_complete (x : Frame) (a : Ending) (w : String) :
    (a,w) ∈ run x ↔ Licensed x a w := by
  rw [transfer,StopChange.complete]

theorem progress (x : Frame) (h : Domain x) :
    (.aniyar,"vañcanīya") ∈ run x ∧ ∀ a, ∃ w, (a,w) ∈ run x := by
  rw [transfer]
  exact StopChange.progress x h

/-- Two possible attachments, one finite inventory scan for each. -/
theorem bound (x : Frame) : (run x).length ≤ 2 := by
  rw [transfer]
  rcases StopChange.bound x with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]

theorem contrast :
    (.nyat,"vaṅkya") ∈ run wood ∧
    (.nyat,"vañcya") ∈ run {wood with sense := .motion} ∧
    (.nyat,"vañkya") ∉ run wood ∧
    (.nyat,"vaṅcya") ∉ run {wood with sense := .motion} := by
  simp [sound_complete,Licensed,Domain,HasObject,wood,tailText]

/-- Oral c has the right place and effort but lacks nasality. Dental n
has the right effort but the wrong place. The i–ś pair is excluded even
under the shared open effort of Initial. -/
theorem controls :
    akin .c .c = true ∧ fits .c .c = false ∧
    fits .c .n = false ∧ fits .k .«ñ» = false ∧
    sameArticulation .i .«ś» = true ∧ akin .i .«ś» = false := by decide

end Panini.Whole.BasisKin
