import Panini.Whole.Resolution
import Panini.Certified.ConsonantChoice

/-!
# Finishing the nominal tail

Only the s and t of the pre-pause table require changes at the right
edge. The remaining nasal test is restricted to the internal n of ena,
ānām and āni. It never changes a pre-existing nasal in the lexical stem.
All other uses of these functions have only an algorithmic interpretation.
-/
namespace Panini.Whole.Nominal
open Batch Integration Certified.ConsonantChoice

/-- Use the two local decisions in sequence. In particular 8.4.56
sees a d and is free to keep it. -/
def dentals : List Sound :=
  if finalVoiced {x := .t, out := .d} then
    [Sound.t,.d].filter (fun outcome => pause {x := .d, out := outcome})
  else []

-- coverage: 8.2.39 | dental_exact | The voiced dental from the ablative is the input to the optional pause operation.
-- coverage: 8.4.56 | dental_exact | Exhaust both permitted dental outputs and exclude every other proposal, including another place of articulation.
theorem dental_exact (outcome : Sound) :
    outcome ∈ dentals ↔ ∃ voicedSound : Sound, FinalVoicedSpec {x := .t, out := voicedSound} ∧
      PauseSpec {x := voicedSound, out := outcome} := by
  have voiced (voicedSound : Sound) : FinalVoicedSpec {x := .t, out := voicedSound} ↔ voicedSound = .d := by
    simp [FinalVoicedSpec, Voice]
  have atPause : PauseSpec {x := .d, out := outcome} ↔ outcome = .d ∨ outcome = .t := by
    simp [PauseSpec,Car]
  simp only [voiced, exists_eq_left,atPause]
  rw [show dentals = [.t,.d] by decide]
  simp [or_comm]

def edges (x : String) : List String :=
  match x.data.reverse with
  | 's' :: rs => (Conflict.Transfer.Trace.finish rs.reverse).toList
  | 't' :: rs => dentals.map fun sound => String.mk (rs.reverse ++ [B175.code sound])
  | _ => [x]

/-- State the admissible spellings independently of the routines. -/
def AtPause (x y : String) : Prop :=
  match x.data.reverse with
  | 's' :: rs => y.data = rs.reverse ++ ['ḥ']
  | 't' :: rs => y.data = rs.reverse ++ ['t'] ∨ y.data = rs.reverse ++ ['d']
  | _ => y = x

theorem edges_iff (x y : String) : y ∈ edges x ↔ AtPause x y := by
  unfold edges AtPause
  split
  · rw [Conflict.Transfer.Trace.final_s]
    cases y
    simp
  · rw [show dentals = [.t,.d] by decide]
    cases y
    simp [B175.code]
  · simp

theorem edges_total (x : String) : ∃ y, AtPause x y := by
  unfold AtPause
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,.inl rfl⟩
  · exact ⟨_,rfl⟩

-- connects: Panini.PluralTrace | Panini.Grammar.Paradigm | edges_agree | The ru path and dental alternatives agree with the previous table on arbitrary tails.
theorem edges_agree (x : String) : edges x = Grammar.Paradigm.pause x := by
  unfold edges Grammar.Paradigm.pause
  split
  · rename_i rs h
    rw [Conflict.Transfer.Trace.final_s, h]
    simp only [(B188.ruBoundary _).1]
    rfl
  · rename_i rs h
    rw [h]
    rfl
  · rename_i ns nt
    split
    · rename_i rs h
      exact (ns _ h).elim
    · rename_i rs h
      exact (nt _ h).elim
    · rfl

def scan (b : String) : Bool := Retroflex.nasalAfter b == 'R'

theorem scan_iff (b : String) : scan b = true ↔ Retroflex.Live b := by
  rw [scan,beq_iff_eq,Retroflex.live_iff]

/-- History retains the tail at pause and the result of scanning
the lexical prefix. In particular final n in -ān is left untouched. -/
def writes (live : Bool) (x : String) : String :=
  if live then
    match x.data with
    | v :: 'n' :: z :: rest => String.mk (v :: 'ṇ' :: z :: rest)
    | _ => x
  else x

theorem writes_agree (live : Bool) (x : String) :
    writes live x = Grammar.Paradigm.nasal live x := by
  cases live with
  | false => rfl
  | true =>
    simp only [writes, if_true, Grammar.Paradigm.nasal]
    split
    · rename_i v z rest eq
      rw [eq]
      rfl
    · rename_i ne
      split
      · rename_i v z rest _ eq
        exact (ne _ _ _ eq).elim
      · rfl

def Finished (s : Tail) (t : String × Bool) (word : String) :=
  AtPause s.text t.1 ∧ (t.2 = true ↔ Retroflex.Live s.base) ∧
  word = s.base ++ writes t.2 t.1

def spellings (s : Tail) : List ((String × Bool) × String) :=
  let live := scan s.base
  (edges s.text).map fun x => ((x,live),s.base ++ Grammar.Paradigm.nasal live x)

theorem spellings_iff (s : Tail) (t : String × Bool) (word : String) :
    (t,word) ∈ spellings s ↔ Finished s t word := by
  rcases t with ⟨x,a⟩
  simp only [spellings,List.mem_map, Prod.mk.injEq, Finished, ← scan_iff,
    writes_agree, edges_iff]
  constructor
  · rintro ⟨_,h,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,Iff.rfl,rfl⟩
  · rintro ⟨h,k,rfl⟩
    exact ⟨x,h,⟨rfl,(Bool.eq_iff_iff.mpr k).symm⟩,by rw [Bool.eq_iff_iff.mpr k]⟩

def surface : Pass Tail (String × Bool) String where
  accepts _ := True
  allows := Finished
  run := spellings
  checked := spellings_iff
  progress s := by
    obtain ⟨x,h⟩ := edges_total s.text
    exact iff_of_true trivial ⟨(x,scan s.base),_,h,scan_iff _,rfl⟩

theorem resolution_safe (split : Bool) : (resolution split).Feeds surface :=
  fun _ _ _ _ => trivial

end Panini.Whole.Nominal
