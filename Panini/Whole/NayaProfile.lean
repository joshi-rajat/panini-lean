import Panini.Whole.NayaGrammar

/-!
# Which combinations of local rule answers can actually occur?

All four tests are on one input. A verbally inferred benefit and a
benefit explicitly signalled by a word are mutually exclusive under
this reading. Every remaining combination has a witness.
-/

namespace Panini.Whole.Naya
open Batch Certified
open B018 (Pada)

def consistent (r : Record) := !(r.verb && r.cue)

def choices (r : Record) : List Pada :=
  if r.sense || r.object || r.verb then [.atmane]
  else if r.cue then [.parasmai,.atmane] else [.parasmai]

theorem summary (x : Input) :
    consistent (record x) = true ∧ series x = choices (record x) := by
  obtain ⟨a,b,c,d⟩ := grounds x
  constructor
  · simp only [consistent,record,Bool.not_eq_true',← Bool.not_eq_true,
      Bool.and_eq_true,c,d]
    exact fun ⟨⟨_,k⟩,h⟩ => k h
  · have f : RemainingVoices.defaultRun (residual x) =
        !(special x || internal x || direct x) :=
      Bool.eq_iff_iff.mpr (by simp only [residue,Must,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,a,b,c,or_assoc])
    rw [series,f,choices,record]
    cases special x <;> cases internal x <;> cases direct x <;> rfl

def sample (b : Pre) (r : Record) : Input :=
  {speech := ⟨8,.request,⟨3,1⟩,some ⟨.yusmad,3,.understood⟩,false⟩,
   pre := b,links := [8],bhvadi := [lead],
   senses := if r.sense then [(8,.honour)] else [],
   args := if r.object then [{event := 8,role := .object,locus := some 3}] else [],
   facts := if r.cue then [(8,.principal 4 3),(8,.cue 4 3)]
      else if r.verb then [(8,.principal 4 3)] else []}

theorem sample_ok (b : Pre) (r : Record) : Eligible (sample b r) := by
  rw [← accepted]
  cases b <;> rfl

theorem sample_record (b : Pre) (r : Record) (h : consistent r = true) :
    record (sample b r) = r := by
  obtain ⟨s,o,v,c⟩ := r
  cases s <;> cases o <;> cases v <;> cases c <;> first | rfl | contradiction

def all : List Record :=
  ([false,true].flatMap fun s => [false,true].flatMap fun o =>
    [false,true].flatMap fun v => [false,true].map (Record.mk s o v)).filter consistent

theorem feasible (r : Record) : r ∈ all ↔ consistent r = true := by
  obtain ⟨s,o,v,c⟩ := r
  cases s <;> cases o <;> cases v <;> cases c <;> decide

theorem profiles (b : Pre) (r : Record) :
    r ∈ all ↔ ∃ x, Eligible x ∧ x.pre = b ∧ record x = r := by
  rw [feasible]
  constructor
  · exact fun h => ⟨_,sample_ok b r,rfl,sample_record b r h⟩
  · rintro ⟨x,_,_,rfl⟩
    exact (summary _).1

def possible (p : Pada) := all.filter fun r => (choices r).contains p
def observations (ps : List Pada) := all.filter fun r => choices r == ps

theorem counts :
    all.length = 12 ∧ all.Nodup ∧
    (possible .parasmai).length = 2 ∧ (possible .atmane).length = 11 ∧
    (observations [.parasmai]).length = 1 ∧ (observations [.atmane]).length = 10 ∧
    (observations [.parasmai,.atmane]).length = 1 := by decide

end Panini.Whole.Naya
