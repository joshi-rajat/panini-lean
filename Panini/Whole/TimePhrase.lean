import Panini.Whole.TimeEdge

/-!
# A time noun and an explicit adverb in continuous spelling

This branch uses an ordinary masculine short-a noun, two construals,
and the three adverbs for which a marked instruction has been supplied.
The noun denotes the time locus, with no duration or attainment reading.
-/

namespace Panini.Whole.Repetition
open Batch B115 Integration
open Derivation.KrtCases (Numeral)
open B063 (Count)
open Nominal (Numbered BaseOf)

structure Phrase where
  link : Link
  stem : String
  periods : Nat
  numeral : Numeral
  scope : CountScope
  events : List Event
  window : Nat

def Phrase.input (q : Phrase) := exactInput q.numeral q.scope q.events q.window
def Phrase.edit (q : Phrase) := suffix q.numeral

def noun (q : Phrase) (broad rel : Bool) : Construction.Input Certified.Genitives.Frequency :=
  ⟨view q.link broad rel q.edit,q.stem,.masc,q.periods⟩

def supported (q : Phrase) :=
  q.link.temporal && q.link.spoken && q.link.counted == q.link.predicate &&
    (adverbs q.input [] .first .sg).contains q.edit

def Supported (q : Phrase) :=
  q.link.temporal = true ∧ q.link.spoken = true ∧ q.link.counted = q.link.predicate ∧
    Matches q.numeral q.scope q.events

theorem supported_iff (q : Phrase) : supported q = true ↔ Supported q := by
  simp [supported,Supported,Phrase.input,Phrase.edit,retained,edits_iff,grant,and_assoc]

theorem requirement {q : Phrase} (h : Supported q) (broad rel : Bool) :
    Condition q.link broad rel q.edit ↔ Free q.link := by
  have e : q.edit ≠ .sakrtSuc := by
    unfold Phrase.edit
    cases q.numeral <;> simp [suffix]
  exact and_iff_left fun _ => ⟨h.1,h.2.1,h.2.2.1,.inr e⟩

def select (s broad rel : Bool) (q : Phrase) :=
  (Related.test.plan.before s).outputs (noun q broad rel)

theorem tails {q : Phrase} {b : String} {n : Count} (h : Supported q)
    (hb : BaseOf q.stem b) (p : Numbered q.periods n) (s broad rel : Bool) :
    select s broad rel q =
      (if Certified.CaseAssignment.pending (argument q.link) then
        [⟨b,Nominal.underlying .masc (row rel) n⟩] else []) := by
  rw [select,Construction.before_outputs _ _ _ b n hb p]
  let y := (noun q broad rel).context
  let cs := Related.test.plan.rows y (Grammar.Roles.nominalCount n)
  have hc (c) : c ∈ cs ↔ Free q.link ∧ c = row rel := by
    rw [Related.test.plan.exactRows,Related.choice]
    exact (choice ..).trans (and_congr_left' (requirement h broad rel))
  split
  · rename_i f
    have g := (Certified.CaseAssignment.exactScope.iff_spec _).mp f
    have t := UniqueRow.singleton (l := cs) (c := row rel)
      (Related.test.nodup ..) (fun c => (hc c).trans (and_iff_right g))
    rw [show Related.test.plan.rows _ _ = _ from t]
    rfl
  · rename_i f
    have g := mt (Certified.CaseAssignment.exactScope.iff_spec _).mpr f
    have t : cs = [] := List.eq_nil_iff_forall_not_mem.mpr fun c a => g ((hc c).mp a).1
    rw [show Related.test.plan.rows _ _ = _ from t]
    rfl

def merge (m : Numeral) (z : Nominal.Tail) :=
  (bound (Grammar.Paradigm.nasal (Nominal.scan z.base) z.text) m).map (z.base ++ ·)

def generate (s broad rel : Bool) (q : Phrase) :=
  if supported q then (select s broad rel q).flatMap (merge q.numeral)
  else []

def written (b : String) (rel : Bool) (n : Count) (m : Numeral) :=
  (account (Nominal.scan b) rel n m).map (b ++ ·)

def Ready (q : Phrase) := Supported q ∧ Free q.link

theorem inventory {q : Phrase} {b : String} {n : Count} (r : Ready q)
    (hb : BaseOf q.stem b) (p : Numbered q.periods n) (s broad rel : Bool) :
    generate s broad rel q = written b rel n q.numeral := by
  rw [generate,if_pos ((supported_iff _).mpr r.1),tails r.1 hb p,
    if_pos ((Certified.CaseAssignment.exactScope.iff_spec _).mpr r.2)]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact congrArg (List.map (b ++ ·)) (calculated (Nominal.scan b) rel n q.numeral)


def Accepts (q : Phrase) := Ready q ∧ (∃ b, BaseOf q.stem b) ∧ 0 < q.periods

theorem inputs {s broad rel : Bool} {q : Phrase} {w : String}
    (h : w ∈ generate s broad rel q) : Accepts q := by
  unfold generate at h
  split at h
  · rename_i u
    have a := (supported_iff q).mp u
    obtain ⟨z,m,_⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨t,_⟩,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨⟨b,hb⟩,hn,v,_⟩ := ((Related.test.plan.before_iff ..).mp p).1
    have c := ((choice ..).mp ((Related.choice ..).mp v)).1
    exact ⟨⟨a,(requirement a broad rel).mp c⟩,⟨b,hb⟩,
      (Alternating.has_number _).mpr ⟨_,hn⟩⟩
  · contradiction

-- connects: Panini.Whole.TimeCase | Panini.Whole.TimeEdge | phrase_iff | Read the complete string back against the event list, the temporal link, the period count, the noun spelling and its grammatical analysis.
theorem phrase_iff (s broad rel : Bool) (q : Phrase) (w : String) :
    w ∈ generate s broad rel q ↔
      Ready q ∧ ∃ b n, BaseOf q.stem b ∧ Numbered q.periods n ∧ w ∈ written b rel n q.numeral := by
  constructor
  · intro h
    obtain ⟨r,⟨b,hb⟩,j⟩ := inputs h
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp j
    exact ⟨r,b,n,hb,hn,by rwa [inventory r hb hn s broad rel] at h⟩
  · rintro ⟨r,b,n,hb,hn,h⟩
    rwa [inventory r hb hn s broad rel]

theorem progress (s broad rel : Bool) (q : Phrase) :
    generate s broad rel q ≠ [] ↔ Accepts q := by
  constructor
  · intro h
    obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ h
    exact inputs m
  · rintro ⟨r,⟨b,hb⟩,j⟩
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp j
    rw [inventory r hb hn s broad rel,written,ne_eq,List.map_eq_nil_iff]
    exact inhabited _ _ _ _

theorem invariant (q : Phrase) (s s' broad broad' rel : Bool) :
    generate s broad rel q = generate s' broad' rel q := by
  by_cases h : Accepts q
  · obtain ⟨r,⟨b,hb⟩,j⟩ := h
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp j
    rw [inventory r hb hn,inventory r hb hn]
  · have z (f g : Bool) := Classical.byContradiction (mt (progress f g rel q).mp h)
    exact (z s broad).trans (z s' broad').symm

end Panini.Whole.Repetition
