import Panini.Whole.PlutaDuration
import Panini.Whole.Pass

/-!
# Optional protraction in replies

The Kāśikā's examples of 8.2.93 end in the particle hi. We restrict
answers to this order. The question must be the one answered. For 8.2.94
the reply recalls the very thesis dislodged by reasoning. Its target is
the sentence end, irrespective of particle status. In both cases the
choice to prolong inherits the high final ṭi prescription of 8.2.82.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.94.htm

The discourse analysis, identity of the issue, particle analysis and
incoming tones are supplied. Earlier nuclei have already been scanned.
We read the last word from the project's unaccented SLP1 inventory.
We give its nuclear projection in the complete reply, with separate
mātrā measurements only for newly prolonged vowels. The timing uses
PlutaDuration before further changes to diphthongs. No judgement of
the argument, generation of the original question, special calls, or
arbitration with other prescriptions is attempted. Rejection means
that neither of these two optional prescriptions supplies a reading.
-/

namespace Panini.Whole.ReplyLength

open Batch Certified Grammar.Phonemes
open WordEndings (Exchange Dialogue Line Timed Span Last LastOrSame changeLast changeLast_iff)
open Pluta (Beat line note raised timings time clock)

inductive Prior where
  | question | thesis | other
  deriving DecidableEq

structure Reply where
  prior : Prior
  previous : Nat
  refutedByReason : Option Nat := none
  act : Exchange
  topic : Nat
  particle : Bool := false
  earlier : List Beat := []
  word : String
  tones : B183.Contour

/-- Discourse requirements independent of the proposed pitch and quantity. -/
def Linked (q : Reply) :=
  (q.act = .answer ∧ q.prior = .question ∧ q.previous = q.topic ∧
    q.particle = true ∧ q.word = "hi") ∨
  (q.act = .challenge ∧ q.prior = .thesis ∧
    q.refutedByReason = some q.previous ∧ q.previous = q.topic)

def Domain (q : Reply) :=
  Linked q ∧ (∃ ps, slp ps = q.word) ∧
  B132.nuclei q.word = q.tones.length ∧ q.tones ≠ []

def scan (q : Reply) :=
  (readSLP? q.word).bind fun ps => Pluta.assign (Pluta.sites ps) q.tones

def Reading (q : Reply) (xs : List Beat) :=
  ∃ ps, slp ps = q.word ∧ Pluta.Aligned ps q.tones xs

theorem scan_iff (q : Reply) (xs : List Beat) :
    scan q = some xs ↔ Reading q xs := by
  simp [scan, Option.bind_eq_some, readSLP_iff, Pluta.assign_iff, Reading, Pluta.Aligned]

theorem ready (q : Reply) :
    Domain q ↔ ∃ xs, Reading q xs ∧ Linked q ∧ xs ≠ [] := by
  constructor
  · rintro ⟨h,⟨ps,p⟩,n,e⟩
    obtain ⟨xs,j⟩ := (Pluta.assigned (Pluta.sites ps) q.tones).mpr
      (by rw [Pluta.vowels,p,n])
    have a := (Pluta.assign_iff ..).mp j
    refine ⟨xs,⟨ps,p,a⟩,h,?_⟩
    intro g
    have l := a.2
    simp [g,e] at l
  · rintro ⟨xs,⟨ps,p,a,b⟩,h,e⟩
    have l := congrArg List.length b
    simp only [List.length_map] at l
    refine ⟨h,⟨ps,p⟩,?_,?_⟩
    · rw [← p,← Pluta.vowels,← a,List.length_map,l]
    · intro g
      simp [g,e] at l

def context (q : Reply) (s : Span) : Dialogue :=
  {kind := q.act, preceding := q.previous, refersTo := q.topic,
   wasQuestion := q.prior == .question,
   refutedByReason := q.prior == .thesis && q.refutedByReason == some q.previous,
   particle := if q.particle then q.word else "", span := s}

/-- The hi test sees the particle alone. The challenge test sees the full reply. -/
def approved (q : Reply) (xs : List Beat) (v : Line) :=
  WordEndings.hi (context q ⟨line xs,v⟩) ||
  WordEndings.challenge (context q ⟨line q.earlier ++ line xs,line q.earlier ++ v⟩)

private theorem same_end (p u v : Line) (ne : u ≠ []) :
    LastOrSame ⟨p ++ u,p ++ v⟩ .high ↔ LastOrSame ⟨u,v⟩ .high := by
  rw [LastOrSame,LastOrSame,← changeLast_iff,← changeLast_iff]
  cases h : u.reverse with
  | nil => simp at h; contradiction
  | cons x a =>
    simp [changeLast,List.reverse_append,h,WordEndings.changeFirst,ne]

theorem approved_iff (q : Reply) (xs : List Beat) (v : Line) (ne : xs ≠ []) :
    approved q xs v = true ↔ Linked q ∧ LastOrSame ⟨line xs,v⟩ .high := by
  have p : (if q.particle then q.word else "") = "hi" ↔
      q.particle = true ∧ q.word = "hi" := by cases q.particle <;> simp
  have nz : line xs ≠ [] := by simp [line,ne]
  rw [approved,Bool.or_eq_true,WordEndings.exactHi.iff_spec,
    WordEndings.exactChallenge.iff_spec,Linked,or_and_right]
  simp only [WordEndings.HiSpec,WordEndings.ChallengeSpec,context,p,
    Bool.and_eq_true,beq_iff_eq,same_end _ _ _ nz,and_assoc]

abbrev Output := Line × List Timed

def branches (q : Reply) (xs : List Beat) : List Output :=
  if xs.isEmpty then [] else
    ((line xs :: (changeLast .high (line xs)).toList).filter (approved q xs)).map
      fun v => (line q.earlier ++ v,timings (line q.earlier ++ v))

def plain (q : Reply) (xs : List Beat) : Output :=
  (line q.earlier ++ line xs,[])

def long (q : Reply) (a : List Beat) (x : Beat) : Output :=
  (line q.earlier ++ (line a ++ [raised x]),[time (raised x)])

private theorem unmarked (xs : List Beat) :
    (line xs).filter (·.pluta) = [] := by
  exact List.length_eq_zero_iff.mp (Pluta.original xs)

theorem pair (q : Reply) (a : List Beat) (x : Beat) (h : Linked q) :
    branches q (a ++ [x]) = [plain q (a ++ [x]),long q a x] := by
  have ok := approved_iff q (a ++ [x]) (line (a ++ [x])) (by simp)
  have u := ok.mpr ⟨h,.inr ⟨by simp [line],rfl⟩⟩
  have last : Last ⟨line (a ++ [x]),line a ++ [raised x]⟩ .high :=
    (Pluta.last_iff ..).mpr ⟨a,x,rfl,rfl⟩
  have c := (changeLast_iff ..).mpr last
  have v := (approved_iff q (a ++ [x]) _ (by simp)).mpr ⟨h,.inl last⟩
  change changeLast .high (line (a ++ [x])) = some (line a ++ [raised x]) at c
  have r : (raised x).pluta = true := rfl
  simp [branches,c,u,v,plain,long,timings,List.filter_append,unmarked,r]

theorem veto (q : Reply) (xs : List Beat) (h : ¬ Linked q) : branches q xs = [] := by
  by_cases e : xs = []
  · simp [branches,e]
  have reject (v : Line) : approved q xs v = false := by
    simp [← Bool.not_eq_true,approved_iff q xs v e,h]
  simp [branches,reject]

/-- A complete hearing either preserves the entire unmarked line or has
one final high vowel with a matching three-mātrā measurement. -/
def Hearing (q : Reply) (xs : List Beat) (o : Output) :=
  o = (line q.earlier ++ line xs,[]) ∨
  ∃ a x t, xs = a ++ [x] ∧
    o = (line q.earlier ++ (line a ++ [⟨(note x).vowel,.high,true⟩]),[t]) ∧
    clock ⟨(note x).vowel,.high,true⟩ t = true ∧
    t.tone = .high ∧ (t.components.map Prod.snd).sum = 3

theorem branches_iff (q : Reply) (xs : List Beat) (o : Output) :
    o ∈ branches q xs ↔ Linked q ∧ xs ≠ [] ∧ Hearing q xs o := by
  constructor
  · intro m
    have h : Linked q := by
      apply Classical.byContradiction
      intro bad
      rw [veto q xs bad] at m
      contradiction
    have ne : xs ≠ [] := by intro e; simp [e,branches] at m
    refine ⟨h,ne,?_⟩
    obtain ⟨a,x,rfl⟩ := Pluta.terminal ne
    rw [pair q a x h,List.mem_cons,List.mem_singleton] at m
    rcases m with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨a,x,time (raised x),rfl,rfl,
        (Pluta.duration_iff ..).mpr ⟨rfl,rfl⟩,Pluta.three (raised x)⟩
  · rintro ⟨h,ne,k⟩
    rcases k with rfl | ⟨a,x,t,rfl,rfl,j,_⟩
    · obtain ⟨a,x,rfl⟩ := Pluta.terminal ne
      rw [pair q a x h]
      exact List.mem_cons_self
    · obtain ⟨_,rfl⟩ := (Pluta.duration_iff ..).mp j
      rw [pair q a x h]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

def run (q : Reply) : List (List Beat × Output) :=
  (scan q).toList.flatMap fun xs => (branches q xs).map (xs,·)

def Allows (q : Reply) (xs : List Beat) (o : Output) :=
  Reading q xs ∧ Linked q ∧ xs ≠ [] ∧ Hearing q xs o

-- connects: Panini.Certified.WordEndings | Panini.Whole.PlutaDuration | complete | Feed the particle and sentence alternatives through the duration test on the actual changed reply.
theorem complete (q : Reply) (xs : List Beat) (o : Output) :
    (xs,o) ∈ run q ↔ Allows q xs o := by
  simp [run,Option.mem_def,scan_iff,branches_iff,Allows]

theorem progress (q : Reply) : Domain q ↔ ∃ xs o, Allows q xs o := by
  rw [ready]
  exact ⟨fun ⟨xs,r,h,e⟩ => ⟨xs,plain q xs,r,h,e,.inl rfl⟩,
    fun ⟨xs,_,r,h,e,_⟩ => ⟨xs,r,h,e⟩⟩

def grammar : Pass Reply (List Beat) Output where
  accepts := Domain
  allows := Allows
  run := run
  checked := complete
  progress := progress

/-- A witness for both continuations, even when the incoming tone is high. -/
theorem outcomes (q : Reply) (h : Domain q) :
    ∃ a x, grammar.outputs q = [plain q (a ++ [x]),long q a x] ∧
      plain q (a ++ [x]) ≠ long q a x := by
  obtain ⟨xs,r,k,ne⟩ := (ready q).mp h
  obtain ⟨a,x,rfl⟩ := Pluta.terminal ne
  refine ⟨a,x,?_,by simp [plain,long]⟩
  change (run q).map Prod.snd = _
  rw [run,(scan_iff ..).mpr r]
  simp [pair q a x k]

/-- The parser and tone assignment recurse down finite lists. The one
successful alignment, if any, produces at most two candidates. -/
theorem bound (q : Reply) : (run q).length ≤ 2 := by
  by_cases h : Domain q
  · obtain ⟨a,x,e,_⟩ := outcomes q h
    change (run q).map Prod.snd = _ at e
    simpa using Nat.le_of_eq (congrArg List.length e)
  · have e : run q = [] := by
      apply Classical.byContradiction
      exact fun ne => h ((grammar.productive q).mpr ne)
    simp [e]

/-- Read the inherited heading at the two internal observer positions.
This is a test of a whole response, distinct from the discourse filters. -/
def inherited (q : Reply) (xs : List Beat) (v : Line) :=
  let observer : ConsonantChoice.PlaceInText :=
    if q.act = .answer then ⟨3781,by decide⟩ else ⟨3782,by decide⟩
  ConsonantChoice.defaultPitch ⟨observer,⟨line q.earlier ++ line xs,v⟩⟩

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.WordEndings | inherits | The inherited high final ṭi applies exactly on the measured alternative of a licensed reply.
theorem inherits (q : Reply) (xs : List Beat) (o : Output) (m : (xs,o) ∈ run q) :
    inherited q xs o.1 = true ↔ o.2 ≠ [] := by
  have eq : inherited q xs o.1 = true ↔
      Last ⟨line q.earlier ++ line xs,o.1⟩ .high := by
    unfold inherited
    rw [ConsonantChoice.exactDefaultPitch.iff_spec]
    split <;> simp [ConsonantChoice.DefaultPitchSpec]
  rw [eq,← changeLast_iff]
  obtain ⟨_,_,ne,k⟩ := (complete ..).mp m
  rcases k with rfl | ⟨a,x,t,rfl,rfl,_⟩
  · obtain ⟨a,x,rfl⟩ := Pluta.terminal ne
    simp [line,changeLast,WordEndings.changeFirst,List.reverse_append,
      note,WordEndings.prolong]
  · simp [line,changeLast,WordEndings.changeFirst,List.reverse_append,
      note,WordEndings.prolong]

/-! Endings of the Kāśikā examples akārṣaṃ hi and ... ityāttha.
The earlier pitches and numeric identifiers are illustrative. -/
private def replyHi : Reply :=
  {prior := .question, previous := 7, act := .answer, topic := 7, particle := true,
   earlier := [⟨⟨.a,[]⟩,.low⟩,⟨⟨.aa,[]⟩,.high⟩,⟨⟨.a,[]⟩,.low⟩],
   word := "hi", tones := [.anudatta]}

private def recall : Reply :=
  {prior := .thesis, previous := 3, refutedByReason := some 3,
   act := .challenge, topic := 3, word := "ityAtTa",
   tones := [.anudatta,.udatta,.anudatta]}

theorem answers :
    grammar.outputs replyHi =
      [(line replyHi.earlier ++ [⟨.i,.low,false⟩],[]),
       (line replyHi.earlier ++ [⟨.i,.high,true⟩],[⟨.high,[(.i,3)]⟩])] ∧
    grammar.outputs {replyHi with topic := 8} = [] ∧
    grammar.outputs {replyHi with particle := false} = [] ∧
    grammar.outputs {replyHi with tones := []} = [] := by decide

theorem challenges :
    grammar.outputs recall =
      [([⟨.i,.low,false⟩,⟨.aa,.high,false⟩,⟨.a,.low,false⟩],[]),
       ([⟨.i,.low,false⟩,⟨.aa,.high,false⟩,⟨.a,.high,true⟩],[⟨.high,[(.a,3)]⟩])] ∧
    grammar.outputs {recall with refutedByReason := none} = [] ∧
    grammar.outputs {recall with refutedByReason := some 4} = [] ∧
    grammar.outputs {recall with prior := .question} = [] := by decide

end Panini.Whole.ReplyLength
