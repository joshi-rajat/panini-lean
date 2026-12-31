import Panini.Whole.HonorClan
import Panini.Whole.SuffixPitch
import Panini.Whole.Nominal
import Panini.Grammar.Phonemes

/-!
# A shared gotra name from the individual pedigrees to the nominative

The head of one analyzed genitive designates the entire set being named.
Member IDs are distinct. Each pedigree is relative to that same founder,
with a complete roster of relevant relatives as in HonorClan. We ask for
the common masculine gotra reading only. A possible yuvan alternative
does not prevent it, but an exclusively yuvan member does. No person is
silently dropped to salvage a smaller group. The input supplies neither
grade, marked affix, grammatical number nor pitch.

In contrast to HonorClan we continue through the svārtha derivative.
In contrast to SuffixPitch we check the rank of every member and use the
same count and effective stem to inflect. Kuñja and Bradhna only. The
first cphañ has c and ñ, the outer ñya has ñ alone. There is no ṅ in
either marker log. SLP1 Y also appears *lexically* in kuYja. The spelling
at pause and the independent stem accent on the four nuclei are reported
separately. No dependent svarita, sentence pitch, compound, mixed rank,
feminine, external plurality, other case or other lineage is claimed.

Kāśikā on the relative distance, exclusive youth and optional changes of rank
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.162.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.163.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.167.htm
Kāśikā and Nyāsa on the two nominative triplets and their accent contrast
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.164.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
The numerical interpretation precedes both loss and ordinary inflection
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
-/

namespace Panini.Whole.FamilyPitch
open Certified
open Batch.B132 (Pattern)
open FamilyNames (Frame Descent Grade)
open Lineage (Pedigree Later Forebear Brother)

structure Input where
  frame : Frame
  counted : Nat
  people : List (Nat × Pedigree)
  tone : Lineage.Tone := .plain

/-- Only the rank calculation is needed. The citation function is never
consulted on the single gotra branch, even in the replay theorem. -/
def person (x : Input) (p : Pedigree) : HonorClan.Request :=
  {frame := x.frame, kin := p, tone := x.tone, cite := fun w => w.base}

def Qualified (x : Input) (p : Pedigree) : Prop :=
  p.male = true ∧ Later p 2 ∧
    (¬ (Later p 3 ∧ (Forebear p ∨ Brother p)) ∨ x.tone = .blame)

def Roster (x : Input) : Prop :=
  x.counted = x.frame.head ∧ (x.people.map Prod.fst).Nodup ∧
    ∀ z ∈ x.people, Qualified x z.2

def accepts (x : Input) : Bool :=
  x.counted == x.frame.head && decide (x.people.map Prod.fst).Nodup &&
    x.people.all fun z =>
      z.2.male && (HonorClan.grades (person x z.2)).contains Grade.gotra

theorem accepts_iff (x : Input) : accepts x = true ↔ Roster x := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,HonorClan.grade_iff,HonorClan.Rank,HonorClan.Mandatory,
    person,Roster,Qualified,and_assoc]

def Scope (x : Input) :=
  Roster x ∧ SuffixPitch.Known x.frame.stem ∧ 0 < x.people.length ∧ Descent x.frame

def job (x : Input) : SuffixPitch.Request :=
  {family := {toFrame := x.frame, grade := .gotra}, number := x.people.length,
   counted := x.counted, intended := x.frame.head}

theorem scope_iff (x : Input) :
    Scope x ↔ Roster x ∧ SuffixPitch.Domain (job x) := by
  simp [Scope,SuffixPitch.Domain,job]

abbrev Pitched := SuffixPitch.Record × SuffixPitch.Output
abbrev Pending := Pattern × Nominal.Request
abbrev Output := String × Pattern

/-- The SLP1 output of the accent pass, including its very last vowel,
is decoded before the nominal parser removes the short thematic a. -/
def prepare (x : Input) (o : SuffixPitch.Output) : Pending :=
  (o.2,⟨(Grammar.Phonemes.slpToIAST? o.1).getD "",.masc,.nom,x.people.length⟩)

def start (x : Input) : List (Pitched × Pending) :=
  if accepts x then
    (SuffixPitch.grammar.run (job x)).map fun r => (r,prepare x r.2)
  else []

def Formation (x : Input) (r : Pitched) (m : Pending) :=
  Roster x ∧ SuffixPitch.Derives (job x) r.1 r.2 ∧ m = prepare x r.2

theorem start_iff (x : Input) (r : Pitched) (m : Pending) :
    (r,m) ∈ start x ↔ Formation x r m := by
  rcases r with ⟨t,o⟩
  simp only [start,List.mem_ite_nil_right,accepts_iff,List.mem_map,Prod.mk.injEq,
    Formation]
  constructor
  · rintro ⟨a,_,h,rfl,rfl⟩
    exact ⟨a,(SuffixPitch.derivation ..).mp h,rfl⟩
  · rintro ⟨a,h,rfl⟩
    exact ⟨a,(t,o),(SuffixPitch.derivation ..).mpr h,rfl,rfl⟩

def formation : Pass Input Pitched Pending where
  accepts := Scope
  allows := Formation
  run := start
  checked := start_iff
  progress x := by
    rw [scope_iff]
    constructor
    · rintro ⟨a,d⟩
      obtain ⟨⟨t,o⟩,h⟩ := List.exists_mem_of_ne_nil _ ((SuffixPitch.productive _).mpr d)
      exact ⟨(t,o),_,a,(SuffixPitch.derivation ..).mp h,rfl⟩
    · rintro ⟨_,_,a,h,_⟩
      exact ⟨a,h.1⟩

private theorem result {x : Input} {r : Pitched} {m : Pending}
    (h : Formation x r m) : SuffixPitch.Result (job x) r.2 := by
  apply (SuffixPitch.exact ..).mp
  exact List.mem_map.mpr ⟨(r.1,r.2),(SuffixPitch.derivation ..).mpr h.2.1,rfl⟩

/-- Every individual admits the very marked choice recovered from the
pitch derivation. The grade of a young male's *first* layer alone would
not suffice for this statement about his final family designation. -/
-- connects: Panini.Whole.HonorClan | Panini.Whole.SuffixPitch | shared | Every counted member has the same single cphañ grant as the one underlying the realized pitch history.
theorem shared {x : Input} {r : Pitched} {m : Pending} (h : Formation x r m) :
    SuffixPitch.History (job x) r.1.2.1 ∧
    ∀ z ∈ x.people, HonorClan.Result.person .gotra (SuffixPitch.proposal (job x)) none ∈
      HonorClan.run (person x z.2) := by
  obtain ⟨first,changes⟩ := SuffixPitch.replay ((SuffixPitch.derivation ..).mpr h.2.1)
  rw [Descendant.record,Descendant.derivation] at first
  refine ⟨changes,?_⟩
  intro z hz
  have q := h.1.2.2 z hz
  have link : HonorClan.primary (person x z.2) .gotra = {family := (job x).family} := by
    simp [HonorClan.primary,HonorClan.twice,person,job,q.1]
  apply (HonorClan.derivation ..).mpr
  refine ⟨⟨rfl,first.1.1,q.2⟩,?_,?_⟩
  · rw [link]
    exact first.2.1
  · simp [HonorClan.Continuation]

def decline : Pass Pending Nominal.History Output where
  accepts m := Nominal.Domain m.2
  allows m t z := Nominal.Licenses m.2 t z.1 ∧ z.2 = m.1
  run m := ((Nominal.grammar false).run m.2).map fun hw => (hw.1,hw.2,m.1)
  checked := by
    rintro m t ⟨w,p⟩
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨u,v⟩,h,e⟩
      obtain ⟨rfl,eq⟩ := Prod.mk.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨(Nominal.sound_complete ..).mp h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(t,w),(Nominal.sound_complete ..).mpr h,rfl⟩
  progress := by
    intro m
    rw [← Nominal.total_iff false]
    constructor
    · intro k
      obtain ⟨⟨t,w⟩,h⟩ := List.exists_mem_of_ne_nil _ k
      exact ⟨t,(w,m.1),(Nominal.sound_complete ..).mp h,rfl⟩
    · rintro ⟨t,z,h,_⟩ e
      have mem := (Nominal.sound_complete false ..).mpr h
      simp [e] at mem

def root (s : String) := if s = "kuñja" then "kauñj" else "brādhn"

private theorem parses {s : String} (k : SuffixPitch.Known s) :
    Integration.Retroflex.base?
      ((Grammar.Phonemes.slpToIAST? (SuffixPitch.host s ++ "Ayana")).getD "") =
        some (root s ++ "āyan") ∧
    Integration.Retroflex.base?
      ((Grammar.Phonemes.slpToIAST? (SuffixPitch.host s ++ "Ayanya")).getD "") =
        some (root s ++ "āyany") := by
  rcases k with rfl|rfl <;> decide

theorem safe : formation.Feeds decline := by
  intro x r m h
  change Formation x r m at h
  obtain ⟨d,f⟩ := result h
  have parse := parses d.1
  rw [h.2.2]
  refine ⟨?_,d.2.1⟩
  rcases f with ⟨_,e⟩|⟨_,e⟩ <;> rw [e]
  · exact ⟨_,(Nominal.parse_iff ..).mp parse.1⟩
  · exact ⟨_,(Nominal.parse_iff ..).mp parse.2⟩

abbrev Trace := Pitched × Pending × Nominal.History

def grammar : Pass Input Trace Output := formation.chain decline safe

def Derives (x : Input) (t : Trace) (z : Output) :=
  Formation x t.1 t.2.1 ∧ Nominal.Licenses t.2.1.2 t.2.2 z.1 ∧ z.2 = t.2.1.1

-- connects: Panini.Whole.SuffixPitch | Panini.Whole.Nominal | sound_complete | Carry the actual accented stem into the masculine nominative and retain the pitch record beside the inflected word at pause.
theorem sound_complete (x : Input) (t : Trace) (z : Output) :
    (t,z) ∈ grammar.run x ↔ Derives x t z := grammar.checked x t z

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Scope x :=
  (grammar.productive x).symm

theorem continues {x : Input} {r : Pitched} {m : Pending} (h : Formation x r m) :
    ∃ t z, ((r,m,t),z) ∈ grammar.run x :=
  formation.continues decline safe ((start_iff ..).mpr h)

theorem rejects {x : Input} (h : ¬ Scope x) : grammar.run x = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ mem =>
    h ((progress x).mp (List.ne_nil_of_mem mem))

/-- A first cphañ can be perfectly genuine yet only preparatory to a
younger derivative. Such a member prevents the common gotra reading in
the absence of censure. This stops before the younger oral citation. -/
-- connects: Panini.Whole.HonorClan | Panini.Whole.SuffixPitch | obstruction | A valid primary cphañ on a compulsory yuvan branch does not license the gotra pitch for the entire set.
theorem obstruction {x : Input} {z : Nat × Pedigree}
    (k : SuffixPitch.Known x.frame.stem) (d : Descent x.frame)
    (hz : z ∈ x.people) (m : z.2.male = true)
    (j : HonorClan.Mandatory z.2) (tone : x.tone ≠ .blame) :
    HonorClan.Licensed (person x z.2) .young ∧
    Descendant.Wins (HonorClan.primary (person x z.2) .young)
      (SuffixPitch.proposal (job x)) ∧ grammar.run x = [] := by
  have n := List.length_pos_iff.mpr (List.ne_nil_of_mem hz)
  have eligible : SuffixPitch.Domain (job x) := ⟨k,n,d,rfl,rfl,rfl,rfl⟩
  obtain ⟨⟨_,_⟩,mem⟩ :=
    List.exists_mem_of_ne_nil _ ((SuffixPitch.productive _).mpr eligible)
  have first := (SuffixPitch.replay mem).1
  rw [Descendant.record,Descendant.derivation] at first
  have link : HonorClan.primary (person x z.2) .young = {family := (job x).family} := by
    simp [HonorClan.primary,HonorClan.twice,person,job,m]
  have later : Later z.2 2 := by
    obtain ⟨a,e⟩ := j.1
    exact ⟨a+1,by rw [e,show 3 + a = 2 + (a+1) by omega]⟩
  rw [link]
  exact ⟨⟨rfl,d,later,.inl j⟩,first.2.1,
    rejects fun h => ((h.1.2.2 z hz).2.2.resolve_right tone) j⟩

/-! ## Observable prediction without intermediate histories -/

def initial : Pattern := [.udatta,.low,.low,.low]
def finalPeak : Pattern := [.low,.low,.low,.udatta]

def Reading (x : Input) (z : Output) : Prop :=
  Scope x ∧
    ((x.people.length = 1 ∧ z = (root x.frame.stem ++ "āyanyaḥ",initial)) ∨
     (x.people.length = 2 ∧ z = (root x.frame.stem ++ "āyanyau",initial)) ∨
     (3 ≤ x.people.length ∧ z = (root x.frame.stem ++ "āyanāḥ",finalPeak)))

private theorem decline_words (m : Pending) :
    decline.outputs m =
      ((Grammar.Paradigm.derive? m.2.stem m.2.gender m.2.cas m.2.count).getD []).map
        fun w => (w,m.1) := by
  rw [← Nominal.agreement false]
  simp [decline,Pass.outputs,Function.comp_def]

private theorem own_iff {x : Input} (h : Roster x) :
    SuffixPitch.Own (job x) ↔ 3 ≤ x.people.length := by
  simp [SuffixPitch.Own,job,h.1]

private theorem shape {x : Input} (h : Scope x) :
    grammar.outputs x =
      [if x.people.length = 1 then (root x.frame.stem ++ "āyanyaḥ",initial)
       else if x.people.length = 2 then (root x.frame.stem ++ "āyanyau",initial)
       else (root x.frame.stem ++ "āyanāḥ",finalPeak)] := by
  have d := ((scope_iff x).mp h).2
  obtain ⟨⟨t,o⟩,run⟩ := List.length_eq_one_iff.mp ((SuffixPitch.unique _).mpr d)
  have f : formation.outputs x = [prepare x o] := by
    simp [formation,Pass.outputs,start,(accepts_iff _).mpr h.1,run]
  have k : o ∈ SuffixPitch.grammar.outputs (job x) := by
    simp [Pass.outputs,run]
  have e := ((SuffixPitch.exact ..).mp k).2
  rw [own_iff h.1] at e
  change (3 ≤ x.people.length ∧ o = (SuffixPitch.host x.frame.stem ++ "Ayana",finalPeak)) ∨
      (¬3 ≤ x.people.length ∧ o = (SuffixPitch.host x.frame.stem ++ "Ayanya",initial)) at e
  rw [grammar,Pass.outputs_chain,f,List.flatMap_singleton,decline_words]
  have pos := h.2.2.1
  obtain ⟨p,q⟩ := parses h.2.1
  rcases e with ⟨many,rfl⟩ | ⟨few,rfl⟩
  · dsimp only [prepare]
    rw [Grammar.Paradigm.count_forms p,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rcases h.2.1 with s|s <;> rw [s] <;> decide
  · dsimp only [prepare]
    rw [Grammar.Paradigm.count_forms q,if_neg (by omega)]
    have small : x.people.length = 1 ∨ x.people.length = 2 := by omega
    rcases small with n|n <;> rcases h.2.1 with s|s <;> rw [n,s] <;> decide

-- connects: Panini.Whole.HonorClan | Panini.Whole.Nominal | words | The pedigree and cardinal facts alone characterize all three nominative spellings together with their independent stem pitch.
theorem words (x : Input) (z : Output) :
    z ∈ grammar.outputs x ↔ Reading x z := by
  by_cases h : Scope x
  · rw [shape h]
    have pos := h.2.2.1
    rcases (show x.people.length = 1 ∨ x.people.length = 2 ∨ 3 ≤ x.people.length by omega)
      with e | e | e
    · simp [Reading,h,e]
    · simp [Reading,h,e]
    · have a : x.people.length ≠ 1 := by omega
      have b : x.people.length ≠ 2 := by omega
      simp [Reading,h,e,a,b]
  · simp [Pass.outputs,rejects h,Reading,h]

/-- Finite roster scans, three rank probes per person, one SuffixPitch
path at most and one nominal path in the nominative. No recursive search
through younger generations or additional affix layers. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  have lengths : (grammar.outputs x).length = (grammar.run x).length := List.length_map _
  by_cases h : Scope x
  · rw [← lengths,shape h]
    simp
  · simp [rejects h]

/-! ## The winning marker and the actual attachment must agree -/

private theorem source {s : String} (h : SuffixPitch.Known s)
    (g : SuffixPitch.Ground) (o : SuffixPitch.Output) :
    (SuffixPitch.Winner (SuffixPitch.inner s) g o →
      g = .cit ∧ o.2 = finalPeak) ∧
    (SuffixPitch.Winner (SuffixPitch.outer s) g o →
      g = .nasal ∧ o.2 = initial) := by
  have a : SuffixPitch.vote (SuffixPitch.inner s) =
      [(.cit,SuffixPitch.host s ++ "Ayana",finalPeak)] := by
    rcases h with rfl|rfl <;> decide
  have b : SuffixPitch.vote (SuffixPitch.outer s) =
      [(.nasal,SuffixPitch.host s ++ "Ayanya",initial)] := by
    rcases h with rfl|rfl <;> decide
  simp only [← SuffixPitch.vote_iff,a,b,List.mem_singleton,Prod.mk.injEq]
  constructor <;> rintro ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩

-- connects: Panini.Whole.SuffixPitch | Panini.Whole.Attachment | agreement | The effective suffix log and winning pitch predict whether the actual suP is jas or a singular or dual ending.
theorem agreement {x : Input} {t : Trace} {z : Output}
    (h : (t,z) ∈ grammar.run x) :
    let a := t.2.2.2.1
    let r := t.1.1
    (a.num = .pl ∧ a.suffix = "jas" ∧ r.2.1.marks = ['c','Y'] ∧
       r.2.2 = .cit ∧ z.2 = finalPeak) ∨
    (((a.num = .sg ∧ a.suffix = "su") ∨ (a.num = .du ∧ a.suffix = "au")) ∧
       r.2.1.marks = ['Y'] ∧ r.2.2 = .nasal ∧ z.2 = initial) := by
  obtain ⟨⟨a,⟨d,_,effect,winner⟩,eq⟩,lic,accent⟩ := (sound_complete ..).mp h
  obtain ⟨b,n,_,num,_,aff⟩ := lic.1
  rw [eq] at num accent aff
  change Nominal.Numbered x.people.length n at num
  change z.2 = t.1.2.2 at accent
  dsimp only
  rw [aff,accent]
  rcases effect with ⟨many,inn⟩|⟨few,out⟩
  · rw [inn] at winner ⊢
    obtain ⟨ground,peak⟩ := (source d.1 _ _).1 winner
    rw [own_iff a] at many
    have plural : n = .pl := by
      cases n <;> simp only [Nominal.Numbered] at num <;> first | rfl | omega
    subst n
    exact .inl ⟨rfl,rfl,rfl,ground,peak⟩
  · rw [out] at winner ⊢
    obtain ⟨ground,peak⟩ := (source d.1 _ _).2 winner
    rw [own_iff a] at few
    refine .inr ⟨?_,rfl,ground,peak⟩
    cases n with
    | sg => exact .inl ⟨rfl,rfl⟩
    | du => exact .inr ⟨rfl,rfl⟩
    | pl => exact (few num).elim

/-! ## A single person's rank can block the entire plural -/

private def senior : Pedigree := ⟨some 2,true,true,30,2,[]⟩
private def junior : Pedigree :=
  ⟨some 3,true,true,20,3,[⟨.forebear,true,true,50,2,true⟩]⟩

private def sample (s : String) (ps : List (Nat × Pedigree)) : Input :=
  ⟨{stem := s},2,ps,.plain⟩

private def two := [(10,senior),(11,senior)]
private def three := two ++ [(12,senior)]
private def blocked := sample "kuñja" (two ++ [(12,junior)])

theorem witnesses :
    grammar.outputs (sample "kuñja" [(10,senior)]) = [("kauñjāyanyaḥ",initial)] ∧
    grammar.outputs (sample "kuñja" two) = [("kauñjāyanyau",initial)] ∧
    grammar.outputs (sample "kuñja" three) = [("kauñjāyanāḥ",finalPeak)] ∧
    grammar.outputs (sample "bradhna" two) = [("brādhnāyanyau",initial)] ∧
    grammar.outputs (sample "bradhna" three) = [("brādhnāyanāḥ",finalPeak)] := by
  decide

theorem controls :
    grammar.outputs blocked = [] ∧
    grammar.outputs {blocked with tone := .blame} = [("kauñjāyanāḥ",finalPeak)] ∧
    grammar.outputs (sample "kuñja" (two ++ [(11,senior)])) = [] ∧
    grammar.outputs {sample "kuñja" three with counted := 9} = [] ∧
    grammar.outputs (sample "kuñja" [(10,{senior with distance := some 1})]) = [] ∧
    grammar.outputs (sample "kuñja" [(10,{senior with male := false})]) = [] ∧
    grammar.outputs (sample "kuñja" []) = [] ∧
    ("brādhnāyanāḥ",initial) ∉ grammar.outputs (sample "bradhna" three) ∧
    ("kauñjāyanyau",finalPeak) ∉ grammar.outputs (sample "kuñja" two) := by
  decide

end Panini.Whole.FamilyPitch
