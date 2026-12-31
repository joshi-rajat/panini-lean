import Panini.Whole.GenitiveJoin
import Panini.Certified.FirstAccent
import Panini.Certified.AccentRemainders
import Panini.Derivation.WordAccent

/-!
# From a genitive dependency to the primary accent of a title

Take the joined reading of two ordinary nominals. The dependent names
what is owned before svāmin, what is ruled before pati, or the spouse
in a marriage reading of pati. The two senses of pati share the same
phones. The input supplies sense, referents, occurrence-level dependency,
cases and the lexical accent (zero-based vowel number and pitch). The
program checks the first stem against its IAST key and uses its actual
phones throughout. Both heads have two vowels. The last vowel of svāmin
precedes a consonant. No assumption about the number of first vowels.

The Kāśikā on 2.2.8 and 11 gives the genitive route and its
coreference exclusion. The Nyāsa on 2.2.10 discusses gṛhasvāmin
explicitly. The ordinary genitive remains available with svāmin even
though 2.3.39 also permits a locative. Only the genitive route is here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.39.htm

The Kāśikā gives the ordinary compound accent, ownership and authority
readings, suppression of retention for four genitive compounds, and both
readings of bhuvana. The Nyāsa supplies the long final of didhiṣū.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.20.htm

Scope is the two-member primary accent before external inflection,
dependent pitches and later sound changes. The first member is already
in its concatenative form using the shared B163 inventory. We assume
the correct lexical analysis and single incoming accent, and no competing
ground outside this family. No lexical inference, free phrase generation,
case selection or aluk is attempted.
-/

namespace Panini.Whole.AgentTone

open Batch Certified Derivation.WordAccent
open B163 (Stem)
open Integration.Nasal (spell)
open Grammar.Phonemes (slp)
open FirstAccent (Contour high)

inductive Meaning where
  | owned | authority | marriage
  deriving DecidableEq

def headKey : Meaning → String
  | .owned => "svāmin"
  | .authority | .marriage => "pati"

def headPhones : Meaning → Stem
  | .owned => [.listed .s,.listed .v,.aa,.listed .m,.listed .i,.listed .n]
  | .authority | .marriage => [.listed .p,.listed .a,.listed .t,.listed .i]

theorem head_shape (m : Meaning) :
    spell (headPhones m) = headKey m ∧ width (headPhones m) = 2 := by
  cases m <;> decide

structure Input where
  pair : Coordination.Pair
  dependent : Nat
  governor : Nat
  sense : Meaning
  left : Stem
  index : Nat
  pitch : B134.Pitch

def body (i : Input) := i.left ++ headPhones i.sense

def gen (i : Input) : CompoundLimits.Gen :=
  { pair := i.pair, dependentRef := i.dependent, headRef := i.governor,
    sense := if i.sense = .marriage then .spouse else .other }

def forms (i : Input) :=
  (GenitiveJoin.plans (gen i)).contains (GenitiveJoin.joined (gen i)) &&
    i.pair.x.key == spell i.left && i.pair.y.key == headKey i.sense &&
    decide (i.index < width i.left)

def Domain (i : Input) :=
  Coordination.Supported i.pair ∧ i.pair.x.vibhakti = some .gen ∧
  i.governor ≠ i.dependent ∧ i.pair.x.key = spell i.left ∧
  i.pair.y.key = headKey i.sense ∧ i.index < width i.left

theorem forms_iff (i : Input) : forms i = true ↔ Domain i := by
  simp only [forms,Bool.and_eq_true,List.contains_iff_mem,GenitiveJoin.join_iff,
    beq_iff_eq,decide_eq_true_eq]
  cases h : i.sense <;>
    simp [gen,h,CompoundLimits.Source,GenitiveJoin.Barred,CompoundLimits.Restricted,
      GenitiveJoin.Present,GenitiveJoin.Place,GenitiveJoin.Withheld,Domain,and_assoc]

inductive Site where
  | inherited | ultimate
  deriving DecidableEq

def old (i : Input) : Contour :=
  List.replicate i.index none ++
    some i.pitch :: List.replicate (width i.left - (i.index + 1)) none

def proposal (i : Input) : Site → Contour
  | .inherited => old i ++ [none,none]
  | .ultimate => List.replicate ((old i).length + 1) none ++ [high]

def project : Option B134.Pitch → B132.Tone
  | none => .low
  | some .udatta => .udatta
  | some .svarita => .svarita

def pattern (i : Input) (s : Site) := (proposal i s).map project

def title (i : Input) : FirstAccent.Compound :=
  { first := i.pair.x.key, second := i.pair.y.key, kind := .dependent,
    sourceCase := .genitive,
    roles := if i.sense = .owned then [.property] else [],
    senses := if i.sense = .authority then [.mastery] else [] }

def ask (i : Input) (s : Site) : FirstAccent.Query :=
  ⟨title i,old i,2,proposal i s⟩

def retains (i : Input) :=
  FirstAccent.run FirstAccent.property .retain (ask i .inherited) ||
  FirstAccent.run FirstAccent.lord .retain (ask i .inherited)

def cancels (i : Input) :=
  FirstAccent.run FirstAccent.lordBar .revert (ask i .ultimate)

def varies (i : Input) :=
  FirstAccent.run FirstAccent.worldLord .vary (ask i .ultimate)

def ordinary (i : Input) (p : B132.Pattern) :=
  AccentRemainders.compound
    ⟨⟨{base := slp (body i)},p⟩,.elsewhere,slp (headPhones i.sense),[]⟩

/-- The reversion and optional routes must actually achieve the ordinary
compound accent on the full SLP1 spelling, including the second member. -/
def grant (i : Input) : Site → Bool
  | .inherited => retains i && !cancels i
  | .ultimate =>
    (!retains i || cancels i || varies i) && ordinary i (pattern i .ultimate)

def Exception (i : Input) :=
  i.pair.x.key = "bhū" ∨ i.pair.x.key = "vāk" ∨
  i.pair.x.key = "cit" ∨ i.pair.x.key = "didhiṣū"

def May (i : Input) : Site → Prop
  | .inherited => i.sense = .owned ∨ i.sense = .authority ∧ ¬ Exception i
  | .ultimate => i.sense = .marriage ∨
      i.sense = .authority ∧ (Exception i ∨ i.pair.x.key = "bhuvana")

theorem body_width (i : Input) : width (body i) = width i.left + 2 := by
  rw [body,width_append,(head_shape i.sense).2]

theorem old_width (i : Input) (d : Domain i) : (old i).length = width i.left := by
  have h := d.2.2.2.2.2
  simp only [old,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem ordinary_iff (i : Input) (p : B132.Pattern) :
    ordinary i p = true ↔ p = B132.acute (width i.left + 1) 0 := by
  rw [ordinary,AccentRemainders.exactCompound.iff_spec]
  simp only [AccentRemainders.Compound,AccentBases.BeforeSuffix,AccentBases.Peak,
    AccentBases.size,nuclei_count,body_width,show B132.nuclei "" = 0 by rfl]
  simp
  rw [show width i.left + 1 - width i.left - 1 = 0 by omega]

private theorem grounds (i : Input) (d : Domain i) :
    (retains i = true ↔ i.sense = .owned ∨ i.sense = .authority) ∧
    (cancels i = true ↔ i.sense = .authority ∧ Exception i) ∧
    (varies i = true ↔ i.sense = .authority ∧ i.pair.x.key = "bhuvana") := by
  have prev : ∃ a : B134.Pitch, some a ∈ old i := ⟨i.pitch,by simp [old]⟩
  have keep : FirstAccent.Event .retain (ask i .inherited) :=
    ⟨prev,[none,none],(FirstAccent.low_iff _ _).mpr rfl,rfl⟩
  have last : FirstAccent.Event .revert (ask i .ultimate) :=
    ⟨prev,_,(FirstAccent.low_iff _ _).mpr rfl,rfl⟩
  have both : FirstAccent.Event .vary (ask i .ultimate) := ⟨prev,.inr last.2⟩
  simp only [retains,cancels,varies,Bool.or_eq_true,FirstAccent.exactProperty.iff_spec,
    FirstAccent.exactLord.iff_spec,FirstAccent.exactLordBar.iff_spec,
    FirstAccent.exactWorldLord.iff_spec,FirstAccent.Property,FirstAccent.Lord,
    FirstAccent.LordBar,FirstAccent.WorldLord,keep,last,both,and_true]
  cases h : i.sense <;>
    simp [ask,title,FirstAccent.Tat,d.2.2.2.2.1,h,headKey,Exception]

theorem grant_iff (i : Input) (d : Domain i) (s : Site) :
    grant i s = true ↔ May i s := by
  obtain ⟨r,c,v⟩ := grounds i d
  have normal : ordinary i (pattern i .ultimate) = true := by
    rw [ordinary_iff]
    simp [pattern,proposal,old_width i d,List.map_replicate,project,high,
      B132.acute,B132.lows]
  cases s <;> simp only [grant,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,r,c,v,normal]
  all_goals cases h : i.sense <;> simp [May,h]

/-- Independent observable criterion on the annotated phone list. -/
def Sounds (i : Input) (s : Site) (w : Reading) :=
  erase w = body i ∧ aligned w ∧
  match s with
  | .inherited =>
    contour w = B132.lows i.index ++
      (project (some i.pitch) :: B132.lows (width i.left - (i.index + 1))) ++ [.low,.low]
  | .ultimate => contour w = B132.acute (width i.left + 1) 0

def Evidence (i : Input) (s : Site) (w : Reading) :=
  Domain i ∧ May i s ∧ Sounds i s w

def choices (i : Input) : List Site :=
  if forms i then [Site.inherited,.ultimate].filter (grant i) else []

def run (i : Input) : List (Site × Reading) :=
  (choices i).filterMap fun s => (attach (body i) (pattern i s)).map (s,·)

theorem choices_iff (i : Input) (s : Site) :
    s ∈ choices i ↔ Domain i ∧ May i s := by
  have all : s ∈ [Site.inherited,.ultimate] := by cases s <;> decide
  by_cases d : Domain i
  · simp [choices,forms_iff,d,all,grant_iff i d]
  · simp [choices,forms_iff,d]

theorem trace_iff (i : Input) (s : Site) (w : Reading) :
    (s,w) ∈ run i ↔ Domain i ∧ May i s ∧ attach (body i) (pattern i s) = some w := by
  simp only [run,List.mem_filterMap,choices_iff,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨d,m⟩,_,a,rfl,rfl⟩
    exact ⟨d,m,a⟩
  · rintro ⟨d,m,a⟩
    exact ⟨s,⟨d,m⟩,w,a,rfl,rfl⟩

-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.FirstAccent | complete | A supported GenitiveJoin branch supplies the same two words and referents to the ownership and authority tests, including both restrictions on pati.
-- connects: Panini.Certified.AccentRemainders | Panini.Derivation.WordAccent | complete | Restore the ordinary last vowel only when warranted and place the winning contour on all and only the actual vowel phones.
theorem complete (i : Input) (s : Site) (w : Reading) :
    (s,w) ∈ run i ↔ Evidence i s w := by
  rw [trace_iff,Evidence]
  refine and_congr_right fun d => and_congr_right fun _ => ?_
  rw [attach_iff]
  cases s
  · simp [Sounds,pattern,proposal,old,List.map_replicate,B132.lows,
      show project none = .low by rfl,and_left_comm,and_assoc,and_comm]
  · simp [Sounds,pattern,proposal,old_width i d,List.map_replicate,project,high,
      B132.acute,B132.lows,and_left_comm,and_assoc,and_comm]

theorem witness (i : Input) (s : Site) (d : Domain i) (m : May i s) :
    ∃ w, (s,w) ∈ run i := by
  have len : (pattern i s).length = width (body i) := by
    cases s <;> simp [pattern,proposal,old_width i d,body_width]
  obtain ⟨w,a⟩ := (attach_domain _ _).mpr len
  exact ⟨w,(trace_iff i s w).mpr ⟨d,m,a⟩⟩

theorem progress (i : Input) : Domain i ↔ ∃ s w, (s,w) ∈ run i := by
  constructor
  · intro d
    by_cases pref : May i .inherited
    · exact ⟨_,witness i _ d pref⟩
    · refine ⟨.ultimate,witness i _ d ?_⟩
      cases h : i.sense <;> simp [May,h] at pref ⊢
      exact .inl pref
  · rintro ⟨s,w,m⟩
    exact ((trace_iff i s w).mp m).1

def derive : Pass Input Site Reading where
  accepts := Domain
  allows := Evidence
  run := run
  checked := complete
  progress i := by simp only [← complete,← progress]

/-- All traversals recurse on finite input lists. There are two candidate
sites, and attaching their pitches never restarts selection. -/
theorem bound (i : Input) : (derive.outputs i).length ≤ 2 := by
  rw [Pass.outputs,List.length_map]
  change (run i).length ≤ 2
  refine Nat.le_trans (List.length_filterMap_le ..) ?_
  unfold choices
  split
  · exact List.length_filter_le _ _
  · decide

theorem spelling {i : Input} {w : Reading} (h : w ∈ derive.outputs i) :
    spell (erase w) = i.pair.x.key ++ i.pair.y.key := by
  obtain ⟨s,d,_,e,_,_⟩ := (derive.realizes i w).mp h
  rw [e,body,Grammar.Phonemes.spell_append,(head_shape i.sense).1,
    d.2.2.2.1,d.2.2.2.2.1]

theorem alternatives (i : Input) :
    (∃ u v, (.inherited,u) ∈ run i ∧ (.ultimate,v) ∈ run i ∧ u ≠ v) ↔
      Domain i ∧ i.sense = .authority ∧ i.pair.x.key = "bhuvana" := by
  constructor
  · rintro ⟨u,v,a,b,_⟩
    obtain ⟨d,p,_⟩ := (trace_iff ..).mp a
    obtain ⟨_,q,_⟩ := (trace_iff ..).mp b
    refine ⟨d,?_⟩
    cases h : i.sense <;> simp [May,h] at p q ⊢
    exact q.resolve_left p
  · rintro ⟨d,m,k⟩
    obtain ⟨u,a⟩ := witness i .inherited d (by simp [May,m,Exception,k])
    obtain ⟨v,b⟩ := witness i .ultimate d (by simp [May,m,k])
    refine ⟨u,v,a,b,?_⟩
    rintro rfl
    have e := ((attach_iff ..).mp ((trace_iff ..).mp a).2.2).2.1.symm.trans
      ((attach_iff ..).mp ((trace_iff ..).mp b).2.2).2.1
    have r := congrArg List.reverse e
    simp [pattern,proposal,project,high] at r

/-- Forget even the site trace. There cannot be two distinct spellings
with the same site, so the analysis of ambiguity is still reversible. -/
theorem two_outputs (i : Input) :
    (∃ u ∈ derive.outputs i, ∃ v ∈ derive.outputs i, u ≠ v) ↔
      Domain i ∧ i.sense = .authority ∧ i.pair.x.key = "bhuvana" := by
  rw [← alternatives]
  have same {s : Site} {u v : Reading} (a : (s,u) ∈ run i) (b : (s,v) ∈ run i) :
      u = v :=
    Option.some.inj (((trace_iff ..).mp a).2.2.symm.trans ((trace_iff ..).mp b).2.2)
  have mem (w : Reading) : w ∈ derive.outputs i ↔ ∃ s, (s,w) ∈ run i := by
    rw [derive.realizes]
    exact exists_congr fun s => (complete i s w).symm
  simp only [mem]
  constructor
  · rintro ⟨u,⟨s,a⟩,v,⟨t,b⟩,ne⟩
    cases s <;> cases t
    · exact (ne (same a b)).elim
    · exact ⟨u,v,a,b,ne⟩
    · exact ⟨v,u,b,a,ne.symm⟩
    · exact (ne (same a b)).elim
  · rintro ⟨u,v,a,b,ne⟩
    exact ⟨u,⟨_,a⟩,v,⟨_,b⟩,ne⟩

private def sample (l : Stem) (m : Meaning) (n : Nat) (p : B134.Pitch := .udatta) : Input :=
  ⟨⟨⟨7,spell l,some .gen⟩,⟨9,headKey m,some .nom⟩,[(9,7)]⟩,2,3,m,l,n,p⟩

private def world := sample [.listed .bh,.listed .u,.listed .v,.listed .a,
  .listed .n,.listed .a] .authority 0
private def earth := sample [.listed .bh,.uu] .authority 0
private def horse := sample [.listed .a,.listed .«ś»,.listed .v,.listed .a] .owned 0
private def grain := sample [.listed .dh,.aa,.listed .n,.listed .y,.listed .a]
  .authority 1 .svarita
private def house := sample [.listed .g,.listed .«ṛ»,.listed .h,.listed .a] .authority 1
private def vrsali := sample [.listed .v,.listed .«ṛ»,.listed .«ṣ»,.listed .a,
  .listed .l,.ii] .marriage 2

example : (derive.outputs horse).map contour = [[.udatta,.low,.low,.low]] ∧
    (derive.outputs grain).map contour = [[.low,.svarita,.low,.low]] ∧
    (derive.outputs earth).map contour = [[.low,.low,.udatta]] ∧
    (derive.outputs world).map contour =
      [[.udatta,.low,.low,.low,.low],[.low,.low,.low,.low,.udatta]] := by decide

example : (derive.outputs house).map contour = [[.low,.udatta,.low,.low]] ∧
    (derive.outputs vrsali).map contour = [[.low,.low,.low,.low,.udatta]] := by decide

/-- Perturb one field at a time. The first is a synthetic sense change,
testing that the mere spelling bhuvana does not create optionality. -/
example : (derive.outputs {world with sense := .marriage}).map contour =
      [[.low,.low,.low,.low,.udatta]] ∧
    derive.outputs {world with governor := world.dependent} = [] ∧
    derive.outputs {world with pair := {world.pair with dependencies := [(9,8)]}} = [] ∧
    derive.outputs {world with index := 3} = [] ∧
    derive.outputs {horse with sense := .authority} = [] ∧
    derive.outputs {horse with pair := {horse.pair with
      x := {horse.pair.x with vibhakti := some .loc}}} = [] := by decide

end Panini.Whole.AgentTone
