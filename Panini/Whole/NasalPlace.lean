import Panini.Whole.Pass
import Panini.Whole.Particles
import Panini.Certified.Augments
import Panini.Certified.VerbAlternation
import Panini.Certified.Sibilants
import Panini.Certified.Consonants
import Panini.Integration.Strong
import Panini.Integration.Nasal

/-!
# Why ati can change the nasal and the vowel in a labh derivative

Special vowel-initial suffixes of labh, 7.1.67–69. The analyst supplies
an already selected suffix, the other true upasargas nearest first and
optionally an outer ati related to this action. Its performance frame
gives praise and steps beyond completion. Outside these two KP uses
we assume ordinary preverb use. We recover its contribution to the
prefix list with Whole.Particles. In particular ati-su counts as one or
two preverbs depending on the reading of ati (Kāśikā and Nyāsa on 68).

The changed aṅga, still with dental n, supplies the actual right context
for 7.2.116. Within the same pada, 8.3.24 and 8.4.58 turn n before bh
into m via anusvāra. Output is the IAST host with the audible suffix
only. Thus ciṇ yields the portion after the past augment, ṇamul one
occurrence before repetition. No preverb spelling, accent, external
junctions, inflection, general vowel rule, prospective y or nominal num.
Eligibility of the supplied affix and absence of intervening changes
are assumptions. A rejected suffix lies outside this transducer.

Sources, with numbering as in the project's Kāśikā reading
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

namespace Panini.Whole.NasalPlace

open Batch Certified
open B163 (Stem labh num)
open Augments (Prior Suffix)

structure Input where
  suffix : Suffix
  inner : List Prior := []
  ati : Option (Bool × Nat) := none

def preverbs (x : Input) : List Prior :=
  match x.ati with
  | none => x.inner
  | some (p,k) =>
    if Particles.accepts ⟨.ati,.performance p k⟩ then x.inner else x.inner ++ [.other]

/-- Independent description using the two semantic observations. -/
def counted (x : Input) :=
  if x.ati = some (false,0) then x.inner ++ [Prior.other] else x.inner

theorem preverbs_eq (x : Input) : preverbs x = counted x := by
  unfold preverbs counted
  cases x.ati with
  | none => rfl
  | some a =>
    rcases a with ⟨p,k⟩
    cases p <;> cases k <;> simp [Particles.grants,Particles.names,B017.candidates]

def sounds : Suffix → Stem
  | .khal | .ghan => [.listed .a]
  | .cin => [.listed .i]
  | .namul => [.listed .a,.listed .m]
  | _ => []

def site (x : Input) (w : Stem) : Augments.Site :=
  {root := .labh, body := labh, suffix := x.suffix, sounds := sounds x.suffix,
   upasargas := preverbs x, output := w}

def permit (x : Input) (w : Stem) :=
  let q := site x w
  Augments.restrictRun q || Augments.singleRun q || Augments.gradedRun q

def stems (x : Input) := [labh,num labh].filter (permit x)

def restricted (s : Suffix) := s = .khal ∨ s = .ghan
def variableNum (s : Suffix) := s = .cin ∨ s = .namul
def domain (x : Input) := restricted x.suffix ∨ variableNum x.suffix

def absentOrLone (ps : List Prior) := ps = [] ∨ ps = [.su] ∨ ps = [.dur]

def Retain (x : Input) :=
  (restricted x.suffix ∧ absentOrLone (counted x)) ∨
  (variableNum x.suffix ∧ counted x = [])

def Insert (x : Input) :=
  (restricted x.suffix ∧ ¬ absentOrLone (counted x)) ∨ variableNum x.suffix

def dental : Stem := [.listed .l,.listed .a,.listed .n,.listed .bh]

def Host (x : Input) (w : Stem) :=
  (Retain x ∧ w = labh) ∨ (Insert x ∧ w = dental)

private theorem augmented (w : Stem) : Augments.Augmented labh w ↔ w = dental := by
  rw [← Augments.num_ok, and_iff_right (show labh.any B163.vowel = true from rfl)]
  exact eq_comm

-- connects: Panini.Whole.Particles | Panini.Certified.Augments | permit_iff | Removing a KP ati first determines whether su or dur is alone for the selected suffix.
theorem permit_iff (x : Input) (w : Stem) : permit x w = true ↔ Host x w := by
  simp only [permit,Bool.or_eq_true,Augments.exactKhalGhan.iff_spec,
    Augments.exactSuDur.iff_spec,Augments.exactCinNamul.iff_spec,
    Augments.Restricted,Augments.LoneVeto,Augments.IsKhalGhan,Augments.CinNamul,
    site,preverbs_eq,augmented,true_and]
  constructor
  · rintro ((⟨hk,⟨h0,hw⟩ | ⟨h0,hs,hd,hw⟩⟩ | ⟨hk,hp,hw⟩) | ⟨hc,hw | ⟨hp,hw⟩⟩)
    · exact .inl ⟨.inl ⟨hk,.inl h0⟩,hw⟩
    · exact .inr ⟨.inl ⟨hk,by simp [absentOrLone,h0,hs,hd]⟩,hw⟩
    · exact .inl ⟨.inl ⟨hk,.inr hp⟩,hw⟩
    · exact .inr ⟨.inr hc,hw⟩
    · exact .inl ⟨.inr ⟨hc,hp⟩,hw⟩
  · rintro (⟨⟨hk,h0 | hp⟩ | ⟨hc,h0⟩,hw⟩ | ⟨⟨hk,hp⟩ | hc,hw⟩)
    · exact .inl (.inl ⟨hk,.inl ⟨h0,hw⟩⟩)
    · exact .inl (.inr ⟨hk,hp,hw⟩)
    · exact .inr ⟨hc,.inr ⟨h0,hw⟩⟩
    · simp only [absentOrLone,not_or] at hp
      exact .inl (.inl ⟨hk,.inr ⟨hp.1,hp.2.1,hp.2.2,hw⟩⟩)
    · exact .inr ⟨hc,.inl hw⟩

theorem stems_iff (x : Input) (w : Stem) : w ∈ stems x ↔ Host x w := by
  rw [stems,List.mem_filter,permit_iff]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,rfl⟩ | ⟨_,rfl⟩)
  · exact .head _
  · exact .tail _ (.head _)

/-- The markers used by the penultimate grade test survive independently
of the phonetic equality of khal and ghañ. -/
def suffixInfo (s : Suffix) : VerbAlternation.Suffix :=
  {cls := .ardha, text := (sounds s).map Integration.Strong.slp,
   marks := match s with
    | .ghan => [.ny]
    | .cin | .namul => [.nn]
    | _ => []
   tag := if s = .cin then .cin else .other}

def trial (s : Suffix) (w : Stem) : VerbAlternation.Site :=
  let text := w.map Integration.Strong.slp
  {left := text.take 1, trial := text[1]?.getD ' ', right := text.drop 2,
   a := suffixInfo s, out := (w.set 1 .aa).map Integration.Strong.slp}

def grade (s : Suffix) (w : Stem) :=
  if VerbAlternation.penultRun (trial s w) then w.set 1 .aa else w

def Raises (s : Suffix) := s = .ghan ∨ s = .cin ∨ s = .namul

private theorem marked_iff (s : Suffix) :
    VerbAlternation.Marked (suffixInfo s) ↔ Raises s := by
  cases s <;> simp [VerbAlternation.Marked,suffixInfo,Raises]

theorem lengthens (s : Suffix) (w : Stem) (h : w = labh ∨ w = dental) :
    VerbAlternation.penultRun (trial s w) = true ↔ w = labh ∧ Raises s := by
  rw [VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult]
  rcases h with rfl | rfl
  · change (VerbAlternation.Marked (suffixInfo s) ∧ 'a' = 'a' ∧
      ∃ c, ['B'] = [c] ∧ ['l','A','B'] = ['l'] ++ ['A',c]) ↔ _
    simp [marked_iff]
  · change (VerbAlternation.Marked (suffixInfo s) ∧ 'a' = 'a' ∧
      ∃ c, ['n','B'] = [c] ∧ ['l','A','n','B'] = ['l'] ++ ['A',c]) ↔ _
    simp [show dental ≠ labh by decide]

def contact (x nextSound : Sound) : Sibilants.Contact :=
  {Sibilants.propose (Sibilants.lit x) (Sibilants.lit nextSound) .anusvara with
    endPada := false, startPada := false}

def place (nextSound : Sound) (z : B200.Segment) : Consonants.NasalSite :=
  ⟨.anusvara,nextSound,true,false,z⟩

def assimilate (x nextSound : Sound) : Option B200.Segment :=
  if Sibilants.internal (contact x nextSound) then B200.followingNasal nextSound else none

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | assimilate_iff | Under internal contact the anusvāra step licenses precisely the following sound's partner when there is one.
theorem assimilate_iff (x nextSound : Sound) (z : B200.Segment) :
    assimilate x nextSound = some z ↔
      Sibilants.InternalSpec (contact x nextSound) ∧ Consonants.nasalSpec (place nextSound z) := by
  rw [← Sibilants.exactInternal.iff_spec,← Consonants.exactAnusvara.iff_spec]
  rw [Consonants.nasalRun,List.contains_iff_mem]
  change _ ↔ _ ∧ z ∈ ((B200.followingNasal nextSound).toList.flatMap fun r => [r])
  cases h : Sibilants.internal (contact x nextSound) <;>
    cases k : B200.followingNasal nextSound <;> simp [assimilate,h,k]
  exact eq_comm

theorem labial : assimilate .n .bh = some (.bare .m) := by
  apply (assimilate_iff ..).mpr
  constructor
  · exact ⟨rfl,rfl,.inl rfl,⟨.bh,rfl,by decide⟩,rfl⟩
  · exact ⟨rfl,rfl,.bare .m,.inr (.inr (.inr (.inr (.inl ⟨by decide,rfl⟩)))),.inl rfl⟩

def close : Stem → Option Stem
  | [l,v,c] => some [l,v,c]
  | [l,v,.listed x,.listed nextSound] =>
    match assimilate x nextSound with
    | some (.bare z) => some [l,v,.listed z,.listed nextSound]
    | _ => none
  | _ => none

def finish (s : Suffix) (w : Stem) : Option String :=
  (close (grade s w)).map fun b => Integration.Nasal.spell (b ++ sounds s)

/-- Expected audible portions. No local checkers or intermediate forms
are needed to state the criterion. -/
def ending : Suffix → String
  | .khal | .ghan => "a"
  | .cin => "i"
  | .namul => "am"
  | _ => ""

def shortOrLong (s : Suffix) : String :=
  (if s = .khal then "labh" else "lābh") ++ ending s

def withNasal (s : Suffix) := "lambh" ++ ending s

def Reading (x : Input) (z : String) :=
  (Retain x ∧ z = shortOrLong x.suffix) ∨ (Insert x ∧ z = withNasal x.suffix)

theorem plain_finish (s : Suffix) (h : restricted s ∨ variableNum s) :
    finish s labh = some (shortOrLong s) := by
  unfold finish grade
  split <;> rename_i hg <;> rw [lengthens s labh (.inl rfl)] at hg <;>
    rcases h with (rfl|rfl)|(rfl|rfl) <;> first | rfl | simp [Raises] at hg

theorem nasal_finish (s : Suffix) : finish s dental = some (withNasal s) := by
  have h : dental ≠ labh := by decide
  unfold finish grade
  rw [if_neg (fun p => h ((lengthens s dental (.inr rfl)).mp p).1)]
  simp only [dental,close,labial]
  cases s <;> rfl

def paths (x : Input) : List (Stem × String) :=
  (stems x).filterMap fun w => (finish x.suffix w).map fun z => (w,z)

def Derives (x : Input) (w : Stem) (z : String) :=
  (Retain x ∧ w = labh ∧ z = shortOrLong x.suffix) ∨
  (Insert x ∧ w = dental ∧ z = withNasal x.suffix)

private theorem in_scope {x : Input} (h : Retain x) : domain x :=
  h.imp And.left And.left

-- connects: Panini.Certified.Augments | Panini.Certified.VerbAlternation | paths_iff | Inserting n moves a out of penultimate position even before a ṇit or ñit suffix.
-- connects: Panini.Certified.Augments | Panini.Certified.Sibilants | paths_iff | Only the augmented aṅga supplies a nonfinal dental nasal before bh.
-- connects: Panini.Certified.Augments | Panini.Certified.Consonants | paths_iff | A surviving num gives the labial nasal inside the same host.
theorem paths_iff (x : Input) (w : Stem) (z : String) :
    (w,z) ∈ paths x ↔ Derives x w z := by
  simp only [paths,List.mem_filterMap,Option.map_eq_some',Prod.mk.injEq,stems_iff]
  constructor
  · rintro ⟨u,hu,v,hv,rfl,rfl⟩
    rcases hu with ⟨hr,rfl⟩ | ⟨hi,rfl⟩
    · rw [plain_finish _ (in_scope hr)] at hv
      exact .inl ⟨hr,rfl,(Option.some.inj hv).symm⟩
    · rw [nasal_finish] at hv
      exact .inr ⟨hi,rfl,(Option.some.inj hv).symm⟩
  · rintro (⟨hr,rfl,rfl⟩ | ⟨hi,rfl,rfl⟩)
    · exact ⟨_,.inl ⟨hr,rfl⟩,_,plain_finish _ (in_scope hr),rfl,rfl⟩
    · exact ⟨_,.inr ⟨hi,rfl⟩,_,nasal_finish _,rfl,rfl⟩

/-- Both choices of an unprefixed ciṇ or ṇamul survive to real outputs. -/
theorem continues (x : Input) (w : Stem) (h : w ∈ stems x) :
    ∃ z, (w,z) ∈ paths x := by
  rcases (stems_iff ..).mp h with ⟨hr,rfl⟩ | ⟨hi,rfl⟩
  · exact ⟨_,(paths_iff ..).mpr (.inl ⟨hr,rfl,rfl⟩)⟩
  · exact ⟨_,(paths_iff ..).mpr (.inr ⟨hi,rfl,rfl⟩)⟩

theorem progress (x : Input) : domain x ↔ ∃ w z, Derives x w z := by
  constructor
  · rintro (hk|hc)
    · by_cases h : absentOrLone (counted x)
      · exact ⟨_,_,.inl ⟨.inl ⟨hk,h⟩,rfl,rfl⟩⟩
      · exact ⟨_,_,.inr ⟨.inl ⟨hk,h⟩,rfl,rfl⟩⟩
    · exact ⟨_,_,.inr ⟨.inr hc,rfl,rfl⟩⟩
  · rintro ⟨_,_,⟨hr,_,_⟩ | ⟨hi,_,_⟩⟩
    · exact in_scope hr
    · exact hi.imp_left And.left

def derive : Pass Input Stem String where
  accepts := domain
  allows := Derives
  run := paths
  checked := paths_iff
  progress := progress

-- connects: Panini.Whole.Particles | Panini.Certified.VerbAlternation | outputs_iff | The semantic use of outer ati controls the surviving vowel in a marked derivative through the effective prefix list and num.
theorem outputs_iff (x : Input) (z : String) :
    z ∈ derive.outputs x ↔ Reading x z := by
  rw [Pass.realizes]
  change (∃ w, Derives x w z) ↔ _
  constructor
  · rintro ⟨_,⟨hr,_,h⟩ | ⟨hi,_,h⟩⟩
    · exact .inl ⟨hr,h⟩
    · exact .inr ⟨hi,h⟩
  · rintro (⟨hr,h⟩ | ⟨hi,h⟩)
    · exact ⟨_,.inl ⟨hr,rfl,h⟩⟩
    · exact ⟨_,.inr ⟨hi,rfl,h⟩⟩

/-- Total prefix projection, two host candidates and one straight-line
grade and internal-contact computation per surviving candidate. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  rw [Pass.outputs,List.length_map]
  change (paths x).length ≤ 2
  exact Nat.le_trans (List.length_filterMap_le ..) (List.length_filter_le ..)

theorem productive (x : Input) : domain x ↔ derive.outputs x ≠ [] := by
  change derive.accepts x ↔ _
  rw [Pass.productive]
  simp [Pass.outputs]

/-- Same outer token and su, different readings of ati. -/
example : derive.outputs ⟨.khal,[.su],some (false,1)⟩ = ["labha"] ∧
    derive.outputs ⟨.khal,[.su],some (false,0)⟩ = ["lambha"] := by decide

example : derive.outputs ⟨.ghan,[.su],some (true,0)⟩ = ["lābha"] ∧
    "lābha" ∉ derive.outputs ⟨.ghan,[.su],some (false,0)⟩ ∧
    derive.outputs ⟨.ghan,[.su],some (false,0)⟩ = ["lambha"] := by decide

example : derive.outputs {suffix := .cin} = ["lābhi","lambhi"] ∧
    derive.outputs {suffix := .cin, inner := [.dur]} = ["lambhi"] ∧
    derive.outputs {suffix := .ghan, inner := [.dur]} = ["lābha"] := by decide

example : derive.outputs {suffix := .namul} = ["lābham","lambham"] ∧
    "laṃbham" ∉ derive.outputs {suffix := .namul} ∧
    "lāmbham" ∉ derive.outputs {suffix := .namul} ∧
    derive.outputs {suffix := .shap} = [] := by decide

end Panini.Whole.NasalPlace
