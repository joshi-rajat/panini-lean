import Panini.Whole.FinalKap
import Panini.Whole.PrefixStack
import Panini.Certified.CompoundScope
import Panini.Certified.FirstAccent
import Panini.Certified.PitchExceptions
import Panini.Certified.ClusterChanges

/-!
# Which reading of pra-vana survives in the sound?

The Nyāsa under 6.2.178 gives two analyses EACH of pra-vana and nir-vana.
An ordinary prādi tatpuruṣa can have a different referent from a shortened
possessive. The new word samāse allows the same high vowel in both. Under
177 a standing bodily disposition is different from an occasional one.
Even a permanent disposition cannot move the high in vi-parśu.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.177.htm
  Kāśikā's prapṛṣṭha, udbāhu and viparśu, Nyāsa's prādi and constancy.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.178.htm
  Nyāsa's prakṛṣṭa or pragata and nirgata, including vanād for the exit
  reading. Its kugatiprādayaḥ is 2.2.18 in the project's numbering.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
  Nominative after pra and ablative after nir in these paraphrases.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
  Apply the nominative test to the FULL predication. Take the vārttika's
  shortened prādi branch, dropping the verbal derivative only afterwards.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.179.htm
  The extension to antar does not depend on its being a preverb.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.39.htm
  Nyāsa on saptamī śauṇḍaiḥ explicitly distinguishes vanāntar from the
  first-principal avyayībhāva antarvaṇam. Only the latter order is here.
  This differs from the place-denoting bahuvrīhi example under 179.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
  Prior preservation for a bahuvrīhi or a nipāta in a tatpuruṣa.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
  Kāśikā under 8.4.5 gives pravaṇe, nirvaṇe, antarvaṇe.

This is a lattice of possible interpretations of two occurrences, with
independent links for internal dependency and external predication. The
prior classifications are those of the external predication alone. We
assume the given lexical senses, a genuine segmented dhātuja when present
and an exhaustive account of the relevant occasions for the disposition.
The current disposition is affirmative. We assess its constancy by testing
every other occasion. We do not reconstruct underlying derivatives.

The output is an SLP1 base and its primary tier, on the joined, no-extra-
ending branch only. No free phrase, longer participial variant, competing
compound suffix, named use, inflection, dependent svarita or sentence
accent. For these six pairs 8.4.5 changes a consonant without consuming a
vowel. We prove alignment on the resulting base. Neither the bahu transfer
of FaceTone nor PrefixTone's glide sites nor the apa/pari exclusions of
SecondMemberAccent are in this domain.
-/

namespace Panini.Whole.ForestTone
open Batch Certified
open B132 (Pattern acute)
open B023 (Vibhakti)

/-- Pairs of lexical entries. No compound analysis or pitch comes with them. -/
inductive Lex where
  | praVana | nirVana | antarVana | praBack | udArm | viRib
  deriving DecidableEq

def Lex.left : Lex → String
  | .praVana | .praBack => "pra"
  | .nirVana => "nir"
  | .antarVana => "antar"
  | .udArm => "ud"
  | .viRib => "vi"

def Lex.right : Lex → String
  | .praBack => "pfzWa" | .udArm => "bAhu" | .viRib => "parSu"
  | _ => "vana"

def Lex.iast : Lex → String
  | .praBack => "pṛṣṭha" | .udArm => "bāhu" | .viRib => "parśu"
  | _ => "vana"

structure Support where
  id : Nat
  slot : B018.Sup
  ref : Nat
  unitId : Nat := 0

def Support.role (a : Support) : Vibhakti :=
  match (B018.caseAt a.slot).val with
  | 0 => .nom | 1 => .acc | 2 => .ins | 3 => .dat
  | 4 => .abl | 5 => .gen | _ => .loc

structure Input where
  w : Lex
  a : Support
  b : Support
  reference : Certified.Particles.Reference := .nonSubstantial
  finite : List Nat := []
  dependencies : List (Nat × Nat) := []
  kp : List Nat := []
  /-- Nonempty remainder of an analysed preverb + derivative, if available. -/
  verbal : String := ""
  target : Nat := 0
  external : List (Nat × Nat × Vibhakti) := []
  prior : Coordination.Record := []
  firstPrincipal : Bool := false
  /-- Whether the disposition holds at each other relevant time. -/
  occasions : List Bool := []

inductive Route where
  | dependent | possessive | adverb
  deriving DecidableEq

def registered (i : Input) :=
  Stack.registered ⟨0,.other "",false⟩ {word := i.w.left,reference := i.reference}

theorem registered_iff (i : Input) :
    registered i = true ↔ i.w ≠ .antarVana ∧ i.reference = .nonSubstantial := by
  have key (w : Lex) : w.left ∈ B015.pradi ↔ w ≠ .antarVana := by
    cases w <;> decide
  rw [registered,Stack.registered_iff]
  exact and_congr_left' (key i.w)

def early (i : Input) : Coordination.Early :=
  ⟨⟨⟨i.a.id,i.w.left,none⟩,⟨i.b.id,i.w.right,some i.b.role⟩,i.dependencies⟩,i.finite⟩

def particle (i : Input) :=
  Coordination.particleRun
    ⟨⟨early i,[],[],if registered i then [i.w.left] else [],i.kp⟩,
       .join .tatpurusa [i.a.id,i.b.id]⟩

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Coordination | particle_iff | The actual non-substantive particle supplies the prādi entry to a nonfinite connected pair, subject to the occurrence-specific veto.
theorem particle_iff (i : Input) :
    particle i = true ↔ Coordination.Compatible (early i) ∧
      (i.w ≠ .antarVana ∧ i.reference = .nonSubstantial) ∧ i.a.id ∉ i.kp := by
  rw [particle,Coordination.exactParticles.iff_spec,← registered_iff]
  cases e : registered i <;>
    simp [Coordination.particleSpec,e,early,Coordination.Pair.ids]

/-- The two readings of the forest noun do not ask for the same case. -/
def dependencyCase (i : Input) :=
  (i.w == .praVana && i.b.role == .nom) || (i.w == .nirVana && i.b.role == .abl)

def expanded (i : Input) : FinalKap.Input :=
  {left := (⟨i.a.id,i.w.left ++ i.verbal,some i.a.role⟩,i.a.ref),
   right := (⟨i.b.id,i.w.right,some i.b.role⟩,i.b.ref),
   target := i.target,links := i.external,prior := i.prior}

def place (i : Input) : CompoundScope.Pair :=
  ⟨⟨⟨i.a.id,i.w.left,.sup i.a.slot⟩,i.a.unitId,i.a.ref,1,true⟩,
   ⟨⟨i.b.id,i.w.right,.sup i.b.slot⟩,i.b.unitId,i.b.ref,2,false⟩⟩

def adverb (i : Input) :=
  CompoundScope.adverbRun
    ⟨⟨place i,.compound .avyayibhava (place i).members⟩,.locativeRelation,i.firstPrincipal⟩

theorem adverb_iff (i : Input) :
    adverb i = true ↔ i.firstPrincipal = true ∧ CompoundScope.Related (place i) := by
  rw [adverb,CompoundScope.exactSenses.iff_spec]
  have rel : CompoundScope.mainMeaning .locativeRelation := .inl rfl
  simp only [CompoundScope.adverbSpec,rel,and_true,or_false,reduceCtorEq,
    false_implies,true_and]
  exact and_iff_right rfl

def accepts (i : Input) : Route → Bool
  | .dependent => dependencyCase i && particle i
  | .possessive => registered i && i.verbal != "" && FinalKap.valid (expanded i)
  | .adverb => i.w == .antarVana && i.b.role == .loc && adverb i

def Formation (i : Input) : Route → Prop
  | .dependent =>
    ((i.w = .praVana ∧ i.b.role = .nom) ∨ (i.w = .nirVana ∧ i.b.role = .abl)) ∧
    Coordination.Compatible (early i) ∧
    (i.w ≠ .antarVana ∧ i.reference = .nonSubstantial) ∧ i.a.id ∉ i.kp
  | .possessive =>
    (i.w ≠ .antarVana ∧ i.reference = .nonSubstantial) ∧
    i.verbal ≠ "" ∧ FinalKap.Valid (expanded i)
  | .adverb =>
    i.w = .antarVana ∧ i.b.role = .loc ∧ i.firstPrincipal = true ∧
    CompoundScope.Related (place i)

-- connects: Panini.Whole.FinalKap | Panini.Certified.CompoundScope | accepts_iff | Test the expanded modifier and external relation separately from the locative dependence of the first-principal adverb.
theorem accepts_iff (i : Input) (r : Route) : accepts i r = true ↔ Formation i r := by
  cases r <;>
    simp only [accepts,Formation,dependencyCase,Bool.and_eq_true,Bool.or_eq_true,
      beq_iff_eq,bne_iff_ne,particle_iff,registered_iff,FinalKap.valid_iff,adverb_iff,and_assoc]

def classify (i : Input) :=
  [Route.dependent,.possessive,.adverb].filter (accepts i)

theorem classified (i : Input) (r : Route) : r ∈ classify i ↔ Formation i r := by
  have h : r ∈ [Route.dependent,.possessive,.adverb] := by cases r <;> decide
  rw [classify,List.mem_filter,accepts_iff,and_iff_right h]

/-! First-member preservation and the later challenges. All three
challenges consult the same formed pair and actual vowel tier. -/

def previous (w : Lex) (r : Route) : FirstAccent.Query :=
  ⟨{first := w.left,second := w.iast,
    kind := match r with
      | .dependent => .dependent | .possessive => .bahuvrihi | .adverb => .avyayibhava
    nipata := w != .antarVana},
    [FirstAccent.high],B143.vowels w.right,[FirstAccent.high,none,none]⟩

def retains (w : Lex) (r : Route) :=
  FirstAccent.run FirstAccent.possessive .retain (previous w r) ||
    FirstAccent.run FirstAccent.firstClasses .retain (previous w r)

theorem right_length (w : Lex) : B143.vowels w.right = 2 := by cases w <;> decide

theorem retains_iff (w : Lex) (r : Route) :
    retains w r = true ↔ r = .possessive ∨ (r = .dependent ∧ w ≠ .antarVana) := by
  have event : FirstAccent.Event .retain (previous w r) := by
    refine ⟨⟨.udatta,List.mem_cons_self⟩,[none,none],?_,rfl⟩
    exact ⟨(right_length w).symm,by simp⟩
  rw [retains,Bool.or_eq_true,FirstAccent.exactPossessive.iff_spec,
    FirstAccent.exactFirstClasses.iff_spec,FirstAccent.Possessive,
    FirstAccent.FirstClasses,and_iff_left event,and_iff_left event]
  have a : w.left ≠ "nañ" := by cases w <;> decide
  have b : w.left ≠ "ku" := by cases w <;> decide
  cases r <;> simp [previous,FirstAccent.Tat,a,b]

def last (w : Lex) := acute (B143.vowels w.left + 1) 0
def initial := acute 0 2

def standing (i : Input) := i.occasions.all id
def Constant (i : Input) := ∀ t ∈ i.occasions, t = true

def ask (i : Input) (r : Route) : PitchExceptions.Ask :=
  ⟨{left := i.w.left,right := i.w.right,ownLimb := i.w.right != "vana",
    fixed := standing i, kind := match r with
      | .dependent => .tat | .possessive => .bahu | .adverb => .avyaya},
   last i.w⟩

theorem end_ok (i : Input) (r : Route) : PitchExceptions.EndMember (ask i r) := by
  change B143.vowels i.w.right ≠ 0 ∧ 0 < B143.vowels i.w.left + B143.vowels i.w.right ∧
    B143.vowels i.w.left + B143.vowels i.w.right ≤
      B143.vowels i.w.left + B143.vowels i.w.right + 0 ∧
    last i.w = acute (B143.vowels i.w.left + B143.vowels i.w.right - 1)
      (B143.vowels i.w.left + B143.vowels i.w.right + 0 -
        (B143.vowels i.w.left + B143.vowels i.w.right))
  simp [last,right_length]

def promotes (i : Input) (r : Route) :=
  let q := ask i r
  PitchExceptions.stable q || PitchExceptions.afterPradi "vana" q ||
    PitchExceptions.pair "antar" "vana" q

/-- This criterion directly describes the lexical and semantic scope.
In particular the class restriction does not reach the forest cases. -/
def Late (i : Input) (r : Route) :=
  i.w.right = "vana" ∨
    (r = .possessive ∧ (i.w = .praBack ∨ i.w = .udArm) ∧ Constant i)

theorem promotes_iff (i : Input) (r : Route) :
    promotes i r = true ↔ Late i r := by
  have j : PitchExceptions.Joined (ask i r).f := by
    cases r <;> simp [PitchExceptions.Joined,ask]
  have bh : (ask i r).f.kind = .bahu ↔ r = .possessive := by cases r <;> simp [ask]
  have p : (ask i r).f.left ∈ PitchExceptions.pradi ↔ i.w ≠ .antarVana := by
    change i.w.left ∈ PitchExceptions.pradi ↔ _
    cases i.w <;> decide
  have st : (ask i r).f.fixed = true ↔ Constant i := by
    simp [ask,standing,Constant,List.all_eq_true]
  simp only [promotes,Bool.or_eq_true,PitchExceptions.exactStable.iff_spec,
    PitchExceptions.exactForest.iff_spec,PitchExceptions.exactBetween.iff_spec,
    PitchExceptions.Stable,PitchExceptions.Forest,PitchExceptions.Between,
    PitchExceptions.At,PitchExceptions.WithPreverb,end_ok,j,bh,p,st,Late]
  cases h : i.w <;> simp [ask,h,Lex.left,Lex.right,and_assoc]

/-! Retroflexion in the same lexical pair. The actual stretch after
the trigger r is a-v-a in pra and v-a in nir and antar. -/

def nasal (w : Lex) (nas : Sound) : ClusterChanges.Compound :=
  let gap := if w.left == "pra" then [ClusterChanges.lit .a] else []
  {w := ClusterChanges.propose (ClusterChanges.lit .r)
     (gap ++ [ClusterChanges.lit .v,ClusterChanges.lit .a]) nas,
   first := w.left,second := w.right}

theorem nasal_iff (w : Lex) (h : w.right = "vana") (nas : Sound) :
    ClusterChanges.forestTen (nasal w nas) = true ↔ nas = .«ṇ» := by
  have path : ClusterChanges.Path (nasal w nas).w := by
    have good (x : Lex) : ClusterChanges.soundPath (nasal x nas).w = true := by
      cases x <;> rfl
    exact (ClusterChanges.sound_iff _).mp (good w)
  have ten : ClusterChanges.Ten (nasal w nas).first := by
    change ClusterChanges.Ten w.left
    cases w <;> simp [Lex.right,Lex.left,ClusterChanges.Ten] at h ⊢
  have forest : ClusterChanges.Forest (nasal w nas) := ⟨⟨rfl,.inl rfl⟩,h⟩
  rw [ClusterChanges.exactForestTen.iff_spec,ClusterChanges.ForestTenSpec,
    and_iff_right path,and_iff_right forest,and_iff_right ten]
  cases w <;> simp [ClusterChanges.Changes,nasal,ClusterChanges.propose,
    ClusterChanges.Unit.spell,ClusterChanges.lit,Lex.left]

def spell (w : Lex) :=
  if w.right == "vana" && ClusterChanges.forestTen (nasal w .«ṇ») then
    w.left ++ "vaRa"
  else w.left ++ w.right

def Written (w : Lex) (s : String) :=
  (w.right = "vana" ∧ s = w.left ++ "vaRa") ∨
    (w.right ≠ "vana" ∧ s = w.left ++ w.right)

theorem spelled (w : Lex) (s : String) : spell w = s ↔ Written w s := by
  by_cases h : w.right = "vana"
  · have n := (nasal_iff w h .«ṇ»).mpr rfl
    simp [spell,Written,h,n]
    exact eq_comm
  · simp [spell,Written,h]
    exact eq_comm

abbrev Output := String × Pattern

def yieldForm (i : Input) (r : Route) : Output :=
  (spell i.w,if promotes i r then last i.w else initial)

def issued (i : Input) (r : Route) := promotes i r || retains i.w r

def run (i : Input) :=
  ((classify i).filter (issued i)).map fun r => (r,yieldForm i r)

def Evidence (i : Input) (r : Route) (o : Output) :=
  Formation i r ∧ Written i.w o.1 ∧
    ((Late i r ∧ o.2 = last i.w) ∨ (¬ Late i r ∧ o.2 = initial))

def Domain (i : Input) :=
  Formation i .dependent ∨ Formation i .possessive ∨ Formation i .adverb

/-- Every successful classification has a continuation. The antar
reading has no prādi grant and needs the independent extension. -/
theorem continues (i : Input) (r : Route) (h : Formation i r) : issued i r = true := by
  rw [issued,Bool.or_eq_true,promotes_iff,retains_iff]
  cases r with
  | dependent => exact .inr (.inr ⟨rfl,h.2.2.1.1⟩)
  | possessive => exact .inr (.inl rfl)
  | adverb => exact .inl (.inl (by rw [h.1]; rfl))

-- connects: Panini.Certified.Coordination | Panini.Certified.PitchExceptions | complete | Form the actual prādi tatpuruṣa before extending the forest accent beyond the preceding possessive scope.
-- connects: Panini.Whole.FinalKap | Panini.Certified.FirstAccent | complete | A temporary or expressly excluded limb on a licensed external reading keeps the previous accent.
-- connects: Panini.Certified.CompoundScope | Panini.Certified.ClusterChanges | complete | The locative adverb in the order antar plus vana reaches the ṇ change on the same primary tier.
theorem complete (i : Input) (r : Route) (o : Output) :
    (r,o) ∈ run i ↔ Evidence i r o := by
  have stage : (r,o) ∈ run i ↔ Formation i r ∧ issued i r = true ∧ yieldForm i r = o := by
    simp only [run,List.mem_map,List.mem_filter,classified,Prod.mk.injEq]
    constructor
    · rintro ⟨a,⟨h,j⟩,rfl,q⟩
      exact ⟨h,j,q⟩
    · rintro ⟨h,j,q⟩
      exact ⟨r,⟨h,j⟩,rfl,q⟩
  rw [stage,Evidence]
  refine and_congr_right fun h => ?_
  rw [and_iff_right (continues i r h)]
  obtain ⟨s,p⟩ := o
  by_cases m : Late i r <;>
    simp [yieldForm,promotes_iff,m,spelled,eq_comm (a := p)]

theorem progress (i : Input) : Domain i ↔ ∃ r o, Evidence i r o := by
  have lift (r : Route) (h : Formation i r) : ∃ r o, Evidence i r o := by
    refine ⟨r,yieldForm i r,(complete ..).mp ?_⟩
    exact List.mem_map.mpr ⟨r,List.mem_filter.mpr
      ⟨(classified ..).mpr h,continues i r h⟩,rfl⟩
  constructor
  · rintro (h|h|h)
    · exact lift _ h
    · exact lift _ h
    · exact lift _ h
  · rintro ⟨r,_,h,_⟩
    cases r
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

def grammar : Pass Input Route Output := ⟨Domain,Evidence,run,complete,progress⟩

theorem productive (i : Input) : run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

/-- Exactly three classification trials followed by finite traversals
of the evidence lists. No recursion on the result. At most two of the
trials can be successful even if the input is ambiguous. -/
theorem bounded (i : Input) : (run i).length ≤ 2 := by
  rw [run,List.length_map]
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  by_cases a : i.w = .antarVana
  · have h : accepts i .possessive = false := by
      rw [← Bool.not_eq_true,accepts_iff]
      exact fun e => e.1.1 a
    simp only [classify,List.filter_cons,h,Bool.false_eq_true,if_false,List.filter_nil]
    split <;> split <;> decide
  · have h : accepts i .adverb = false := by
      rw [← Bool.not_eq_true,accepts_iff]
      exact fun e => a e.1
    simp only [classify,List.filter_cons,h,Bool.false_eq_true,if_false,List.filter_nil]
    split <;> split <;> decide

/-- Invert the audible contrast without retaining the rule trace. -/
theorem first_iff (i : Input) (s : String) :
    (s,initial) ∈ grammar.outputs i ↔
      Formation i .possessive ∧ Written i.w s ∧ i.w.right ≠ "vana" ∧
      (i.w = .viRib ∨ ¬ Constant i) := by
  have different : initial ≠ last i.w :=
    B132.different_sites (by omega)
  rw [Pass.realizes]
  change (∃ r, Evidence i r (s,initial)) ↔ _
  simp only [Evidence,different,and_false,false_or,and_true]
  have own : ¬ Late i .possessive ↔ i.w.right ≠ "vana" ∧
      (i.w = .viRib ∨ ¬ Constant i) := by
    unfold Late
    cases i.w <;> simp [Lex.right]
  constructor
  · rintro ⟨r,h,w,k⟩
    cases r with
    | dependent =>
      rcases h.1 with ⟨q,_⟩|⟨q,_⟩ <;> exact (k (.inl (by rw [q]; rfl))).elim
    | possessive => exact ⟨h,w,own.mp k⟩
    | adverb => exact (k (.inl (by rw [h.1]; rfl))).elim
  · rintro ⟨h,w,k⟩
    exact ⟨.possessive,h,w,own.mpr k⟩

-- connects: Panini.Certified.PitchExceptions | Panini.Certified.ClusterChanges | forest_iff | Across all surviving analyses the high is on the last vowel of the actual retroflexed stem.
theorem forest_iff (i : Input) (h : i.w.right = "vana") (r : Route) (o : Output) :
    (r,o) ∈ run i ↔ Formation i r ∧ o = (i.w.left ++ "vaRa",
      acute (B143.vowels (i.w.left ++ "vaRa") - 1) 0) := by
  have m : Late i r := .inl h
  have count (w : Lex) : B143.vowels (w.left ++ "vaRa") - 1 =
      B143.vowels w.left + 1 := by cases w <;> decide
  obtain ⟨s,p⟩ := o
  simp [complete,Evidence,Written,h,m,last,count]

/-- Even if an earlier retention is licensed, there is no second
forest reading leaving the high vowel on the first member. -/
theorem priority (i : Input) (h : i.w.right = "vana") (r : Route)
    (g : Formation i r) (a : r ≠ .adverb) :
    retains i.w r = true ∧
    (r,i.w.left ++ "vaRa",last i.w) ∈ run i ∧
    ∀ s, (r,s,initial) ∉ run i := by
  refine ⟨(retains_iff ..).mpr ?_,(complete ..).mpr
    ⟨g,.inl ⟨h,rfl⟩,.inl ⟨.inl h,rfl⟩⟩,?_⟩
  · cases r with
    | dependent => exact .inr ⟨rfl,g.2.2.1.1⟩
    | possessive => exact .inl rfl
    | adverb => contradiction
  · intro s k
    have t := ((complete ..).mp k).2.2
    rcases t with ⟨_,eq⟩ | ⟨ne,_⟩
    · exact B132.different_sites (by omega : 0 ≠ B143.vowels i.w.left + 1) eq
    · exact ne (.inl h)

theorem aligned (i : Input) (r : Route) (o : Output) (m : (r,o) ∈ run i) :
    o.2.length = B143.vowels o.1 ∧ B132.marks o.2 = 1 := by
  by_cases f : i.w.right = "vana"
  · obtain ⟨_,rfl⟩ := (forest_iff i f r o).mp m
    cases i.w <;> decide
  have widths (w : Lex) (h : w.right ≠ "vana") :
      B143.vowels w.left = 1 ∧ B143.vowels (w.left ++ w.right) = 3 := by
    cases w <;> simp [Lex.right] at h <;> decide
  obtain ⟨left,size⟩ := widths i.w f
  obtain ⟨_,written,high⟩ := (complete ..).mp m
  have key : o.1 = i.w.left ++ i.w.right := written.elim (fun v => (f v.1).elim) And.right
  rw [key,size]
  rcases high with ⟨_,eq⟩|⟨_,eq⟩
  · rw [eq,last,left]
    decide
  · rw [eq]
    decide

/-- Two readings can share a surface. The ablative required in the
dependent nir construction prevents it from sharing the nominative
support of the expanded predication. -/
theorem ambiguity (i : Input) (d : Formation i .dependent)
    (b : Formation i .possessive) :
    i.w = .praVana ∧ ∀ o, (.dependent,o) ∈ run i ↔ (.possessive,o) ∈ run i := by
  have n : i.b.role = .nom := by
    obtain ⟨_,_,_,g,_⟩ := b.2.2.1
    have a := (g (expanded i).right (by simp [FinalKap.group,expanded])).1
    exact Option.some.inj a
  have ident : i.w = .praVana := by
    rcases d.1 with ⟨a,_⟩|⟨_,a⟩
    · exact a
    · rw [a] at n
      contradiction
  have v : i.w.right = "vana" := by rw [ident]; rfl
  exact ⟨ident,fun o => by rw [forest_iff i v,forest_iff i v,and_iff_right d,and_iff_right b]⟩

private def grove (w : Lex) : Input :=
  {w, a := ⟨1,0,4,1⟩, b := ⟨2,0,4,1⟩, dependencies := [(2,1)],
   verbal := "gata",target := 9,external := [(4,9,.gen)]}

theorem same_sound :
    run (grove .praVana) =
      [(.dependent,"pravaRa",acute 2 0),(.possessive,"pravaRa",acute 2 0)] ∧
    run {grove .praVana with kp := [1]} = [(.possessive,"pravaRa",acute 2 0)] ∧
    run {grove .praVana with prior := [(.tatpurusa,[1,2])],finite := [2]} = [] := by
  decide +kernel

theorem exit_case :
    let x := grove .nirVana
    run x = [(.possessive,"nirvaRa",acute 2 0)] ∧
    run {x with b.slot := 12} = [(.dependent,"nirvaRa",acute 2 0)] ∧
    run {x with b.slot := 12,dependencies := []} = [] ∧
    run {x with b.slot := 15} = [] := by
  decide +kernel

theorem inside :
    let x := {grove .antarVana with b.slot := 18,firstPrincipal := true}
    run x = [(.adverb,"antarvaRa",acute 3 0)] ∧
    run {x with firstPrincipal := false} = [] ∧
    run {x with b.unitId := 2} = [] ∧
    ("antarvana",acute 3 0) ∉ grammar.outputs x := by
  decide +kernel

/-- The commentaries supply the stable back, occasional arm and excluded
rib. The stable arm is a prediction under a changed temporal premise. The
illustrative verbal remainder is input, not an etymological claim. -/
theorem posture :
    let arm := grove .udArm
    grammar.outputs {grove .praBack with occasions := [true,true]} =
      [("prapfzWa",acute 2 0)] ∧
    grammar.outputs {arm with occasions := [true,false]} = [("udbAhu",initial)] ∧
    grammar.outputs {arm with occasions := [true,true]} = [("udbAhu",acute 2 0)] ∧
    grammar.outputs {grove .viRib with occasions := [true,true]} = [("viparSu",initial)] ∧
    run {arm with external := [(4,9,.nom)]} = [] := by
  decide +kernel

end Panini.Whole.ForestTone
