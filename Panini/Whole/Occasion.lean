import Panini.Certified.ComparisonSense
import Panini.Certified.EndingChanges
import Panini.Certified.VrddhiBases
import Panini.Certified.RootGrades
import Panini.Whole.Pass

/-!
# From a supported reading to an exposed taddhita suffix

5.1.97–113, on the derivative branch of an already connected paraphrase.
The input is a ComparisonSense clause with normalized IAST lemma, semantic
relation, case, referent and register. Explicit left constituents are in
scope only for samāpana in the purpose construction. A pada there is an
actual analysed word. Bahuc is an affix. For ekāgāra the sense is an
isolated house. Lexical gaṇas and spelling follow ComparisonSense.

The Kāśikā treats 100, 106, 111 and 112 as displacements, 102 as
retaining both choices and 113 as a restriction even when the ordinary
purpose rule could otherwise apply. We use its second analysis of 113,
with the replacement aikāgāra and ikaṭ. The two ordered pairs at 110 are
the only special mantha/daṇḍa readings here.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/

Each winning marked affix travels with the same source to the second
pass. We take the regular marker analysis as given. Exposed material
is in SLP1. The ch/gh changes and the ṭh competition use
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
The last sound is read on the base before any subsequent vowel loss.
We exclude the specifically affixal is/us endings, further supplements,
the fee and bhava transfers of 95–96, endpoint and comparison readings
of 114–115, grading other than the stipulated replacement, accent, stem
junction and inflection. A suffix body here is not a finished word.

Both passes are acyclic. The first uses bounded lexical tests and at
most two choices. The second scans the finite citation for its end and
makes one substitution decision per choice.
-/

namespace Panini.Whole.Occasion

open Panini.Certified
open ComparisonSense
open Panini.Batch.B100 (Precedent)

inductive Mark where
  | than | an | na | yat | ukan | ghas | cha | ikat
  deriving DecidableEq, Repr

/-! ## Independent criteria on the paraphrase -/

def Shape (x : Clause) : Prop :=
  x.preceding = .bare ∨ (x.word = "samāpana" ∧ x.meaning = .purpose)

def Dawn (x : Clause) := x.role = .locative ∧ x.word ∈ dawnList
def Hand (x : Clause) := x.role = .instrumental ∧ x.word = "hasta"
def Casual (x : Clause) :=
  x.role = .manner ∧ x.word = "yathākathāca" ∧ x.disregard = true
def Dress (x : Clause) := x.word = "karman" ∨ x.word = "veṣa"
def Capable (x : Clause) :=
  x.word ∈ suffering ∨ x.word = "saktu" ∨ x.word = "māṃsa" ∨
  x.word = "odana" ∨ x.word = "saktumāṃsaudana"
def Weapon (x : Clause) := x.word = "karman" ∧ x.denotes = .bow
def Paired (x : Clause) :=
  (x.word = "viśākhā" ∧ x.denotes = .mantha) ∨
  (x.word = "āṣāḍhā" ∧ x.denotes = .danda)
def Lesson (x : Clause) :=
  x.word ∈ studyList ∨ (x.word = "samāpana" ∧ ∃ w, x.preceding = .pada w)

/-- Admission has no suffix, plan, or derivation evidence as input. -/
def Admitted (x : Clause) : Prop :=
  Shape x ∧ match x.meaning with
  | .given | .obligation => Dawn x ∨ Hand x ∨ Casual x
  | .improvement => x.role = .instrumental
  | .ability => x.role = .dative ∧ (Capable x ∨ x.word = "yoga" ∨ Weapon x)
  | .arrived => Frame x ∧ (x.word = "samaya" ∨ x.word = "ṛtu" ∨ x.word = "kāla")
  | .extendedDuration => Frame x ∧ x.word = "kāla"
  | .purpose => Frame x ∧ (x.word ≠ "ekāgāra" ∨ x.denotes = .thief)
  | _ => False

/-- In particular a negative answer to the thief test cannot resurrect
the general purpose grant. A non-pada prefix fails just the cha test. -/
def Right (x : Clause) (a : Mark) : Prop :=
  match x.meaning with
  | .given | .obligation =>
    (Dawn x ∧ a = .an) ∨ (Hand x ∧ a = .yat) ∨ (Casual x ∧ a = .na)
  | .improvement =>
    x.role = .instrumental ∧ ((Dress x ∧ a = .yat) ∨ (¬ Dress x ∧ a = .than))
  | .ability => x.role = .dative ∧
    ((Capable x ∧ a = .than) ∨ (x.word = "yoga" ∧ (a = .yat ∨ a = .than)) ∨
      (Weapon x ∧ a = .ukan))
  | .arrived => Frame x ∧
    ((x.word = "samaya" ∧ a = .than) ∨
     (x.word = "ṛtu" ∧ ((x.vedic = false ∧ a = .an) ∨ (x.vedic = true ∧ a = .ghas))) ∨
     (x.word = "kāla" ∧ a = .yat))
  | .extendedDuration => Frame x ∧ x.word = "kāla" ∧ a = .than
  | .purpose => Frame x ∧
    ((x.word = "ekāgāra" ∧ x.denotes = .thief ∧ a = .ikat) ∨
     (x.word ≠ "ekāgāra" ∧ ((Paired x ∧ a = .an) ∨ (Lesson x ∧ a = .cha) ∨
       (¬ Paired x ∧ ¬ Lesson x ∧ a = .than))))
  | _ => False

/-! ## The proposal engine

Only the semantic analysis selects a family. Local certificates determine
the grants. In the two overlapping default constructions we withdraw the
whole default when a competing grant succeeds. -/

def fits (x : Clause) :=
  x.preceding == .bare || (x.word == "samāpana" && x.meaning == .purpose)

def events (x : Clause) : List Mark :=
  give (run atEvent ⟨x,"aṇ"⟩) [.an] ++ give (run means ⟨x,"yat"⟩) [.yat] ++
  give (run means ⟨x,"ṇa"⟩) [.na]

def enhancement (x : Clause) : List Mark :=
  if run special ⟨x,"yat"⟩ then [.yat]
  else give (run improved ⟨x,"ṭhañ"⟩) [.than]

def fitness (x : Clause) : List Mark :=
  give (run capable ⟨x,"ṭhañ"⟩) [.than] ++
    give (run yoga ⟨x,"yat"⟩ && run yoga ⟨x,"ṭhañ"⟩) [.yat,.than] ++
    give (run bow ⟨x,"ukañ"⟩) [.ukan]

def arrival (x : Clause) : List Mark :=
  give (run (time "samaya" "समय" .than) ⟨x,.attach .than⟩) [.than] ++
    give (run (time "ṛtu" "ऋतु" .an) ⟨x,.attach .an⟩) [.an] ++
    give (run (time "ṛtu" "ऋतु" .ghas) ⟨x,.attach .ghas⟩) [.ghas] ++
    give (run (time "kāla" "काल" .yat) ⟨x,.attach .yat⟩) [.yat]

def purpose (x : Clause) : List Mark :=
  if x.word == "ekāgāra" then
    give (run robbery ⟨x,.replaceAndAttach "aikāgāra" .ikat⟩) [.ikat]
  else
    let pair := run churning ⟨x,"aṇ"⟩
    let learn := run study ⟨x,"cha"⟩ || run completion ⟨x,"cha"⟩
    give pair [.an] ++ give learn [.cha] ++
      give (run (forPurpose (fun _ => true) "ṭhañ") ⟨x,"ṭhañ"⟩ &&
        !pair && !learn) [.than]

def offers (x : Clause) : List Mark :=
  match x.meaning with
  | .given | .obligation => events x
  | .improvement => enhancement x
  | .ability => fitness x
  | .arrived => arrival x
  | .extendedDuration =>
    give (run (time "kāla" "काल" .than) ⟨x,.attach .than⟩) [.than]
  | .purpose => purpose x
  | _ => []

private theorem event_iff' (x : Clause) (a : Mark) (h : Event x) :
    a ∈ events x ↔ (Dawn x ∧ a = .an) ∨ (Hand x ∧ a = .yat) ∨ (Casual x ∧ a = .na) := by
  have diff : "yat" ≠ "ṇa" := by decide
  simp [events,give_iff,exactDawn.iff_spec,exactMeans.iff_spec,atEventSpec,
    meansSpec,h,Dawn,Hand,Casual,diff,Ne.symm diff,or_assoc]

private theorem neg_test (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

private theorem purpose_iff' (x : Clause) (a : Mark) (h : x.meaning = .purpose) :
    a ∈ purpose x ↔ Right x a := by
  by_cases k : x.word = "ekāgāra"
  · simp [purpose,k,give_iff,exactThief.iff_spec,robberySpec,Purpose,Right,h,and_assoc]
  · by_cases f : Frame x
    · simp only [purpose,beq_iff_eq,if_neg k,List.mem_append,give_iff,List.mem_singleton,
        Bool.and_eq_true,neg_test,Bool.or_eq_true,exactChurning.iff_spec,
        exactStudy.iff_spec,exactCompletion.iff_spec,exactPurpose.iff_spec,churningSpec,
        studySpec,completionSpec,generalSpec,Purpose,Right,h,f,Paired,Lesson]
      simp [k,or_assoc,and_assoc]
    · simp only [purpose,beq_iff_eq,if_neg k,List.mem_append,give_iff,List.mem_singleton,
        Bool.and_eq_true,Bool.or_eq_true,exactChurning.iff_spec,exactStudy.iff_spec,
        exactCompletion.iff_spec,exactPurpose.iff_spec,churningSpec,studySpec,completionSpec,
        generalSpec,Purpose,Right,h,f]
      simp

theorem offers_iff (x : Clause) (a : Mark) : a ∈ offers x ↔ Right x a := by
  cases h : x.meaning with
  | given => simpa [offers,Right,h] using event_iff' x a (.inl h)
  | obligation => simpa [offers,Right,h] using event_iff' x a (.inr h)
  | improvement =>
    by_cases d : x.word = "karman" ∨ x.word = "veṣa" <;> by_cases r : x.role = .instrumental <;>
      simp [offers,Right,h,enhancement,give_iff,exactGarment.iff_spec,exactImproved.iff_spec,
        specialSpec,improvedSpec,Dress,d,r]
  | ability =>
    simp [offers,Right,h,fitness,give_iff,exactCapable.iff_spec,exactYoga.iff_spec,
      exactBow.iff_spec,capableSpec,yogaSpec,bowSpec,Capable,Weapon,and_or_left,or_and_right,and_assoc,or_assoc]
  | arrived =>
    simp [offers,Right,h,arrival,give_iff,exactSamaya.iff_spec,exactVedicSeason.iff_spec,
      exactSeason.iff_spec,exactKala.iff_spec,timelySpec,seasonSpec,vedicSpec,arrivalSpec,
      and_or_left,or_and_right,and_assoc,and_left_comm,and_comm,or_assoc]
  | extendedDuration =>
    simp [offers,Right,h,give_iff,exactDuration.iff_spec,durationSpec,and_assoc,and_left_comm,and_comm]
  | purpose =>
    rw [offers,h]
    exact purpose_iff' x a h
  | _ => simp [offers,Right,h]

theorem admitted_iff (x : Clause) :
    Admitted x ↔ ∃ a, Shape x ∧ Right x a := by
  cases h : x.meaning with
  | arrived =>
    cases v : x.vedic <;>
      simp [Admitted,Right,h,v,← and_assoc,exists_or,or_and_right,and_or_left]
  | purpose =>
    by_cases k : x.word = "ekāgāra"
    · simp [Admitted,Right,h,k]
    · by_cases p : Paired x <;> by_cases l : Lesson x <;>
        simp [Admitted,Right,h,k,p,l,exists_or,and_or_left]
  | improvement => by_cases d : Dress x <;> simp [Admitted,Right,h,d]
  | _ => simp [Admitted,Right,h,exists_or,and_or_left]

private theorem events_bound (x : Clause) : (events x).length ≤ 1 := by
  cases hr : x.role <;>
    simp [events,give,exactDawn.iff_spec,exactMeans.iff_spec,atEventSpec,
      meansSpec,hr,show "yat" ≠ "ṇa" by decide,show "ṇa" ≠ "yat" by decide] <;>
    split <;> simp

private theorem fitness_bound (x : Clause) : (fitness x).length ≤ 2 := by
  have h₁ : "yoga" ∉ suffering := by decide
  have h₂ : "karman" ∉ suffering := by decide
  by_cases y : x.word = "yoga"
  · simp [fitness,give,exactCapable.iff_spec,exactYoga.iff_spec,exactBow.iff_spec,
      capableSpec,yogaSpec,bowSpec,y,h₁]
    split <;> simp
  · by_cases k : x.word = "karman"
    · simp [fitness,give,exactCapable.iff_spec,exactYoga.iff_spec,exactBow.iff_spec,
        capableSpec,yogaSpec,bowSpec,k,h₂]
      split <;> simp
    · simp [fitness,give,exactYoga.iff_spec,exactBow.iff_spec,yogaSpec,bowSpec,y,k]
      split <;> simp

private theorem arrival_bound (x : Clause) : (arrival x).length ≤ 1 := by
  by_cases r : x.word = "ṛtu"
  · cases v : x.vedic <;>
      simp [arrival,give,exactSamaya.iff_spec,exactVedicSeason.iff_spec,exactSeason.iff_spec,
        exactKala.iff_spec,timelySpec,seasonSpec,vedicSpec,arrivalSpec,r,v] <;>
      split <;> simp
  · by_cases k : x.word = "kāla" <;>
      simp [arrival,give,exactSamaya.iff_spec,exactVedicSeason.iff_spec,exactSeason.iff_spec,
        exactKala.iff_spec,timelySpec,seasonSpec,vedicSpec,arrivalSpec,r,k] <;>
      split <;> simp

private theorem purpose_bound (x : Clause) : (purpose x).length ≤ 1 := by
  by_cases k : x.word = "ekāgāra"
  · simp [purpose,give,k]
    split <;> simp
  · have sep : Paired x → ¬ Lesson x := by
      rintro (⟨h,_⟩|⟨h,_⟩) <;> rw [Lesson,h] <;>
        simp [studyList]

    by_cases p : run churning ⟨x,"aṇ"⟩ = true
    · have hp : Paired x := ((exactChurning.iff_spec _).mp p).2.1
      have nl : (run study ⟨x,"cha"⟩ || run completion ⟨x,"cha"⟩) = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq,Bool.or_eq_true,exactStudy.iff_spec,exactCompletion.iff_spec]
        exact fun h => sep hp (h.imp (fun t => t.2.1) (fun t => ⟨t.2.1,t.2.2.1⟩))
      simp only [purpose,nl,p]
      simp [give,k]
    · cases l : (run study ⟨x,"cha"⟩ || run completion ⟨x,"cha"⟩) <;>
        simp only [purpose,l,Bool.eq_false_iff.mpr p] <;>
        simp [give,k]
      split <;> simp

theorem offers_bound (x : Clause) : (offers x).length ≤ 2 := by
  cases h : x.meaning with
  | ability => exact (by simpa [offers,h] using fitness_bound x)
  | given | obligation =>
    simpa [offers,h] using Nat.le_trans (events_bound x) (by decide : 1 ≤ 2)
  | arrived => simpa [offers,h] using Nat.le_trans (arrival_bound x) (by decide : 1 ≤ 2)
  | purpose => simpa [offers,h] using Nat.le_trans (purpose_bound x) (by decide : 1 ≤ 2)
  | improvement =>
    simp [offers,h,enhancement,give]
    split
    · decide
    · split <;> decide
  | extendedDuration => simp [offers,h,give]; split <;> simp
  | _ => simp [offers,h]

/-! ## Attachment and realization -/

structure Attachment where
  prior : Precedent
  base : String
  affix : Mark
  deriving DecidableEq, Repr

def attach (x : Clause) (a : Mark) : Attachment :=
  ⟨x.preceding, if a = .ikat then "aikāgāra" else x.word, a⟩

def select : Pass Clause Mark Attachment where
  accepts := Admitted
  allows x a m := Shape x ∧ Right x a ∧ m = attach x a
  run x := (give (fits x) (offers x)).map fun a => (a,attach x a)
  checked := by
    intro x a m
    have fit : fits x ↔ Shape x := by simp [fits,Shape]
    simp only [List.mem_map,Prod.mk.injEq,give_iff,offers_iff,fit]
    constructor
    · rintro ⟨_,⟨f,r⟩,rfl,rfl⟩
      exact ⟨f,r,rfl⟩
    · rintro ⟨f,r,rfl⟩
      exact ⟨a,⟨f,r⟩,rfl,rfl⟩
  progress := by
    intro x
    simp [admitted_iff]

/-- Markerless affix bodies, before replacing the live initial. -/
def citation : Mark → List Char
  | .than => ['W','a']
  | .an | .na => ['a']
  | .yat => ['y','a']
  | .ukan => ['u','k','a']
  | .ghas => ['G','a']
  | .cha => ['C','a']
  | .ikat => ['i','k','a']

/-- SLP1 projection of the final IAST segment needed for 7.3.51.
All uninspected endings share a sentinel outside uk and t. -/
def finalKey (base : String) : Char :=
  match base.toList.getLast? with
  | some 'u' => 'u'
  | some 'ū' => 'U'
  | some 'ṛ' => 'f'
  | some 'ṝ' => 'F'
  | some 'ḷ' => 'x'
  | some 'ḹ' => 'X'
  | some 't' => 't'
  | _ => '#'

def Short (c : Char) :=
  c = 'u' ∨ c = 'U' ∨ c = 'f' ∨ c = 'F' ∨ c = 'x' ∨ c = 't' ∨ c = 'X'

/-- Segmental criterion, including the two distinct lengths in īya/iya. -/
def Body (c : Char) (a : Mark) (ys : List Char) : Prop :=
  match a with
  | .than => (Short c ∧ ys = ['k','a']) ∨ (¬ Short c ∧ ys = ['i','k','a'])
  | .cha => ys = ['I','y','a']
  | .ghas => ys = ['i','y','a']
  | .an | .na => ys = ['a']
  | .yat => ys = ['y','a']
  | .ukan => ys = ['u','k','a']
  | .ikat => ys = ['i','k','a']

/-- Only an actual ṭh can win 7.3.51 or 50. Only ch and gh among these
eight affixes are eligible for 7.1.2. Each edit preserves the tail. -/
def expose (c : Char) (a : Mark) : List Char :=
  let xs := citation a
  let short := 'k' :: xs.tail
  let long := 'i' :: short
  let iya := 'i' :: 'y' :: xs.tail
  let longIya := 'I' :: 'y' :: xs.tail
  if RootGrades.thaRun ⟨.other c, xs, short⟩ then short
  else if VrddhiBases.thaRun ⟨.affix, xs, long⟩ then long
  else if EndingChanges.initialRun ⟨.otherAffix,xs,[],longIya⟩ then longIya
  else if EndingChanges.initialRun ⟨.otherAffix,xs,[],iya⟩ then iya
  else xs

theorem expose_iff (c : Char) (a : Mark) (ys : List Char) :
    ys = expose c a ↔ Body c a ys := by
  cases a <;>
    simp [expose,Body,citation,RootGrades.exactTha.iff_spec,RootGrades.SubstituteK,
      VrddhiBases.exactTha.iff_spec,VrddhiBases.ThaReplacement,
      EndingChanges.exactInitial.iff_spec,EndingChanges.InitialChange,Short,exists_or]
  split <;> simp_all
  rename_i h
  rcases h with h|h|h|h|h|h|h <;> simp [h]

structure Result where
  entry : Attachment
  visible : List Char
  deriving DecidableEq, Repr

def realize : Pass Attachment Unit Result where
  accepts _ := True
  allows m _ r := r.entry = m ∧ Body (finalKey m.base) m.affix r.visible
  run m := [((),⟨m,expose (finalKey m.base) m.affix⟩)]
  checked := by
    rintro m ⟨⟩ ⟨n,ys⟩
    simp [expose_iff]
  progress := by
    intro m
    exact iff_of_true trivial ⟨(),⟨m,_⟩,rfl,(expose_iff _ _ _).mp rfl⟩

theorem feeds : select.Feeds realize := fun _ _ _ _ => trivial

def pipeline := select.chain realize feeds
def derive (x : Clause) := pipeline.outputs x

def Licensed (x : Clause) (r : Result) : Prop :=
  Shape x ∧ Right x r.entry.affix ∧ r.entry.prior = x.preceding ∧
  r.entry.base = (if r.entry.affix = .ikat then "aikāgāra" else x.word) ∧
  Body (finalKey r.entry.base) r.entry.affix r.visible

-- connects: Panini.Certified.ComparisonSense | Panini.Certified.EndingChanges | complete | A real preceding pada can switch samāpana from the ordinary purpose choice to cha with exposed īya, while Vedic ṛtu selects ghas with iya.
-- connects: Panini.Certified.VrddhiBases | Panini.Certified.RootGrades | complete | Only a surviving ṭhañ undergoes ṭh substitution, with the shorter k selected by the original stem ending before any vowel loss.
theorem complete (x : Clause) (r : Result) : r ∈ derive x ↔ Licensed x r := by
  rw [derive,Pass.realizes]
  change (∃ t : Mark × Attachment × Unit,
    (Shape x ∧ Right x t.1 ∧ t.2.1 = attach x t.1) ∧
    r.entry = t.2.1 ∧ Body (finalKey t.2.1.base) t.2.1.affix r.visible) ↔ _
  constructor
  · rintro ⟨⟨a,m,u⟩,h,k⟩
    have hm : m = attach x a := h.2.2
    have hr : r.entry = m := k.1
    subst m
    unfold Licensed
    rw [hr]
    exact ⟨h.1,h.2.1,rfl,rfl,k.2⟩
  · rcases r with ⟨⟨p,b,a⟩,s⟩
    rintro ⟨f,h,hp,hb,g⟩
    change p = x.preceding at hp
    change b = (if a = .ikat then "aikāgāra" else x.word) at hb
    subst p b
    exact ⟨(a,attach x a,()),⟨f,h,rfl⟩,rfl,g⟩

theorem productive (x : Clause) : Admitted x ↔ derive x ≠ [] := by
  change pipeline.accepts x ↔ (pipeline.run x).map Prod.snd ≠ []
  simpa using pipeline.productive x

/-- No licensed alternative is lost or duplicated by realization. -/
theorem count (x : Clause) :
    (derive x).length = (give (fits x) (offers x)).length := by
  rw [derive,pipeline,Pass.outputs_chain]
  have h (l : List Attachment) : (l.flatMap realize.outputs).length = l.length := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      change 1 + l.length = l.length + 1
      exact Nat.add_comm _ _
  rw [h]
  simp [Pass.outputs,select]

theorem bound (x : Clause) : (derive x).length ≤ 2 := by
  rw [count,give]
  split
  · exact offers_bound x
  · decide

/-- Read back the complete purpose condition from the cha history.
The explicit ekāgāra veto in the selector needs no separate premise. -/
theorem study_iff (x : Clause) :
    ⟨⟨x.preceding,x.word,.cha⟩,['I','y','a']⟩ ∈ derive x ↔
      Shape x ∧ x.meaning = .purpose ∧ Frame x ∧ Lesson x := by
  have excl : (x.word ≠ "ekāgāra" ∧ Lesson x) ↔ Lesson x := by
    refine ⟨And.right,fun l => ⟨?_,l⟩⟩
    intro e
    simp [Lesson,e,studyList] at l
  cases h : x.meaning <;> simp [complete,Licensed,Right,Body,h,excl]

/-! ## Worked derivations and controls

Praveśana belongs to both lists. Only its role and interpretation
distinguish the two readings. Likewise karman with improvement and
capacity uses different cases. Exact lists exclude residual defaults.
-/

theorem two_readings :
    derive {word := "praveśana",role := .locative,meaning := .given} =
      [⟨⟨.bare,"praveśana",.an⟩,['a']⟩] ∧
    derive (aim "praveśana") = [⟨⟨.bare,"praveśana",.cha⟩,['I','y','a']⟩] ∧
    derive {aim "praveśana" with role := .locative} = [] := by decide

theorem completion_controls :
    derive {aim "samāpana" with preceding := .pada "vyākaraṇa"} =
      [⟨⟨.pada "vyākaraṇa","samāpana",.cha⟩,['I','y','a']⟩] ∧
    derive {aim "samāpana" with preceding := .bahuc} =
      [⟨⟨.bahuc,"samāpana",.than⟩,['i','k','a']⟩] ∧
    derive {aim "samāpana" with preceding := .pada "vyākaraṇa",bearer := .dative} = [] ∧
    derive (aim "ekāgāra" .thief) = [⟨⟨.bare,"aikāgāra",.ikat⟩,['i','k','a']⟩] ∧
    derive (aim "ekāgāra" .mendicant) = [] := by decide

theorem capacity_controls :
    derive {word := "karman",role := .instrumental,meaning := .improvement} =
      [⟨⟨.bare,"karman",.yat⟩,['y','a']⟩] ∧
    derive {word := "karman",role := .dative,meaning := .ability,denotes := .bow} =
      [⟨⟨.bare,"karman",.ukan⟩,['u','k','a']⟩] ∧
    derive {word := "karman",role := .dative,meaning := .ability} = [] ∧
    derive {word := "saktu",role := .dative,meaning := .ability} =
      [⟨⟨.bare,"saktu",.than⟩,['k','a']⟩] ∧
    derive {word := "yoga",role := .dative,meaning := .ability} =
      [⟨⟨.bare,"yoga",.yat⟩,['y','a']⟩,⟨⟨.bare,"yoga",.than⟩,['i','k','a']⟩] := by decide

theorem time_controls :
    derive (atTime "ṛtu") = [⟨⟨.bare,"ṛtu",.an⟩,['a']⟩] ∧
    derive (atTime "ṛtu" true) = [⟨⟨.bare,"ṛtu",.ghas⟩,['i','y','a']⟩] ∧
    derive (atTime "kāla") = [⟨⟨.bare,"kāla",.yat⟩,['y','a']⟩] ∧
    derive longDebt = [⟨⟨.bare,"kāla",.than⟩,['i','k','a']⟩] ∧
    derive {longDebt with word := "ṛtu"} = [] := by decide

end Panini.Whole.Occasion
