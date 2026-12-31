import Panini.Whole.Pass
import Panini.Certified.TemporalScope
import Panini.Integration.Strong
import Panini.Integration.Nasal

/-!
# A food name or a possessive description at a given locus

5.2.82–83, 94–100. The Kāśikā on these rules and their gaṇas is at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
See also its contrast of lexical and literal readings at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.98.htm

Given a nominal, an identified bearer and a ledger of observations, require
an instance with the **same stem, bearer and sense**. A name built on the
predominant food of a locus and a description of what is there are different
intentions. For the former the presence check of 94 is reused as a necessary
condition (predominance entails presence). There is no inheritance of 94
backwards into 82 and no matup fallback for a failed naming request.

For descriptions take the sensory reading of rasādi and separate ekāc
restriction of 95. These bar additional affixes. The two idiomatic senses
in 98 are lexicalized and take lac alone. In literal use keep matup and
merge the optional contributions of 96, 97, 99 and 100 **by affix**.
In particular sneha is listed under 97 but the sensory restriction matters,
and overlapping gaṇas can add distinct suffixes to a single description.

The caller supplies a canonical simple nominal in the shared phone
inventory plus anusvāra, its contextual meaning, cases in the paraphrase
and the intended mode of possession. One sense per analysis. 'limb' means
a part of a living being, 'fine' is the special aṅga reading and
'predominant' records contextual food abundance without a numeric cutoff.
We report technical affixes and the gaṇa changes attached to lac. Other
stem operations (including in 100), accent, endings, 80–81, 84–93,
the independent quality luk supplement and rules after 100 are outside
this pass. All searches use finite lists. Selection tests at most five
suffixes per reading and the second pass makes one edit per result.
-/

namespace Panini.Whole.Possess

open Batch Certified Integration
open B106 (Vibhakti)
open Possession (Aspect Support)

inductive Letter where
  | phone (p : B163.Phone)
  | anusvara

def Letter.text : Letter → String
  | .phone p => Nasal.iast p
  | .anusvara => "ṃ"

def Letter.code : Letter → Char
  | .phone p => Strong.slp p
  | .anusvara => 'M'

inductive Sense where
  | ordinary | limb | sensory | tiny | illness | fine | diversity
  | affection | strength | predominant | occasional
  deriving DecidableEq

inductive Purpose where
  | name
  | description (aspect : Aspect)
  deriving DecidableEq

structure Scene where
  stem : List Letter
  sense : Sense
  bearer : Nat
  observations : List (String × Nat × Sense)
  purpose : Purpose
  source : Vibhakti := .nom
  target : Vibhakti := .gen

def Scene.word (x : Scene) := String.join (x.stem.map Letter.text)
def Scene.code (x : Scene) := x.stem.map Letter.code
def Scene.mode (x : Scene) : Aspect :=
  match x.purpose with
  | .name => .abundance
  | .description a => a

def Scene.support (x : Scene) : Support :=
  ⟨x.source,x.target,x.observations.count (x.word,x.bearer,x.sense),x.mode⟩

def Standing (x : Scene) :=
  x.source = .nom ∧ (x.target = .gen ∨ x.target = .loc) ∧
  (x.word,x.bearer,x.sense) ∈ x.observations ∧ x.purpose ≠ .description .incidental

theorem competent (x : Scene) : Possession.Appropriate x.support ↔ Standing x := by
  have count (n : Nat) : (∃ k, n = k+1) ↔ 0 < n := by cases n <;> simp
  cases e : x.purpose with
  | name =>
    simp [Possession.Appropriate,Scene.support,Scene.mode,count,List.count_pos_iff,Standing,e]
  | description a =>
    cases a <;>
      simp [Possession.Appropriate,Scene.support,Scene.mode,count,List.count_pos_iff,Standing,e]

def present (x : Scene) := Possession.test Possession.ordinary ⟨x.support,.matup⟩

theorem present_iff (x : Scene) : present x ↔ Standing x := by
  rw [present,Possession.exactMatup.iff_spec]
  simp [competent]

inductive Suffix where
  | kan | ini | «añ» | matup | lac | ilac | sha | na
  deriving DecidableEq, Repr

/-! ## The naming branch -/

def Scene.foodUse (x : Scene) : Possession.FoodUse :=
  match x.sense with
  | .predominant => .predominant
  | .occasional => .occasional
  | _ => .nonFood

def Scene.meal (x : Scene) : Possession.Meal :=
  ⟨x.word,x.source,x.target,x.foodUse,x.purpose == .name⟩

def foodTest (x : Scene) : Suffix → Bool
  | .kan => Possession.test (Possession.food false) ⟨x.meal,.kan⟩
  | .ini => Possession.test (Possession.food false) ⟨x.meal,.ini⟩
  | .«añ» => Possession.test (Possession.food true) ⟨x.meal,.«añ»⟩
  | _ => false

def names (x : Scene) := [Suffix.kan,.ini,.«añ»].filter (foodTest x)

def FoodName (x : Scene) (a : Suffix) :=
  x.target = .loc ∧ x.sense = .predominant ∧
   ((x.word = "kulmāṣa" ∧ a = .«añ») ∨ (x.word = "vaṭaka" ∧ a = .ini) ∨
    (x.word ≠ "kulmāṣa" ∧ x.word ≠ "vaṭaka" ∧ a = .kan))

theorem names_iff (x : Scene) (a : Suffix) (h : Standing x) (n : x.purpose = .name) :
    a ∈ names x ↔ FoodName x a := by
  have food : x.foodUse = .predominant ↔ x.sense = .predominant := by
    cases e : x.sense <;> simp [Scene.foodUse,e]
  cases a <;>
    simp only [names,List.mem_filter,foodTest,Possession.exactFood.iff_spec,
      Possession.exactKulmasa.iff_spec,Possession.foodReading,Scene.meal,food] <;>
    simp [FoodName,n,h.1,and_comm,and_left_comm,and_assoc]

/-! ## Proposals for the same descriptive reading -/

def Scene.meaning (x : Scene) : B106.Reading :=
  match x.sense with
  | .affection => .affection
  | .strength => .strength
  | .sensory => .literal .sensory
  | .limb => .literal .bodyPart
  | _ => .literal .ordinary

def figurative (x : Scene) := x.sense == .affection || x.sense == .strength
def Figurative (x : Scene) := x.sense = .affection ∨ x.sense = .strength
def Idiom (x : Scene) :=
  (x.word = "vatsa" ∧ x.sense = .affection) ∨ (x.word = "aṃsa" ∧ x.sense = .strength)

def fixed (x : Scene) :=
  Possession.offer Possession.nonliteral ⟨x.support,⟨x.word,x.meaning⟩,.lac⟩

theorem fixed_iff (x : Scene) (h : Standing x) : fixed x ↔ Idiom x := by
  rw [fixed,Possession.exactAffection.iff_spec]
  cases e : x.sense <;>
    simp [Possession.scope,competent,h,Scene.meaning,Idiom,e]

def restrict (x : Scene) :=
  Possession.offer Possession.sensation ⟨x.support,⟨x.code,x.sense == .sensory⟩,.matup⟩

def Restricted (x : Scene) :=
  Possession.oneVowel x.code ∨ (x.sense = .sensory ∧
    (x.code = "rasa".toList ∨ x.code = "rUpa".toList ∨ x.code = "ganDa".toList ∨
      x.code = "sparSa".toList ∨ x.code = "Sabda".toList ∨ x.code = "sneha".toList))

theorem restrict_iff (x : Scene) (h : Standing x) : restrict x ↔ Restricted x := by
  rw [restrict,Possession.exactRasa.iff_spec]
  simp [Possession.scope,competent,h,Restricted]

def limb (x : Scene) :=
  let site : Possession.Locus := if x.sense = .limb then .livingPart else .elsewhere
  Possession.offer Possession.body ⟨x.support,⟨x.word,site⟩,.lac⟩

def Body (x : Scene) :=
  x.sense = .limb ∧ ∃ p, x.word.toList = p ++ ['ā']

theorem limb_iff (x : Scene) (h : Standing x) : limb x ↔ Body x := by
  simp only [limb,Possession.exactBody.iff_spec]
  by_cases e : x.sense = .limb <;> simp [Possession.scope,competent,h,Body,e]

def Scene.listed (x : Scene) : Possession.Listed :=
  ⟨x.word,match x.sense with
    | .tiny => .tinyCreature
    | .illness => .ailment
    | _ => .other⟩

def listedLac (x : Scene) :=
  Possession.inUse Possession.sidhma
    ⟨x.support,x.listed,Possession.lacBase x.word,.lac⟩

theorem listed_iff (x : Scene) (h : Standing x) :
    listedLac x ↔ Possession.sidhmaClass x.support x.listed := by
  have edit := (Possession.lac_iff x.word (Possession.lacBase x.word)).mp rfl
  rw [listedLac,Possession.exactSidhma.iff_spec]
  simp [competent,h,show x.listed.stem = x.word from rfl,edit]

def foam (x : Scene) (a : B106.Affix) :=
  Possession.offer Possession.foam ⟨x.support,x.word,a⟩

theorem foam_iff (x : Scene) (h : Standing x) (a : B106.Affix) :
    foam x a ↔ x.word = "phena" ∧ (a = .ilac ∨ a = .lac ∨ a = .matup) := by
  rw [foam,Possession.exactFoam.iff_spec]
  simp [Possession.scope,competent,h]

def Scene.group (x : Scene) : TemporalScope.Group :=
  ⟨x.word,x.sense == .fine,x.mode == .disparagement,x.sense == .diversity⟩

def grouped (x : Scene) (a : B107.Operation) :=
  Possession.offer TemporalScope.groups ⟨x.support,x.group,a⟩

theorem grouped_iff (x : Scene) (h : Standing x) (a : B107.Operation) :
    grouped x a ↔ TemporalScope.GroupRule x.group a := by
  rw [grouped,TemporalScope.exactGroups.iff_spec]
  simp [Possession.scope,competent,h]

def extra (x : Scene) : Suffix → Bool
  | .lac => limb x || listedLac x || foam x .lac
  | .ilac => foam x .ilac || grouped x .ilac
  | .sha => grouped x .sha
  | .na => grouped x .na
  | _ => false

def Extra (x : Scene) : Suffix → Prop
  | .lac => Body x ∨ Possession.sidhmaClass x.support x.listed ∨ x.word = "phena"
  | .ilac => x.word = "phena" ∨ TemporalScope.Feather x.group
  | .sha => TemporalScope.Hair x.word
  | .na => TemporalScope.Skin x.group
  | _ => False

def additions (x : Scene) := [Suffix.lac,.ilac,.sha,.na].filter (extra x)

-- connects: Panini.Certified.Possession | Panini.Certified.TemporalScope | additions_iff | The same supported stem can meet both sidhmādi and a group of 100. Merge shared suffixes before applying the restriction.
theorem additions_iff (x : Scene) (a : Suffix) (h : Standing x) :
    a ∈ additions x ↔ Extra x a := by
  cases a <;>
    simp [additions,extra,Extra,limb_iff x h,listed_iff x h,foam_iff x h,
      grouped_iff x h,TemporalScope.GroupRule,or_assoc,
      show x.group.lexeme = x.word from rfl]

/-! ## Effective choices, then the base that accompanies the suffix -/

def choose (x : Scene) : List Suffix :=
  if present x then
    match x.purpose with
    | .name => names x
    | .description _ =>
      if figurative x then Possession.gate (fixed x) [.lac]
      else if restrict x then [.matup] else .matup :: additions x
  else []

def Licensed (x : Scene) (a : Suffix) :=
  Standing x ∧
  match x.purpose with
  | .name => FoodName x a
  | .description _ =>
    (Idiom x ∧ a = .lac) ∨
    (¬ Figurative x ∧ (a = .matup ∨ (¬ Restricted x ∧ Extra x a)))

-- connects: Panini.Certified.Possession | Panini.Certified.TemporalScope | choose_iff | Check actual presence at this bearer, remove optional choices under 95 or 98 and retain the union of surviving lexical and bodily proposals.
theorem choose_iff (x : Scene) (a : Suffix) : a ∈ choose x ↔ Licensed x a := by
  unfold choose Licensed
  by_cases h : Standing x
  · rw [if_pos ((present_iff x).mpr h),and_iff_right h]
    cases n : x.purpose with
    | name => exact names_iff x a h n
    | description t =>
      have fg : figurative x ↔ Figurative x := by simp [figurative,Figurative]
      by_cases f : Figurative x
      · simp [fg,f,fixed_iff x h]
      · have ni : ¬ Idiom x := by
          rintro (⟨_,e⟩ | ⟨_,e⟩)
          · exact f (.inl e)
          · exact f (.inr e)
        by_cases r : Restricted x <;>
          simp [fg,f,ni,restrict_iff x h,r,additions_iff x a h]
  · simp [present_iff,h]

/-- A positive paraphrase suffices for literal description. In a name,
or a nonliteral reading, its additional analysis must be available. -/
def Domain (x : Scene) :=
  Standing x ∧
    match x.purpose with
    | .name => x.target = .loc ∧ x.sense = .predominant
    | .description _ => Idiom x ∨ ¬ Figurative x

theorem progress (x : Scene) : Domain x ↔ ∃ a, Licensed x a := by
  unfold Domain Licensed
  cases x.purpose with
  | name =>
    constructor
    · rintro ⟨s,h,f⟩
      by_cases k : x.word = "kulmāṣa"
      · exact ⟨.«añ»,s,h,f,.inl ⟨k,rfl⟩⟩
      by_cases v : x.word = "vaṭaka"
      · exact ⟨.ini,s,h,f,.inr (.inl ⟨v,rfl⟩)⟩
      · exact ⟨.kan,s,h,f,.inr (.inr ⟨k,v,rfl⟩)⟩
    · rintro ⟨_,s,h,f,_⟩
      exact ⟨s,h,f⟩
  | description t =>
    constructor
    · rintro ⟨s,h|h⟩
      · exact ⟨.lac,s,.inl ⟨h,rfl⟩⟩
      · exact ⟨.matup,s,.inr ⟨h,.inl rfl⟩⟩
    · rintro ⟨_,s,⟨h,_⟩|⟨h,_⟩⟩
      · exact ⟨s,.inl h⟩
      · exact ⟨s,.inr h⟩

abbrev Boundary := String × Suffix

def selection : Pass Scene Suffix Boundary where
  accepts := Domain
  allows x a m := Licensed x a ∧ m = (x.word,a)
  run x := (choose x).map fun a => (a,x.word,a)
  checked x a m := by
    simp only [List.mem_map,choose_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl,rfl⟩
  progress x := by simp [progress]

def prepare (m : Boundary) : Boundary :=
  (if m.2 = .lac then Possession.lacBase m.1 else m.1,m.2)

def Base (w : String) (a : Suffix) (z : String) :=
  if a = .lac then Possession.adjusted w z else z = w

theorem prepare_iff (m y : Boundary) :
    y = prepare m ↔ y.2 = m.2 ∧ Base m.1 m.2 y.1 := by
  rcases m with ⟨w,a⟩
  rcases y with ⟨z,b⟩
  by_cases h : a = .lac <;> simp [prepare,Base,h,Possession.lac_iff,and_comm]

def edits : Pass Boundary Unit Boundary where
  accepts _ := True
  allows m _ y := y.2 = m.2 ∧ Base m.1 m.2 y.1
  run m := [((),prepare m)]
  checked := by
    rintro m ⟨⟩ y
    simp [prepare_iff]
  progress m := iff_of_true trivial ⟨(),prepare m,(prepare_iff m _).mp rfl⟩

def pipeline := selection.chain edits (fun _ _ _ _ => trivial)

def Derives (x : Scene) (y : Boundary) :=
  Licensed x y.2 ∧ Base x.word y.2 y.1

-- connects: Panini.Certified.Possession | Panini.Certified.TemporalScope | complete | Resolve all live suffixes for this single analysis and obtain exactly their respective bases, including lac-specific lengthening and ū replacement.
theorem complete (x : Scene) (y : Boundary) :
    y ∈ pipeline.outputs x ↔ Derives x y := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨a,m,_⟩,⟨ha,hm⟩,hb,hz⟩
    change m = (x.word,a) at hm
    subst m
    change y.2 = a at hb
    subst a
    exact ⟨ha,hz⟩
  · rintro ⟨ha,hz⟩
    exact ⟨(y.2,(x.word,y.2),()),⟨ha,rfl⟩,rfl,hz⟩

theorem productive (x : Scene) : Domain x ↔ ∃ y, y ∈ pipeline.outputs x := by
  change pipeline.accepts x ↔ _
  rw [pipeline.progress]
  simp only [Pass.realizes]
  exact exists_comm

theorem outputs_eq (x : Scene) :
    pipeline.outputs x = (choose x).map fun a => prepare (x.word,a) := by
  unfold pipeline
  rw [Pass.outputs_chain]
  simp [Pass.outputs,selection,edits,List.flatMap_map,Function.comp_def]
  induction choose x with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem finite_choices (x : Scene) : (choose x).length ≤ 5 ∧ (choose x).Nodup := by
  unfold choose
  split
  · cases x.purpose with
    | name =>
      exact ⟨Nat.le_trans (List.length_filter_le (foodTest x) [Suffix.kan,.ini,.«añ»]) (by decide),
        (show [Suffix.kan,.ini,.«añ»].Nodup by decide).filter _⟩
    | description t =>
      dsimp only
      split
      · cases h : fixed x <;> simp [Possession.gate]
      · split
        · decide
        · refine ⟨Nat.succ_le_succ (List.length_filter_le (extra x)
            [Suffix.lac,.ilac,.sha,.na]), ?_⟩
          rw [List.nodup_cons]
          exact ⟨by simp [additions],
            (show [Suffix.lac,.ilac,.sha,.na].Nodup by decide).filter _⟩
  · decide

theorem bounded (x : Scene) :
    (pipeline.outputs x).length ≤ 5 ∧ (pipeline.outputs x).Nodup := by
  rw [outputs_eq,List.length_map,List.Nodup,List.pairwise_map]
  exact ⟨(finite_choices x).1,
    (finite_choices x).2.imp (fun h e => h (congrArg Prod.snd e))⟩

/-- In particular the double alternative is not a diagnostic for phena.
It can also reflect *two* lexical grants, or the body grant and picchādi. -/
theorem lac_and_ilac (x : Scene) (t : Aspect) (n : x.purpose = .description t)
    (f : ¬ Figurative x) :
    (.lac ∈ choose x ∧ .ilac ∈ choose x) ↔ Standing x ∧ ¬ Restricted x ∧
      (x.word = "phena" ∨
        ((Body x ∨ Possession.sidhmaClass x.support x.listed) ∧ TemporalScope.Feather x.group)) := by
  have ni : ¬ Idiom x := by
    rintro (⟨_,e⟩ | ⟨_,e⟩)
    · exact f (.inl e)
    · exact f (.inr e)
  simp only [choose_iff,Licensed,n,ni,f,Extra,false_and,false_or,not_false_eq_true,
    true_and,reduceCtorEq]
  constructor
  · rintro ⟨⟨s,r,h⟩,_,_,p|g⟩
    · exact ⟨s,r,.inl p⟩
    · rcases h with b|d|p
      · exact ⟨s,r,.inr ⟨.inl b,g⟩⟩
      · exact ⟨s,r,.inr ⟨.inr d,g⟩⟩
      · exact ⟨s,r,.inl p⟩
  · rintro ⟨s,r,p|⟨b|d,g⟩⟩
    · exact ⟨⟨s,r,.inr (.inr p)⟩,s,r,.inl p⟩
    · exact ⟨⟨s,r,.inl b⟩,s,r,.inr g⟩
    · exact ⟨⟨s,r,.inr (.inl d)⟩,s,r,.inr g⟩

/-! ## Examples, with observations supplied independently of the phones -/

private def sample (ps : B163.Stem) (w : String) (s : Sense) : Scene :=
  {stem := ps.map Letter.phone, sense := s, bearer := 2,
   observations := [(w,2,s)], purpose := .description .constant}

open B163.Phone (listed)

private def feast : Scene :=
  {sample [listed .k,listed .u,listed .l,listed .m,.aa,listed .«ṣ»,listed .a]
    "kulmāṣa" .predominant with target := .loc, purpose := .name}

example : pipeline.outputs feast = [("kulmāṣa",.«añ»)] ∧
    pipeline.outputs {feast with purpose := .description .abundance} =
      [("kulmāṣa",.matup)] ∧
    pipeline.outputs {feast with target := .gen} = [] ∧
    pipeline.outputs {feast with bearer := 3} = [] ∧
    pipeline.outputs {feast with
      sense := .occasional, observations := [("kulmāṣa",2,.occasional)]} = [] := by decide

example : pipeline.outputs
    {sample [listed .v,listed .a,listed .«ṭ»,listed .a,listed .k,listed .a]
      "vaṭaka" .predominant with target := .loc, purpose := .name} =
      [("vaṭaka",.ini)] := by decide

example : pipeline.outputs
    {sample [listed .t,listed .i,listed .l,.aa,listed .p,.uu,listed .p,listed .a]
      "tilāpūpa" .predominant with target := .loc, purpose := .name} =
      [("tilāpūpa",.kan)] := by decide

private def tooth := sample [listed .d,listed .a,listed .n,listed .t,listed .a] "danta" .limb

example : pipeline.outputs tooth = [("danta",.matup),("dantū",.lac)] ∧
    pipeline.outputs {tooth with purpose := .description .incidental} = [] ∧
    pipeline.outputs {tooth with source := .acc} = [] := by decide

example : pipeline.outputs (sample [listed .p,.aa,listed .r,listed .«ṣ»,listed .«ṇ»,listed .i]
    "pārṣṇi" .limb) = [("pārṣṇi",.matup),("pārṣṇī",.lac)] := by decide

private def fond := sample [listed .v,listed .a,listed .t,listed .s,listed .a] "vatsa" .affection

example : pipeline.outputs fond = [("vatsa",.lac)] ∧
    pipeline.outputs {fond with sense := .ordinary, observations := [("vatsa",2,.ordinary)]} =
      [("vatsa",.matup)] ∧
    pipeline.outputs {fond with sense := .strength, observations := [("vatsa",2,.strength)]} =
      [] := by decide

example : pipeline.outputs
    {stem := [.phone (listed .a),.anusvara,.phone (listed .s),.phone (listed .a)],
     sense := .strength, bearer := 2, observations := [("aṃsa",2,.strength)],
     purpose := .description .constant} = [("aṃsa",.lac)] := by decide

private def oil (s : Sense) :=
  sample [listed .s,listed .n,listed .e,listed .h,listed .a] "sneha" s

example : listedLac (oil .sensory) = true ∧
    pipeline.outputs (oil .sensory) = [("sneha",.matup)] ∧
    pipeline.outputs (oil .ordinary) = [("sneha",.matup),("sneha",.lac)] := by decide

private def lockOfHair := sample [listed .j,listed .a,listed .«ṭ»,.aa] "jaṭā" .limb

example : pipeline.outputs lockOfHair = [("jaṭā",.matup),("jaṭā",.lac)] ∧
    pipeline.outputs {lockOfHair with purpose := .description .disparagement} =
      [("jaṭā",.matup),("jaṭā",.lac),("jaṭā",.ilac)] := by decide

example : pipeline.outputs (sample [listed .ph,listed .e,listed .n,listed .a]
    "phena" .ordinary) = [("phena",.matup),("phena",.lac),("phena",.ilac)] := by decide

example : pipeline.outputs (sample [listed .k,listed .a,listed .p,listed .i]
    "kapi" .ordinary) = [("kapi",.matup),("kapi",.lac),("kapi",.sha)] := by decide

example : pipeline.outputs (sample [listed .a,listed .«ṅ»,listed .g,listed .a]
    "aṅga" .fine) = [("aṅga",.matup),("aṅga",.na)] ∧
    pipeline.outputs (sample [listed .a,listed .«ṅ»,listed .g,listed .a]
    "aṅga" .limb) = [("aṅga",.matup)] := by decide

end Panini.Whole.Possess
