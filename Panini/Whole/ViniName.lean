import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.PossessiveClasses
import Panini.Certified.TemporalScope
import Panini.Certified.MeasuresOfTime
import Panini.Certified.RegionalUsage

/-!
# Possessives with vini, ini, ṭhan and matup

This is the derivative branch of 4.1.82. A single lexical analysis feeds
5.2.94, the short-a and vrīhi alternatives of 115–116, vini under 121–122
and the specialized ini readings of 131–137. The result records the
technical choice, including the intermediate vin stem where relevant.

Kāśikā on 121 explicitly combines vini with matup and, for māyā, the two
earlier suffixes. On 131 the Nyāsa explains the other direction of the
interaction. Mālā already has ini and matup. Disparagement removes matup.
On 132 take anta distributively and require a preceding constituent.
On 136 keep exactly ini and matup even where 115 would admit ṭhan.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.121.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.131.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.132.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.136.htm

Use 133–135 for the species, student and place readings, and 137 specifically
for a conventional name on man or ma. In those dedicated readings this
fragment derives the designation through ini. A descriptive use, e.g.
soma outside the naming construction, is evaluated independently.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.133.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.134.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.135.htm
https://akshara.ru/sutraani/5/2/137

Register evidence follows RegionalUsage.Vedic and the extra grants reading
at https://akshara.ru/sutraani/5/2/122 . The evidence extends the open
alternatives. It never vetoes earlier vini or rewrites a dedicated reading.
No claim about a separate Vedic exception to an ini restriction, a common
speech supplement for āmaya, or dialect geography is intended.

Scope is selection within this set only. Assume an independently analyzed
lexeme and intended sense with no other applicable restriction. Omitted
are 120, 123–130 and 138–140, earlier independent special provisions,
ikan, full phonology, gender and inflection. In particular an unmodeled
disease or ordinal rule cannot be inferred from a fallback here.
-/

namespace Panini.Whole.ViniName
open Certified Batch Grammar
open Possession (Appropriate Support offer gate)
open RegionalUsage

/-- Join-ready IAST constituents before affixation, with the SLP1 spelling
of the same whole for the phoneme-based 115 test. A simplex has no prior
member. The lexical boundary, meanings and citations are supplied analyses.
The short-a citations use SLP1. The Vedic corpus and predicted host use IAST. -/
structure Input where
  before : String := ""
  last : String
  code : String
  support : Support := Possession.owner
  krt : Option String := none
  baseKind : Bool := false
  examples : List PossessiveClasses.Citation := []
  reading : B108.Reading := .ordinary
  social : MeasuresOfTime.Class := .other
  initiated : Bool := false
  disciplined : Bool := false
  register : B106.Register := .common
  usage : RegionalUsage.Corpus := {}
  host : String := ""

def Input.word (x : Input) := x.before ++ x.last

def Domain (x : Input) : Prop :=
  x.last ≠ "" ∧ x.code ∈ Phonemes.iastToSLP x.word ∧ Appropriate x.support

def licensed (x : Input) : Bool :=
  x.last != "" && Phonemes.slpToIAST? x.code == some x.word &&
    Possession.test Possession.ordinary ⟨x.support,.matup⟩

theorem licensed_iff (x : Input) : licensed x = true ↔ Domain x := by
  simp only [licensed, Domain, Phonemes.conversions_agree, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq, Possession.exactMatup.iff_spec, and_true, and_assoc]

/-! ## Restrictions and the paired grant -/

def Required (x : Input) :=
  MeasuresOfTime.SukhaGroup x.word (x.support.aspect == .disparagement) ∨
  (x.before ≠ "" ∧ (x.last = "dharma" ∨ x.last = "śīla" ∨ x.last = "varṇa")) ∨
  (x.word = "hasta" ∧ x.reading = .species) ∨
  (x.reading = .student ∧ x.word = "varṇa" ∧
    (x.social = .brahmana ∨ x.social = .ksatriya ∨ x.social = .vaisya) ∧
    x.initiated = true ∧ x.disciplined = true) ∨
  (MeasuresOfTime.LotusGroup x.word ∧ x.reading = .place) ∨
  (x.reading = .name ∧
    (List.IsSuffix ['m','a','n'] x.word.toList ∨ List.IsSuffix ['m','a'] x.word.toList))

def restricted (x : Input) : Bool :=
  offer MeasuresOfTime.sukha ⟨x.support,(x.word,x.support.aspect == .disparagement),.ini⟩ ||
  offer MeasuresOfTime.finalMember ⟨x.support,⟨x.before,x.last⟩,.ini⟩ ||
  offer MeasuresOfTime.trunk ⟨x.support,(x.word,x.reading),.ini⟩ ||
  (x.reading == .student && offer MeasuresOfTime.discipline
    ⟨x.support,⟨x.word,x.social,x.initiated,x.disciplined⟩,.ini⟩) ||
  offer MeasuresOfTime.lotus ⟨x.support,(x.word,x.reading),.ini⟩ ||
  offer MeasuresOfTime.designation ⟨x.support,(x.word,x.reading),.ini⟩

theorem restricted_iff (x : Input) (h : Appropriate x.support) :
    restricted x = true ↔ Required x := by
  simp only [restricted, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    MeasuresOfTime.exactSukha.iff_spec, MeasuresOfTime.exactFinalMember.iff_spec,
    MeasuresOfTime.exactTrunk.iff_spec, MeasuresOfTime.exactDiscipline.iff_spec,
    MeasuresOfTime.exactLotus.iff_spec, MeasuresOfTime.exactDesignation.iff_spec,
    Possession.scope, h, true_and, and_true, Required, or_assoc]

def paired (x : Input) : Bool :=
  offer MeasuresOfTime.strength ⟨x.support,x.word,.ini⟩

theorem paired_iff (x : Input) (h : Appropriate x.support) :
    paired x = true ↔ MeasuresOfTime.StrengthGroup x.word := by
  simp only [paired, MeasuresOfTime.exactStrength.iff_spec, Possession.scope, h,
    true_or, true_and, and_true]

/-! ## Earlier alternatives, compared on exactly the same base -/

def Input.shortQuery (x : Input) (s : PossessiveClasses.Suffix) :
    PossessiveClasses.Possessor :=
  ⟨x.support,x.code,x.krt,x.baseKind,x.examples,s⟩

def Input.lexeme (x : Input) : TemporalScope.Source :=
  if x.before = "" then .simple x.last else .otherCompound

def Earlier (x : Input) (ending label : String) :=
  ((∃ p, x.code.toList = p ++ ['a']) ∧
    PossessiveClasses.Licensed (x.shortQuery .matup) ending) ∨
  TemporalScope.Rice x.lexeme label

def addIni (x : Input) :=
  PossessiveClasses.possess (x.shortQuery .ini) ||
    offer TemporalScope.rice ⟨x.support,x.lexeme,"ini"⟩

def addThan (x : Input) :=
  PossessiveClasses.possess (x.shortQuery .than) ||
    offer TemporalScope.rice ⟨x.support,x.lexeme,"ṭhan"⟩

theorem ini_iff (x : Input) (h : Appropriate x.support) :
    addIni x = true ↔ Earlier x "in" "ini" := by
  simp only [addIni, Bool.or_eq_true, PossessiveClasses.exactPossess.iff_spec,
    PossessiveClasses.PossessSpec, TemporalScope.exactRice.iff_spec, Possession.scope,
    Input.shortQuery, h, true_and, reduceCtorEq, and_false, false_or, or_false, and_true]
  rfl

theorem than_iff (x : Input) (h : Appropriate x.support) :
    addThan x = true ↔ Earlier x "ika" "ṭhan" := by
  simp only [addThan, Bool.or_eq_true, PossessiveClasses.exactPossess.iff_spec,
    PossessiveClasses.PossessSpec, TemporalScope.exactRice.iff_spec, Possession.scope,
    Input.shortQuery, h, true_and, reduceCtorEq, and_false, false_or, or_false, and_true]
  rfl

/-! ## Choosing and spelling vini -/

def Input.vedic (x : Input) (w : String) : Vedic.Question :=
  ⟨x.word,x.support,x.register,x.usage,x.host,(.vini,w)⟩

def Extension (x : Input) (w : String) :=
  x.register = .vedic ∧ ¬Vedic.Prior x.word ∧
    ∃ b, Vedic.Source (x.vedic "") b ∧ w = b ++ "vin"

def extra (x : Input) : List String :=
  (Vedic.extend (x.vedic "")).filterMap
    fun p => if p.1 = .vini then some p.2 else none

theorem extra_iff (x : Input) (h : Appropriate x.support) (w : String) :
    w ∈ extra x ↔ Extension x w := by
  have eq : w ∈ extra x ↔ Vedic.vini (x.vedic w) = true := by
    change w ∈ extra x ↔ (Vedic.extend (x.vedic "")).contains (.vini,w) = true
    simp [extra, List.mem_filterMap, Prod.exists, ite_eq_right_iff]
  rw [eq, Vedic.exactVini.iff_spec]
  simp only [Vedic.Law, Input.vedic, h, true_and, Prod.mk.injEq, Extension]
  rfl

def Vin (x : Input) (w : String) : Prop :=
  (Vedic.Prior x.word ∧ w = (if x.word = "sraj" then "sragvin" else x.word ++ "vin")) ∨
  Extension x w

def vinWords (x : Input) : List String :=
  if offer MeasuresOfTime.ordinaryOptions ⟨x.support,x.word,.vini⟩
  then [B108.realize x.word .vini] else extra x

theorem vinWords_iff (x : Input) (h : Appropriate x.support) (w : String) :
    w ∈ vinWords x ↔ Vin x w := by
  have p : offer MeasuresOfTime.ordinaryOptions ⟨x.support,x.word,.vini⟩ = true ↔
      Vedic.Prior x.word := by
    simp only [MeasuresOfTime.exactOrdinaryVini.iff_spec, Possession.scope,
      Vedic.Prior, h, true_and, true_or, and_true]
  have form : B108.realize x.word .vini =
      (if x.word = "sraj" then "sragvin" else x.word ++ "vin") := by
    by_cases e : x.word = "sraj" <;> simp [B108.realize,e]
    rfl
  by_cases a : Vedic.Prior x.word
  · simp [vinWords,p,a,form,Vin,Extension]
  · simp [vinWords,p,a,extra_iff x h,Vin]

/-! ## Effective choices and priority -/

inductive Choice where
  | matup | ini | than | vini (stem : String)
  deriving DecidableEq, Repr

inductive Mode where
  | exclusive | pair | ordinary
  deriving DecidableEq, Repr

def Alternative (x : Input) : Choice → Prop
  | .matup => True
  | .ini => Earlier x "in" "ini"
  | .than => Earlier x "ika" "ṭhan"
  | .vini w => Vin x w

def alternatives (x : Input) : List Choice :=
  .matup :: (gate (addIni x) [.ini] ++ gate (addThan x) [.than] ++
    (vinWords x).map Choice.vini)

theorem alternatives_iff (x : Input) (h : Appropriate x.support) (c : Choice) :
    c ∈ alternatives x ↔ Alternative x c := by
  cases c <;> simp [alternatives, Alternative, ini_iff x h, than_iff x h, vinWords_iff x h]

def Derives (x : Input) (m : Mode) (c : Choice) : Prop :=
  Domain x ∧
  ((Required x ∧ m = .exclusive ∧ c = .ini) ∨
   (¬Required x ∧ MeasuresOfTime.StrengthGroup x.word ∧ m = .pair ∧
      (c = .matup ∨ c = .ini)) ∨
   (¬Required x ∧ ¬MeasuresOfTime.StrengthGroup x.word ∧ m = .ordinary ∧ Alternative x c))

def run (x : Input) : List (Mode × Choice) :=
  if licensed x then
    if restricted x then [(.exclusive,.ini)]
    else if paired x then [(.pair,.matup),(.pair,.ini)]
    else (alternatives x).map fun c => (.ordinary,c)
  else []

-- connects: Panini.Certified.PossessiveClasses | Panini.Certified.TemporalScope | run_iff | Earlier short-a and vrīhi alternatives use the same stem and compete with the later ini restrictions.
-- connects: Panini.Certified.MeasuresOfTime | Panini.Certified.RegionalUsage | run_iff | The resolved portfolio retains ordinary vini and uses independent Vedic evidence only for additional formations.
theorem run_iff (x : Input) (m : Mode) (c : Choice) :
    (m,c) ∈ run x ↔ Derives x m c := by
  by_cases h : Domain x
  · have a := h.2.2
    by_cases r : Required x
    · simp [run, licensed_iff, h, restricted_iff x a, r, Derives]
    by_cases p : MeasuresOfTime.StrengthGroup x.word
    · simp [run, licensed_iff, h, restricted_iff x a, r, paired_iff x a, p,
        Derives, and_or_left]
    · simp [run, licensed_iff, h, restricted_iff x a, r, paired_iff x a, p,
        Derives, alternatives_iff x a, eq_comm (a := Mode.ordinary), and_comm]
      constructor
      · rintro ⟨_,⟨rfl,hm⟩,hc⟩
        exact ⟨hm,hc⟩
      · rintro ⟨hm,hc⟩
        exact ⟨c,⟨rfl,hm⟩,hc⟩
  · simp [run, licensed_iff, h, Derives]

theorem progress (x : Input) : Domain x ↔ ∃ m c, Derives x m c := by
  constructor
  · intro h
    by_cases r : Required x
    · exact ⟨.exclusive,.ini,h,.inl ⟨r,rfl,rfl⟩⟩
    by_cases p : MeasuresOfTime.StrengthGroup x.word
    · exact ⟨.pair,.matup,h,.inr (.inl ⟨r,p,rfl,.inl rfl⟩)⟩
    · exact ⟨.ordinary,.matup,h,.inr (.inr ⟨r,p,rfl,True.intro⟩)⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def selection : Pass Input Mode Choice :=
  ⟨Domain,Derives,run,run_iff,progress⟩

theorem matup_iff (x : Input) :
    .matup ∈ selection.outputs x ↔ Domain x ∧ ¬Required x := by
  rw [Pass.realizes]
  change (∃ m, Derives x m .matup) ↔ _
  constructor
  · rintro ⟨m,h,(_|⟨r,_⟩|⟨r,_⟩)⟩
    · simp_all
    · exact ⟨h,r⟩
    · exact ⟨h,r⟩
  · rintro ⟨h,r⟩
    by_cases p : MeasuresOfTime.StrengthGroup x.word
    · exact ⟨.pair,h,.inr (.inl ⟨r,p,rfl,.inl rfl⟩)⟩
    · exact ⟨.ordinary,h,.inr (.inr ⟨r,p,rfl,True.intro⟩)⟩

theorem obligatory_iff (x : Input) :
    selection.outputs x = [.ini] ↔ Domain x ∧ Required x := by
  constructor
  · intro e
    have h : Domain x := (selection.productive x).mpr (by
      intro f
      simp [Pass.outputs,f] at e)
    by_cases r : Required x
    · exact ⟨h,r⟩
    · have m := (matup_iff x).mpr ⟨h,r⟩
      simp [e] at m
  · rintro ⟨h,r⟩
    change (run x).map Prod.snd = _
    simp [run, licensed_iff, h, restricted_iff x h.2.2, r]

theorem vini_iff (x : Input) (w : String) :
    .vini w ∈ selection.outputs x ↔
      Domain x ∧ ¬Required x ∧ ¬MeasuresOfTime.StrengthGroup x.word ∧ Vin x w := by
  rw [Pass.realizes]
  change (∃ m, Derives x m (.vini w)) ↔ _
  simp [Derives, Alternative, and_assoc]

/-- Vini is never obligatory here, including its Vedic extensions. -/
theorem retains_matup {x : Input} {w : String}
    (h : .vini w ∈ selection.outputs x) : .matup ∈ selection.outputs x := by
  obtain ⟨d,r,_⟩ := (vini_iff x w).mp h
  exact (matup_iff x).mpr ⟨d,r⟩

/-- Outside both lexical inventories, a matching Vedic passage for the
predicted host is necessary. The same passage cannot bypass a restriction. -/
theorem citation_iff (x : Input) (w : String) (prior : ¬Vedic.Prior x.word)
    (fresh : ∀ b, ¬Vedic.BuiltIn x.word b) :
    .vini w ∈ selection.outputs x ↔
      Domain x ∧ ¬Required x ∧ ¬MeasuresOfTime.StrengthGroup x.word ∧
      x.register = .vedic ∧ Evidence x.usage x.word .vedicPossession x.host "vin" ∧
      w = x.host ++ "vin" := by
  simp [vini_iff, Vin, Extension, Vedic.Source, Input.vedic, prior, fresh, and_assoc]

/-- All tests are total traversals of finite words, lexical lists or
corpora. Even an arbitrarily large corpus supplies at most one extra
form for the given predicted host. -/
theorem vin_bound (x : Input) : (vinWords x).length ≤ 1 := by
  have b : (Vedic.bases (x.vedic "")).length ≤ 1 := by
    unfold Vedic.bases
    dsimp only
    repeat' split
    all_goals simp
  have e : (Vedic.extend (x.vedic "")).length ≤ 1 := by
    unfold Vedic.extend
    split
    · simpa only [List.length_map] using b
    · decide
  unfold vinWords
  split
  · simp
  · exact Nat.le_trans (List.length_filterMap_le _ _) e

theorem bound (x : Input) : (selection.run x).length ≤ 4 := by
  change (run x).length ≤ 4
  have a : (alternatives x).length ≤ 4 := by
    have b := vin_bound x
    unfold alternatives gate
    repeat' split
    all_goals simp only [List.length_cons, List.length_append, List.length_map,
      List.length_nil] <;> omega
  unfold run
  repeat' split
  all_goals simp [a]

/-! ## Effective contrasts -/

example : selection.outputs {last := "māyā", code := "mAyA"} =
    [.matup,.ini,.than,.vini "māyāvin"] := by decide

example : selection.outputs {last := "mālā", code := "mAlA"} = [.matup,.ini] ∧
    selection.outputs
      {last := "mālā", code := "mAlA", support := ⟨.nom,.gen,1,.disparagement⟩} =
      [.ini] := by decide

example : selection.outputs {last := "bala", code := "bala"} = [.matup,.ini] ∧
    selection.outputs {last := "daṇḍa", code := "daRqa"} = [.matup,.ini,.than] := by decide

example : selection.outputs {before := "brāhmaṇa", last := "varṇa", code := "brAhmaRavarRa"} =
      [.ini] ∧
    selection.outputs {last := "varṇa", code := "varRa"} = [.matup,.ini,.than] ∧
    selection.outputs
      {last := "varṇa", code := "varRa", reading := .student,
       social := .vaisya, initiated := true, disciplined := true} = [.ini] := by decide

example : selection.outputs {last := "dāman", code := "dAman", reading := .name} = [.ini] ∧
    selection.outputs {last := "dāman", code := "dAman"} = [.matup] := by decide

example : selection.outputs {last := "marman", code := "marman", register := .vedic} =
      [.matup,.vini "marmāvin"] ∧
    selection.outputs {last := "marman", code := "marman"} = [.matup] ∧
    selection.outputs {last := "tejas", code := "tejas", register := .vedic} =
      [.matup,.vini "tejasvin"] := by decide

example : selection.outputs {last := "mekhalā", code := "meKalA", register := .vedic} =
      [.matup,.ini,.vini "mekhalāvin"] ∧
    selection.outputs {last := "mekhalā", code := "meKalA"} = [.matup,.ini] := by decide

example : selection.outputs
    {last := "māyā", code := "mAyA", support := ⟨.nom,.gen,0,.constant⟩} = [] ∧
    selection.outputs {last := "māyā", code := "bala"} = [] := by decide

end Panini.Whole.ViniName
