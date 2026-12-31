import Panini.Whole.Attachment
import Panini.Certified.Declension
import Panini.Certified.PronounScope
import Panini.Certified.StemEndings
import Panini.Certified.StemElisions

/-!
# Weak -an bases at a live suP boundary

The input identifies a simple nonnumeral prātipadika, case and number.
An ordinary entry gives its SLP1 segment before final an and gender. Its
lexical classification excludes the three named entries, arvan, special
substitutions, mantra uses and other exceptional histories. The three
named masculine stems have their own lexical keys. No compound analysis,
lexicon validation, taddhita or Vedic alternatives are inferred here.

We follow the instrumental and locative singular and the two neuter
direct dual slots. The two neuter direct plurals get real substitutions
but fail the bha test. A rejection concerns only this weak-stem pass.
The suP name is in IAST. The stem and marker-free ending are joined in
SLP1 before tripādī changes such as rAjn → rAjY or parvan → parvaR.
The trace also retains the stem and any new marker before vocalization.

Kāśikā and Nyāsa on the long and short substitutes and the bha exclusion
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm

For maghavan the optional tṛ analysis follows the Laghu. Kāśikā gives
maghavatā and maghonā. The Bālamanoramā on 133 requires an audible n
and shows maghoni and śuni. The locative option in 136 concerns ordinary
a-loss, never a license to undo this special vocalization. The prohibition
in 137 suppresses the loss even when the suffix would permit a choice.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.134.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.136.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.137.htm
-/

namespace Panini.Whole.WeakStem
open Batch Certified
open B063 (Case Count)
open StemElisions (Text)

inductive Base where
  | ordinary (left : Text) (gender : Declension.Gender)
  | svan | yuvan | maghavan
  deriving DecidableEq

def Base.body : Base → Text
  | .ordinary p _ => p ++ ['a','n']
  | .svan => "Svan".toList
  | .yuvan => "yuvan".toList
  | .maghavan => "maGavan".toList

def Base.gender : Base → Declension.Gender
  | .ordinary _ g => g
  | _ => .masculine

structure Request where
  base : Base
  c : Case
  n : Count

inductive Ending where
  | inst | loc | long | short
  deriving DecidableEq, Repr

def row : Case → B161.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def col : Count → B161.Count
  | .sg => .sg | .du => .du | .pl => .pl

def citation (x : Request) := Nominal.notationOf (Nominal.recorded x.c x.n)

def attached (x : Request) :=
  let w := String.mk x.base.body
  Feminines.inflect ⟨.stem,w,x.c,x.n,w,citation x⟩

theorem attached_ok (x : Request) : attached x = true := by
  apply (Feminines.exactSup.iff_spec _).mpr
  exact ⟨by simp [Feminines.Nominal],congrArg (Prod.mk _) (Nominal.recitations x.c x.n).2.1⟩

/-- The two requests have the same host, slot and absence of numerical
or feminine-suffix history. They ask about distinct marked replacements. -/
def directDual (x : Request) :=
  Declension.run (.both .du) Declension.dualNeuter
    ⟨⟨x.base.body,.other,x.base.gender⟩,row x.c,col x.n,.replace "śī"⟩

def directPlural (x : Request) :=
  Declension.run (.both .pl) Declension.neuterPlural
    ⟨⟨x.base.body,.other,x.base.gender⟩,row x.c,col x.n,.replace "śi"⟩

def Direct (x : Request) (n : Count) :=
  (x.c = .nom ∨ x.c = .acc) ∧ x.n = n ∧ x.base.gender = .neuter

instance (x : Request) (n : Count) : Decidable (Direct x n) := by
  unfold Direct
  infer_instance

theorem dual_iff (x : Request) : directDual x ↔ Direct x .du := by
  rw [directDual,Declension.neuterDual.iff_spec]
  cases hc : x.c <;> cases hn : x.n <;>
    simp [Declension.neuterSpec,Declension.Slot,Direct,hc,hn,row,col]

theorem plural_iff (x : Request) : directPlural x ↔ Direct x .pl := by
  rw [directPlural,Declension.shortShi.iff_spec]
  cases hc : x.c <;> cases hn : x.n <;>
    simp [Declension.shortShiSpec,Declension.Slot,Declension.SixClass,Direct,hc,hn,row,col]

def select (x : Request) : Option Ending :=
  if attached x then
    if citation x == "ṭā" then some .inst
    else if citation x == "ṅi" then some .loc
    else if directDual x then some .long
    else if directPlural x then some .short
    else none
  else none

def Offered (x : Request) : Ending → Prop
  | .inst => x.c = .instr ∧ x.n = .sg
  | .loc => x.c = .loc ∧ x.n = .sg
  | .long => Direct x .du
  | .short => Direct x .pl

-- connects: Panini.Whole.Attachment | Panini.Certified.Declension | selected | Identify the suP case slot and resolve the two distinct neuter substitutions.
theorem selected (x : Request) (e : Ending) : select x = some e ↔ Offered x e := by
  have hi : (citation x == "ṭā") = true ↔ x.c = .instr ∧ x.n = .sg := by
    rw [citation,(Nominal.recitations x.c x.n).2.1]
    cases x.c <;> cases x.n <;> decide
  have hl : (citation x == "ṅi") = true ↔ x.c = .loc ∧ x.n = .sg := by
    rw [citation,(Nominal.recitations x.c x.n).2.1]
    cases x.c <;> cases x.n <;> decide
  simp only [select,attached_ok,if_true,hi,hl,dual_iff,plural_iff]
  cases hc : x.c <;> cases hn : x.n <;> cases e <;>
    simp [Offered,Direct,hc,hn] <;> split <;> simp_all

def analysis (g : Declension.Gender) (e : Ending) : PronounScope.Nominal :=
  ⟨match g with
    | .masculine => .masculine | .feminine => .feminine | .neuter => .neuter,
   match e with
    | .inst => .sup ⟨.instrumental,.singular⟩
    | .loc => .sup ⟨.locative,.singular⟩
    | .long => .other
    | .short => .shi⟩

def strong (g : Declension.Gender) (e : Ending) :=
  PronounScope.endingRule .substitute (analysis g e) ||
  PronounScope.endingRule .ordinary (analysis g e)

theorem strong_iff (g : Declension.Gender) (e : Ending) : strong g e ↔ e = .short := by
  rw [strong,Bool.or_eq_true,PronounScope.exactShi.iff_spec,PronounScope.exactSut.iff_spec]
  cases e <;> simp [PronounScope.shiSpec,PronounScope.sutSpec,analysis]

/-- Sound records vowel classes. Length is retained at the actual junction. -/
def edge (x : Request) (e : Ending) : Bases.Suffix where
  family := .sup (Nominal.cellIndex x.c x.n)
  onset := if e == .inst then .a else .i
  markers := match e with
    | .inst => [.«ṭ»] | .loc => [.«ṅ»] | .long | .short => [.«ś»]
  sarvanamasthana := strong x.base.gender e

def bha (x : Request) (e : Ending) :=
  Bases.classify Bases.bha ⟨[.n],some (edge x e),.bha⟩

theorem bha_iff (x : Request) (e : Ending) : bha x e ↔ e ≠ .short := by
  rw [bha,Bases.exactBha.iff_spec]
  constructor
  · rintro ⟨s,h,⟨_,hs⟩,_⟩
    cases h
    exact fun he => Bool.false_ne_true (hs.symm.trans ((strong_iff _ _).mpr he))
  · intro h
    refine ⟨edge x e,rfl,⟨.inl ⟨_,rfl⟩,?_⟩,?_,.inr ?_,rfl⟩
    · exact Bool.eq_false_iff.mpr (mt (strong_iff _ _).mp h)
    · cases e <;> simp [edge]
    · cases e <;> simp only [edge] <;> decide

def weak (x : Request) := (select x).filter (bha x)
def Cell (x : Request) (e : Ending) := Offered x e ∧ e ≠ .short

-- connects: Panini.Certified.PronounScope | Panini.Certified.Bases | weak_iff | Apply sarvanāmasthāna to the actual replacement, rejecting short śi while admitting long śī.
theorem weak_iff (x : Request) (e : Ending) : weak x = some e ↔ Cell x e := by
  simp only [weak,Option.filter_eq_some,Option.mem_def,selected,bha_iff,Cell]

def Ending.affix : Ending → StemElisions.Affix
  | .inst => { tag := .inst, sounds := ['A'], marks := ['w'], series := .nominal }
  | .loc => { tag := .loc, sounds := ['i'], marks := ['N'], series := .nominal }
  | .long => { tag := .shi, sounds := ['I'], marks := ['S'], series := .nominal }
  | .short => { tag := .other, sounds := ['i'], marks := ['S'], series := .nominal }

/- The caller of this stage has already established bha by weak_iff. -/
def site (p : Text) (e : Ending) (out : Text) : StemElisions.An :=
  { left := p, penult := 'a', last := 'n', bha := true, following := e.affix, out }

def Shield (p : Text) :=
  StemElisions.Cluster p ∧ ∃ t c, p = t ++ [c] ∧ (c = 'v' ∨ c = 'm')

def protectedAn (p : Text) (e : Ending) :=
  StemElisions.protect (site p e (p ++ ['a','n']))

def loss (p : Text) (e : Ending) :=
  StemElisions.dropA (site p e (p ++ ['n']))

def optionAn (p : Text) (e : Ending) :=
  StemElisions.twoEndings (site p e (p ++ ['a','n']))

theorem protected_iff (p : Text) (e : Ending) : protectedAn p e ↔ Shield p := by
  simp [protectedAn,StemElisions.exactProtect.iff_spec,StemElisions.Protect,
    StemElisions.RetainA,StemElisions.AnTest,site,Shield]

theorem loss_ok (p : Text) (e : Ending) : loss p e := by
  simp [loss,StemElisions.exactDropA.iff_spec,StemElisions.DropA,
    StemElisions.AnTest,site]

theorem option_iff (p : Text) (e : Ending) : optionAn p e ↔ e = .loc ∨ e = .long := by
  cases e <;> simp [optionAn,StemElisions.exactTwoEndings.iff_spec,StemElisions.TwoEndings,
    StemElisions.AnTest,site,Ending.affix]

def ordinary (p : Text) (e : Ending) : List Text :=
  if protectedAn p e then [p ++ ['a','n']]
  else (if loss p e then [p ++ ['n']] else []) ++
       (if optionAn p e then [p ++ ['a','n']] else [])

def Regular (p : Text) (e : Ending) (w : Text) :=
  (¬Shield p ∧ w = p ++ ['n'] ++ e.affix.sounds) ∨
  ((Shield p ∨ e = .loc ∨ e = .long) ∧ w = p ++ ['a','n'] ++ e.affix.sounds)

theorem ordinary_iff (p : Text) (e : Ending) (w : Text) :
    w ∈ (ordinary p e).map (· ++ e.affix.sounds) ↔ Regular p e w := by
  by_cases h : Shield p <;> by_cases k : e = .loc ∨ e = .long <;>
    simp only [ordinary,protected_iff,loss_ok,option_iff,Regular,h,k] <;> simp

/-! The marked t and retained n are intermediate bodies. Each must still
undergo the same lexical test against its own current sounds. -/
abbrev Stage := Text × Text
def original (s : Base) : Stage := (s.body,[])
def tagged (s : Base) : Stage := (s.body.dropLast ++ ['t'],['f'])

def issue (s : Base) : List Stage :=
  if s == .maghavan then
    [tagged s,original s].filter fun m =>
      StemEndings.generous ⟨[],s.body,false,.other,m.1,m.2⟩
  else [original s]

theorem maghavan_choices : issue .maghavan = [tagged .maghavan,original .maghavan] := by
  have ht : StemEndings.generous
      ⟨[],Base.maghavan.body,false,.other,(tagged .maghavan).1,(tagged .maghavan).2⟩ :=
    (StemEndings.exactGenerous.iff_spec _).mpr ⟨rfl,.inl ⟨by decide,rfl⟩⟩
  have hn : StemEndings.generous
      ⟨[],Base.maghavan.body,false,.other,(original .maghavan).1,(original .maghavan).2⟩ :=
    (StemEndings.exactGenerous.iff_spec _).mpr ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  simp only [issue,beq_self_eq_true,if_true,List.filter_cons,ht,hn,List.filter_nil]

def part : Base → StemElisions.FinalPart
  | .ordinary .. => .other
  | .maghavan => .maghavan | .svan => .svan | .yuvan => .yuvan

def target : Base → Text
  | .maghavan => "maGon".toList
  | .svan => "Sun".toList
  | .yuvan => "yUn".toList
  | s => s.body

def vocalize (s : Base) (m : Stage) (e : Ending) :=
  StemElisions.three
    { prior := [], part := part s, body := m.1, bha := true,
      following := e.affix, out := target s }

theorem vocalize_iff (s : Base) (m : Stage) (e : Ending) :
    vocalize s m e ↔ part s ≠ .other ∧ m.1 = s.body := by
  cases s <;> simp [vocalize,StemElisions.exactThree.iff_spec,StemElisions.Three,
    StemElisions.LocalEdit,part,target,Base.body]

def finish (s : Base) (m : Stage) (e : Ending) : List Text :=
  let stems := match s with
    | .ordinary p _ => ordinary p e
    | _ => [if vocalize s m e then target s else m.1]
  stems.map (· ++ e.affix.sounds)

def paths (s : Base) (e : Ending) : List (Stage × Text) :=
  (issue s).flatMap fun m => (finish s m e).map fun w => (m,w)

def Route (s : Base) (e : Ending) (m : Stage) (w : Text) : Prop :=
  match s with
  | .ordinary p _ => m = (p ++ ['a','n'],[]) ∧ Regular p e w
  | .svan => m = ("Svan".toList,[]) ∧ w = "Sun".toList ++ e.affix.sounds
  | .yuvan => m = ("yuvan".toList,[]) ∧ w = "yUn".toList ++ e.affix.sounds
  | .maghavan =>
    (m = ("maGavat".toList,['f']) ∧ w = "maGavat".toList ++ e.affix.sounds) ∨
    (m = ("maGavan".toList,[]) ∧ w = "maGon".toList ++ e.affix.sounds)

theorem two_paths (e : Ending) : paths .maghavan e =
    [(("maGavat".toList,['f']),"maGavat".toList ++ e.affix.sounds),
     (("maGavan".toList,[]),"maGon".toList ++ e.affix.sounds)] := by
  have t : (tagged .maghavan).1 ≠ Base.maghavan.body := by decide
  have n : (original .maghavan).1 = Base.maghavan.body := rfl
  rw [paths,maghavan_choices]
  simp only [List.flatMap_cons,List.flatMap_nil,finish,vocalize_iff,t,n,part,
    reduceCtorEq,not_false_eq_true,and_false,and_true,if_true,if_false]
  rfl

theorem paths_iff (s : Base) (e : Ending) (m : Stage) (w : Text) :
    (m,w) ∈ paths s e ↔ Route s e m w := by
  cases s with
  | maghavan => simp [two_paths,Route]
  | svan | yuvan =>
    simp [paths,issue,finish,vocalize_iff,Route,part,original,target,Base.body]
  | ordinary p g =>
    have first : issue (.ordinary p g) = [original (.ordinary p g)] := rfl
    rw [paths,first,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map]
    constructor
    · rintro ⟨a,h,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨rfl,(ordinary_iff _ _ _).mp h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨w,(ordinary_iff _ _ _).mpr h,rfl⟩

abbrev Trace := Ending × Stage
def derive (x : Request) : List (Trace × Text) :=
  (weak x).toList.flatMap fun e => (paths x.base e).map fun r => ((e,r.1),r.2)

def Evidence (x : Request) (t : Trace) (w : Text) :=
  Cell x t.1 ∧ Route x.base t.1 t.2 w

-- connects: Panini.Certified.StemEndings | Panini.Certified.StemElisions | derive_iff | Recover exactly the licensed stem, markers and joined ending, including both maghavan histories and the cluster veto.
theorem derive_iff (x : Request) (t : Trace) (w : Text) :
    (t,w) ∈ derive x ↔ Evidence x t w := by
  rcases t with ⟨e,m⟩
  simp only [derive,List.mem_flatMap,Option.mem_toList,Option.mem_def,weak_iff,
    List.mem_map,Prod.mk.injEq,Evidence]
  constructor
  · rintro ⟨_,h,⟨_,_⟩,r,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,(paths_iff _ _ _ _).mp r⟩
  · rintro ⟨h,r⟩
    exact ⟨e,h,(m,w),(paths_iff _ _ _ _).mpr r,⟨rfl,rfl⟩,rfl⟩

/-- The choices are exclusive across families. The only split on an
ordinary base is optional a-loss. The marked t split is lexical. -/
theorem path_bound (s : Base) (e : Ending) :
    1 ≤ (paths s e).length ∧ (paths s e).length ≤ 2 := by
  cases s with
  | maghavan => simp [two_paths]
  | svan | yuvan => simp [paths,issue,finish]
  | ordinary p g =>
    cases h : protectedAn p e <;> cases k : optionAn p e <;>
      simp [paths,issue,finish,ordinary,h,k,loss_ok]

def Domain (x : Request) :=
  (x.c = .instr ∧ x.n = .sg) ∨ (x.c = .loc ∧ x.n = .sg) ∨ Direct x .du

theorem entry (x : Request) : Domain x ↔ ∃ e, Cell x e := by
  constructor
  · rintro (h|h|h)
    · exact ⟨.inst,h,by decide⟩
    · exact ⟨.loc,h,by decide⟩
    · exact ⟨.long,h,by decide⟩
  · rintro ⟨e,h,ne⟩
    cases e
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact False.elim (ne rfl)

theorem continues (x : Request) (e : Ending) (h : Cell x e) :
    ∃ m w, ((e,m),w) ∈ derive x := by
  have p := (path_bound x.base e).1
  cases eq : paths x.base e with
  | nil => simp [eq] at p
  | cons a l =>
    exact ⟨a.1,a.2,(derive_iff _ _ _).mpr ⟨h,(paths_iff _ _ _ _).mp (by simp [eq])⟩⟩

def grammar : Pass Request Trace Text where
  accepts := Domain
  allows := Evidence
  run := derive
  checked := derive_iff
  progress x := by
    rw [entry]
    constructor
    · rintro ⟨e,h⟩
      obtain ⟨m,w,hm⟩ := continues x e h
      exact ⟨(e,m),w,(derive_iff _ _ _).mp hm⟩
    · rintro ⟨t,w,h,_⟩
      exact ⟨t.1,h⟩

/-- All list iterations scan finite inputs. The derivation inspects at most
one selected slot, two marked stages and two surviving readings in total. -/
theorem bound (x : Request) : (grammar.run x).length ≤ 2 := by
  change (derive x).length ≤ 2
  cases h : weak x with
  | none => simp [derive,h]
  | some e => simpa [derive,h] using (path_bound x.base e).2

def Reading (s : Base) (e : Ending) (w : Text) : Prop :=
  match s with
  | .ordinary p _ => Regular p e w
  | .svan => w = "Sun".toList ++ e.affix.sounds
  | .yuvan => w = "yUn".toList ++ e.affix.sounds
  | .maghavan => w = "maGavat".toList ++ e.affix.sounds ∨
      w = "maGon".toList ++ e.affix.sounds

-- connects: Panini.Certified.Declension | Panini.Certified.StemElisions | readings | Recover the complete joined output language from case, number, gender, lexical class and left cluster.
theorem readings (x : Request) (w : Text) :
    w ∈ grammar.outputs x ↔ ∃ e, Cell x e ∧ Reading x.base e w := by
  rw [Pass.realizes]
  change (∃ t, Evidence x t w) ↔ _
  rw [Prod.exists]
  apply exists_congr
  intro e
  simp only [Evidence,exists_and_left]
  apply and_congr_right
  intro _
  cases x.base <;> simp [Route,Reading,exists_or]

/-- Even when two readings survive, their spelling determines the earlier
marked stem. In particular tṛ cannot disappear into the maghon branch. -/
theorem recover (x : Request) (w : Text) (t u : Trace)
    (ht : (t,w) ∈ grammar.run x) (hu : (u,w) ∈ grammar.run x) : t = u := by
  rcases t with ⟨e,m⟩
  rcases u with ⟨f,n⟩
  obtain ⟨ce,hm⟩ := (derive_iff _ _ _).mp ht
  obtain ⟨cf,hn⟩ := (derive_iff _ _ _).mp hu
  have ef : e = f := Option.some.inj
    (((weak_iff x e).mpr ce).symm.trans ((weak_iff x f).mpr cf))
  subst f
  suffices m = n by rw [this]
  change Route x.base e m w at hm
  change Route x.base e n w at hn
  cases h : x.base <;> rw [h] at hm hn
  · exact hm.1.trans hn.1.symm
  · exact hm.1.trans hn.1.symm
  · exact hm.1.trans hn.1.symm
  · have separate : "maGavat".toList ≠ "maGon".toList := by decide
    rcases hm with ⟨t₁,a⟩ | ⟨n₁,a⟩ <;> rcases hn with ⟨t₂,b⟩ | ⟨n₂,b⟩
    · exact t₁.trans t₂.symm
    · exact False.elim (separate (List.append_cancel_right (a.symm.trans b)))
    · exact False.elim (separate (List.append_cancel_right (b.symm.trans a)))
    · exact n₁.trans n₂.symm

/-- No loss candidate survives a final v/m cluster, even before śī.
A single m leaves both readings, as in sāmnī and sāmanī. -/
theorem dual_split (p : Text) :
    (grammar.outputs ⟨.ordinary p .neuter,.acc,.du⟩).length = 2 ↔ ¬Shield p := by
  let x : Request := ⟨.ordinary p .neuter,.acc,.du⟩
  have he : weak x = some .long := (weak_iff _ _).mpr ⟨⟨.inr rfl,rfl,rfl⟩,by decide⟩
  change (derive x |>.map Prod.snd).length = 2 ↔ _
  by_cases h : Shield p <;>
    simp [derive,he,paths,issue,finish,x,ordinary,protected_iff,loss_ok,option_iff,h]

private def song : Base := .ordinary "sAm".toList .neuter

theorem witness : grammar.outputs ⟨song,.nom,.du⟩ =
    ["sAmnI".toList,"sAmanI".toList] := by decide

example : select ⟨song,.nom,.pl⟩ = some .short := by decide
example : grammar.outputs ⟨song,.nom,.pl⟩ = [] := by decide
example : grammar.outputs ⟨song,.loc,.sg⟩ = ["sAmni".toList,"sAmani".toList] := by decide
example : grammar.outputs ⟨song,.instr,.sg⟩ = ["sAmnA".toList] := by decide
example : grammar.outputs ⟨.ordinary "carm".toList .neuter,.acc,.du⟩ =
    ["carmanI".toList] := by decide
example : grammar.outputs ⟨.ordinary "parv".toList .neuter,.instr,.sg⟩ =
    ["parvanA".toList] := by decide
example : grammar.outputs ⟨.ordinary "takz".toList .masculine,.instr,.sg⟩ =
    ["takznA".toList] := by decide
example : grammar.outputs ⟨.svan,.loc,.sg⟩ = ["Suni".toList] := by decide
example : grammar.outputs ⟨.yuvan,.instr,.sg⟩ = ["yUnA".toList] := by decide
example : grammar.outputs ⟨.maghavan,.instr,.sg⟩ =
    ["maGavatA".toList,"maGonA".toList] := by decide
example : ((Ending.inst,tagged .maghavan),"maGonA".toList) ∉
    grammar.run ⟨.maghavan,.instr,.sg⟩ := by decide
example : "maGavani".toList ∉ grammar.outputs ⟨.maghavan,.loc,.sg⟩ := by decide
example : grammar.outputs ⟨.maghavan,.nom,.du⟩ = [] := by decide

end Panini.Whole.WeakStem
