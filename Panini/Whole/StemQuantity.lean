import Panini.Whole.CountNum
import Panini.Certified.PronounScope
import Panini.Certified.StemLength

/-!
# Stem choices at the live suffix boundary

The output pairs give the edited aṅga and its audible ending in SLP1.
Both pieces are still separate. In particular the n of pañcān and the n
of nām coexist here, before 8.2.7. We use the Kāśikā readings recorded
in Certified.StemLength, Certified.PronounScope and Certified.Augments.

For ordinary lexical stems in -an, derive a principal numeral's augmented
genitive plural and the strong accusative singular or dual of nonnumerals.
The count has the ordinary cardinal reading of Whole.CountNum. We assume
the given lexical status and stem boundary, with no independent special
stem operation. Empty output means no license in these two environments.
The register flag refers specifically to nigama.

For verbs we take a live root, its analyzed final unit including any tuk,
and a licensed suffix with effective markers and a prior iṭ decision.
The local pass keeps the unchanged pair when none of 6.4.17, 19–21
acts. It does not perform reduplication, further stem edits, accent or
junction. Compare Batch.B151.tanAlternatives and pairedSubstitution,
Batch.B152.contract_five and remove_after_r. For the nasal extension of
6.4.20 we use the wider reading in Certified.StemLength.
-/
namespace Panini.Whole.StemQuantity

open Batch Certified
open StemLength (Text)

structure Noun where
  first : B163.Phone
  rest : B163.Stem
  cas : B161.Case
  count : Nat
  gender : Indeclinables.Gender := .masculine
  numeral : Bool := false
  subordinate : Bool := false
  nigama : Bool := false

def code : B163.Phone → Char
  | .listed sound => B175.code sound
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def front (x : Noun) := (x.first :: x.rest).map code

def label (x : Noun) : Labels.Stem :=
  let tail := x.rest.map B163.Phone.base ++ [.a,.n]
  if x.numeral then .ordinaryNumeral x.first.base tail else .other x.first.base tail

theorem sat_iff (x : Noun) : Labels.from24 (label x) = true ↔ x.numeral = true := by
  rw [PronounScope.exactFinalSat.iff_spec]
  cases h : x.numeral
  · simp [PronounScope.finalSat, PronounScope.numeral, PronounScope.additional, label, h]
  · refine iff_of_true ⟨.inl ⟨x.first.base,x.rest.map B163.Phone.base ++ [.a,.n],?_⟩, ?_⟩ rfl
    · simp [label, h]
    · exact ⟨x.first.base :: (x.rest.map B163.Phone.base ++ [.a]), .n,
        by simp [label,h,Labels.original], .inr rfl⟩

def counting (x : Noun) : CountNum.Input :=
  ⟨String.mk (front x ++ ['a','n']), x.first :: (x.rest ++ [.listed .a,.listed .n]),
    x.count, some x.cas, x.subordinate⟩

def request (x : Noun) : Augments.Nominal :=
  { slot := CountNum.slot (counting x), body := (counting x).stem,
    sat := Labels.from24 (label x), subordinate := x.subordinate, result := CountNum.nam }

def Genitive (x : Noun) :=
  (x.cas = .gen ∧ 3 ≤ x.count) ∧ x.numeral = true ∧ x.subordinate = false

theorem nam_iff (x : Noun) : Augments.numeralRun (request x) = true ↔ Genitive x := by
  rw [Augments.exactNumeralNut.iff_spec]
  simp only [Augments.NumeralNut, Augments.GenPl, request, CountNum.slot_iff, sat_iff]
  simp [counting, Genitive, CountNum.nam, CountNum.bare]

def acc (x : Noun) : PronounScope.Nominal :=
  ⟨x.gender, .sup ⟨.accusative,
    if x.count = 1 then .singular else if x.count = 2 then .dual else .plural⟩⟩

def Accusative (x : Noun) :=
  (x.cas = .acc ∧ x.numeral = false) ∧ x.gender ≠ .neuter ∧
    (x.count = 1 ∨ x.count = 2)

def strongAcc (x : Noun) :=
  (x.cas == .acc && !x.numeral) && PronounScope.endingRule .ordinary (acc x)

theorem strong_iff (x : Noun) : strongAcc x = true ↔ Accusative x := by
  simp only [strongAcc, Bool.and_eq_true, PronounScope.exactSut.iff_spec]
  by_cases h : x.count = 1 <;> by_cases k : x.count = 2 <;>
    simp [Accusative, PronounScope.sutSpec, acc, h, k]

def ending (x : Noun) : StemLength.Sup :=
  if Augments.numeralRun (request x) then .nam
  else if strongAcc x then (if x.count = 1 then .am else .auT)
  else .other

def offered (x : Noun) (b : Text) :=
  let q : StemLength.Nominal := ⟨⟨front x,'a',['n'],b⟩,ending x,x.nigama⟩
  StemLength.nGenRun q || StemLength.nStrongRun q || StemLength.retroflexRun q

def Variant (x : Noun) (b : Text) :=
  b = front x ++ ['A','n'] ∨
    (x.nigama = true ∧ (∃ ys, front x = ys ++ ['z']) ∧ b = front x ++ ['a','n'])

private theorem offered_iff (x : Noun) (b : Text) :
    offered x b = true ↔
    (ending x = .nam ∧ b = front x ++ ['A','n']) ∨
      (StemLength.Strong (ending x) ∧ Variant x b) := by
  simp only [offered, Bool.or_eq_true, StemLength.exactNGen.iff_spec,
    StemLength.exactNStrong.iff_spec, StemLength.exactRetroflex.iff_spec]
  simp [StemLength.NGen, StemLength.NStrong, StemLength.Retroflex, StemLength.Penult,
    StemLength.EitherLength, StemLength.Length, Variant]
  constructor
  · rintro ((h | ⟨k,l⟩) | ⟨k,v,s,h | l⟩)
    · exact .inl h
    · exact .inr ⟨k,.inl l⟩
    · exact .inr ⟨k,.inr ⟨v,s,h⟩⟩
    · exact .inr ⟨k,.inl l⟩
  · rintro (h | ⟨k,l | ⟨v,s,h⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨k,l⟩)
    · exact .inr ⟨k,v,s,.inl h⟩

def accText (x : Noun) := if x.count = 1 then ['a','m'] else ['O']

def spell : StemLength.Sup → Text
  | .nam => CountNum.nam.map code
  | .am => ['a','m']
  | .auT => ['O']
  | _ => []

def nominal (x : Noun) : List (Text × Text) :=
  let candidates := [front x ++ ['a','n'],front x ++ ['A','n']]
  (candidates.filter (offered x)).map fun b => (b,spell (ending x))

def NominalPair (x : Noun) (b e : Text) :=
  (Genitive x ∧ b = front x ++ ['A','n'] ∧ e = ['n','A','m']) ∨
  (Accusative x ∧ Variant x b ∧ e = accText x)

-- connects: Panini.Certified.Augments | Panini.Certified.StemLength | nominal_iff | Numeral nuṭ makes nām available to the n-stem operation.
theorem nominal_iff (x : Noun) (b e : Text) :
    (b,e) ∈ nominal x ↔ NominalPair x b e := by
  have available : offered x b = true →
      b ∈ [front x ++ ['a','n'],front x ++ ['A','n']] := by
    rw [offered_iff]
    rintro (⟨_,h⟩ | ⟨_,h | ⟨_,_,h⟩⟩) <;> simp [h]
  have mem : (b,e) ∈ nominal x ↔ offered x b = true ∧ e = spell (ending x) := by
    simp only [nominal,List.mem_map,List.mem_filter,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · exact fun ⟨h,k⟩ => ⟨b,⟨available h,h⟩,rfl,k.symm⟩
  rw [mem,offered_iff]
  by_cases gen : Genitive x
  · have na : ¬Accusative x := fun a => by
      have absurdCase := gen.1.1.symm.trans a.1.1
      contradiction
    have hn := (nam_iff x).mpr gen
    have hs : spell .nam = ['n','A','m'] := rfl
    simp [NominalPair, gen, na, ending, hn, StemLength.Strong, hs]
  · have hn := mt (nam_iff x).mp gen
    by_cases a : Accusative x
    · have ha := (strong_iff x).mpr a
      by_cases one : x.count = 1 <;>
        simp [NominalPair, gen, a, ending, hn, ha, one, StemLength.Strong, spell, accText]
    · have ha := mt (strong_iff x).mp a
      simp [NominalPair, gen, a, ending, hn, ha, StemLength.Strong]

private def five : Noun :=
  { first := .listed .p, rest := [.listed .a,.listed .«ñ»,.listed .c],
    cas := .gen, count := 5, numeral := true }

private def carpenter : Noun :=
  { first := .listed .t, rest := [.listed .a,.listed .k,.listed .«ṣ»],
    cas := .acc, count := 1, nigama := true }

example : nominal five = [("paYcAn".toList,"nAm".toList)] ∧
    nominal { five with subordinate := true } = [] ∧
    nominal { five with count := 2 } = [] := by decide

example : nominal carpenter = [("takzan".toList,"am".toList),("takzAn".toList,"am".toList)] ∧
    nominal { carpenter with nigama := false } = [("takzAn".toList,"am".toList)] ∧
    nominal { carpenter with gender := .neuter } = [] ∧
    nominal { carpenter with first := .listed .r, rest := [.aa,.listed .j], count := 2 } =
      [("rAjAn".toList,['O'])] := by decide

/-! ## Competing edits and the audible suffix -/

inductive Suffix where
  | kvi
  | san (it : Bool)
  | other (body marks : Text) (it : Bool)

def audible : Suffix → Text
  | .kvi => []
  | .san it => if it then ['i','s','a'] else ['s','a']
  | .other body _ it => if it then 'i' :: body else body

def affix (a : Suffix) : StemLength.Affix :=
  let onset := (audible a).head?
  match a with
  | .kvi => ⟨.kvi,onset,['k']⟩
  | .san _ => ⟨.san,onset,['n']⟩
  | .other _ marks _ => ⟨.other,onset,marks⟩

structure Verb where
  body : Text
  unit : Text
  suffix : Suffix

def old (x : Verb) := x.body ++ x.unit

def finalSite (x : Verb) (b : Text) : StemLength.Final :=
  ⟨x.body,x.unit,affix x.suffix,b⟩

def rootSite (x : Verb) (b : Text) : StemLength.Root :=
  ⟨String.mk (old x),affix x.suffix,b⟩

/-- Read the executable parameter of the certificate for the private
quantity checker. -/
private def tanTest {f : StemLength.Verbal → Bool}
    (_ : RuleExact "6.4.17" f StemLength.TanChoice) := f

def options (x : Verb) :=
  if old x = ['t','a','n'] then
    [['t','a','n'],['t','A','n']].filter fun b =>
      tanTest StemLength.exactTan ⟨⟨['t'],'a',['n'],b⟩,affix x.suffix,false⟩
  else []

def Tan (x : Verb) (b : Text) :=
  old x = ['t','a','n'] ∧ x.suffix = .san false ∧
    (b = ['t','a','n'] ∨ b = ['t','A','n'])

private theorem san_iff (a : Suffix) :
    ((affix a).tag = .san ∧ StemLength.Jhal (affix a)) ↔ a = .san false := by
  cases a with
  | kvi => simp [affix]
  | other => simp [affix]
  | san i =>
    cases i <;> simp [affix, StemLength.Jhal, audible] <;> decide

theorem options_iff (x : Verb) (b : Text) : b ∈ options x ↔ Tan x b := by
  have cert : tanTest StemLength.exactTan
      ⟨⟨['t'],'a',['n'],b⟩,affix x.suffix,false⟩ = true ↔
      x.suffix = .san false ∧ (b = ['t','a','n'] ∨ b = ['t','A','n']) := by
    refine (StemLength.exactTan.iff_spec _).trans ?_
    simp [StemLength.TanChoice, ← san_iff, and_assoc]
  rw [options, List.mem_ite_nil_right, List.mem_filter, cert]
  simp [Tan,and_left_comm]

def specific (x : Verb) : List Text :=
  let fused := [['j','U','r'],['t','U','r'],['s','r','U'],['U'],['m','U']].filter
    fun b => StemLength.fusionRun (rootSite x b)
  let dropped := [x.body].filter fun b => StemLength.afterRRun (finalSite x b)
  options x ++ (fused ++ dropped)

def ordinary (x : Verb) : List Text :=
  [x.body ++ ['S'],x.body ++ ['U']].filter fun b => StemLength.pairRun (finalSite x b)

/-- Any special license preempts the general proposals for the entire
site, including when the two operations give different outputs. -/
def prefer (xs ys : List Text) := if xs.isEmpty then ys else xs

def verbal (x : Verb) :=
  (prefer (specific x) (prefer (ordinary x) [old x])).map fun b => (b,audible x.suffix)

def Special (x : Verb) (b : Text) :=
  Tan x b ∨ StemLength.Fusion (rootSite x b) ∨ StemLength.AfterR (finalSite x b)

def General (x : Verb) (b : Text) := StemLength.Pair (finalSite x b)

def VerbalPair (x : Verb) (b e : Text) :=
  (Special x b ∨ (¬∃ c, Special x c) ∧
    (General x b ∨ (¬∃ c, General x c) ∧ b = old x)) ∧ e = audible x.suffix

private theorem filter_iff {xs : List Text} {f : Text → Bool} {P : Text → Prop}
    (ok : ∀ b, f b = true ↔ P b) (covers : ∀ b, P b → b ∈ xs) (b : Text) :
    b ∈ xs.filter f ↔ P b := by
  rw [List.mem_filter, ok]
  exact ⟨And.right,fun h => ⟨covers b h,h⟩⟩

theorem specific_iff (x : Verb) (b : Text) : b ∈ specific x ↔ Special x b := by
  simp only [specific,List.mem_append,options_iff,Special]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · apply filter_iff (fun c => StemLength.exactFusion.iff_spec (rootSite x c))
    rintro c ⟨_,(⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩|⟨_,h⟩)⟩ <;> simp [rootSite] at h <;> simp [h]
  · apply filter_iff (fun c => StemLength.exactAfterR.iff_spec (finalSite x c))
    exact fun _ h => List.mem_singleton.mpr h.2.2.2

theorem ordinary_iff (x : Verb) (b : Text) : b ∈ ordinary x ↔ General x b := by
  unfold ordinary General
  apply filter_iff (fun c => StemLength.exactPair.iff_spec (finalSite x c))
  rintro c ⟨_,(⟨_,h⟩|⟨_,h⟩)⟩ <;> simp [finalSite] at h <;> simp [h]

theorem prefer_iff (xs ys : List Text) (b : Text) :
    b ∈ prefer xs ys ↔ b ∈ xs ∨ (¬∃ c, c ∈ xs) ∧ b ∈ ys := by
  cases xs with
  | nil => simp [prefer]
  | cons c cs =>
    have h : ∃ v, v ∈ c :: cs := ⟨c,by simp⟩
    simp only [prefer,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,h,
      not_true_eq_false,false_and,or_false]

theorem verbal_iff (x : Verb) (b e : Text) :
    (b,e) ∈ verbal x ↔ VerbalPair x b e := by
  simp only [verbal,List.mem_map,Prod.mk.injEq,prefer_iff,specific_iff,ordinary_iff,
    List.mem_singleton,VerbalPair]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · exact fun ⟨h,k⟩ => ⟨b,h,rfl,k.symm⟩


def WithIt : Suffix → Prop
  | .kvi => False
  | .san it | .other _ _ it => it = true

/-- The loss of the consonantal onset under iṭ is enough to settle the
whole competition, even for a marked suffix on one of the five roots. -/
theorem it_blocks (x : Verb) (augmented : WithIt x.suffix) (b e : Text) :
    (b,e) ∈ verbal x ↔ b = old x ∧ e = audible x.suffix := by
  have boundary : (affix x.suffix).tag ≠ .kvi ∧
      (affix x.suffix).onset = some 'i' ∧ x.suffix ≠ .san false := by
    revert augmented
    cases x.suffix <;> simp [WithIt,affix,audible] <;> intro h <;> simp [h]
  have nj : ¬StemLength.Jhal (affix x.suffix) := by
    simp [StemLength.Jhal,boundary.2.1]
  have nk : ¬StemLength.KviOrMarked (affix x.suffix) := by
    simp [StemLength.KviOrMarked,boundary.1,nj]
  have ne : ¬StemLength.IncludingNasal (affix x.suffix) := by
    simp [StemLength.IncludingNasal,StemLength.Nasal,boundary.2.1,nk]
  have nos (c : Text) : ¬Special x c := by
    simp [Special,Tan,boundary.2.2,StemLength.Fusion,StemLength.AfterR,rootSite,finalSite,ne,nk]
  have nog (c : Text) : ¬General x c := by
    simp [General,StemLength.Pair,finalSite,ne]
  simp [verbal_iff,VerbalPair,nos,nog]

example : verbal ⟨['t','a'],['n'],.san false⟩ =
      [("tan".toList,"sa".toList),("tAn".toList,"sa".toList)] ∧
    verbal ⟨['t','a'],['n'],.san true⟩ = [("tan".toList,"isa".toList)] := by decide

private def kta := Suffix.other ['t','a'] ['k'] false
private def sriv : Verb := ⟨"sri".toList,['v'],kta⟩
private def turv : Verb := ⟨"tUr".toList,['v'],kta⟩

/-- Both general ū proposals succeed locally. Each is displaced, by
fusion in sriv and by deletion after r in tūrv. -/
example : ordinary sriv = ["sriU".toList] ∧
    verbal sriv = [("srU".toList,"ta".toList)] ∧
    ordinary turv = ["tUrU".toList] ∧
    verbal turv = [("tUr".toList,"ta".toList)] := by decide

/-- The nasal extension reaches fusion but cannot trigger deletion. -/
example : verbal { sriv with suffix := .other ['n','a'] [] false } =
      [("srU".toList,"na".toList)] ∧
    verbal { turv with suffix := .other ['n','a'] [] false } =
      [("tUrU".toList,"na".toList)] ∧
    verbal { turv with suffix := .kvi } = [("tUr".toList,[])] := by decide

example : verbal ⟨"mUr".toList,['C'],kta⟩ = [("mUr".toList,"ta".toList)] ∧
    verbal ⟨"mUr".toList,['c','C'],kta⟩ = [("mUrS".toList,"ta".toList)] ∧
    verbal ⟨"di".toList,['v'],.other "tvA".toList ['k'] true⟩ =
      [("div".toList,"itvA".toList)] := by decide

end Panini.Whole.StemQuantity
