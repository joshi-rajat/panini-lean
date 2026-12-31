import Panini.Whole.CallGrade
import Panini.Certified.PronounScope
import Panini.Certified.Sandhi

/-!
# The contraction assumed by CallGrade for the third ordinal

Kāśikā on 1.1.45 distinguishes a replacement already made from one still
to come. Here 5.2.55 licenses the edit. We check its accomplished history
before using the vowel for 6.1.108. Bālamanoramā on treḥ explicitly takes
r to ṛ, then pūrvarūpa, with no further lengthening. We follow that last
restriction without modelling 6.4.2. Numbers follow the Kāśikā headings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.108.htm

Only simple tri, ordinary connected pronunciation, feminine at pause,
and the cases of CallGrade. The Kāśikā gives both dative forms at 7.3.115.
Locatives are predictions under the same analysis as CallGrade.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.115.htm
-/

namespace Panini.Whole.BasisSam
open Certified
open Batch.B063 (Case)
open CallGrade (Cell Port)

/-- An alignment against zero-based t, r, i. The middle output has a
consumed source slot or is an insertion. The following i has a retained
slot or arrived later. Only the actual old r and i can be used here.
The analyst supplies these links, the two cases, sense and outer count. -/
structure Input where
  consumed : Option Nat
  retained : Option Nat
  inner : Case
  sense : Numerals.Completion
  row : Case
  count : Nat

def History (i : Input) :=
  i.inner = .gen ∧ i.sense = .completesCount ∧
  i.consumed = some 1 ∧ i.retained = some 2

def ordinal (i : Input) (vowel : Sound) : Numerals.Ordinal :=
  ⟨{lemma := "tri", kind := .cardinal 3, source := i.inner, meaning := i.sense},
   ⟨Integration.Nasal.spell [.listed .t,.listed vowel,.listed .i],.none,"tīya"⟩⟩

def link (i : Input) (vowel : Sound) : PronounScope.Correspondence :=
  ⟨if i.consumed = some 1 then .effected else .adjacent,.r,vowel⟩

def contact (i : Input) (vowel : Sound) : Sandhi.Samprasarana :=
  ⟨⟨Sandhi.basic vowel,Sandhi.basic .i,true,[Sandhi.basic vowel]⟩,some .r,
   if i.retained = some 2 then .atVocalization else .later,false⟩

def check (i : Input) (vowel : Sound) :=
  Numerals.tiya true (ordinal i vowel) && PronounScope.samRun (link i vowel) &&
    Sandhi.vocalized (contact i vowel)

-- connects: Panini.Certified.PronounScope | Panini.Certified.Sandhi | check_iff | The replaced r and the old i have different obligations even when the intermediate spelling is identical.
theorem check_iff (i : Input) (vowel : Sound) :
    check i vowel = true ↔ History i ∧ vowel = .«ṛ» := by
  have l : PronounScope.samRun (link i vowel) = true ↔
      i.consumed = some 1 ∧ vowel = .«ṛ» := by
    rw [PronounScope.exactSamprasarana.iff_spec]
    by_cases h : i.consumed = some 1 <;> simp [PronounScope.samSpec,link,h]
  have a : Numerals.tiya true (ordinal i .«ṛ») = true ↔
      i.inner = .gen ∧ i.sense = .completesCount := by
    rw [Numerals.exactThird.iff_spec]
    exact and_iff_left ⟨rfl,rfl⟩
  have c : Sandhi.vocalized (contact i .«ṛ») = true ↔ i.retained = some 2 := by
    rw [Sandhi.exactVocalized.iff_spec]
    constructor
    · intro h
      have z := h.2.2.1
      by_cases p : i.retained = some 2
      · exact p
      · simp [contact,p] at z
    · intro h
      exact ⟨rfl,.inr (.inr (.inl ⟨rfl,rfl⟩)),by simp [contact,h],
        .inl (by change Sandhi.Short (Sandhi.basic .i); decide),.inl rfl⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true,l]
  constructor
  · rintro ⟨⟨g,k,rfl⟩,m⟩
    exact ⟨⟨(a.mp g).1,(a.mp g).2,k,c.mp m⟩,rfl⟩
  · rintro ⟨⟨s,t,k,m⟩,rfl⟩
    exact ⟨⟨a.mpr ⟨s,t⟩,k,rfl⟩,c.mpr m⟩

/-- Generate the candidate from the sound tables. Keep the first vowel
of the validated contact and append the affix of that same proposal. -/
def stem (i : Input) : Option String :=
  (Indeclinables.samprasarana? .r).bind fun vowel =>
    if check i vowel then
      some (Integration.Nasal.spell [.listed .t,.listed vowel] ++ (ordinal i vowel).output.affix)
    else none

-- connects: Panini.Certified.Numerals | Panini.Whole.CallGrade | stem_iff | The pre-contraction formation fixes the suffix, while only a licensed contraction supplies the lexical key used before ṭāp.
theorem stem_iff (i : Input) (s : String) :
    stem i = some s ↔ History i ∧ CallGrade.Head.third.key = s := by
  have r : Indeclinables.samprasarana? .r = some .«ṛ» :=
    (Indeclinables.samprasarana_iff ..).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  simp only [stem,r,Option.some_bind,Option.ite_none_right_eq_some,
    Option.some.injEq,check_iff,and_true]
  rfl

def request (i : Input) : CallGrade.Input :=
  ⟨.ranked "tri" i.inner i.sense,i.row,i.count,.feminine⟩

def prepare (i : Input) :=
  (CallGrade.prepare (request i)).filter fun z => stem i == some z.2.head.key

def Fits (i : Input) (c : Cell) :=
  i.row = c.row ∧ Nominal.Numbered i.count c.num

theorem prepared (i : Input) (u : String) (p : Port) :
    prepare i = some (u,p) ↔
    History i ∧ p.head = .third ∧ Fits i p.cell ∧ u = p.cell.tag := by
  simp only [prepare,Option.filter_eq_some,Option.mem_def,CallGrade.prepared,
    beq_iff_eq,stem_iff,CallGrade.Admitted,request,CallGrade.Source]
  constructor
  · rintro ⟨⟨⟨⟨_,_,(⟨h,_⟩ | ⟨_,e⟩)⟩,_,k⟩,t⟩,g,_⟩
    · contradiction
    · exact ⟨g,e,k,t⟩
  · rintro ⟨g,e,k,t⟩
    exact ⟨⟨⟨⟨g.1,g.2.1,.inr ⟨trivial,e⟩⟩,trivial,k⟩,t⟩,g,by rw [e]⟩

def first : Pass Input String Port where
  accepts i := History i ∧ ∃ c, Fits i c
  allows i u p := History i ∧ p.head = .third ∧ Fits i p.cell ∧ u = p.cell.tag
  run i := (prepare i).toList
  checked i u p := by simp [Option.mem_def,prepared]
  progress i := by
    constructor
    · rintro ⟨g,c,k⟩
      exact ⟨c.tag,⟨.third,c⟩,g,rfl,k,rfl⟩
    · rintro ⟨_,p,g,_,k,_⟩
      exact ⟨g,p.cell,k⟩

def grammar := first.chain CallGrade.last (fun _ _ _ _ => trivial)

theorem progress (i : Input) :
    grammar.run i ≠ [] ↔ History i ∧ ∃ c, Fits i c :=
  (grammar.productive i).symm

-- connects: Panini.Whole.Pass | Panini.Whole.CallGrade | sound_complete | Only a historically matched third ordinal reaches the choice of coupled shortening and syāṭ or regular yāṭ.
theorem sound_complete (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔
      History i ∧ ∃ c, Fits i c ∧ CallGrade.Reading .third c w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨_,p,e⟩,⟨g,h,k,_⟩,a⟩
    have b := (CallGrade.readback p w).mp ⟨e,a⟩
    rw [h] at b
    exact ⟨g,p.cell,k,b⟩
  · rintro ⟨g,c,k,b⟩
    obtain ⟨e,a⟩ := (CallGrade.readback ⟨.third,c⟩ w).mpr b
    exact ⟨(c.tag,⟨.third,c⟩,e),⟨g,rfl,k,rfl⟩,a⟩

/-- One table lookup, one optional port, then CallGrade's finite edits. -/
theorem bounded (i : Input) : (grammar.run i).length ≤ 2 := by
  cases h : prepare i with
  | none => simp [grammar,Pass.chain,first,h]
  | some z =>
    have a : CallGrade.prepare (request i) = some z :=
      (Option.filter_eq_some.mp h).1
    simpa [grammar,Pass.chain,first,h,CallGrade.grammar,CallGrade.first,a]
      using CallGrade.bounded (request i)

def sample : Input := ⟨some 1,some 2,.gen,.completesCount,.dat,1⟩

theorem witnessed :
    grammar.outputs sample = ["tṛtīyasyai","tṛtīyāyai"] := by decide

theorem controls :
    grammar.outputs {sample with consumed := none} = [] ∧
    grammar.outputs {sample with retained := none} = [] ∧
    grammar.outputs {sample with sense := .physicalFilling} = [] ∧
    grammar.outputs {sample with count := 2} = [] := by decide

end Panini.Whole.BasisSam
