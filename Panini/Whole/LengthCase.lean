import Panini.Whole.StriyaResolved
import Panini.Whole.Attachment
import Panini.Whole.DualVowel
import Panini.Whole.KinName
import Panini.Certified.PronounScope
import Panini.Certified.VowelStrength
import Panini.Certified.NominalBases

/-!
# Why svasārau and mātarau differ after the same feminine prohibition

An IAST citation denotes a simple feminine kin term in the lexical reading
of the Kāśikā. No agent formative, compound, address, Vedic option, accent
or external sandhi. The assigned case and ordinary cardinal are supplied.
The four cells are the direct dual, accusative singular and locative singular.
Nominative singular has a different anaṅ path. Plural is outside this study.

StriyaResolved stops at an affixed base. LongStem concerns genitive plural.
Here both the inherited 4.1.10 veto and the surviving case token matter.
Only one of the five non-numeral terms of svasrādi belongs to the lexical
list in 6.4.11. Both the strong endings and ṅi supply ar by 7.3.110, but
only the former supply a possible site for the longer vowel. The r separates
the vowels from the surviving ending. There is no vowel merger at this edge.

* Kāśikā 4.1.10, the seven terms and the scope of the veto
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
* 4.1.2, especially the explanation of the markers of auṭ and ṅi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
* Kāśikā 1.1.43 on the five ordinary strong cells
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
* Kāśikā 7.3.110 explicitly gives mātari and mātarau
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.110.htm
* Kāśikā 6.4.11 explicitly contrasts svasārau and mātarau. Nyāsa
  distinguishes the singular path and explains guṇa before lengthening.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.11.htm
* Check on the two main paradigms, including svasari and svasāram
  https://learnsanskrit.org/guide/nominals-1/r-stems/

Other applications here are predictions of this restricted reading.
-/

namespace Panini.Whole.LengthCase
open Batch Certified
open B063 (Case Count)

structure Input where
  key : String
  row : Case
  count : Nat
  deriving DecidableEq

def Family (k : String) :=
  k = "svasṛ" ∨ k = "duhitṛ" ∨ k = "nanāndṛ" ∨ k = "yātṛ" ∨ k = "mātṛ"

def base (k : String) : Feminines.Stem := {word := k, citation := k}
def bare (k : String) : VanStem.Form := (k.toList, .bare)

/-- Extract the family from the actual veto, removing the two numerals.
The same citation supplies the spoken body and the lexical key. -/
def family (k : String) :=
  VanStem.test Feminines.suppress (base k) .vetoAll && k != "tisṛ" && k != "catasṛ"

theorem family_iff (k : String) : family k = true ↔ Family k := by
  simp only [family,Bool.and_eq_true,bne_iff_ne,VanStem.ban_iff]
  simp [VanStem.Ban,base,Feminines.Feminine,Feminines.Svasradi,Family]
  constructor
  · rintro ⟨⟨h,t⟩,c⟩
    rcases h with h | h | h | h | h | h | h <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide

theorem final_r {k : String} (h : Family k) : k.toList.getLast? = some 'ṛ' := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- In this domain every 4.1.5 proposal is suppressed, *and* every
surviving pair has this same body and ending. Thus head? below cannot
lose a distinct result, even if a source repeated its evidence. -/
-- connects: Panini.Whole.VanStem | Panini.Whole.StriyaResolved | survivor | The shared feminine veto forces exactly the bare ṛ base paired with the case recital.
theorem survivor {k : String} (h : Family k) (c : Case) (n : Count)
    (f : VanStem.Form) (u : String) :
    (f,u) ∈ Striya.casesOf (base k) c n ↔ f = bare k ∧ u = B063.sup c n := by
  have veto : VanStem.Ban (base k) := by
    have g := (family_iff k).mpr h
    simp only [family,Bool.and_eq_true,VanStem.ban_iff] at g
    exact g.1.1
  have rn : VanStem.RN (base k) :=
    ⟨veto.1,.inl ((Feminines.ends_iff _ _).mp (beq_iff_eq.mpr (final_r h)))⟩
  rw [Striya.resolved]
  have same : VanStem.original (base k) .bare = bare k := rfl
  simp [VanStem.Reading,veto,rn,same]

def attach (k : String) (c : Case) (n : Count) :=
  if family k then (Striya.casesOf (base k) c n).head? else none

theorem attached (k : String) (c : Case) (n : Count) (p : VanStem.Form × String) :
    attach k c n = some p ↔ Family k ∧ p = (bare k,B063.sup c n) := by
  by_cases h : Family k
  · have mem := (survivor h c n (bare k) (B063.sup c n)).mpr ⟨rfl,rfl⟩
    rw [attach,if_pos ((family_iff k).mpr h)]
    cases a : Striya.casesOf (base k) c n with
    | nil => simp [a] at mem
    | cons x xs =>
      obtain ⟨f,u⟩ := x
      obtain ⟨rfl,rfl⟩ := (survivor h c n f u).mp (by rw [a]; exact List.mem_cons_self)
      simp [h,eq_comm]
  · simp [attach,family_iff,h]

inductive Cell where
  | au | aut | am | ngi
  deriving DecidableEq, Repr

def Cell.row : Cell → Case
  | .au => .nom
  | .aut | .am => .acc
  | .ngi => .loc

def Cell.number : Cell → Count
  | .au | .aut => .du
  | .am | .ngi => .sg

def decode : String → Option Cell
  | "au" => some .au
  | "auṭ" => some .aut
  | "am" => some .am
  | "ṅi" => some .ngi
  | _ => none

theorem decode_iff (c : Case) (n : Count) (e : Cell) :
    decode (B063.sup c n) = some e ↔ c = e.row ∧ n = e.number := by
  cases c <;> cases n <;> cases e <;> decide

def select (x : Input) : Option (VanStem.Form × Cell) := do
  let n ← Integration.NumberCase.number? x.count
  let p ← attach x.key x.row n
  let e ← decode p.2
  return (p.1,e)

def Fits (x : Input) (e : Cell) :=
  Family x.key ∧ x.row = e.row ∧ Nominal.Numbered x.count e.number

-- connects: Panini.Whole.Attachment | Panini.Whole.StriyaResolved | selected | Decode the case token of the retained feminine base in the column fixed by the cardinal.
theorem selected (x : Input) (f : VanStem.Form) (e : Cell) :
    select x = some (f,e) ↔ Fits x e ∧ f = bare x.key := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some,Nominal.column,attached,
    pure,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨n,num,_,⟨k,rfl⟩,_,d,rfl,rfl⟩
    obtain ⟨r,rfl⟩ := (decode_iff _ _ _).mp d
    exact ⟨⟨k,r,num⟩,rfl⟩
  · rintro ⟨⟨k,r,num⟩,rfl⟩
    exact ⟨_,num,_,⟨k,rfl⟩,_,(decode_iff _ _ _).mpr ⟨r,rfl⟩,rfl,rfl⟩

/-- The four recitations keep the two technical dual tokens separate.
Reuse the direct-ending scripts from DualVowel. -/
def Cell.script : Cell → List B008.Phone
  | .au => (DualVowel.Ending.dual false false).taught
  | .aut => (DualVowel.Ending.dual true false).taught
  | .am => DualVowel.Ending.am.taught
  | .ngi => [.c (.stop .velar .nasal),B008.oral .i]

def Cell.sounds (e : Cell) := B008.surface (.affix false true) e.script

def Cell.tail (e : Cell) := String.join (e.sounds.map fun
  | .v .a _ false => "a"
  | .v .au _ false => "au"
  | .v .i _ false => "i"
  | .c (.stop .labial .nasal) => "m"
  | _ => "?")

def Cell.audible : Cell → String
  | .au | .aut => "au"
  | .am => "am"
  | .ngi => "i"

theorem released (e : Cell) : e.tail = e.audible := by cases e <;> decide

def Cell.analysis (e : Cell) : PronounScope.Nominal :=
  ⟨.feminine,.sup (match e with
    | .au => ⟨.nominative,.dual⟩
    | .aut => ⟨.accusative,.dual⟩
    | .am => ⟨.accusative,.singular⟩
    | .ngi => ⟨.locative,.singular⟩)⟩

def strong (e : Cell) := PronounScope.endingRule .ordinary e.analysis

theorem strong_iff (e : Cell) : strong e = true ↔ e.row ≠ .loc := by
  rw [strong,PronounScope.exactSut.iff_spec]
  cases e <;> simp [PronounScope.sutSpec,Cell.analysis,Cell.row]

def Cell.gradeEnding : Cell → VowelStrength.Ending
  | .ngi => .sg .ngi
  | .am => .sg .other
  | .au | .aut => .du .other

def Cell.right : Cell → List Sound
  | .ngi => [.i]
  | .am => [.a,.m]
  | .au | .aut => [.au]

def Cell.marks : Cell → List Sound
  | .ngi => [.«ṅ»]
  | .aut => [.«ṭ»]
  | .au | .am => []

def gradeQuery (f : VanStem.Form) (e : Cell) : VowelStrength.Query :=
  {last := if f.2 == .bare && f.1.getLast? == some 'ṛ' then .vocalicR else .other
   gender := .feminine
   ending := e.gradeEnding
   right := e.right
   markers := e.marks
   proposed := VowelStrength.change .ar
   sarvanamasthana := strong e}

structure Segment where
  front : List Char
  vowel : Char
  coda : Char
  deriving DecidableEq

def grade (f : VanStem.Form) (e : Cell) : Option Segment :=
  if VowelStrength.liquidGrade (gradeQuery f e) then
    some ⟨f.1.dropLast,'a','r'⟩ else none

def graded (k : String) : Segment := ⟨k.toList.dropLast,'a','r'⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.VowelStrength | reaches_ar | Strong designation licenses guṇa on both direct cases, whereas the locative reaches the same segment by ṅi alone.
theorem reaches_ar {k : String} (h : Family k) (e : Cell) :
    grade (bare k) e = some (graded k) := by
  have ok : VowelStrength.liquidGrade (gradeQuery (bare k) e) = true := by
    rw [VowelStrength.exactLiquid.iff_spec]
    simp only [VowelStrength.liquidSpec,gradeQuery,VowelStrength.Optionally,
      VowelStrength.change,bare,final_r h,strong_iff]
    cases e <;> simp [Cell.row,Cell.gradeEnding]
  rw [grade,if_pos ok]
  rfl

def Cell.label : Cell → StemLength.Sup
  | .au => .au
  | .aut => .auT
  | .am => .am
  | .ngi => .other

/-- Label only a genuinely strong token as strong at the 6.4 site. -/
def effective (e : Cell) := if strong e then e.label else StemLength.Sup.other

theorem alignment (e : Cell) : StemLength.Strong (effective e) ↔ e.row ≠ .loc := by
  simp only [effective,strong_iff]
  cases e <;> simp [Cell.row,Cell.label,StemLength.Strong]

/-- KinName's SLP1 fragment is sufficient for all five citations and
their graded fronts. The lexical test reads the old citation, while the
quantity test reads the new segment. -/
def site (f : VanStem.Form) (e : Cell) (g : Segment) : NominalBases.Kinsman :=
  let left := KinName.slp g.front
  ⟨String.mk (KinName.slp f.1),.other,effective e,
    ⟨left,g.vowel,[g.coda],left ++ ['A',g.coda]⟩⟩

theorem length_iff {k : String} (h : Family k) (e : Cell) :
    NominalBases.kin (site (bare k) e (graded k)) = true ↔
      k = "svasṛ" ∧ e.row ≠ .loc := by
  rw [NominalBases.exactKinsman.iff_spec]
  simp only [NominalBases.Kin,site,graded,bare,alignment]
  conv => rhs; rw [and_comm]
  apply and_congr_right
  intro _
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

def realize (f : VanStem.Form) (e : Cell) (g : Segment) : String :=
  let v := if NominalBases.kin (site f e g) then 'ā' else g.vowel
  String.mk (g.front ++ [v,g.coda] ++ e.tail.toList)

def finish (f : VanStem.Form) (e : Cell) : Option String :=
  (grade f e).map (realize f e)

/-- Independent surface criterion. No affix search, veto test, script,
designation engine, grade query or length query occurs here. -/
def spelling (k : String) (v : Char) (e : Cell) :=
  String.mk (k.toList.dropLast ++ [v,'r'] ++ e.audible.toList)

def expected (k : String) (e : Cell) :=
  spelling k (if k = "svasṛ" ∧ e.row ≠ .loc then 'ā' else 'a') e

-- connects: Panini.Certified.VowelStrength | Panini.Certified.NominalBases | transfer | The new a of ar is the penultimate target. Only lexical svasṛ before a strong ending lengthens it.
theorem transfer {k : String} (h : Family k) (e : Cell) :
    finish (bare k) e = some (expected k e) := by
  rw [finish,reaches_ar h]
  change some (realize (bare k) e (graded k)) = some (expected k e)
  simp only [realize,length_iff h,released,expected]
  rfl

/-- Every reachable handoff, including both routes to short ar, has
a continuation carrying its own ending. -/
theorem continues {x : Input} {f : VanStem.Form} {e : Cell}
    (s : select x = some (f,e)) : finish f e = some (expected x.key e) := by
  obtain ⟨h,rfl⟩ := (selected ..).mp s
  exact transfer h.1 e

def derive (x : Input) : Option (Cell × String) :=
  (select x).bind fun p => (finish p.1 p.2).map fun w => (p.2,w)

def Reading (x : Input) (e : Cell) (w : String) :=
  Fits x e ∧ w = expected x.key e

-- connects: Panini.Whole.StriyaResolved | Panini.Certified.NominalBases | sound_complete | From the resolved feminine slot through guṇa and selective length to the marker-free word in precisely that cell.
theorem sound_complete (x : Input) (e : Cell) (w : String) :
    (e,w) ∈ (derive x).toList ↔ Reading x e w := by
  simp only [derive,Option.mem_toList,Option.mem_def,Option.bind_eq_some,Option.map_eq_some',
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f,_⟩,s,_,q,rfl,rfl⟩
    exact ⟨((selected ..).mp s).1,Option.some.inj (q.symm.trans (continues s))⟩
  · rintro ⟨h,rfl⟩
    exact ⟨(_,_),(selected ..).mpr ⟨h,rfl⟩,_,transfer h.1 _,rfl,rfl⟩

def Domain (x : Input) :=
  Family x.key ∧
    (((x.row = .nom ∨ x.row = .acc) ∧ x.count = 2) ∨
     ((x.row = .acc ∨ x.row = .loc) ∧ x.count = 1))

theorem admissible (x : Input) : Domain x ↔ ∃ e w, Reading x e w := by
  constructor
  · rintro ⟨h,⟨r|r,n⟩|⟨r|r,n⟩⟩
    · exact ⟨.au,_,⟨h,r,n⟩,rfl⟩
    · exact ⟨.aut,_,⟨h,r,n⟩,rfl⟩
    · exact ⟨.am,_,⟨h,r,n⟩,rfl⟩
    · exact ⟨.ngi,_,⟨h,r,n⟩,rfl⟩
  · rintro ⟨e,_,⟨h,r,n⟩,_⟩
    refine ⟨h,?_⟩
    cases e
    · exact .inl ⟨.inl r,n⟩
    · exact .inl ⟨.inr r,n⟩
    · exact .inr ⟨.inl r,n⟩
    · exact .inr ⟨.inr r,n⟩

def grammar : Pass Input Cell String where
  accepts := Domain
  allows := Reading
  run x := (derive x).toList
  checked := sound_complete
  progress := admissible

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ e, Reading x e w := grammar.realizes x w

/-- A finite case recital, structurally recursive spelling conversions,
one segment edit and one marker scan. There is no iteration or fuel.
The unique-pair theorem justifies collapsing duplicate evidence. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 1 := by
  rw [Pass.outputs,List.length_map]
  change (derive x).toList.length ≤ 1
  cases derive x <;> simp

/-- One can read the exceptional length back from an actual word.
In particular a strong ending alone does not suffice, nor does svasṛ
before ṅi despite the same intermediate ar. -/
theorem long_visible (x : Input) (e : Cell) :
    (e,spelling x.key 'ā' e) ∈ grammar.run x ↔
      Fits x e ∧ x.key = "svasṛ" ∧ x.row ≠ .loc := by
  rw [grammar.checked]
  change Reading _ _ _ ↔ _
  rw [Reading]
  apply and_congr_right
  intro h
  rw [h.2.1]
  simp only [expected,spelling,String.mk.injEq,List.append_cancel_right_eq,
    List.append_cancel_left_eq,List.cons.injEq,and_true]
  split <;> simp_all

theorem examples :
    grammar.run ⟨"svasṛ",.nom,2⟩ = [(.au,"svasārau")] ∧
    grammar.run ⟨"svasṛ",.acc,2⟩ = [(.aut,"svasārau")] ∧
    grammar.run ⟨"mātṛ",.nom,2⟩ = [(.au,"mātarau")] ∧
    grammar.run ⟨"mātṛ",.loc,1⟩ = [(.ngi,"mātari")] ∧
    grammar.run ⟨"svasṛ",.loc,1⟩ = [(.ngi,"svasari")] ∧
    grammar.run ⟨"svasṛ",.acc,1⟩ = [(.am,"svasāram")] := by decide +kernel

theorem predictions :
    grammar.outputs ⟨"duhitṛ",.acc,1⟩ = ["duhitaram"] ∧
    grammar.outputs ⟨"nanāndṛ",.nom,2⟩ = ["nanāndarau"] ∧
    grammar.outputs ⟨"yātṛ",.loc,1⟩ = ["yātari"] := by decide +kernel

theorem controls :
    "mātārau" ∉ grammar.outputs ⟨"mātṛ",.nom,2⟩ ∧
    "svasāri" ∉ grammar.outputs ⟨"svasṛ",.loc,1⟩ ∧
    "svasarau" ∉ grammar.outputs ⟨"svasṛ",.acc,2⟩ ∧
    (.au,"svasārau") ∉ grammar.run ⟨"svasṛ",.acc,2⟩ ∧
    grade ("svasṛ".toList,.ngip) .au = none ∧
    grammar.outputs ⟨"tisṛ",.nom,2⟩ = [] ∧
    grammar.outputs ⟨"kartṛ",.nom,2⟩ = [] ∧
    grammar.outputs ⟨"svasṛ",.nom,1⟩ = [] ∧
    grammar.outputs ⟨"svasṛ",.loc,0⟩ = [] := by decide +kernel

end Panini.Whole.LengthCase
