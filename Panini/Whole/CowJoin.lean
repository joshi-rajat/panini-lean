import Panini.Certified.Hiatus
import Panini.Certified.Sandhi
import Panini.Certified.VowelJunctions
import Panini.Whole.Pass

/-!
# From go and a second member to all the licensed contact strings

The [Kāśikā on 6.1.122–124](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/)
gives go agram alongside go 'gram, gavāgram, gavaudanam / gavodanam,
gavoṣṭram / gavuṣṭram, obligatory gavākṣa and gavendra. We follow its
vyavasthitavibhāṣā and nityam readings. Consult the same chapter at
78, 87–88, 101 and 109 for the subsequent contact. A released o+a
takes pūrvarūpa in preference to av. A released o+u takes av. With
avaṅ the exposed vowel is now a, so neither o treatment survives.

Scope is ordinary joined speech, a lexical o-final left member, right
initial short a, i, u or o, at a pada edge. Left identity is supplied.
On the right, the segmented stem spelling identifies indra and akṣa
unambiguously in this domain. A separate compound analysis distinguishes
lexical gavākṣa. The caller separates any further ending from the stem.
Both remainders pass through unchanged. No independent hiatus ground,
Vedic recitation, pluta, special affix, later consonant change, or
compound reaccentuation is considered. The local edit carries the
initial accent of avaṅ until the segmental projection.
-/
namespace Panini.Whole.CowJoin

open Certified
open Sandhi (Letter basic aa)
open VowelJunctions (Construction)

abbrev Form := List Letter

inductive Initial where
  | a | i | u | o
  deriving DecidableEq

def Initial.sound : Initial → Sound
  | .a => .a
  | .i => .i
  | .u => .u
  | .o => .o

structure Input where
  left : String := "go"
  connected : Bool := true
  padaEnd : Bool := true
  use : Construction := .otherCompound
  first : Initial
  inside : Form
  ending : Form := []

def Input.stem (x : Input) : Form := basic x.first.sound :: x.inside
def Input.rest (x : Input) := x.inside ++ x.ending
def indraWord : Form := [basic .i,basic .n,basic .d,basic .r,basic .a]
def aksaWord : Form := [basic .a,basic .k,basic .«ṣ»,basic .a]

def Boundary (x : Input) :=
  x.connected = true ∧ x.padaEnd = true ∧ x.left = "go"

def Scope (x : Input) :=
  Boundary x ∧ (x.use = .lexicalGavaksa → x.stem = aksaWord)

def Unforced (x : Input) :=
  ¬(x.use = .lexicalGavaksa ∧ x.stem = aksaWord) ∧ x.stem ≠ indraWord

inductive Path where
  | substitute | keep | ordinary
  deriving DecidableEq

/-- Independent right-hand reflex after exposure of the final a of ava. -/
def joint : Initial → Letter
  | .a => aa
  | .i => basic .e
  | .u => basic .o
  | .o => basic .au

def Permitted (x : Input) : Path → Prop
  | .substitute => True
  | .keep => Unforced x ∧ x.first = .a
  | .ordinary => Unforced x

def contact (onset : Initial) : Path → Form
  | .substitute => [basic .a,basic .v,joint onset]
  | .keep => [basic .o,basic .a]
  | .ordinary => if onset = .a then [basic .o] else [basic .a,basic .v,basic onset.sound]

def Reading (x : Input) (p : Path) (w : Form) :=
  Scope x ∧ Permitted x p ∧ w = basic .g :: (contact x.first p ++ x.rest)

/-! ## Lexical choice at the original boundary -/

def key (x : Input) :=
  if x.stem == indraWord then "indra"
  else if x.stem == aksaWord then "akṣa" else ""

private theorem namedI (x : Input) : key x = "indra" ↔ x.stem = indraWord := by
  unfold key
  split <;> simp_all
  split <;> decide

private theorem namedA (x : Input) : key x = "akṣa" ↔ x.stem = aksaWord := by
  by_cases h : x.stem = indraWord
  · simp [key,h,show indraWord ≠ aksaWord by decide]
  · simp [key,h]

private theorem beginsI (x : Input) (h : key x = "indra") : x.first.sound = .i := by
  have e := (namedI x).mp h
  simpa [Input.stem,indraWord,basic] using congrArg List.head? e

def proposal (onset : Initial) : Path → Hiatus.Edit
  | .substitute => .replace (Hiatus.ava ++ [Hiatus.lit onset.sound])
  | .keep => .protect (Hiatus.lit .o) (Hiatus.lit onset.sound)
  | .ordinary => .release (Hiatus.lit .o) (Hiatus.lit onset.sound)

def site (x : Input) (p : Path) : Hiatus.Verse :=
  { left := x.left, right := key x, padaEnd := x.padaEnd
    c := {x := Hiatus.lit .o, y := Hiatus.lit x.first.sound,
          connected := x.connected, out := proposal x.first p} }

def released (x : Input) :=
  VowelJunctions.avang ⟨site x .ordinary,x.use⟩

def offer (x : Input) : Path → Bool
  | .substitute =>
      if key x == "indra" then Hiatus.indra (site x .substitute)
      else VowelJunctions.avang ⟨site x .substitute,x.use⟩
  | .keep => released x && Hiatus.choice (site x .keep)
  | .ordinary => released x && (x.first != .a || Hiatus.choice (site x .ordinary))

def licensed (x : Input) (p : Path) :=
  offer x p && (x.use != .lexicalGavaksa || key x == "akṣa")

private theorem vowel (onset : Initial) : Hiatus.Vowel (Hiatus.lit onset.sound) := by
  exact ⟨.p onset.sound,rfl,by cases onset <;> decide⟩

private theorem substitute_iff (x : Input) :
    offer x .substitute = true ↔ Boundary x := by
  rw [offer]
  split
  · next h =>
      have he := beq_iff_eq.mp h
      rw [Hiatus.exactIndra.iff_spec]
      simp [Hiatus.IndraSpec,Hiatus.Go,site,Boundary,he,beginsI x he,
        proposal,Hiatus.ava,Hiatus.lit]
  · rw [VowelJunctions.exactCow.iff_spec]
    simp only [VowelJunctions.CowRule,site,vowel,true_and]
    simp [Boundary,Hiatus.Go,proposal,Hiatus.ava,Hiatus.lit]

private theorem released_iff (x : Input) :
    released x = true ↔ Boundary x ∧ Unforced x := by
  rw [released,VowelJunctions.exactCow.iff_spec]
  simp only [VowelJunctions.CowRule,site,vowel,true_and]
  simp [Boundary,Unforced,Hiatus.Go,Hiatus.release,proposal,Hiatus.lit,
    namedA,namedI,and_assoc,Ne]

private theorem choice_iff (x : Input) (p : Path) (hp : p ≠ .substitute) :
    Hiatus.choice (site x p) = true ↔ Boundary x ∧ x.first = .a := by
  have a : x.first.sound = .a ↔ x.first = .a := by
    cases x.first <;> decide
  rw [Hiatus.exactGo.iff_spec]
  cases p <;> try contradiction
  all_goals simp [Hiatus.ChoiceSpec,Hiatus.Context,Hiatus.Go,
    Hiatus.En,Hiatus.ShortA,Hiatus.release,Hiatus.preserve,site,proposal,
    Hiatus.lit,a,Boundary,and_assoc,and_comm,and_left_comm]

private theorem offer_iff (x : Input) (p : Path) :
    offer x p = true ↔ Boundary x ∧ Permitted x p := by
  cases p with
  | substitute => simp [substitute_iff,Permitted]
  | keep =>
    simp only [offer,Bool.and_eq_true,released_iff,choice_iff x .keep (by decide),Permitted]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  | ordinary =>
    simp only [offer,Bool.and_eq_true,released_iff,Bool.or_eq_true,
      choice_iff x .ordinary (by decide),Permitted]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    by_cases z : x.first = .a
    · exact .inr ⟨h.1,z⟩
    · exact .inl (by simp [z])

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Hiatus | licensed_iff | Make both go alternatives conditional on release by the lexical avaṅ prescription and use obligatory replacement for Indra.
theorem licensed_iff (x : Input) (p : Path) :
    licensed x p = true ↔ Scope x ∧ Permitted x p := by
  by_cases h : x.use = .lexicalGavaksa <;>
    simp [licensed,offer_iff,namedA,Scope,h,and_assoc,and_left_comm,and_comm]

/-! ## Interpret the edit itself. A replacement supplies a different
left vowel for the next rule. The release case tries 109 before 78. -/

def segment (z : Hiatus.Letter) : Letter :=
  match z.value with
  | some v => .ordinary v
  | none => .accessory

def lengthen (x y : Letter) : Sandhi.Window :=
  ⟨x,y,true,(Sandhi.longKey x).toList⟩

def grade (strong : Bool) (x y : Letter) : Sandhi.Window :=
  ⟨x,y,true,(y.base.bind (Sandhi.grade strong)).getD []⟩

def contract (x y : Letter) : Option Form :=
  if Sandhi.homogeneous (lengthen x y) then some (lengthen x y).out
  else if Sandhi.basicGuna (grade false x y) then some (grade false x y).out
  else if Sandhi.elevated (grade true x y) then some (grade true x y).out
  else none

def elide (x y : Letter) : Sandhi.Context :=
  {w := ⟨x,y,true,[x]⟩,padaEnd := true}

def expand (x y : Letter) : Sandhi.Window :=
  ⟨x,y,true,(x.base.bind Sandhi.ec).getD [] ++ [y]⟩

def finish : Hiatus.Edit → Option Form
  | .protect x y => some [segment x,segment y]
  | .release a b =>
      let x := segment a
      let y := segment b
      if Sandhi.endEng (elide x y) then some (elide x y).w.out
      else if Sandhi.beforeVowel Sandhi.ec (expand x y) then some (expand x y).out
      else none
  | .replace [a,v,x,y] =>
      (contract (segment x) (segment y)).map fun zs => segment a :: segment v :: zs
  | .replace _ => none

private theorem long_test (onset : Initial) :
    Sandhi.homogeneous (lengthen (basic .a) (basic onset.sound)) = (onset == .a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Sandhi.exactHomogeneous.iff_spec]
  cases onset <;> simp [Sandhi.Homogeneous,Sandhi.Family,lengthen,Initial.sound,
    basic,Sandhi.Letter.base,Batch.B126.Phone.radical,Sandhi.longKey,aa,Sandhi.ii,Sandhi.uu]

private theorem weak_test (onset : Initial) :
    Sandhi.basicGuna (grade false (basic .a) (basic onset.sound)) = (onset == .i || onset == .u) := by
  apply Bool.eq_iff_iff.mpr
  rw [Sandhi.exactGuna.iff_spec]
  cases onset <;> simp [Sandhi.Guna,Sandhi.A,Sandhi.Graded,grade,Sandhi.grade,
    Sandhi.gunaRows,Initial.sound,basic,Sandhi.Letter.base,Batch.B126.Phone.radical]

private theorem strong_test :
    Sandhi.elevated (grade true (basic .a) (basic .o)) = true := by
  rw [Sandhi.exactVrddhi.iff_spec]
  exact ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.o,rfl,by decide⟩

private theorem contract_iff (onset : Initial) :
    contract (basic .a) (basic onset.sound) = some [joint onset] := by
  rw [contract,long_test,weak_test]
  cases onset with
  | o => simp only [Initial.sound,strong_test]; rfl
  | _ => rfl

private theorem earlier (onset : Initial) :
    Sandhi.endEng (elide (basic .o) (basic onset.sound)) = (onset == .a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Sandhi.exactEndEng.iff_spec]
  cases onset <;> simp [Sandhi.EndEng,Sandhi.Eng,elide,Initial.sound,basic,
    Sandhi.Letter.base,Batch.B126.Phone.radical]

private theorem expansion (onset : Initial) :
    Sandhi.beforeVowel Sandhi.ec (expand (basic .o) (basic onset.sound)) = true := by
  rw [Sandhi.exactExpansion.iff_spec]
  refine ⟨rfl,?_,.o,[basic .a,basic .v],rfl,by decide,rfl⟩
  cases onset <;> simp [Sandhi.Ac,expand,Initial.sound]

/-- Even a released pair has a licensed continuation. A protected pair
is the only case where both original vowels reach the output. -/
theorem feeds (x : Input) (p : Path) (h : Permitted x p) :
    finish (site x p).c.out = some (contact x.first p) := by
  change finish (proposal x.first p) = _
  cases p with
  | substitute =>
    change (contract (basic .a) (basic x.first.sound)).map
      (fun zs => basic .a :: basic .v :: zs) = _
    rw [contract_iff]
    rfl
  | keep => rw [show x.first = .a from h.2]; rfl
  | ordinary =>
    have lit (sym : Sound) : segment (Hiatus.lit sym) = basic sym := rfl
    simp only [proposal,finish,lit,earlier,expansion]
    cases x.first <;> rfl

/-! ## Finite enumeration, progress, and exclusion of spurious outputs -/

def attempt (x : Input) (p : Path) : Option (Path × Form) :=
  if licensed x p then
    (finish (site x p).c.out).map fun zs => (p,basic .g :: (zs ++ x.rest))
  else none

def paths : List Path := [.substitute,.keep,.ordinary]
def run (x : Input) := paths.filterMap (attempt x)

private theorem reaches (x : Input) (p t : Path) (w : Form) :
    attempt x p = some (t,w) ↔ p = t ∧ Reading x p w := by
  unfold attempt
  split
  · next h =>
      obtain ⟨a,b⟩ := (licensed_iff x p).mp h
      rw [feeds x p b]
      simp [Reading,a,b,eq_comm (b := w)]
  · next h =>
      rw [licensed_iff] at h
      simp only [Reading,reduceCtorEq,false_iff]
      exact fun k => h ⟨k.2.1,k.2.2.1⟩

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sandhi | join_iff | Feed the actual protected, released or avaṅ-edited contact to vowel sandhi and reconstruct the entire word including its unchanged ending.
theorem join_iff (x : Input) (p : Path) (w : Form) :
    (p,w) ∈ run x ↔ Reading x p w := by
  have all : p ∈ paths := by cases p <;> decide
  simp only [run,List.mem_filterMap,reaches]
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact h
  · exact fun h => ⟨p,all,rfl,h⟩

/-- The avaṅ path always provides a concrete witness on this domain. -/
theorem progress (x : Input) :
    Scope x ↔ (.substitute,basic .g :: basic .a :: basic .v :: joint x.first :: x.rest) ∈ run x := by
  rw [join_iff]
  simp [Reading,Permitted,contact]

def pass : Pass Input Path Form where
  accepts := Scope
  allows := Reading
  run := run
  checked := join_iff
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,(join_iff _ _ _).mp ((progress x).mp h)⟩,
      fun ⟨_,_,h⟩ => h.1⟩

/-- One traversal of three choices, each with a nonrecursive
continuation. No retry or fuel bound is needed. -/
theorem width (x : Input) : (run x).length ≤ 3 :=
  List.length_filterMap_le _ _

/-- A result with its original analysis determines which path was taken. -/
theorem unique_path {x : Input} {p q : Path} {w : Form}
    (hp : (p,w) ∈ run x) (hq : (q,w) ∈ run x) : p = q := by
  have injective (v : Initial) (r s : Path) : contact v r = contact v s → r = s := by
    cases v <;> cases r <;> cases s <;> decide
  have e := ((join_iff _ _ _).mp hp).2.2.symm.trans ((join_iff _ _ _).mp hq).2.2
  exact injective x.first p q (List.append_cancel_right (List.cons.inj e).2)

/-- The local 78 candidate is real even before a, but does not reach
speech. Its short a after v distinguishes it from the avaṅ outcome. -/
theorem priority (x : Input) (h : x.first = .a) :
    Sandhi.beforeVowel Sandhi.ec (expand (basic .o) (basic x.first.sound)) = true ∧
    (basic .g :: basic .a :: basic .v :: basic .a :: x.rest) ∉ pass.outputs x := by
  refine ⟨expansion x.first,?_⟩
  rw [Pass.realizes]
  rintro ⟨p,hp⟩
  change Reading x p _ at hp
  have e := hp.2.2
  cases p <;> simp [contact,h,joint,basic,aa] at e

theorem forced_only (x : Input) (h : x.stem = indraWord ∨
    (x.use = .lexicalGavaksa ∧ x.stem = aksaWord)) (p : Path) (w : Form) :
    (p,w) ∈ run x ↔ Scope x ∧ p = .substitute ∧
      w = basic .g :: basic .a :: basic .v :: joint x.first :: x.rest := by
  have barred : ¬Unforced x := fun b => h.elim b.2 b.1
  rw [join_iff]
  cases p <;> simp [Reading,Permitted,barred,contact]

def agra : Input :=
  {first := .a,inside := [basic .g,basic .r,basic .a],ending := [basic .m]}
def aksa : Input :=
  {first := .a,inside := [basic .k,basic .«ṣ»,basic .a],use := .lexicalGavaksa}
def indra : Input := {first := .i,inside := [basic .n,basic .d,basic .r,basic .a]}
def ustra : Input :=
  {first := .u,inside := [basic .«ṣ»,basic .«ṭ»,basic .r,basic .a],ending := [basic .m]}
def odana : Input :=
  {first := .o,inside := [basic .d,basic .a,basic .n,basic .a],ending := [basic .m]}

theorem ordinary_examples :
    pass.outputs agra =
      [[basic .g,basic .a,basic .v,aa,basic .g,basic .r,basic .a,basic .m],
       [basic .g,basic .o,basic .a,basic .g,basic .r,basic .a,basic .m],
       [basic .g,basic .o,basic .g,basic .r,basic .a,basic .m]] ∧
    pass.outputs ustra =
      [[basic .g,basic .a,basic .v,basic .o] ++ ustra.rest,
       [basic .g,basic .a,basic .v,basic .u] ++ ustra.rest] ∧
    pass.outputs odana =
      [[basic .g,basic .a,basic .v,basic .au] ++ odana.rest,
       [basic .g,basic .a,basic .v,basic .o] ++ odana.rest] := by
  decide +kernel

theorem lexical_controls :
    pass.outputs aksa = [[basic .g,basic .a,basic .v,aa,basic .k,basic .«ṣ»,basic .a]] ∧
    (run {aksa with use := .otherCompound}).length = 3 ∧
    pass.outputs indra =
      [[basic .g,basic .a,basic .v,basic .e,basic .n,basic .d,basic .r,basic .a]] ∧
    (run {indra with inside := [basic .«ṣ»,basic .«ṭ»,basic .a]}).length = 2 ∧
    run {agra with connected := false} = [] ∧
    run {agra with padaEnd := false} = [] ∧
    run {agra with use := .lexicalGavaksa} = [] ∧
    run {agra with left := "uro"} = [] := by
  decide +kernel

end Panini.Whole.CowJoin
