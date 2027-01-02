import Panini.Whole.WordContact
import Panini.Whole.CowJoin
import Panini.Certified.Sandhi

/-!
# An ordinary word-final a or ā before any ordinary vowel

Both words are in saṃhitā. The caller has already released this boundary
for ordinary contraction. Exclude pluta, pragṛhya, shortening or other
hiatus, Vedic treatment, lexical exceptions and specialised morphological
constructions. In particular a following o has no special oṃ analysis.
No accent or subsequent consonant changes are represented.

Use the Kāśikā reading of 6.1.87, 88 and 101 in Certified.Sandhi.
CowJoin.contract implements the three tests on a shared pair of letters.
Here they are applied directly to the two actual vowels, independently
of the lexical derivation studied in CowJoin. The output is the entire
joint replacement of the two positions. Guṇa before ṛ or ṝ produces
short a and r, and before ḷ short a and l, even when the left vowel
was long. Each diphthong occupies one phone in B126.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.PlainA

open Certified
open Batch.B126 (Form Phone)
open Initial (Vowel)

/-- Independent inventory of the seven possible replacement spans. -/
def table : Vowel → Form
  | .a | .«ā» => [.aa]
  | .i | .«ī» => [.p .e]
  | .u | .«ū» => [.p .o]
  | .«ṛ» | .«ṝ» => [.p .a,.p .r]
  | .«ḷ» => [.p .a,.p .l]
  | .e | .ai => [.p .ai]
  | .o | .au => [.p .au]

def Reading (x z : Vowel) (ys : Form) : Prop :=
  (x = .a ∨ x = .«ā») ∧ ys = table z

def letter (v : Vowel) := Sandhi.Letter.ordinary (TimedIk.actual v)

private def project : Sandhi.Letter → Option Phone
  | .ordinary p => some p
  | _ => none

/-- The empty list is a failure sentinel outside the a-final domain.
Conversion back to ordinary phones must succeed on the entire result. -/
def run (x z : Vowel) : Form :=
  if Sandhi.avarna (letter x) then
    ((CowJoin.contract (letter x) (letter z)).bind fun ys => ys.mapM project).getD []
  else []

theorem base (v : Vowel) : (letter v).base = some v.base :=
  congrArg some (TimedIk.sound v)

private theorem initialA (x : Vowel) (a : x = .a ∨ x = .«ā») :
    (letter x).base = some .a := by rcases a with rfl | rfl <;> rfl

/-- Check all three proposals even when an earlier test succeeds. The
three right-hand classes are disjoint, so priority never breaks a tie. -/
theorem tests (x z : Vowel) (a : x = .a ∨ x = .«ā») :
    (Sandhi.homogeneous (CowJoin.lengthen (letter x) (letter z)) = true ↔
        z.base = .a) ∧
    (Sandhi.basicGuna (CowJoin.grade false (letter x) (letter z)) = true ↔
        Initial.ik z = true) ∧
    (Sandhi.elevated (CowJoin.grade true (letter x) (letter z)) = true ↔
        z.base ∈ [Sound.e,.o,.ai,.au]) := by
  rw [Sandhi.exactHomogeneous.iff_spec,Sandhi.exactGuna.iff_spec,
    Sandhi.exactVrddhi.iff_spec]
  simp only [Sandhi.Homogeneous,Sandhi.Family,CowJoin.lengthen,Sandhi.longKey,
    Sandhi.Guna,Sandhi.Elevated,Sandhi.A,Sandhi.Graded,Sandhi.Ec,
    CowJoin.grade,initialA x a,base z]
  cases z <;> simp [Initial.Vowel.base,Initial.ik_iff,Sandhi.grade,
    Sandhi.gunaRows,Sandhi.vrddhiRows] <;> decide

theorem exact_span (x z : Vowel) (a : x = .a ∨ x = .«ā») :
    CowJoin.contract (letter x) (letter z) =
      some ((table z).map Sandhi.Letter.ordinary) := by
  obtain ⟨h,g,v⟩ := tests x z a
  simp only [CowJoin.contract,h,g,v]
  simp only [CowJoin.lengthen,CowJoin.grade,Sandhi.longKey,
    initialA x a,base z]
  cases z <;> rfl

theorem run_eq (x z : Vowel) (a : x = .a ∨ x = .«ā») : run x z = table z := by
  rw [run,exact_span x z a,Sandhi.avarna,initialA x a]
  cases z <;> rfl

-- connects: Panini.Whole.CowJoin | Panini.Certified.Sandhi | run_iff | The three contraction tests select one ordinary span for either length of final a and all thirteen onsets.
theorem run_iff (x z : Vowel) (a : x = .a ∨ x = .«ā») (ys : Form) :
    run x z = ys ↔ Reading x z ys := by
  rw [run_eq x z a,Reading,and_iff_right a,eq_comm]

theorem nonempty (x z : Vowel) (a : x = .a ∨ x = .«ā») : run x z ≠ [] := by
  rw [run_eq x z a]
  cases z <;> decide

theorem domain (x z : Vowel) : run x z ≠ [] ↔ x = .a ∨ x = .«ā» := by
  refine ⟨fun h => ?_,nonempty x z⟩
  cases x <;> first | exact .inl rfl | exact .inr rfl | exact (h rfl).elim

theorem changed (x z : Vowel) (a : x = .a ∨ x = .«ā») :
    run x z ≠ [TimedIk.actual x,TimedIk.actual z] := by
  rw [run_eq x z a]
  rcases a with rfl | rfl <;> cases z <;> decide

/-- Ask all three rules about an arbitrary proposed replacement, including
ones containing an accessory or a pluta. -/
def accept (x z : Vowel) (out : List Sandhi.Letter) :=
  let w : Sandhi.Window := ⟨letter x,letter z,true,out⟩
  Sandhi.avarna w.x && (Sandhi.homogeneous w || Sandhi.basicGuna w || Sandhi.elevated w)

/-- The generator misses no legal proposal, even if we remove priority
and allow arbitrary letter spans in the checker. -/
theorem accept_iff (x z : Vowel) (a : x = .a ∨ x = .«ā») (out : List Sandhi.Letter) :
    accept x z out = true ↔ out = (run x z).map Sandhi.Letter.ordinary := by
  rw [run_eq x z a]
  simp only [accept,Sandhi.avarna,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Sandhi.exactHomogeneous.iff_spec,
    Sandhi.exactGuna.iff_spec,Sandhi.exactVrddhi.iff_spec,Sandhi.Homogeneous,
    Sandhi.Family,Sandhi.Guna,Sandhi.Elevated,Sandhi.A,Sandhi.Graded,Sandhi.Ec,
    initialA x a,base z]
  cases z <;> simp [Initial.Vowel.base,table,Sandhi.gunaRows,Sandhi.vrddhiRows,
    Sandhi.basic,Sandhi.aa,Sandhi.ii,Sandhi.uu,Sandhi.rr]

/-- What can be recovered if the material surrounding the edit is fixed?
The left quantity disappears. On the right, e and ai coincide, as do
o and au, while vocalic ṛ and ḷ still give distinguishable outputs. -/
def Same (z t : Vowel) :=
  z.base = t.base ∨ (z ∈ [.e,.ai] ∧ t ∈ [.e,.ai]) ∨ (z ∈ [.o,.au] ∧ t ∈ [.o,.au])

theorem same_iff (left right : Form) (x y z t : Vowel)
    (a : x = .a ∨ x = .«ā») (b : y = .a ∨ y = .«ā») :
    left ++ run x z ++ right = left ++ run y t ++ right ↔ Same z t := by
  rw [run_eq x z a,run_eq y t b]
  have h : left ++ table z ++ right = left ++ table t ++ right ↔ table z = table t :=
    ⟨fun e => List.append_cancel_left (List.append_cancel_right e),fun e => by rw [e]⟩
  rw [h]
  unfold Same
  cases z <;> cases t <;> decide

theorem witnesses :
    run .a .«ā» = [.aa] ∧ run .«ā» .a = [.aa] ∧
    run .«ā» .«ī» = [.p .e] ∧ run .a .«ū» = [.p .o] ∧
    run .«ā» .«ṝ» = [.p .a,.p .r] ∧ run .a .«ḷ» = [.p .a,.p .l] ∧
    run .a .e = [.p .ai] ∧ run .«ā» .ai = [.p .ai] ∧
    run .a .o = [.p .au] ∧ run .«ā» .au = [.p .au] := by
  decide +kernel

theorem rejections :
    accept .a .«ā» [Sandhi.basic .a] = false ∧
    accept .«ā» .i [Sandhi.basic .ai] = false ∧
    accept .«ā» .«ṛ» [Sandhi.aa,Sandhi.basic .r] = false ∧
    accept .a .«ḷ» [Sandhi.basic .a,Sandhi.basic .r] = false ∧
    accept .a .«ṝ» [Sandhi.basic .a] = false ∧
    accept .a .o [Sandhi.basic .o] = false ∧
    accept .a .e [Sandhi.basic .ai,Sandhi.basic .e] = false ∧
    accept .i .i [Sandhi.ii] = false ∧ run .i .i = [] := by
  decide +kernel

end Panini.Whole.PlainA
