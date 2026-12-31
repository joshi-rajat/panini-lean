import Panini.Whole.Oblation
import Panini.Whole.MealJoin
import Panini.Whole.PairBoundary
import Panini.Certified.Hiatus
import Panini.Certified.Opening

/-!
# The join before brūhi, anubrūhi and preṣya

The outer boundary follows a neuter object in the accusative or
genitive. Work on the inflected ending after applying the stem scan.
A final e here belongs to the dual. It never takes the ordinary e+a
route. For i+a keep both the glide and the optional hiatus.
-/

namespace Panini.Whole.Oblation
open Batch Certified Grammar Directive
open B063 (Count Case)

def designation (n : Count) : Opening.DualQuery :=
  ⟨.word [] (.listed .e) {ending := if n = .du then .nominalDual else .other},
    [.listed .a,.listed .n,.listed .u,.listed .b,.listed .r,.longU,.listed .h,.listed .i],
    .marked⟩

open Hiatus in
def adjacent (n : Count) : Hiatus.Site :=
  {c := hold (lit .e) (lit .a), pragrhya := Opening.regularDual (designation n),
   next := "anubrūhi"}

def keep (n : Count) := Hiatus.protection (adjacent n)

-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | protect | The designated dual e retains its position before the initial a of anubrūhi.
theorem protect (n : Count) : keep n = true ↔ n = .du := by
  rw [keep,Hiatus.exactProtection.iff_spec]
  have h : Opening.regularDual (designation n) = true ↔ n = .du := by
    rw [Opening.exactDual.iff_spec]
    cases n <;> simp [designation,Opening.regularDualSpec,Pragrhya.Form.analysis,Pragrhya.Form.last]
  have a : Hiatus.AtTrigger (adjacent n) :=
    ⟨rfl,⟨_,rfl,by decide⟩,⟨_,rfl,by decide⟩,rfl⟩
  rw [Hiatus.ProtectionSpec,and_iff_right a]
  simp [Hiatus.preserve,adjacent,h,Hiatus.hold,Hiatus.lit]

open Sandhi in
def long : Window := ⟨basic .a,basic .a,true,[aa]⟩
open Sandhi in
def sliding : Window := ⟨basic .i,basic .a,true,[basic .y,basic .a]⟩
open Hiatus in
def apart : Sakala := {s := {c := hold (lit .i) (lit .a), next := "anubrūhi"}}

def adjacentI := Sandhi.beforeVowel Sandhi.yan sliding && Hiatus.different apart

theorem vowelRules :
    Sandhi.Homogeneous long ∧ Sandhi.BeforeVowel Sandhi.yanRows sliding ∧
      Hiatus.DifferentSpec apart := by
  exact ⟨(Sandhi.exactHomogeneous.iff_spec _).mp rfl,(Sandhi.exactGlide.iff_spec _).mp rfl,
    (Hiatus.exactDifferent.iff_spec _).mp rfl⟩

def nasalSite (sym : Sound) (r : B200.Segment) : Consonants.NasalSite :=
  ⟨.anusvara,sym,true,true,r⟩

def nasal (sym : Sound) (r : B200.Segment) :=
  Sibilants.finalM (Meal.nasal sym) && Consonants.wordNasal (nasalSite sym r)

theorem nasal_iff (sym : Sound) (r : B200.Segment) :
    nasal sym r = true ↔ Sibilants.FinalMSpec (Meal.nasal sym) ∧
      Consonants.wordNasalSpec (nasalSite sym r) := by
  rw [nasal,Bool.and_eq_true,Sibilants.exactFinalM.iff_spec,Consonants.exactFinalAnusvara.iff_spec]

def nasals (b w : String) (x : Sound) :=
  ([B200.Segment.anusvara,.bare .m].filter (nasal x)).map fun z => b ++ Meal.spellNasal z ++ w

def edgeWith (aa ee ii : Bool) (u w : String) : List String :=
  let b := String.mk u.toList.dropLast
  let sym := String.mk w.toList.tail
  match u.toList.getLast?, w.toList.head? with
  | some 's', some 'a' =>
    if Meal.softR b (.vowel .a) 'a' then [b ++ "r" ++ w] else []
  | some 's', some 'b' =>
    if Meal.softR b (.voiced .labial false) 'b' then [b ++ "r" ++ w] else []
  | some 's', some 'p' => (Pairs.edges u).map (fun z => z.2 ++ w)
  | some 'm', some 'a' => if Sibilants.finalM (Meal.nasal .a) then [] else [u ++ w]
  | some 'm', some 'b' => nasals b w .b
  | some 'm', some 'p' => nasals b w .p
  | some 'a', some 'a' =>
    if aa then VowelJunction.surfaces b .word false .a .a sym else []
  | some 'e', some 'a' => VowelJunction.surfaces b .word ee .e .a sym
  | some 'i', some 'a' =>
    if ii then VowelJunction.surfaces b .word false .i .a sym else []
  | some _, some 'b' | some _, some 'p' => [u ++ w]
  | _, _ => []


def edge (n : Count) := edgeWith (Sandhi.homogeneous long) (keep n) adjacentI

/-- The left member contributes the case, its number and the result of the
earlier ṇatva scan. The table is independent of the junction algorithm. -/
inductive Role where
  | direct | offering
  deriving DecidableEq, Repr

def cas : Role → Case
  | .direct => .acc
  | .offering => .gen

def letter (live : Bool) := if live then "āṇ" else "ān"

def account (live : Bool) : Role → Count → Verb → List String
  | .direct, .sg, .repeatAfter => ["amanubrūhi"]
  | .direct, .sg, v => ["aṃ" ++ target v,"am" ++ target v]
  | .direct, .du, v => ["e" ++ target v]
  | .direct, .pl, .repeatAfter => [letter live ++ "yanubrūhi",letter live ++ "ianubrūhi"]
  | .direct, .pl, v => [letter live ++ "i" ++ target v]
  | .offering, .sg, .repeatAfter => ["asyānubrūhi"]
  | .offering, .sg, v => ["asya" ++ target v]
  | .offering, .du, .send => ["ayoḥpreṣya","ayoḫpreṣya"]
  | .offering, .du, v => ["ayor" ++ target v]
  | .offering, .pl, .repeatAfter => [letter live ++ "āmanubrūhi"]
  | .offering, .pl, v => [letter live ++ "āṃ" ++ target v,letter live ++ "ām" ++ target v]

def ending (live : Bool) (r : Role) (n : Count) :=
  Paradigm.nasal live (Nominal.underlying .neuter (cas r) n)

theorem junction (live : Bool) (r : Role) (n : Count) (v : Verb) :
    edge n (ending live r n) (target v) = account live r n v := by
  have h : Sandhi.homogeneous long = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr vowelRules.1
  have p : adjacentI = true := (Bool.and_eq_true _ _).mpr
    ⟨(Sandhi.exactGlide.iff_spec _).mpr vowelRules.2.1,
      (Hiatus.exactDifferent.iff_spec _).mpr vowelRules.2.2⟩
  have e : keep n = decide (n = .du) := Bool.eq_iff_iff.mpr ((protect n).trans (by simp))
  rw [edge,h,p,e]
  cases live <;> cases r <;> cases n <;> cases v <;> rfl

end Panini.Whole.Oblation
