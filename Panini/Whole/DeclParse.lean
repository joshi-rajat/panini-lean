import Panini.Whole.DeclCode
import Panini.Whole.VowelWritten
import Panini.Whole.Unknown

/-!
# Reading a short-a nominal and its adverb with both boundaries hidden

The input is the whole precomposed IAST string, without spaces, avagraha,
or a known stem. Try the remainders of atra and adhunā separately. Their
initial a belongs to the joint replacement and can be absent as a
separate character. For example, removing tra leaves phale in phaletra
but phalea in phaleatra. The next cut must distinguish e from ea.

Use the comparison table in DeclCode, including the alternatives before
later optional consonant operations. Every table entry has one of six
character lengths. After each proposed cut, check the entire recovered
base with Nominal.parse_iff and use its own retroflexion scan to select
the table. The scan is never guessed from the right-hand nasal.

The result gives the body without final a, either supported gender, a
case and number, and the adverb cue. It makes no lexical, syntactic or
phone segmentation claim. Counts within a grammatical number are outside
this inverse. Compare VowelWritten.strip_iff for exact right cancellation
and Unknown for the independent reader of words at pause.
-/

namespace Panini.Whole.DeclParse

open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender Cell)
open DrinkGrade (Cue)

structure Reading where
  base : String
  gender : Gender
  cas : Case
  num : Count
  cue : Cue
  deriving DecidableEq

/-- Lengths are in written characters, so bh contributes two. -/
def widths := [1,2,3,4,5,7]

theorem width (live : Bool) (g : Gender) (c : Case) (n : Count) :
    ∀ s ∈ DeclCode.core live g c n, s.data.length ∈ widths := by
  cases live <;> cases g <;> cases c <;> cases n <;> decide +kernel

/-- The cut must leave at least one character before the joint span.
Restore the final a temporarily for the shared short-a validator. -/
def cut (u : String) (k : Nat) : Option (String × String) :=
  let left := u.data.length - k
  let b := String.mk (u.data.take left)
  if k < u.data.length && Integration.Retroflex.base? (b ++ "a") == some b
  then some (b,String.mk (u.data.drop left)) else none

theorem cut_iff (u b s : String) (k : Nat) :
    cut u k = some (b,s) ↔
      Nominal.BaseOf (b ++ "a") b ∧ b ++ s = u ∧ s.data.length = k := by
  simp only [cut,Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Nominal.parse_iff]
  constructor
  · rintro ⟨⟨h,v⟩,rfl,rfl⟩
    refine ⟨v,String.ext ?_,?_⟩
    · exact List.take_append_drop _ _
    · change (u.data.drop (u.data.length - k)).length = k
      rw [List.length_drop]
      omega
  · rintro ⟨v,rfl,rfl⟩
    have pos := List.length_pos_iff.mpr v.2.1
    simp [v,pos]

def cuts (u : String) := widths.filterMap (cut u)

theorem cuts_iff (u b s : String) :
    (b,s) ∈ cuts u ↔
      Nominal.BaseOf (b ++ "a") b ∧ b ++ s = u ∧ s.data.length ∈ widths := by
  simp only [cuts,List.mem_filterMap,cut_iff]
  constructor
  · rintro ⟨_,m,v,e,rfl⟩
    exact ⟨v,e,m⟩
  · rintro ⟨v,e,m⟩
    exact ⟨_,m,v,e,rfl⟩

def slots : List (Gender × Cell) :=
  [Gender.masc,.neuter].flatMap fun g => B063.allCells.map (g,·)

def lookup (b s : String) :=
  let live := Nominal.scan b
  slots.filter fun x => (DeclCode.core live x.1 x.2.1 x.2.2).contains s

theorem lookup_iff (b s : String) (g : Gender) (c : Case) (n : Count) :
    (g,c,n) ∈ lookup b s ↔ s ∈ DeclCode.core (Nominal.scan b) g c n := by
  have all : (g,c,n) ∈ slots := by cases g <;> cases c <;> cases n <;> decide
  simp only [lookup,List.mem_filter,all,true_and,List.contains_iff_mem]

/-- All analyses for one successfully stripped adverb remainder. -/
def body (q : Cue) (u : String) :=
  (cuts u).flatMap fun p =>
    (lookup p.1 p.2).map fun x => Reading.mk p.1 x.1 x.2.1 x.2.2 q

theorem body_iff (q : Cue) (u : String) (r : Reading) :
    r ∈ body q u ↔ q = r.cue ∧ Nominal.BaseOf (r.base ++ "a") r.base ∧
      ∃ s ∈ DeclCode.core (Nominal.scan r.base) r.gender r.cas r.num, r.base ++ s = u := by
  rcases r with ⟨b,g,c,n,t⟩
  simp only [body,List.mem_flatMap,Prod.exists,cuts_iff,List.mem_map,lookup_iff,Reading.mk.injEq]
  constructor
  · rintro ⟨_,s,⟨v,e,_⟩,_,_,_,m,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,v,s,m,e⟩
  · rintro ⟨rfl,v,s,m,e⟩
    exact ⟨b,s,⟨v,e,width _ _ _ _ _ m⟩,g,c,n,m,rfl,rfl,rfl,rfl,rfl⟩

def probe (w : String) (q : Cue) :=
  (VowelWritten.strip w (DrinkGrade.tail q)).toList.flatMap (body q)

-- connects: Panini.Whole.VowelWritten | Panini.Whole.DeclCode | probe_iff | Exact cancellation of the adverb remainder leaves every possible joint span for the validated body.
theorem probe_iff (w : String) (q : Cue) (r : Reading) :
    r ∈ probe w q ↔ q = r.cue ∧ Nominal.BaseOf (r.base ++ "a") r.base ∧
      w ∈ DeclCode.forms r.base r.gender r.cas r.num r.cue := by
  simp only [probe,List.mem_flatMap,Option.mem_toList,Option.mem_def,
    VowelWritten.strip_iff,body_iff,DeclCode.form_iff]
  constructor
  · rintro ⟨_,e,rfl,v,s,m,rfl⟩
    exact ⟨rfl,v,s,m,e⟩
  · rintro ⟨rfl,v,s,m,e⟩
    exact ⟨_,e,rfl,v,s,m,rfl⟩

def read (w : String) : List Reading :=
  Unknown.unique (probe w .place ++ probe w .time)

theorem nodup (w : String) : (read w).Nodup := Unknown.nodup _

-- connects: Panini.Whole.VowelWritten | Panini.Whole.DeclCode | exact | Recover the complete unsegmented spelling across both adverbs and every gender, case and number without a stem dictionary.
theorem exact (w : String) (r : Reading) :
    r ∈ read w ↔ Nominal.BaseOf (r.base ++ "a") r.base ∧
      w ∈ DeclCode.forms r.base r.gender r.cas r.num r.cue := by
  rw [read,Unknown.mem_unique,List.mem_append,probe_iff,probe_iff]
  cases r.cue <;> simp

/-! The first two controls reprise VowelWritten without a supplied
adverb or gender. The remaining inputs exercise the longer cue,
alternative spellings of a single cell, and the seven-character cut. -/

theorem place_readings :
    read "phaletra" =
      [⟨"phal",.masc,.loc,.sg,.place⟩,⟨"phal",.neuter,.loc,.sg,.place⟩] ∧
    read "phaleatra" =
      [⟨"phal",.neuter,.nom,.du,.place⟩,⟨"phal",.neuter,.acc,.du,.place⟩] ∧
    ⟨"phal",.masc,.instr,.du,.place⟩ ∈ read "phalābhyāmatra" := by decide +kernel

theorem endings :
    ⟨"rām",.masc,.instr,.sg,.time⟩ ∈ read "rāmeṇādhunā" ∧
    ⟨"rām",.masc,.instr,.sg,.time⟩ ∉ read "rāmenādhunā" ∧
    ⟨"phal",.neuter,.nom,.pl,.place⟩ ∈ read "phalānyatra" ∧
    ⟨"phal",.neuter,.nom,.pl,.place⟩ ∈ read "phalāniatra" ∧
    ⟨"phal",.neuter,.nom,.pl,.place⟩ ∉ read "phalāṇiatra" := by decide +kernel

theorem rejected :
    read "etra" = [] ∧ read "eatra" = [] ∧ read "phal?etra" = [] ∧
    read "phale atra" = [] ∧ read "phaletri" = [] ∧ read "" = [] := by decide +kernel

end Panini.Whole.DeclParse
