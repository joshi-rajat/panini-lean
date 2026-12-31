import Panini.Whole.RuView

/-!
# Competing changes to final ru after short a

The right segment is one of the 46 ordinary phones of B126.
None marks pause. At hard onsets this stage stops at visarga.
-/

namespace Panini.Whole.Ru
open Batch Certified
open B126 (Phone)
open ConsonantChoice (PlaceInText Seen)

inductive Zone where | pause | hard | shortA | hash | rest
  deriving DecidableEq, Repr

def zone : Option Phone → Zone
  | none => .pause
  | some (.p .a) => .shortA
  | some (.p .kh) | some (.p .ph) | some (.p .ch) | some (.p .«ṭh») |
      some (.p .th) | some (.p .c) | some (.p .«ṭ») | some (.p .t) |
      some (.p .k) | some (.p .p) | some (.p .«ś») | some (.p .«ṣ») |
      some (.p .s) => .hard
  | some (.p .h) | some (.p .y) | some (.p .v) | some (.p .r) |
      some (.p .l) | some (.p .«ñ») | some (.p .m) | some (.p .«ṅ») |
      some (.p .«ṇ») | some (.p .n) | some (.p .jh) | some (.p .bh) |
      some (.p .gh) | some (.p .«ḍh») | some (.p .dh) | some (.p .j) |
      some (.p .b) | some (.p .g) | some (.p .«ḍ») | some (.p .d) => .hash
  | _ => .rest

/-- For the visarga test alone all non-khar onsets can share a proxy. -/
def forPause (x : Phone) : B191.Phone :=
  match x.radical with
  | .kh => .unvoiced .velar true
  | .k => .unvoiced .velar false
  | .ph => .unvoiced .labial true
  | .p => .unvoiced .labial false
  | .ch => .unvoiced .palatal true
  | .c => .unvoiced .palatal false
  | .«ṭh» => .unvoiced .retroflex true
  | .«ṭ» => .unvoiced .retroflex false
  | .th => .unvoiced .dental true
  | .t => .unvoiced .dental false
  | .«ś» => .sh
  | .«ṣ» => .ss
  | .s => .s
  | _ => .vowel .a

def atSite : Option Phone → B191.Site
  | none => .pause
  | some x => .across (forPause x)

def breath (body : List Char) (r : Option Phone) :=
  Pause.visargaRun ⟨body ++ ['a'],.ru,atSite r,body ++ ['a','ḥ']⟩

theorem breath_iff (body : List Char) (r : Option Phone) :
    breath body r = true ↔ zone r = .pause ∨ zone r = .hard := by
  rw [breath,Pause.exactVisarga.iff_spec]
  simp only [Pause.Visarga,List.append_assoc,List.cons_append,List.nil_append,or_true,
    true_and,and_true]
  have k (p : B191.Phone) : Pause.Environment (.across p) ↔ p.khar = true := by
    cases p <;> simp [Pause.Environment,Pause.Hard,B191.Phone.khar,B191.Phone.khay]
    rename_i a b
    cases b <;> simp
  cases r with
  | none => simp [atSite,Pause.Environment,zone]
  | some x =>
    rw [atSite,k]
    cases x with
    | p sym => cases sym <;> decide
    | _ => decide

open Hiatus in
def question (r : Phone) (z : Visibility.Result) : RSite :=
  let y : Letter := {value := some r}
  ⟨lit .a,{x := if z.2 = [.r] then lit .r else lit .s,y,out := .replace [lit .u,y]},
    if z.1 = .new then .ru else .other⟩

def early (p : Access) (r : Phone) :=
  Hiatus.substitute Hiatus.atShort (question r (see p between)) ||
    Hiatus.substitute Hiatus.hash (question r (see p voiced))

theorem early_iff (p : Access) (r : Phone) :
    early p r = true ↔
      (p.a = true ∧ zone (some r) = .shortA) ∨
      (p.hash = true ∧ zone (some r) = .hash) := by
  have a : Hiatus.ShortA {value := some r} ↔ zone (some r) = .shortA := by
    simp only [Hiatus.ShortA,and_true,Option.some.injEq]
    cases r with
    | p sym => cases sym <;> decide
    | _ => decide
  have h : Hiatus.Hash {value := some r} ↔ zone (some r) = .hash := by
    rw [← Hiatus.hash_iff]
    cases r with
    | p sym => cases sym <;> decide +kernel
    | _ => decide +kernel
  simp only [early,Bool.or_eq_true,Hiatus.exactRuA.iff_spec,Hiatus.exactRuHash.iff_spec,
    Hiatus.RuA,Hiatus.RuHash,Hiatus.RuSpec,(views p).1,(views p).2.1]
  cases ha : p.a <;> cases hb : p.hash <;>
    simp [question,Hiatus.lit,a,h,show Hiatus.ShortA {value := some (.p .a)} from ⟨rfl,rfl⟩]

open Sibilants in
def glide (p : Access) (r : Phone) :=
  let z := see p later
  glideY {c := {propose (if z.2 = [.r] then lit .r else lit .s) (.plain r) (lit .y)
    with before := [lit .a]}, sourceRu := z.1 == .new}

open Sibilants in
theorem glide_iff (p : Access) (r : Phone) :
    glide p r = true ↔ zone (some r) ≠ .hard := by
  have h : Ash (.plain r) ↔ zone (some r) ≠ .hard := by
    rw [← ash_iff]
    cases r with
    | p sym => cases sym <;> decide +kernel
    | _ => decide +kernel
  simp [glide,(views p).2.2,exactGlideY.iff_spec,GlideYSpec,AtAsh,h,Left,ABefore,
    propose,Output,base,lit,Phone.radical]

end Panini.Whole.Ru
