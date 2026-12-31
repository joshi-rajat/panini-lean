import Panini.Whole.VipsaContact
import Panini.Batch.B132

/-!
# The complete quality clause

The predicate is an ordinary masculine short-a adjective in
agreement with one referent. Both words must be in the haś
branch. We retain the input contour only on the first copy.
-/

namespace Panini.Whole.Vipsa
open Batch Certified Integration Nominal
open Repetition (Form)
open B183 (Contour)
open Near (Soft)
open Construction (Before)

structure Query where
  situation : Scene
  stem : String
  tones : Contour

def Aligned (x : Query) :=
  ∃ s, Nasal.spell s = x.stem ∧ B132.nuclei (Grammar.Phonemes.slp s) = x.tones.length

def consistent (x : Query) :=
  (Grammar.Phonemes.readIAST x.stem).any fun s =>
    B132.nuclei (Grammar.Phonemes.slp s) == x.tones.length

theorem aligned (x : Query) : consistent x = true ↔ Aligned x := by
  simp [consistent,List.any_eq_true,Grammar.Phonemes.mem_readIAST,Aligned]

def unit (x : Query) (h : Before) : Form :=
  {key := x.stem,ending := [h.2.2.2.1.suffix],tones := x.tones}

structure Path where
  before : Before
  tail : Tail
  key : Key
  pair : Echo.Pair
  adjective : Construction.Path
  surface : String

def options (x : Query) (h : Before) :=
  (generate x.situation (unit x h) []).filter fun t =>
    t.1.relation == .quality && consistent x

theorem options_iff (x : Query) (h : Before) (k : Key) (p : Echo.Pair) :
    (k,p) ∈ options x h ↔ Covers x.situation k ∧ p = Echo.pair (unit x h) ∧
      k.relation = .quality ∧ Aligned x := by
  simp [options,complete,aligned,and_assoc,withDegree]

def run (a : Bool) (x : Query) : List (Path × String) :=
  ((plain.before a).run (one x.stem)).flatMap fun (h,z) =>
    (options x h).flatMap fun (k,p) =>
      ((plain.derive a).run (one k.predicate)).flatMap fun (t,d) =>
        (connect z d).map fun w => (⟨h,z,k,p,t,d⟩,w)

def Adjective (s : String) (t : Construction.Path) (d : String) :=
  plain.Selects (one s) t.1 t.2.1 ∧ Licenses t.2.1 t.2.2 d

theorem last {s t d} (k : Adjective s t d) :
    ∃ b, BaseOf s b ∧ d = b ++ "aḥ" := by
  obtain ⟨b,h⟩ := k.1.1
  have p := (plain.history_iff false (one s) t d).mpr k
  have q : d ∈ (plain.derive false).outputs (one s) := List.mem_map.mpr ⟨_,p,rfl⟩
  rw [predicate _ s _ h] at q
  exact ⟨b,h,List.mem_singleton.mp q⟩

def Qualifies (x : Query) (k : Key) :=
  Covers x.situation k ∧ k.relation = .quality ∧ Aligned x ∧ Soft x.stem ∧ Soft k.predicate

def Permits (x : Query) (t : Path) (w : String) :=
  BeforeWord x.stem t.before t.tail ∧ Qualifies x t.key ∧
    t.pair = Echo.pair (unit x t.before) ∧
    Adjective t.key.predicate t.adjective t.surface ∧
    w = t.tail.base ++ "o" ++ (t.tail.base ++ "o" ++ t.surface)

theorem exact (a : Bool) (x : Query) (q : Path) (w : String) :
    (q,w) ∈ run a x ↔ Permits x q w := by
  obtain ⟨h,z,k,p,t,d⟩ := q
  simp only [run,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,j,⟨r,g⟩,m,⟨f,y⟩,l,b,o,e⟩
    obtain ⟨s,rfl⟩ := Prod.mk.inj e
    cases s
    have a1 : BeforeWord x.stem u v := (plain.before_iff ..).mp j
    have a2 : Adjective r.predicate f y := (plain.history_iff ..).mp l
    obtain ⟨c,ep,r,g⟩ := (options_iff ..).mp m
    obtain ⟨i,a3,rfl⟩ := last a2
    obtain ⟨u,v,w⟩ := (speak a1 a3 _).mp o
    exact ⟨a1,⟨c,r,g,u,v⟩,ep,a2,w⟩
  · rintro ⟨a1,⟨c,r,g,u,v⟩,e,a2,q⟩
    change Adjective k.predicate t d at a2
    obtain ⟨i,a3,rfl⟩ := last a2
    exact ⟨(h,z),(plain.before_iff ..).mpr a1,(k,p),(options_iff ..).mpr ⟨c,e,r,g⟩,
      (t,_),(plain.history_iff ..).mpr a2,w,(speak a1 a3 _).mpr ⟨u,v,q⟩,rfl⟩

end Panini.Whole.Vipsa
