import Panini.Whole.LiquidSplit

/-!
# All explanations of an unsegmented input

The parser reconstructs the possessor description, object base, adverb
and both contact decisions. Neither object gender nor the identifiers
in the report of possession can be reconstructed. Both genders are
possible by construction for every accepted spelling.
-/

namespace Panini.Whole.Liquid
open Grammar

def Matches (x : Input) (r : Reading) :=
  r.item = x.owner.item ∧ r.base = x.base ∧ r.cue = x.cue

-- connects: Panini.Whole.LiquidRun | Panini.Whole.LiquidSplit | recover | All and only the matching grammatical inputs can yield a given continuous spelling.
theorem recover (x : Input) (w : String) :
    w ∈ run x ↔ Domain x ∧ ∃ r, parse w = some r ∧ Matches x r := by
  rw [exact,Describes]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨m,g,k⟩
    exact ⟨reading x m g,(parse_iff ..).mpr ⟨h.2.2.2.1,k⟩,rfl,rfl,rfl⟩
  · rintro ⟨⟨i,b,c,m,g⟩,k,s⟩
    have t := ((parse_iff ..).mp k).2
    change i = _ ∧ b = _ ∧ c = _ at s
    obtain ⟨rfl,rfl,rfl⟩ := s
    exact ⟨m,g,t⟩

def build (r : Reading) (g : Paradigm.Gender) : Input :=
  ⟨Gomati.sample r.item,0,⟨4,1⟩,⟨5,1⟩,(PresentGrade.sample .drink).time,r.base,g,r.cue⟩

theorem valid (r : Reading) (g : Paradigm.Gender) (h : Valid r.base) :
    Domain (build r g) := by
  refine ⟨by change 4 ≠ 5; decide,
    ⟨⟨rfl,.inl rfl,List.mem_cons_self⟩,rfl,rfl⟩,rfl,h,?_⟩
  simp [Certified.Tense.Present,Certified.Tense.times,Certified.Tense.finish,build,
    PresentGrade.sample]

theorem replay {w : String} {r : Reading} (h : parse w = some r) (g : Paradigm.Gender) :
    w ∈ run (build r g) :=
  (recover ..).mpr ⟨valid r g ((parse_iff ..).mp h).1,r,h,rfl,rfl,rfl⟩

theorem all_genders (w : String) (g : Paradigm.Gender) :
    parse w ≠ none ↔ ∃ x, x.gender = g ∧ w ∈ run x := by
  constructor
  · intro h
    cases k : parse w with
    | none => contradiction
    | some r => exact ⟨_,rfl,replay k g⟩
  · rintro ⟨x,_,h⟩
    obtain ⟨_,r,k,_⟩ := (recover ..).mp h
    simp [k]

theorem same (x y : Input) (w : String) (h : w ∈ run x) (k : w ∈ run y) :
    x.owner.item = y.owner.item ∧ x.base = y.base ∧ x.cue = y.cue := by
  obtain ⟨_,r,u,a,b,c⟩ := (recover ..).mp h
  obtain ⟨_,s,v,f,g,d⟩ := (recover ..).mp k
  obtain rfl := Option.some.inj (u.symm.trans v)
  exact ⟨a.symm.trans f,b.symm.trans g,c.symm.trans d⟩

def choices : List (Bool × Bool) :=
  [(false,false),(true,false),(false,true),(true,true)]

def forms (x : Input) := choices.map fun p => render (reading x p.1 p.2)

theorem four (x : Input) (h : Domain x) :
    (forms x).length = 4 ∧ (forms x).Nodup ∧ ∀ w, w ∈ forms x ↔ w ∈ run x := by
  refine ⟨rfl,?_,?_⟩
  · rw [forms,List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ (show choices.Nodup by decide)
    rintro ⟨m,g⟩ ⟨n,f⟩ d e
    have a := unique e
    simp [reading] at a
    exact d (Prod.ext a.1 a.2)
  · intro w
    rw [exact,Describes,and_iff_right h,forms,List.mem_map]
    constructor
    · rintro ⟨⟨m,g⟩,_,d⟩
      exact ⟨m,g,d.symm⟩
    · rintro ⟨m,g,k⟩
      exact ⟨(m,g),by cases m <;> cases g <;> decide,k.symm⟩

end Panini.Whole.Liquid
