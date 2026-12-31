import Panini.Whole.BhujPaths

/-!
# Agreement with derivations that inspect the actual next word

Sequence order is utterance order. The temporal comparison of one
modifier with the motion never implies one with a sibling modifier.
-/

namespace Panini.Whole.Bhuj

def Derives (x : Main) : List Block → List Choice → String → Prop
  | [],[],w => Going x ∧ Finite w
  | b :: bs,c :: cs,w =>
    ∃ tail e ys, Derives x bs cs tail ∧ readHead tail = some e ∧
      Trial x b e c ys ∧ w = String.join ys ++ tail
  | _,_,_ => False

theorem normal (x : Main) (bs : List Block) (cs : List Choice) (w : String) :
    Derives x bs cs w ↔ Authorized x bs cs ∧ w = render bs cs := by
  induction bs generalizing cs w with
  | nil =>
    cases cs with
    | nil =>
      have j := principal_iff x w
      rw [principal,finite.1] at j
      rw [Derives,Authorized,render,← j,← moving_iff]
      cases admit x <;> simp
    | cons => simp [Derives,Authorized]
  | cons b bs ih =>
    cases cs with
    | nil => simp [Derives,Authorized]
    | cons c cs =>
      rw [Derives,Authorized,render]
      constructor
      · rintro ⟨tail,e,ys,k,n,m,rfl⟩
        obtain ⟨a,rfl⟩ := (ih ..).mp k
        obtain rfl := Option.some.inj ((preview a).symm.trans n)
        obtain ⟨g,f,rfl⟩ := (trial ..).mp m
        exact ⟨⟨g,f,a⟩,rfl⟩
      · rintro ⟨⟨g,f,a⟩,rfl⟩
        exact ⟨_,_,_,(ih ..).mpr ⟨a,rfl⟩,preview a,(trial ..).mpr ⟨g,f,rfl⟩,rfl⟩

structure Scene where
  main : Main
  blocks : List Block

def run (r : Scene) :=
  (paths r.main r.blocks).map fun cs => (cs,render r.blocks cs)

-- connects: Panini.Certified.Nonfinite | Panini.Certified.Repetition | exact | Carry the suffix, veto, repeated word, sound contacts and finite verb across a list of arbitrary length.
theorem exact (r : Scene) (cs : List Choice) (w : String) :
    (cs,w) ∈ run r ↔ Derives r.main r.blocks cs w := by
  simp only [run,List.mem_map,Prod.mk.injEq,normal,paired]
  exact ⟨by rintro ⟨_,a,rfl,rfl⟩; exact ⟨a,rfl⟩,by rintro ⟨a,rfl⟩; exact ⟨_,a,rfl,rfl⟩⟩

def grammar : Pass Scene (List Choice) String where
  accepts r := Accepts r.main r.blocks
  allows r := Derives r.main r.blocks
  run := run
  checked := exact
  progress r := by
    constructor
    · intro h
      exact ⟨_,_,(normal ..).mpr ⟨continues _ _ h,rfl⟩⟩
    · rintro ⟨cs,w,k⟩
      exact safe ((normal ..).mp k).1

theorem outputs (r : Scene) (w : String) :
    w ∈ grammar.outputs r ↔ ∃ cs, Derives r.main r.blocks cs w := Pass.realizes ..

end Panini.Whole.Bhuj
