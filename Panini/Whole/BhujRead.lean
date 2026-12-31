import Panini.Whole.BhujCount

/-!
# Read one continuous text given the semantic analysis

Turn the spelling into a list of characters once. Compare only the
initial characters needed by the possible pieces of each modifier.
No enumeration of complete sentences and no backtracking are needed.
-/

namespace Panini.Whole.Bhuj

def chars (b : Block) (e : Next) (c : Choice) :=
  (chunk b.head.act (frequent b) e c).data

def seek (x : Main) (b : Block) (e : Next) (l : List Char) :=
  (choices x b e).find? fun c => (chars b e c).isPrefixOf l

theorem seek_iff (x : Main) (b : Block) (e : Next) (l : List Char) (c : Choice) :
    seek x b e l = some c ↔ c ∈ choices x b e ∧ chars b e c <+: l := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun z => (chars b e z).isPrefixOf l) h)⟩
  · rintro ⟨m,k⟩
    cases p : seek x b e l with
    | none =>
      exact ((List.find?_eq_none.mp p) c m (List.isPrefixOf_iff_prefix.mpr k)).elim
    | some d =>
      have j : chars b e d <+: l := List.isPrefixOf_iff_prefix.mp (List.find?_some (p := fun z => (chars b e z).isPrefixOf l) p)
      rcases List.prefix_or_prefix_of_prefix k j with u|u
      · rw [show c = d from no_prefix _ _ _ _ _ u]
      · rw [show d = c from no_prefix _ _ _ _ _ u]

def scan (x : Main) : List Block → List Char → Option (List Choice)
  | [],l => if admit x && l == "vrajati".data then some [] else none
  | b :: bs,l => (seek x b (next bs) l).bind fun c =>
      (scan x bs (l.drop (chars b (next bs) c).length)).map (c :: ·)

theorem scanner (x : Main) (bs : List Block) (l : List Char) (cs : List Choice) :
    scan x bs l = some cs ↔ Authorized x bs cs ∧ l = (render bs cs).data := by
  induction bs generalizing cs l with
  | nil =>
    cases cs <;> simp [scan,Authorized,render,← moving_iff] <;> split <;> simp_all
  | cons b bs ih =>
    rw [scan,Option.bind_eq_some]
    constructor
    · rintro ⟨d,p,v⟩
      obtain ⟨m,tail,rfl⟩ := (seek_iff ..).mp p
      obtain ⟨a,g⟩ := (choices_iff ..).mp m
      rw [List.drop_left] at v
      obtain ⟨t,w,rfl⟩ := Option.map_eq_some.mp v
      obtain ⟨f,rfl⟩ := (ih ..).mp w
      exact ⟨⟨a,g,f⟩,rfl⟩
    · cases cs with
      | nil => simp [Authorized]
      | cons c cs =>
        rintro ⟨⟨a,g,f⟩,rfl⟩
        change ∃ d, seek x b (next bs) (chars b (next bs) c ++ (render bs cs).data) = some d ∧ _
        refine ⟨c,(seek_iff ..).mpr ⟨(choices_iff ..).mpr ⟨a,g⟩,List.prefix_append _ _⟩,?_⟩
        change (scan x bs ((chars b (next bs) c ++ (render bs cs).data).drop
          (chars b (next bs) c).length)).map _ = _
        rw [List.drop_left,(ih ..).mpr ⟨f,rfl⟩]
        rfl

def read (r : Scene) (w : String) := scan r.main r.blocks w.data

theorem reader (r : Scene) (w : String) (cs : List Choice) :
    read r w = some cs ↔ (cs,w) ∈ run r := by
  rw [read,scanner,exact,normal]
  exact and_congr_right fun _ => ⟨String.ext,congrArg String.data⟩

end Panini.Whole.Bhuj
