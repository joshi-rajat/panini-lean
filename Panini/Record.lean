import Panini.Words

/-!
# An inspectable direct-case derivation

We render the input, the original affix, the substitute and all subsequent
boundary changes. A numbered step can involve multiple sūtras. The case is
supplied by the caller. The initial number line records the class selected
by the natural count. All later data come from the actual search record.
-/

namespace Panini.Record

open Integration

structure Step where
  rules : List Catalog.Ref
  result : String
  deriving Repr, DecidableEq

def numberLine : Fruit.Number → Step
  | .singular => ⟨[⟨1,4,22⟩], "singular"⟩
  | .dual => ⟨[⟨1,4,22⟩], "dual"⟩
  | .plural => ⟨[⟨1,4,21⟩], "plural"⟩

def replacement : Fruit.Number → Fruit.Rule
  | .singular => .replaceSu
  | .dual => .replaceAu
  | .plural => .replaceJas

def visible (base : String) (r : Fruit.Rule) (s : Fruit.State) : String :=
  let sep := if (Fruit.step s).isNone then "" else " + "
  let note := if r == .classify then " (sarvanāmasthāna)" else ""
  base ++ (s.stemTail ++ sep ++ s.ending.text ++ note)

def render (n : Fruit.Number) (h : Words.History) : List Step :=
  numberLine n ::
  ⟨Execution.cites .attach, h.base ++ ("a + " ++ h.initial.citation)⟩ ::
  ⟨Execution.cites (replacement n), h.base ++ ("a + " ++ h.replacement.spelling)⟩ ::
  h.steps.map (fun e => ⟨Execution.cites e.1, visible h.base e.1 e.2⟩)

def explain (stem : String) (d : Words.Case) (k : Nat) : List (List Step) :=
  (Fruit.number? k).toList.flatMap fun n => (Words.generate stem d k).map (render n)

def read (line : Step) : String × String :=
  (String.intercalate ", " (line.rules.map Execution.refText), line.result)

-- connects: Panini.Words | Panini.Integration.Direct | generated | Complete display records correspond exactly to search histories under the two direct cases.
theorem generated (stem : String) (d : Words.Case) (k : Nat) :
    explain stem d k =
      (match Fruit.base? stem, Fruit.number? k with
       | some b, some n => [render n (Direct.history b d n)]
       | _, _ => []) := by
  simp only [explain, Words.history_eq, Direct.history?]
  cases Fruit.base? stem <;> cases Fruit.number? k <;> rfl

theorem final (n : Fruit.Number) (base : String) (d : Words.Case) :
    ((render n (Direct.history base d n)).getLast?).map Step.result =
      some (Direct.form base d n) := by
  rw [Direct.form_eq_fruit]
  unfold render
  rw [Direct.steps_eq_fruit]
  cases n <;> rfl

-- connects: Panini.Fruit | Panini.Integration.Engine | final_answer | Filtering to the last line of every history yields exactly the list of generated words for either case.
theorem final_answer (stem : String) (d : Words.Case) (k : Nat) :
    (explain stem d k).filterMap (fun xs => xs.getLast?.map Step.result) =
      Words.words stem d k := by
  rw [generated, Words.words_eq, Direct.derive?, Direct.history?]
  cases Fruit.base? stem with
  | none => cases Fruit.number? k <;> rfl
  | some b =>
    cases Fruit.number? k with
    | none => rfl
    | some n => simp only [List.filterMap_cons, final]; rfl

theorem in_catalog (n : Fruit.Number) (h : Words.History)
    {l : Step} (hl : l ∈ render n h) :
    l.rules ≠ [] ∧ ∀ r ∈ l.rules, r ∈ Catalog.refs := by
  simp only [render, List.mem_cons, List.mem_map] at hl
  rcases hl with rfl | rfl | rfl | ⟨e, _, rfl⟩
  · constructor
    · cases n <;> decide
    · intro r hr
      apply (Catalog.mem_refs r).mpr
      cases n <;> simp [numberLine] at hr <;> subst r <;> decide
  · exact Execution.cited_in_inventory .attach
  · exact Execution.cited_in_inventory (replacement n)
  · exact Execution.cited_in_inventory e.1

-- connects: Panini.Catalog | Panini.Words | grounded | Each step has at least one reference and is linked only to references present in the verified inventory.
theorem grounded {stem : String} {d : Words.Case} {k : Nat}
    {xs : List Step} (hx : xs ∈ explain stem d k)
    {l : Step} (hl : l ∈ xs) :
    l.rules ≠ [] ∧ ∀ r ∈ l.rules, r ∈ Catalog.refs := by
  obtain ⟨n, _, hm⟩ := List.mem_flatMap.mp hx
  obtain ⟨h, _, he⟩ := List.mem_map.mp hm
  cases he
  exact in_catalog n h hl

def display (stem : String) (d : Words.Case) (k : Nat) :=
  (explain stem d k).map (List.map read)

theorem nominative (stem : String) (k : Nat) :
    display stem .nom k = (Fruit.explain? stem k).toList := by
  simp only [display, generated, Fruit.explain?]
  cases Fruit.base? stem with
  | none => cases Fruit.number? k <;> rfl
  | some b =>
    cases Fruit.number? k with
    | none => rfl
    | some n =>
      simp only [List.map_cons, List.map_nil, render, Direct.steps_eq_fruit]
      have sub : (Direct.history b .nom n).replacement =
          .replace (Direct.shared n).ending.text := (Direct.substitution b .nom n).1
      rw [sub]
      cases n <;> rfl

end Panini.Record
