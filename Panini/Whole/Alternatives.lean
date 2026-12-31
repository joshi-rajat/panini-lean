import Panini.Whole.Object

/-!
# Distinct cases with coincident sounds

Keep the case in the trace until after every branch has been checked.
No deduplication by the citation or final word occurs. In particular
the number of histories need not be the number of distinct words.
-/

namespace Panini.Whole.Construction
open Batch Integration Grammar
open B063 (Case Count)
variable {I : Type} (p : Construction I)

theorem list_eq (s : Bool) (i : Input I) (b : String) (n : Count)
    (hb : Nominal.BaseOf i.stem b) (hn : Nominal.Numbered i.count n) :
    (p.derive s).outputs i = (p.rows i.context (Roles.nominalCount n)).flatMap
      (fun c => Paradigm.forms b i.gender c n) := by
  rw [derive, Pass.outputs_chain]
  have h (c : Case) : (Nominal.grammar s).outputs (i.request c) =
      Paradigm.forms b i.gender c n := by
    rw [Nominal.agreement]
    simp [Input.request, Paradigm.derive?,(Nominal.parse_iff _ _).mpr hb,
      (Nominal.column _ _).mpr hn]
  change ((p.select i).map Prod.snd).flatMap _ = _
  simp [select,(Nominal.parse_iff _ _).mpr hb,(Nominal.column _ _).mpr hn,
    List.flatMap_map,Function.comp_def,h]

theorem size (s : Bool) (i : Input I) (b : String) (n : Count)
    (hb : Nominal.BaseOf i.stem b) (hn : Nominal.Numbered i.count n) :
    let cs := p.rows i.context (Roles.nominalCount n)
    ((p.derive s).run i).length = cs.length + if n = .sg then cs.count .abl else 0 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,p.list_eq s i b n hb hn]
  generalize p.rows i.context (Roles.nominalCount n) = cs
  dsimp only
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons,List.length_append,Paradigm.alternatives,ih,
      List.length_cons,List.count_cons,beq_iff_eq]
    by_cases hs : n = .sg <;> by_cases ha : c = .abl <;> simp [hs,ha] <;> omega

end Panini.Whole.Construction

namespace Panini.Whole.Alternatives
open Batch Grammar Certified.CaseAssignment Cases Construction
open B063 (Case Count)

def separated := localRule exactSeparation

def Separate (g : Graph Term) :=
  Related g fun w => (w.category = .particle ∨ w.category = .otherIndeclinable) ∧
    w.sense = .separation ∧ (w.lemma = "pṛthak" ∨ w.lemma = "vinā" ∨ w.lemma = "nānā")

theorem separated_rows (g : Graph Term) (n : Count) (h : Separate g) :
    separated.plan.rows g (Roles.nominalCount n) = [.acc,.instr,.abl] := by
  have rule (c : Case) : separationCase (canonical g n c) = true ↔
      c = .instr ∨ c = .abl ∨ c = .acc := by
    rw [exactSeparation.iff_spec]
    simp only [separationSpec,reads_iff]
    exact and_iff_right h
  simp [separated,localRule,Test.plan,allCases,rule]

-- coverage: 2.3.32 | separation_count | Each linked separator licenses three case histories. A second pause variant in the singular gives a fourth history.
theorem separation_count (s : Bool) (i : Input (Graph Term)) (b : String) (n : Count)
    (hb : Nominal.BaseOf i.stem b) (hn : Nominal.Numbered i.count n) (h : Separate i.context) :
    ((separated.plan.derive s).run i).length = if n = .sg then 4 else 3 := by
  rw [size _ s i b n hb hn, separated_rows _ _ h]
  cases n <;> decide

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.Nominal | dual_collision | Both instrumental and ablative histories survive the shared dual form, for either gender and any licensed stem.
theorem dual_collision (s : Bool) (i : Input (Graph Term)) (b : String)
    (hb : Nominal.BaseOf i.stem b) (hn : i.count = 2) (h : Separate i.context) :
    (separated.plan.derive s).outputs i =
      [b ++ (if i.gender = .masc then "au" else "e"),b ++ "ābhyām",b ++ "ābhyām"] := by
  rw [list_eq _ s i b .du hb hn,separated_rows _ _ h]
  simp only [Paradigm.forms,Paradigm.tails,Paradigm.endings,Nominal.table_agrees]
  cases i.gender <;> cases (Integration.Retroflex.nasalAfter b == 'R') <;> rfl

def indication := (localRule exactTimeSign).either (localRule exactDisregard)

-- coverage: 2.3.37 | indication_iff | The locative reading of the bearer requires the directed indication and survives when disregard adds another case.
-- coverage: 2.3.38 | indication_iff | The extra genitive reading requires a matching directed disregard edge to this very bearer.
theorem indication_iff (v : Indication) (n : Count) (c : Case) :
    indication.allows (canonical v n c) ↔
      ∃ a b, Indicates v a b ∧ (c = .loc ∨ (c = .gen ∧ (b,v.target) ∈ v.disregards)) := by
  simp only [indication, Test.either, localRule, timeSignSpec,disregardSpec,reads_iff]
  constructor
  · rintro (⟨⟨a,b,h⟩,k⟩ | ⟨⟨a,b,h,e⟩,k|k⟩)
    · exact ⟨a,b,h,.inl k⟩
    · exact ⟨a,b,h,.inr ⟨k,e⟩⟩
    · exact ⟨a,b,h,.inl k⟩
  · rintro ⟨a,b,h,k|⟨k,e⟩⟩
    · exact .inl ⟨⟨a,b,h⟩,k⟩
    · exact .inr ⟨⟨a,b,h,e⟩,.inl k⟩

end Panini.Whole.Alternatives
