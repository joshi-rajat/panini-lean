import Panini.Whole.Surface

/-!
# End-to-end nominal histories for two ordinary short-a paradigms

A derivation carries the case-number index, the actual affixed form,
the winning rule where there is a live competition, the pre-pause tail,
its chosen pause realization, and the result of scanning the stem.
One Boolean switches between the two site conventions of LiveBhis.
Neither that switch nor the enumerator occurs in the license relation.
-/

namespace Panini.Whole.Nominal
open Batch Integration

abbrev History := Fin 21 × Affixed × Option Conflict.Rule × Tail × String × Bool

def suffixes (split : Bool) := (resolution split).chain surface (resolution_safe split)

theorem ready (split : Bool) : attachment.Feeds (suffixes split) := attach_safe split

def grammar (split : Bool) : Pass Request History String :=
  attachment.chain (suffixes split) (ready split)

def Licenses (x : Request) (h : History) (word : String) :=
  Attached x h.1 h.2.1 ∧ Resolved h.2.1 h.2.2.1 h.2.2.2.1 ∧
  Finished h.2.2.2.1 h.2.2.2.2 word

theorem sound_complete (split : Bool) (x : Request) (h : History) (word : String) :
    (h,word) ∈ (grammar split).run x ↔ Licenses x h word :=
  (grammar split).checked x h word

theorem total_iff (split : Bool) (x : Request) :
    (grammar split).run x ≠ [] ↔ Domain x := ((grammar split).productive x).symm

theorem words (split : Bool) (x : Request) (w : String) :
    w ∈ (grammar split).outputs x ↔ ∃ h, Licenses x h w :=
  (grammar split).realizes x w

theorem resolve_outputs (split : Bool) (a : Affixed) (ha : a.suffix = B063.sup a.cas a.num) :
    (resolution split).outputs a = [⟨a.base, underlying a.gender a.cas a.num⟩] := by
  change (compute split a).map Prod.snd = _
  rw [computed, if_pos ha]
  rfl

theorem continuation (x : Request) (b : String) (n : B063.Count) (split : Bool) :
    (suffixes split).outputs (attachAt x b n) = Grammar.Paradigm.forms b x.gender x.cas n := by
  rw [suffixes, Pass.outputs_chain,resolve_outputs _ _ rfl]
  simp [attachAt, Pass.outputs, surface,spellings,edges_agree,scan,Grammar.Paradigm.forms,
    Grammar.Paradigm.tails,Grammar.Paradigm.endings,table_agrees,Function.comp_def]

-- connects: Panini.Whole.Pass | Panini.Grammar.Paradigm | agreement | All words agree in order and multiplicity, even when either the spelling or the count is rejected.
theorem agreement (split : Bool) (x : Request) :
    (grammar split).outputs x =
      (Grammar.Paradigm.derive? x.stem x.gender x.cas x.count).getD [] := by
  rw [grammar,Pass.outputs_chain]
  change ((produce x).toList.map Prod.snd).flatMap _ = _
  rw [selected]
  cases hb : Retroflex.base? x.stem <;> cases hn : NumberCase.number? x.count <;>
    simp [Grammar.Paradigm.derive?,hb,hn,continuation]

theorem inverse (x : Request) (word : String) :
    (∃ h, Licenses x h word) ↔ ∃ n, Numbered x.count n ∧
      (x.cas,n) ∈ Grammar.Paradigm.analyze x.stem x.gender word := by
  rw [← words false,agreement]
  simp only [← column, ← Grammar.Paradigm.derive_inverse_iff]
  cases Grammar.Paradigm.derive? x.stem x.gender x.cas x.count <;> simp

theorem multiplicity (split : Bool) (x : Request) (b : String) (n : B063.Count)
    (hb : BaseOf x.stem b) (hn : Numbered x.count n) :
    ((grammar split).run x).length = if x.cas = .abl ∧ n = .sg then 2 else 1 := by
  rw [← List.length_map (f := Prod.snd), ← Pass.outputs, agreement]
  simp [Grammar.Paradigm.derive?, (parse_iff _ _).mpr hb, (column _ _).mpr hn,
    Grammar.Paradigm.alternatives]

/-- Changing site granularity preserves even the histories, with the
same order and multiplicities. This keeps the priority criteria fixed. -/
theorem same_histories (x : Request) : (grammar true).run x = (grammar false).run x := by
  simp only [grammar,suffixes,Pass.chain,resolution,computed]


/-- Different histories of the same request actually differ in their
final word. This need not hold if the case is also inferred. -/
theorem distinct (split : Bool) (x : Request) : ((grammar split).outputs x).Nodup := by
  rw [agreement]
  unfold Grammar.Paradigm.derive?
  cases hb : Retroflex.base? x.stem with
  | none => simp
  | some b =>
    cases hn : NumberCase.number? x.count with
    | none => simp
    | some n =>
      change (Grammar.Paradigm.forms b x.gender x.cas n).Nodup
      by_cases two : x.cas = .abl ∧ n = .sg
      · rw [two.1, two.2, Grammar.Paradigm.forms,Grammar.Paradigm.tails,
          (Grammar.Paradigm.ablative_pause _).2.2]
        have ne : b ++ "āt" ≠ b ++ "ād" := by
          intro h
          have hd := congrArg String.data h
          simp only [String.data_append] at hd
          exact (by decide : "āt".data ≠ "ād".data) (List.append_inj_right hd rfl)
        cases (Retroflex.nasalAfter b == 'R') <;>
          change [b ++ "āt",b ++ "ād"].Nodup <;> simp [ne]
      · have short := Grammar.Paradigm.alternatives b x.gender x.cas n
        rw [if_neg two] at short
        obtain ⟨a,h⟩ := List.length_eq_one_iff.mp short
        rw [h]
        simp

/-- The caller may submit a complete derivation, including intermediate
states. Passing the final spelling alone cannot validate it. -/
def check (x : Request) (h : History) (w : String) : Bool :=
  decide ((h,w) ∈ (grammar false).run x)

theorem check_iff (x : Request) (h : History) (w : String) :
    check x h w = true ↔ Licenses x h w := by
  rw [check,decide_eq_true_eq,sound_complete]

theorem controls :
    (grammar false).outputs ⟨"rāma",.masc,.abl,1⟩ = ["rāmāt","rāmād"] ∧
    (grammar true).outputs ⟨"rāma",.masc,.instr,1⟩ = ["rāmeṇa"] ∧
    (grammar false).outputs ⟨"rāma",.masc,.acc,10⟩ = ["rāmān"] ∧
    (grammar true).outputs ⟨"mantra",.masc,.loc,42⟩ = ["mantreṣu"] ∧
    (grammar false).outputs ⟨"phala",.neuter,.nom,2⟩ = ["phale"] ∧
    (grammar true).outputs ⟨"phala",.neuter,.nom,0⟩ = [] ∧
    (grammar false).outputs ⟨"hari",.masc,.nom,1⟩ = [] := by decide +kernel

def witness (i : Fin 21) (r : Conflict.Rule) (s : String) : History :=
  (i,⟨"phal",.neuter,.instr,.pl,"bhis"⟩,some r,⟨"phal",s⟩,"aiḥ",false)

theorem forged_histories :
    let x : Request := ⟨"phala",.neuter,.instr,4⟩
    check x (witness 8 .replace "ais") "phalaiḥ" = true ∧
    check x (witness 7 .replace "ais") "phalaiḥ" = false ∧
    check x (witness 8 .raise "ais") "phalaiḥ" = false ∧
    check x (witness 8 .replace "ebhis") "phalaiḥ" = false ∧
    check x (witness 8 .replace "ais") "phalebhiḥ" = false := by decide +kernel

end Panini.Whole.Nominal
