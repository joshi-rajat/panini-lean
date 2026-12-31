import Panini.Whole.Arguments

/-!
# Pre-pause inflection

A noun inside a clause has a following word. Its case and boundary
resolution agree with the isolated word, but the final s or m has to be
available to the next rule. Retain the state instead of guessing the
earlier consonant from the spelling at pause.
-/

namespace Panini.Whole
open Batch Integration Grammar Nominal

abbrev PrefixHistory := Fin 21 × Affixed × Option Conflict.Rule

def prePause (split : Bool) : Pass Request PrefixHistory Tail :=
  attachment.chain (resolution split) (attach_safe split)

theorem pre_exact (split : Bool) (x : Request) (t : PrefixHistory) (s : Tail) :
    (t,s) ∈ (prePause split).run x ↔ Attached x t.1 t.2.1 ∧ Resolved t.2.1 t.2.2 s :=
  (prePause split).checked x t s

theorem pre_continuation (split : Bool) (x : Request) (t : PrefixHistory) (s : Tail) :
    (t,s) ∈ (prePause split).run x ↔
      ∃ f w, ((t.1,t.2.1,t.2.2,s,f),w) ∈ (grammar split).run x := by
  simp only [pre_exact,sound_complete, Licenses]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨f,w,h⟩ := (surface.progress s).mp trivial
    exact ⟨f,w,a,b,h⟩
  · rintro ⟨_,_,a,b,_⟩
    exact ⟨a,b⟩

theorem pre_eq (split : Bool) (x : Request) (b : String) (n : B063.Count)
    (hb : BaseOf x.stem b) (hn : Numbered x.count n) :
    (prePause split).outputs x = [⟨b,underlying x.gender x.cas n⟩] := by
  rw [prePause,Pass.outputs_chain]
  change ((produce x).toList.map Prod.snd).flatMap _ = _
  rw [selected,(parse_iff _ _).mpr hb,(column _ _).mpr hn]
  simp
  exact resolve_outputs split (attachAt x b n) rfl

namespace Construction
variable {I : Type} (p : Construction I)

abbrev Before := Paradigm.Cell × Request × PrefixHistory

def before (s : Bool) : Pass (Input I) Before Tail :=
  p.selection.chain (prePause s) (p.safe s)

theorem before_iff (split : Bool) (i : Input I) (t : Before) (s : Tail) :
    (t,s) ∈ (p.before split).run i ↔ p.Selects i t.1 t.2.1 ∧
      Attached t.2.1 t.2.2.1 t.2.2.2.1 ∧ Resolved t.2.2.2.1 t.2.2.2.2 s :=
  (p.before split).checked i t s

theorem before_outputs (split : Bool) (i : Input I) (b : String) (n : B063.Count)
    (hb : BaseOf i.stem b) (hn : Numbered i.count n) :
    (p.before split).outputs i = (p.rows i.context (Roles.nominalCount n)).map
      (fun c => ⟨b,underlying i.gender c n⟩) := by
  rw [before,Pass.outputs_chain]
  change ((p.select i).map Prod.snd).flatMap _ = _
  have h (c : B063.Case) : (prePause split).outputs (i.request c) =
      [⟨b,underlying i.gender c n⟩] := pre_eq _ _ _ _ hb hn
  simp [select,(parse_iff _ _).mpr hb,(column _ _).mpr hn,
    List.flatMap_map,Function.comp_def,h]
  induction (p.rows i.context (Roles.nominalCount n)) <;> simp_all

end Construction
end Panini.Whole
