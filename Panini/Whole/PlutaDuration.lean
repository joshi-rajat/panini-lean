import Panini.Whole.PlutaAudible

/-!
# Duration of the protracted vowel

Interpret only prolonged nuclei in units of mātrās. Ordinary vowels
keep the quantity represented in their phone. The 1+2 components of
a protracted ai or au are internal timing, independent of the separate
replacement by two nuclei. The latter is blocked for distant calls.
-/

namespace Panini.Whole.Pluta
open Batch Certified Grammar.Phonemes
open B163 (Phone Stem)
open WordEndings (Nucleus Vocalic Line prolong)
open ConsonantChoice (AddressSource Protraction)
open WordEndings (Timed)

def radical : Vocalic → Sound
  | .a | .aa => .a | .i | .ii => .i | .u | .uu => .u
  | .r | .rr => .«ṛ» | .l => .«ḷ» | .e => .e | .o => .o | .ai => .ai | .au => .au

def time (n : Nucleus) : Timed :=
  match WordEndings.aiOrAu n.vowel with
  | some part => ⟨n.tone,[(.a,1),(part,2)]⟩
  | none => ⟨n.tone,[(n.vowel,3)]⟩

def clock (n : Nucleus) (t : Timed) :=
  n.pluta && Quantity.measure ⟨[radical n.vowel],2 * (t.components.map Prod.snd).sum,.pluta⟩ &&
    (WordEndings.weight ⟨n,t⟩ ||
      (n.vowel != .ai && n.vowel != .au && t == ⟨n.tone,[(n.vowel,3)]⟩))

theorem duration_iff (n : Nucleus) (t : Timed) :
    clock n t = true ↔ n.pluta = true ∧ t = time n := by
  have a : Quantity.single [radical n.vowel] :=
    ⟨_,rfl,by unfold Quantity.vowel; cases n.vowel <;> decide⟩
  simp only [clock,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    Quantity.exactMeasure.iff_spec,Quantity.measured,a,
    WordEndings.exactWeight.iff_spec,WordEndings.WeightSpec]
  cases h : n.vowel <;>
    simp [time,h,WordEndings.aiOrAu,B006.matras] <;>
    intro j k <;> subst t <;> simp_all

def timings (o : Line) := (o.filter (·.pluta)).map time

theorem located (o : Line) (t : Timed) :
    t ∈ timings o ↔ ∃ n ∈ o, clock n t = true := by
  simp [timings,duration_iff,and_assoc]
  exact ⟨fun ⟨n,j,k,e⟩ => ⟨n,j,k,e.symm⟩,fun ⟨n,j,k,e⟩ => ⟨n,j,k,e.symm⟩⟩

theorem three (n : Nucleus) :
    (time n).tone = n.tone ∧ ((time n).components.map Prod.snd).sum = 3 := by
  cases h : n.vowel <;> simp [time,h,WordEndings.aiOrAu]

theorem intact (n : Nucleus) (p : WordEndings.Split) (g : WordEndings.Glide)
    (h : p.input = n) (e : p.distantAddress = true) (j : g.origin = p) :
    WordEndings.broken p = false ∧ WordEndings.reconnect g = false := by
  simp [← Bool.not_eq_true,WordEndings.exactSplit.iff_spec,WordEndings.exactReconnect.iff_spec,
    WordEndings.ReconnectSpec,j,WordEndings.BrokenSpec,e,h]

def stamps (p : Pair) := timings (p.1 ++ p.2)

theorem timing {q : Request} {h : Trace} {o : Output} (m : (h,o) ∈ generate q) :
    (stamps o.2).length ≤ 1 ∧ (obligatory q → (stamps o.2).length = 1) ∧
    ∀ t ∈ stamps o.2, ∃ n ∈ o.2.1 ++ o.2.2,
      clock n t = true ∧ t.tone = n.tone ∧ (t.components.map Prod.snd).sum = 3 ∧
      ∀ (p : WordEndings.Split) (g : WordEndings.Glide), p.input = n →
        p.distantAddress = true → g.origin = p →
        WordEndings.broken p = false ∧ WordEndings.reconnect g = false := by
  have z : (stamps o.2).length = amount o.2 := by
    simp [stamps,timings,amount,prolonged,List.filter_append]
  obtain ⟨b,u,_⟩ := safe _ _ _ m
  rw [z]
  refine ⟨b,u,?_⟩
  intro t l
  obtain ⟨n,d,j⟩ := (located ..).mp l
  obtain ⟨_,rfl⟩ := (duration_iff ..).mp j
  exact ⟨n,d,j,(three n).1,(three n).2,intact n⟩

end Panini.Whole.Pluta
