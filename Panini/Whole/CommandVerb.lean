import Panini.Whole.MarkerEffect
import Panini.Certified.Sandhi
import Panini.Certified.CaseOptions
import Panini.Grammar.Phonemes

/-!
# Three ordinary imperatives from supplied stem stages

Begin with brū and iṣya at the ending boundary, the latter already
including the class suffix. Keep preverbs outside that boundary.
These three unaccented tests exclude special call intonation, metrical
marking alternatives and other replacements of sip.
-/

namespace Panini.Whole.Directive
open Batch Grammar Certified
open StemElisions (Slot)

inductive Verb where
  | say | repeatAfter | send
  deriving DecidableEq, Repr

def root : Verb → CaseOptions.OrderRoot
  | .say | .repeatAfter => .bru
  | .send => .isDivadi

def preverbs : Verb → List String
  | .say => []
  | .repeatAfter => ["anu"]
  | .send => ["pra"]

def site : Verb → Site
  | .say | .repeatAfter => ⟨.other,"br".data,'U',.root⟩
  | .send => ⟨.other,"izy".data,'a',.otherAffix⟩

def target : Verb → String
  | .say => "brūhi"
  | .repeatAfter => "anubrūhi"
  | .send => "preṣya"

def finalSlot : Verb → Slot
  | .say | .repeatAfter => retained
  | .send => .luk

def sounds : Slot → List Char
  | .luk => []
  | .visible xs => xs

open Sandhi in
def contact : Window := ⟨basic .a,basic .i,true,[basic .e]⟩

def join (v : Verb) (z : Slot) : Option String := do
  let main := current (site v) ++ sounds z
  let letters ← match preverbs v,main with
    | [],_ => some main
    | ["anu"],'b' :: _ => some ("anu".data ++ main)
    | ["pra"],'i' :: rest =>
        if Sandhi.basicGuna contact then some (['p','r','e'] ++ rest) else none
    | _,_ => none
  Phonemes.slpToIAST? ⟨letters⟩

theorem guna : Sandhi.Guna contact := (Sandhi.exactGuna.iff_spec _).mp rfl

theorem joined (v : Verb) : join v (finalSlot v) = some (target v) := by
  have e := (Sandhi.exactGuna.iff_spec _).mpr guna
  cases v
  · rfl
  · rfl
  · simp only [join,preverbs,finalSlot,current,site,sounds]
    change ((if Sandhi.basicGuna contact then some "prezya".data else none).bind
      fun letters => Phonemes.slpToIAST? ⟨letters⟩) = _
    rw [if_pos e]
    rfl

abbrev Trace := B062.Imperative × Slot

def verbs (first : Bool) (i : Speech) (v : Verb) :=
  if i.metrical then [] else
    (run first (site v) i).flatMap fun p =>
      (join v p.2).toList.map (p,·)

def Eligible (i : Speech) := i.metrical = false ∧ Addresses i

theorem resolved (first : Bool) (i : Speech) (v : Verb) (a : Eligible i) :
    run first (site v) i = [(hi false,finalSlot v)] := by
  rw [run,list_forms a.2,a.1]
  cases v <;> cases first <;> rfl

theorem spells (first : Bool) (i : Speech) (v : Verb) (a : Eligible i) :
    verbs first i v = [((hi false,finalSlot v),target v)] := by
  simp [verbs,a.1,resolved first i v a,joined]

-- connects: Panini.Whole.HiChoice | Panini.Certified.Sandhi | spells_iff | From a directive and counted addressee to three ordinary endings and the prefix junction, with the same result in both orders.
theorem spells_iff (first : Bool) (i : Speech) (v : Verb) (p : Trace) (w : String) :
    (p,w) ∈ verbs first i v ↔ Eligible i ∧ p = (hi false,finalSlot v) ∧ w = target v := by
  by_cases a : Eligible i
  · simp [spells first i v a,a]
  · cases e : i.metrical
    · have h : run first (site v) i = [] := by
        apply Classical.byContradiction
        intro m
        exact a ⟨e,(productive ..).mp m⟩
      simp [verbs,e,h,a]
    · simp [verbs,e,a]

end Panini.Whole.Directive
