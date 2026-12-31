import Panini.Whole.CarrierReader
import Panini.Whole.LooseReplay

/-!
# A shared finite verb with an unbounded list of earlier actions

One subject and one person, number, tense and voice assignment. The
kṛ compound and *each* intervening action must fit that assignment.
The list records utterance order. No relative temporal order between
sibling modifiers is imposed. Keep word breaks after the subject and
the kṛ form. The rest uses the continuous spelling checked by Bhuj.

The language is a controlled test of composition. No claim of
idiomatic usage or external sandhi across either break is made.
-/

namespace Panini.Whole.Trip
open Bhuj (Block Choice)
open Lyap (Suffix)
open Gomati (Item)

structure Request where
  lead : Carrier.Input
  blocks : List Block

def onward (x : Request) : Bhuj.Scene := ⟨x.lead.last,x.blocks⟩

abbrev Trace := Suffix × List Choice

def tag : Suffix → String
  | .lyap => "prakṛtya"
  | .ktva => "prakṛtvā"

def start (n : String) (k : Suffix) := n ++ " " ++ tag k ++ " "

def join (a : Carrier.Trace × String) (b : List Choice × String) : Trace × String :=
  ((a.1.1,b.1),start a.1.2.1 a.1.1 ++ b.2)

def run (x : Request) :=
  (Carrier.run x.lead).flatMap fun a => (Bhuj.run (onward x)).map (join a)

def Eligible (x : Request) :=
  Carrier.Eligible x.lead ∧ Bhuj.Accepts x.lead.last x.blocks

def Derives (x : Request) (t : Trace) (w : String) :=
  Carrier.Eligible x.lead ∧ Carrier.Allowed x.lead t.1 ∧
    ∃ rest, Bhuj.Derives x.lead.last x.blocks t.2 rest ∧
      w = start x.lead.owner.item.expected t.1 ++ rest

-- connects: Panini.Whole.CarrierClause | Panini.Whole.BhujGrammar | exact | A single finite occurrence governs the subject, the compound and all intervening actions.
theorem exact (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  rcases t with ⟨k,cs⟩
  simp only [run,List.mem_flatMap,List.mem_map,Prod.exists,Carrier.exact,Bhuj.exact,
    Carrier.Derives,onward,join,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,_,⟨e,a,rfl,rfl,rfl⟩,_,rest,g,⟨rfl,rfl⟩,rfl⟩
    exact ⟨e,a,rest,g,rfl⟩
  · rintro ⟨e,a,rest,g,d⟩
    exact ⟨k,_,_,_,⟨e,a,rfl,rfl,rfl⟩,cs,rest,g,⟨rfl,rfl⟩,d.symm⟩

def grammar : Pass Request Trace String where
  accepts := Eligible
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · rintro ⟨h,b⟩
      obtain ⟨cs,w,g⟩ := (Bhuj.grammar.progress (onward x)).mp b
      exact ⟨(.lyap,cs),_,h,.inl rfl,w,g,rfl⟩
    · rintro ⟨t,w,h,_,r,g,_⟩
      exact ⟨h,(Bhuj.grammar.progress (onward x)).mpr ⟨_,_,g⟩⟩

theorem surface (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Carrier.Eligible x.lead ∧
      ∃ k rest, Carrier.Allowed x.lead k ∧ rest ∈ Bhuj.grammar.outputs (onward x) ∧
        w = start x.lead.owner.item.expected k ++ rest := by
  rw [Pass.realizes]
  simp only [Bhuj.outputs,onward]
  constructor
  · rintro ⟨⟨k,cs⟩,h,a,r,g,b⟩
    exact ⟨h,k,r,a,⟨cs,g⟩,b⟩
  · rintro ⟨h,k,r,a,⟨cs,g⟩,b⟩
    exact ⟨(k,cs),h,a,r,g,b⟩

theorem bare (x : Carrier.Input) (w : String) :
    w ∈ grammar.outputs ⟨x,[]⟩ ↔ w ∈ Carrier.grammar.outputs x := by
  rw [surface,Carrier.surface]
  refine and_congr_right fun h => ?_
  have g : Bhuj.Going x.last := h.2.2.2.2.2.2.2.2
  have f (s : String) : s ∈ Bhuj.grammar.outputs (onward ⟨x,[]⟩) ↔ s = "vrajati" := by
    rw [Bhuj.outputs]
    constructor
    · rintro ⟨cs,p⟩
      obtain ⟨a,t⟩ := (Bhuj.normal ..).mp p
      cases cs with
      | nil => exact t
      | cons => contradiction
    · rintro rfl
      exact ⟨[],(Bhuj.normal ..).mpr ⟨g,rfl⟩⟩
  have z (k : Suffix) : start x.owner.item.expected k ++ "vrajati" =
      Carrier.text x.owner.item.expected (Carrier.phrase k) := by
    cases k <;> simp [start,tag,Carrier.text,Carrier.phrase,String.append_assoc]
  simp only [f]
  constructor
  · rintro ⟨k,_,a,rfl,b⟩
    exact ⟨k,a,b.trans (z k)⟩
  · rintro ⟨k,a,b⟩
    exact ⟨k,_,a,rfl,b.trans (z k).symm⟩

end Panini.Whole.Trip
