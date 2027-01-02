import Panini.Whole.DeclRoster
import Panini.Whole.DeclStateRank

/-!
# Counting and selecting analyses with unknown controller and references

Read the common verb and adverb once. Each candidate controller has
its own local scanner and a block of readings in DeclRoster.all.
Skip blocks by exact state counts. Only the selected block needs
DeclStateRank's decoding pass. Counts and decoding use the same scanner,
participant plan and initial state. Neither operation builds the list
of complete readings.

The distinctness claim concerns a controller identity and an ordered
list of identity/tag pairs. Multiple participants sharing a name may
still yield several analyses of the same printed word.
-/

namespace Panini.Whole.DeclRosterRank

open Batch
open B063 (Count)
open DeclRoster

def empty : Nat × (Nat → Option Analysis) := (0,fun _ => none)

/-- One width and a deferred decoder per controller. -/
def blockWith (r : Context) (h : Option DeclListen.Header) (a : Nat)
    (check : DeclState.Machine Pick DeclLexicon.Need) :
    Nat × (Nat → Option Analysis) :=
  match h with
  | none => empty
  | some (u,q,e,m) =>
    if u ≠ "" ∧ DeclIntent.guard (request r a []) q e m = true then
      let localScan := scan r a m
      (DeclState.count localScan check initial true u.data,fun i =>
        (DeclStateRank.unrank localScan check initial true u.data i).map (a,·))
    else empty

private def block (r : Context) (h : Option DeclListen.Header) (a : Nat) :=
  blockWith r h a (machine r.plan)

private theorem block_eq (r : Context) (w : String) (a : Nat) :
    (block r (DeclListen.header w) a).1 = ((read r a w).map (a,·)).length ∧
    ∀ i, (block r (DeclListen.header w) a).2 i = ((read r a w).map (a,·))[i]? := by
  unfold DeclRoster.read ready DeclIntent.ready
  cases DeclListen.header w with
  | none => simp [block,blockWith,empty]
  | some h =>
    rcases h with ⟨u,q,e,m⟩
    simp only [block,blockWith,Option.toList_some,List.flatMap_singleton,Option.any_some]
    split
    · simp [DeclState.exact,DeclStateRank.exact]
    · simp [empty]

def count (r : Context) (w : String) :=
  let b := block r (DeclListen.header w)
  ((actors r).map fun a => (b a).1).sum

def get (r : Context) (w : String) (i : Nat) :=
  DeclChartCount.seek (block r (DeclListen.header w)) (actors r) i

theorem exact (r : Context) (w : String) : count r w = (all r w).length := by
  rw [all,List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => (block_eq r w a).1)

-- connects: Panini.Whole.DeclRoster | Panini.Whole.DeclStateRank | at_index | Rank within one controller after skipping whole controller blocks in the same order as the roster reader.
theorem at_index (r : Context) (w : String) (i : Nat) :
    get r w i = (all r w)[i]? :=
  DeclChartCount.seek_eq _ _ _ _ (fun a _ => (block_eq r w a).1)
    (fun a _ => (block_eq r w a).2)

private theorem erase {r : Context} {a : Nat} {m : Count} {first : Bool}
    {w : String} {x : Pick} (h : x ∈ scan r a m first w) :
    x.2 ∈ DeclChunk.read m first w := by
  obtain ⟨z,hz,k⟩ := List.mem_flatMap.mp ((Unknown.mem_unique ..).mp h)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
  exact hz

private theorem routes (r : Context) (a : Nat) (w : String) : (read r a w).Nodup := by
  unfold DeclRoster.read
  cases DeclListen.header w with
  | none => simp
  | some h =>
    simp only [Option.toList_some,List.flatMap_singleton]
    split
    · apply List.Pairwise.filter
      apply DeclChartUnique.unique
      · intro first u
        exact Unknown.nodup _
      · intro first p q x hp hq
        exact DeclListen.exclusive _ _ _ _ x.2 (erase hp) (erase hq)
    · exact List.nodup_nil

theorem distinct (r : Context) (w : String) : (all r w).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact List.pairwise_map.mpr ((routes r a w).imp fun ne e => ne (Prod.mk.inj e).2)
  · have nd : (actors r).Nodup := Unknown.nodup _
    refine nd.imp ?_
    intro a b ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj e).1

/-- Two controllers bear the same name. Repeating the first ID in the
roster does not give it a second analysis. Unknown.unique keeps the
last occurrence, so the second controller comes first. -/
def shared : Context where
  facts := {participants := [1,2,1]}
  pop := fun _ => 1
  names := fun _ => [.ordinary "rāma" .masc]
  adverb := VowelScene.plain .place
  time := ⟨7,4,2,⟨4,some 3⟩,[]⟩
  plan := .free

example :
    count shared "rāmotrapaśyati" = 2 ∧
    get shared "rāmotrapaśyati" 0 = some (2,[(2,⟨"rām",.masc,.agent,.sg⟩)]) ∧
    get shared "rāmotrapaśyati" 1 = some (1,[(1,⟨"rām",.masc,.agent,.sg⟩)]) ∧
    get shared "rāmotrapaśyati" 2 = none ∧
    count shared "rāmotrapaśyanti" = 0 := by
  simp only [exact,at_index]
  decide +kernel


end Panini.Whole.DeclRosterRank
