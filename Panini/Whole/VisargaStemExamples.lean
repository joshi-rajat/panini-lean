import Panini.Whole.VisargaStemGender

/-!
# Recovering lexical visarga through a complete proximity phrase

The gender alternatives represent the open spelling interface.
A dictionary may reject one of them.
-/

namespace Panini.Whole.VisargaStem.Proximity
open Batch
open B063 (Count)
open Near (Input Manner Mode)
open Nouns (Entry)

theorem alternatives {i : Input} {m : Manner} {b z v s g n} (j : 'ḥ' ∈ String.data s)
    (a : (v,.ordinary s g,n) ∈ parse i m b z) (u : Mode) (e : Entry) (r : Count) :
    (u,e,r) ∈ parse i m b z ↔ u = v ∧ r = n ∧
      ∃ k, e = .ordinary s k ∧ (n = .sg ∨ k = g) := by
  obtain ⟨w,h,l,t,d,f,y⟩ := (recover ..).mp a
  have p := fixed (g := g) (n := n) (w := w) j y e r
  rw [recover]
  constructor
  · rintro ⟨w',h',_,_,_,_,q⟩
    have k := ((Near.splits ..).mpr h').symm.trans ((Near.splits ..).mpr h)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj k)
    exact ⟨rfl,p.mp q⟩
  · rintro ⟨rfl,q⟩
    exact ⟨w,h,l,t,d,f,p.mpr q⟩

open Near.Examples (temporal)

def pain (k : Nat) : Near.Context :=
  ⟨temporal,{},true,.ordinary "duḥkha" .neuter,k⟩

theorem example_forms :
    (grammar true).outputs (pain 1) = ["upariupariduḥkham","uparyupariduḥkham"] ∧
    (grammar false).outputs (pain 2) = ["upariupariduḥkhe","uparyupariduḥkhe"] ∧
    (grammar true).outputs (pain 50) = ["upariupariduḥkhāni","uparyupariduḥkhāni"] ∧
    (grammar false).outputs (pain 0) = [] ∧
    (grammar true).outputs {pain 1 with supplement := false} = [] ∧
    (grammar false).outputs {pain 1 with noun := .ordinary "duḥgha" .neuter} = [] := by
  decide +kernel

theorem example_readings :
    (identify "duḥkham").length = 3 ∧
    parse temporal {} true "uparyupariduḥkham" =
      [(.upGlide,.ordinary "duḥkha" .masc,.sg),(.upGlide,.ordinary "duḥkha" .neuter,.sg)] ∧
    parse temporal {} true "uparyupariduḥkhe" =
      [(.upGlide,.ordinary "duḥkha" .neuter,.du)] ∧
    parse temporal {} true "uparyupariduḥkhāni" =
      [(.upGlide,.ordinary "duḥkha" .neuter,.pl)] := by
  decide +kernel

end Panini.Whole.VisargaStem.Proximity
