import Panini.Whole.IkChainSearch

/-!
# Can a glide always wait?

We work with the two substitutions and local retiming of IkChain.
A transition here forgets the full proposal but retains its cause,
source and target. The classification into phases concerns completed
outputs. It does not license a previously unavailable contact.
-/
namespace Panini.Whole.IkPhases
open Batch.B126 TimedIk

def Edit (k : Cause) (w u : Form) :=
  ∃ m, IkChain.Step w m ∧ m.history.cause = k ∧ m.target = u

abbrev Contract := Edit .length
abbrev Glide := Edit .glide

inductive Steps (k : Cause) : Form → Form → Prop where
  | nil (w) : Steps k w w
  | cons {x y z} : Edit k x y → Steps k y z → Steps k x z

def Phased (w u : Form) :=
  ∃ v, Steps .length w v ∧ Steps .glide v u ∧ IkChain.Final u

/-- A block of edits of one kind can be attached to any finishing
history from its endpoint. The returned history records all decisions. -/
theorem prefix_steps {k w v u} (e : Steps k w v)
    (h : ∃ ms, IkChain.Derivation v ms u) : ∃ ms, IkChain.Derivation w ms u := by
  induction e with
  | nil => exact h
  | cons m _ ih =>
    obtain ⟨a,b,_,rfl⟩ := m
    obtain ⟨ms,t⟩ := ih h
    exact ⟨a :: ms,.more b t⟩

theorem sound {w u} (h : Phased w u) : ∃ ms, (ms,u) ∈ IkChain.search w := by
  obtain ⟨v,c,g,f⟩ := h
  obtain ⟨ms,d⟩ := prefix_steps c (prefix_steps g ⟨[],.done f⟩)
  exact ⟨ms,(IkChain.sound_complete ..).mpr d⟩

def Interchange := ∀ {x y z}, Glide x y → Contract y z →
  ∃ t, Contract x t ∧ Glide t z

theorem postpone (swap : Interchange) {x y z} (g : Glide x y) (c : Steps .length y z) :
    ∃ t, Steps .length x t ∧ Glide t z := by
  induction c generalizing x with
  | nil => exact ⟨_,.nil _,g⟩
  | cons a _ ih =>
    obtain ⟨v,b,d⟩ := swap g a
    obtain ⟨u,h,j⟩ := ih d
    exact ⟨u,.cons b h,j⟩

/-- No choice of first site is assumed. A phase boundary need not
exhaust all lengthening offers, since a later glide can block one. -/
theorem arrange (swap : Interchange) {w ms u} (h : IkChain.Derivation w ms u) :
    Phased w u := by
  induction h with
  | done f => exact ⟨_,.nil _,.nil _,f⟩
  | @more w m ms u a _ ih =>
    obtain ⟨v,c,g,f⟩ := ih
    cases e : m.history.cause with
    | length => exact ⟨v,.cons ⟨m,a,e,rfl⟩ c,g,f⟩
    | glide =>
      obtain ⟨t,j,r⟩ := postpone swap ⟨m,a,e,rfl⟩ c
      exact ⟨t,j,.cons r g,f⟩

theorem phases (swap : Interchange) (w u : Form) :
    Phased w u ↔ ∃ ms, (ms,u) ∈ IkChain.search w :=
  ⟨sound,fun ⟨_,t⟩ => arrange swap ((IkChain.sound_complete ..).mp t)⟩

end Panini.Whole.IkPhases
