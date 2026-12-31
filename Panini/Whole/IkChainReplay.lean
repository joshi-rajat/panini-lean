import Panini.Whole.IkChainSearch

/-!
# Check a single supplied history

Reconstruct the input from the two contexts at each site, then check
the proposal and the winning output at that site alone. Scan for
other possible edits only at the end, to reject premature stops.
-/

namespace Panini.Whole.IkChain
open Batch.B126 (Form)

def check : Form → List Move → Form → Bool
  | w, [], u => w == u && (choices w).isEmpty
  | w, m :: ms, u =>
    w == m.source && offer? m.site.2.1 m.site.2.2.1 == some m.history &&
      check m.target ms u

theorem check_iff (w : Form) (ms : List Move) (u : Form) :
    check w ms u = true ↔ Derivation w ms u := by
  induction ms generalizing w with
  | nil =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,stopped]
    constructor
    · rintro ⟨rfl,a⟩
      exact .done a
    · intro h
      cases h with
      | done a => exact ⟨rfl,a⟩
  | cons m ms ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,offer_iff,ih]
    constructor
    · exact fun h => .more h.1 h.2
    · intro h
      cases h with
      | more a b => exact ⟨a,b⟩

-- connects: Panini.Whole.IkChainSearch | Panini.Whole.IkChainSites | check_search | A single proposed schedule passes exactly when exhaustive search includes that schedule and output.
theorem check_search (w : Form) (ms : List Move) (u : Form) :
    check w ms u = true ↔ (ms,u) ∈ search w := by
  rw [check_iff,sound_complete]

end Panini.Whole.IkChain
