import Panini.ElevenOrder
import Panini.Derivation.TwelveLayout
import Panini.Derivation.TwelveLower

/-!
# Exact cost of twelve cuts

At length 48 or less, Orientation.dichotomy supplies four representatives
with unique occurrences. Two independent arguments rule out the two
orders. The existing 49-position word checks the other direction.
-/

namespace Panini.TwelveMinimum
open Derivation Tradeoff
variable {xs : List Sound} {ms : List Nat}

-- coverage: 1.1.71 | lower | Within the 41 literal sound sets, allowing at most twelve cuts forces 49 or more sound occurrences.
-- connects: Panini.Derivation.TwelveLayout | Panini.Derivation.TwelveLower | lower | Both possible orientations exclude a competitor with only 48 positions, under arbitrary reassignment of starts and ends.
theorem lower (ok : Represents xs ms) (few : ms.length ≤ 12) : 49 ≤ xs.length := by
  by_cases h : xs.length ≤ 48
  · obtain ⟨_,_,_,_,hv,hm,hj,hk,sv,sm,sj,sk,⟨a,b,c⟩ | ⟨a,b,c⟩⟩ :=
      Orientation.dichotomy ok.realizes (by omega)
    · exact False.elim (TwelveLayout.forward ok h few hv hm hj hk sv sm sj sk a b c)
    · exact False.elim (TwelveLower.reverse ok h few hv hm hj hk sv sm sj sk a b c)
  · omega

-- coverage: 1.1.71 | exact_minimum | The checked 49-sound 12-cut witness and matching universal lower bound for the 41 target sets.
-- connects: Panini.Tradeoff | Panini.Orientation | exact_minimum | Match a concrete word to the universal lower bound obtained by splitting on the orientation.
theorem exact_minimum :
    Represents twelveSounds twelveEnds ∧ twelveEnds.length = 12 ∧
    twelveSounds.length = 49 ∧
    ∀ xs ms, Represents xs ms → ms.length ≤ 12 → 49 ≤ xs.length :=
  ⟨twelve_represents, twelve_sizes.1, twelve_sizes.2.2, fun _ _ => lower⟩

-- connects: Panini.ElevenOrder | Panini.Derivation.TwelveLower | eleven | The reverse cost bound and the stronger forward argument improve the unconditional result when a further cut is removed.
theorem eleven (ok : Represents xs ms) (few : ms.length ≤ 11) : 54 ≤ xs.length := by
  by_cases h : xs.length ≤ 53
  · obtain ⟨_,_,_,_,hv,hm,hj,hk,sv,sm,sj,sk,⟨a,b,c⟩ | ⟨a,b,c⟩⟩ :=
      ElevenOrder.dichotomy ok few (by omega)
    · exact False.elim (TwelveLayout.forward_eleven_impossible ok few hv hm hj hk sv sm sj sk a b c)
    · exact False.elim (TwelveLower.reverse_eleven ok h few hv hm hj hk sv sm sj sk a b c)
  · omega

end Panini.TwelveMinimum
