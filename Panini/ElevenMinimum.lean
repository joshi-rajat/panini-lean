import Panini.Exceptional
import Panini.TwelveMinimum

/-!
# Eleven cuts require exactly 58 sounds

There is no shorter competitor. The proof allows arbitrary lists of
sounds and cuts. The only constraint is that each of the 41 literal
sets must be recoverable as an interval ending at one of the cuts.
-/

namespace Panini.ElevenMinimum
open Derivation Tradeoff

-- coverage: 1.1.71 | lower | Any encoding of the fixed sets with at most eleven cuts needs at least 58 sound positions, including repeats.
-- connects: Panini.Exceptional | Panini.Derivation.TwelveLower | lower | In the short regime all representatives exist and the reverse order incurs at least sixteen repeat positions.
-- connects: Panini.Derivation.TwelveLayout | Panini.Derivation.ThirdH | lower | The forward order contradicts cut sharing. The other order forces three h positions and four repeated glides.
theorem lower {xs ms} (ok : Represents xs ms) (few : ms.length ≤ 11) : 58 ≤ xs.length := by
  by_cases short : xs.length ≤ 57
  · obtain ⟨_,_,_,_,hv,hm,hj,hk,sv,sm,sj,sk,⟨a,b,c⟩ | ⟨a,b,c⟩⟩ :=
      Exceptional.dichotomy ok few short
    · exact False.elim (TwelveLayout.forward_eleven_impossible ok few hv hm hj hk sv sm sj sk a b c)
    · have glides := ThirdH.reverse_glides ok few hv hm hj hk sv sm sj sk a b c
      have third := ThirdH.reverse_three ok few hv hm hj hk sv sm sj sk a b c
      exact False.elim (TwelveLower.reverse_eleven_full ok short few hv hm hj hk sv sm sj sk a b c glides third)
  · omega

-- coverage: 1.1.71 | exact_minimum | The 58-position eleven-cut list attains the minimum even when cuts can be reassigned arbitrarily.
-- connects: Panini.Tradeoff | Panini.Exceptional | exact_minimum | Pair a verified 58-sound construction with the exclusion of every shorter word.
theorem exact_minimum :
    Represents elevenSounds elevenEnds ∧ elevenEnds.length = 11 ∧
    elevenSounds.length = 58 ∧
    ∀ xs ms, Represents xs ms → ms.length ≤ 11 → 58 ≤ xs.length :=
  ⟨eleven_represents, eleven_sizes.1, eleven_sizes.2.2, fun _ _ => lower⟩

end Panini.ElevenMinimum
