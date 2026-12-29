import Panini.Batch.B049
import Panini.Batch.B050
import Panini.Batch.B051
import Panini.Grammar.Phonemes

/-!
# How long is the vowel when we select a suffix?

Compare three independently written accounts of the action suffixes.
We check the default before individual lexical rules, then two exceptions.
The ordinary agent of sṛ, the enduring agent and the action itself are
distinct questions. The measurement example in the Kāśikā on 3.3.20
uses kṝ 'scatter', distinct from kṛ. Here the two preverbs ud and ni
with kṝ are restricted to scattering with and without the grain reading.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.20.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.27.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm
-/
namespace Panini.Derivation.VowelQuantity
open Batch Grammar

def asBase : B049.Nominal → B051.Base
  | .ghan => .ghan
  | .ac => .ac
  | .ap => .ap

def rime : B049.Ending → B051.Rime
  | .consonant => .medialA "" -- only tests the default, not a claim about phonemes
  | .shortI => .i
  | .shortR => .shortR
  | .longR => .longR
  | .u => .u

-- coverage: 3.3.56 | defaults | At the length-sensitive default step before exceptions, every represented i-final agrees with ac.
-- coverage: 3.3.57 | defaults | Short ṛ has the ordinary default. Long ṝ and u have ap. Verify the distinction on every root in the earlier selection fragment.
-- connects: Panini.Batch.B049 | Panini.Batch.B051 | defaults | The first module's background agrees with the second's rule by ending for all sixteen roots.
theorem defaults (r : B049.Root) :
    asBase (B049.background r) = B051.byEnding (rime (B049.ending r)) := by
  cases r <;> rfl

-- coverage: 3.3.17 | contrast | The enduring agent and the action of sṛ coincide in suffix, while ordinary agents are outside the restricted license.
-- coverage: 3.3.20 | contrast | Any modeled measurement overrides the competing ap for long-vowel kṝ. There is no such change from the default ghañ of short-vowel sṛ.
-- connects: Panini.Batch.B049 | Panini.Batch.B051 | contrast | The rime of kṛ 'do' also selects the short-vowel default, distinct from the measurement example's kṝ.
theorem contrast (a : B049.Amount) (n : Bool) (q : B049.Quality) :
    (B049.nominal ⟨.sr,none⟩ (.participant .agent n q) none =
      B049.nominal ⟨.sr,none⟩ .action none ↔ q = .enduring) ∧
    B049.actionSuffix ⟨.sr,none⟩ (some a) = B049.background .sr ∧
    B049.actionSuffix ⟨.krrScatter,none⟩ (some a) = .ghan ∧
    B049.background .krrScatter = .ap ∧
    B051.byEnding (B051.shape .kr).2 = asBase (B049.background .sr) ∧
    B051.byEnding (B051.shape .kr).2 ≠ asBase (B049.background .krrScatter) := by
  rw [(B049.enduring_sr none q n).2,(B049.enduring_sr none q n).1]
  exact ⟨Iff.rfl,rfl,rfl,rfl,rfl,by decide⟩

inductive Shared where
  | ci | ru | yu | dru
  deriving DecidableEq, Repr

def first : Shared → B049.Root
  | .ci => .ci | .ru => .ru | .yu => .yu | .dru => .dru

def second : Shared → B051.Root
  | .ci => .ci | .ru => .ru | .yu => .yu | .dru => .dru

def pre : Option B049.Preverb → B051.Preverb
  | none => .bare
  | some .sam => .sam | some .upa => .upa | some .adhi => .other
  | some .ni => .ni | some .pra => .pra

-- coverage: 3.3.22 | mismatch | For ru, every preverb choice in the earlier module gives the same prefix-sensitive result as the later module.
-- coverage: 3.3.23 | mismatch | The sam exception for yu and dru is retained by the later selector.
-- coverage: 3.3.27 | mismatch | Pra with dru is the sole discrepancy between the two stages on the four shared roots and six prefix settings. No measurement, pervasion or other specialization is supplied.
-- connects: Panini.Batch.B049 | Panini.Batch.B051 | mismatch | Locate the sole difference caused by stopping before the intervening pra rule.
theorem mismatch (x : Shared) (p : Option B049.Preverb) :
    asBase (B049.actionSuffix ⟨first x,p⟩ none) ≠ B051.prior (second x) (pre p) ↔
      x = .dru ∧ p = some .pra := by
  cases p with
  | none => cases x <;> decide
  | some q => cases x <;> cases q <;> decide


def p50 : Option B049.Preverb → Option B050.Preverb
  | none => some .bare
  | some .sam => some .sam | some .upa => some .upa
  | some .adhi => none | some .ni => some .ni | some .pra => some .pra

def repaired (x : Shared) (p : Option B049.Preverb) : B051.Base :=
  let available := if x = .dru then (p50 p).bind fun q =>
    B050.selectGhan q .dru .ordinary else none
  if available.isSome then .ghan else asBase (B049.actionSuffix ⟨first x,p⟩ none)

-- coverage: 3.3.27 | restored | Applying the intermediate ghañ license for dru reconciles every one of the 24 comparisons.
-- connects: Panini.Batch.B049 | Panini.Batch.B050 | restored | The additional license updates the earlier suffix rather than extending its list with a spurious option.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | restored | The updated choice agrees with the later selector before further sense-specific overrides.
theorem restored (x : Shared) (p : Option B049.Preverb) :
    repaired x p = B051.prior (second x) (pre p) := by
  cases p with
  | none => cases x <;> rfl
  | some q => cases x <;> cases q <;> rfl

theorem surface :
    (B050.stem .pra .dru .ordinary).bind Phonemes.slpToIAST? = some "pradrāva" ∧
    B051.render .dru (repaired .dru (some .pra)).affix = some "drāva" ∧
    B051.render .dru (repaired .dru none).affix = some "drava" := by decide +kernel

inductive Prefix where
  | ud | ni
  deriving DecidableEq, Repr

def Prefix.as50 : Prefix → B050.Preverb
  | .ud => .ud | .ni => .ni

def scatter (p : Prefix) (grain : Bool) (amount : Option B049.Amount) : String :=
  let f := B050.selectGhan p.as50 .scatter (if grain then .grain else .ordinary)
  let a := if f.isSome then B049.Nominal.ghan else B049.actionSuffix ⟨.krrScatter,none⟩ amount
  B050.join p.as50 (B050.beforeA (a == .ghan) (B050.spelling .scatter) ++ "a")

-- coverage: 3.3.30 | grain_or_measure | In the restricted comparison the long grade after ud or ni identifies grain only in the absence of a separate measure reading.
-- connects: Panini.Batch.B049 | Panini.Batch.B050 | grain_or_measure | Either the amount or the grain specialization overrides weak grade for the same long-ṝ root kṝ 'scatter'.
-- connects: Panini.Batch.B050 | Panini.Grammar.Phonemes | grain_or_measure | The four outputs from the SLP1 derivations read back in IAST.
theorem grain_or_measure (p : Prefix) (g : Bool) (a : Option B049.Amount) :
    Phonemes.slpToIAST? (scatter p g a) =
      some ((if p = .ud then "ut" else "ni") ++
        (if g || a.isSome then "kāra" else "kara")) ∧
    (scatter p g a = scatter p true none ↔ g = true ∨ a.isSome = true) := by
  cases a with
  | none => cases g <;> cases p <;> decide +kernel
  | some a => cases g <;> cases p <;>
      exact ⟨rfl,⟨fun _ => .inr rfl,fun _ => rfl⟩⟩

end Panini.Derivation.VowelQuantity
