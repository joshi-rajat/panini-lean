import Panini.RuleExact
import Panini.Batch.B123

/-!
# Observed length in a repeated syllable, 6.1.7

The Kāśikā and Nyāsa understand ādi as a type, not a starting
point in the Dhātupāṭha. The point is to sanction a lengthening
found in the Vedic text without an ordinary prescription. It is
not a license to put a long vowel into every copy of tuj.

We take as input the ordinary short copy after its reduction, its
flanking sounds, the root and the suffix. The source gives Vedic
utterances with independently analysed root and suffix at the locus.
The other, separate input lists ordinary realizations in that same
environment, before any use of 6.1.7. The compared texts are normalized
to the same phonological boundary and abstract away accent. If a
regular derivation already accounts for the long copy we do not give
this special sanction. A list need not lack short alternatives.
The theorem is conditional on the analyses and on complete evidence
at the site. It makes no claim to enumerate Vedic attestations.
-/

namespace Panini.Certified.ObservedLength
open Batch.B123

structure Citation where
  root : String
  suffix : String
  sounds : Text
  deriving DecidableEq

structure Query where
  vedic : Bool
  root : String
  suffix : String
  left : Text
  copy : Block
  right : Text
  tradition : List Citation
  regular : List Text
  proposed : Text

def edited (q : Query) :=
  q.left ++ {q.copy with vowel := lengthen q.copy.vowel}.text ++ q.right

def sanction (q : Query) :=
  let w := edited q
  q.vedic && lengthen q.copy.vowel != q.copy.vowel &&
    !q.regular.contains w && q.tradition.contains ⟨q.root,q.suffix,w⟩ && w == q.proposed

def Long (x y : V) : Prop :=
  (x = .a ∧ y = .aa) ∨ (x = .i ∧ y = .ii) ∨
  (x = .u ∧ y = .uu) ∨ (x = .rv ∧ y = .rrv)

def Stated (q : Query) :=
  q.vedic = true ∧
  (∃ y, Long q.copy.vowel y ∧ q.proposed =
    q.left ++ consonants q.copy.onset ++ [.vow y] ++ consonants q.copy.coda ++ q.right) ∧
  (∀ w ∈ q.regular, w ≠ q.proposed) ∧
    ∃ c ∈ q.tradition, c.root = q.root ∧ c.suffix = q.suffix ∧ c.sounds = q.proposed

theorem long_iff (x y : V) : Long x y ↔ lengthen x ≠ x ∧ lengthen x = y := by
  cases x <;> simp [Long,lengthen,eq_comm]

theorem witnessed (q : Query) :
    Citation.mk q.root q.suffix q.proposed ∈ q.tradition ↔
    ∃ c ∈ q.tradition, c.root = q.root ∧ c.suffix = q.suffix ∧ c.sounds = q.proposed := by
  constructor
  · exact fun h => ⟨_,h,rfl,rfl,rfl⟩
  · rintro ⟨⟨r,f,t⟩,h,hr,hf,ht⟩
    simp only at hr hf ht
    subst r f t
    exact h

def unaltered : Text := [.con .t,.vow .u,.con .t,.vow .u,.con .j,.vow .aa,.con .n,.vow .a]
def longForm : Text := [.con .t,.vow .uu,.con .t,.vow .u,.con .j,.vow .aa,.con .n,.vow .a]
def exampleTuj : Query :=
  ⟨true,"tuj","kānac",[],⟨[.t],.u,[]⟩,[.con .t,.vow .u,.con .j,.vow .aa,.con .n,.vow .a],
   [⟨"tuj","kānac",longForm⟩],[unaltered],longForm⟩

-- coverage: 6.1.7 | exactTuj | Sanction otherwise unprescribed lengthening in the repeated syllable exactly on a matching Vedic attestation for this root and suffix.
-- reading: 6.1.7 | exactTuj | Kāśikā and Nyāsa on ādi as a type and validation of observed length in a particular suffix environment. | Vedic register, root and suffix, reduced abhyāsa and flanking sounds, ordinary derivations for this site, unsegmented Vedic citations with root and suffix, proposed full text. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.7.htm
theorem exactTuj : RuleExact "6.1.7" sanction Stated := by
  refine ⟨?_,⟨exampleTuj,by decide⟩,⟨{exampleTuj with suffix := "ṇal"},by decide⟩⟩
  intro q
  have hn : (∀ w ∈ q.regular, w ≠ q.proposed) ↔ q.proposed ∉ q.regular := by
    constructor
    · exact fun h hm => h _ hm rfl
    · exact fun h _ hw e => h (e ▸ hw)
  unfold Stated
  rw [← witnessed,hn]
  have he : (∃ y, Long q.copy.vowel y ∧ q.proposed =
      q.left ++ consonants q.copy.onset ++ [.vow y] ++ consonants q.copy.coda ++ q.right) ↔
      lengthen q.copy.vowel ≠ q.copy.vowel ∧ edited q = q.proposed := by
    simp [long_iff,edited,Block.text,List.append_assoc,and_assoc,eq_comm (a := q.proposed)]
  rw [he]
  by_cases h : edited q = q.proposed
  · simp [sanction,h,and_assoc]
  · simp [sanction,h]

theorem controls :
    sanction {exampleTuj with vedic := false} = false ∧
    sanction {exampleTuj with regular := [unaltered,longForm]} = false ∧
    sanction {exampleTuj with proposed := unaltered} = false ∧
    sanction {exampleTuj with root := "mah"} = false ∧
    sanction {exampleTuj with tradition := []} = false := by decide

end Panini.Certified.ObservedLength
