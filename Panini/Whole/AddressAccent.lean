import Panini.Whole.AddressWord
import Panini.Certified.AccentBases
import Panini.Certified.SentenceAccent

/-!
# The first high vowel belongs to the whole word

Code for the final nucleus uses SLP1 O for au, A for ā. The final
visarga flag affects spelling but supplies no new vowel. Use the
complete count of vowels on the resulting form even when the
singular suffix itself has been deleted.
-/

namespace Panini.Whole.Address
open Batch Certified Cases
open B063 (Count Case)
open CaseAssignment (Graph Query Reads)
open Genitives (Act Addressee)
open B183 (Tone Contour nighata)

def last : Count → Citation.Form
  | .sg => ⟨"a",false⟩
  | .du => ⟨"O",false⟩
  | .pl => ⟨"A",true⟩

def written (x : Input) (n : Count) := Citation.attach x.code (last n)

theorem last_iff (n : Count) :
    (last n).read = some (ending n) ∧
    (∃ t, Grammar.Phonemes.slpToIAST? (last n).body = some t) ∧
    B132.nuclei (last n).body = 1 := by
  cases n <;> exact ⟨rfl,⟨_,rfl⟩,rfl⟩

theorem writes {x : Input} {h : History} {w : String} (u : (h,w) ∈ run x) :
    (written x h.affix.num).read = some w := by
  obtain ⟨b,n,⟨m,_,_⟩,rfl,rfl⟩ := (complete ..).mp u
  have j := Citation.composes m.1 _ (last_iff n).2.1
  rw [(last_iff n).1] at j
  change (written x n).read.toList = [b ++ ending n] at j
  change (written x n).read = _
  cases p : (written x n).read <;> simp [p] at j ⊢
  exact j

def lexical (x : Input) (h : History) : AccentBases.Form :=
  {base := x.code,ending := (last h.affix.num).body,elided := h.lost,
   caseNo := if h.affix.cas == .nom then 1 else 0,
   address := calling ⟨x.acts,h.affix.num,h.affix.cas,h.affix.suffix⟩}

def initial (x : Input) := B132.acute 0 (B132.nuclei x.code)

def tone : B132.Tone → Tone
  | .udatta => .udatta
  | .low => .anudatta
  | .svarita => .svarita

def high (x : Input) := (initial x).map tone

-- connects: Panini.Whole.AddressWord | Panini.Certified.AccentBases | accent | An actual address at every number earns exactly the word-initial high contour, even with elided singular su.
theorem accent {x : Input} {h : History} {w : String}
    (u : (h,w) ∈ run x) (p : B132.Pattern) :
    AccentBases.vocative ⟨lexical x h,p⟩ = true ↔ p = initial x := by
  obtain ⟨b,n,⟨_,_,m⟩,rfl,rfl⟩ := (complete ..).mp u
  rw [AccentBases.exactVocative.iff_spec,AccentBases.Vocative,AccentBases.Initial,
    AccentBases.Peak]
  change calling (call x.acts n) = true ∧ 1 = (1 : Nat) ∧
    0 < B132.nuclei x.code + B132.nuclei (last n).body ∧
      p = B132.acute 0 (B132.nuclei x.code + B132.nuclei (last n).body - 0 - 1) ↔ _
  simp [admits,m,(last_iff n).2.2,initial]

theorem pattern_iff (x : Input) :
    high x = .udatta :: List.replicate (B132.nuclei x.code) Tone.anudatta := by
  simp [high,initial,B132.acute,B132.lows,tone,List.map_replicate]

theorem distinct (x : Input) : high x ≠ nighata (high x) := by
  simp [pattern_iff,nighata,List.replicate_succ]

end Panini.Whole.Address
