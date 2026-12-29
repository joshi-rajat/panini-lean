import Panini.Pronouns
import Panini.Batch.B002
import Panini.Batch.B063
import Panini.Batch.B160

/-!
# From sarvanāman to masculine short-a endings

Inputs are a single stem with the sense analysis of Panini.Pronouns and
a licensed case and number. The four cells are nominative plural and
dative, ablative and locative singular. We assume ordinary usage, masculine
gender and a simple short-a form. We do not decide whether the intended
referent supports the requested gender or number. No caller-supplied
pronoun flag, list-of-nine flag or competing-rule winner is used.

The designation option acts on jas alone. A different option at 7.1.16
acts on ṅasi and ṅi *after* obligatory designation of the qualified nine.
A dative probes that distinction because it has neither option.

Sources for the two stages and the displayed forms
* Kāśikā on 1.1.27–36, including examples of both branches
  https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/प्रथमः_पादः
* Nyāsa on 1.1.33 for the restriction on ubhaya as in Panini.Pronouns
  https://sanskritvidya.com/panini/1/1/33
* Kāśikā and Padamañjarī on 7.1.13–17
  https://ashtadhyayi.com/padamanjari/26
  https://ashtadhyayi.com/sutraani/7/1/16
* https://learnsanskrit.org/guide/nominals/a-stems/
  https://learnsanskrit.org/guide/nominals-2/pronominal-adjectives/
-/

namespace Panini.Integration.PronounEnding

open Panini.Pronouns Panini.Batch Panini.Batch.B160

/-- The spelling before final short a. Senses share the same spelling. -/
def body : Stem → String
  | .core w => match w with
    | .sarva => "sarv" | .visva => "viśv" | .anya => "any"
    | .katara => "katar" | .katama => "katam" | .ubhaya => "ubhay"
  | .first w => match w with
    | .prathama => "pratham" | .carama => "caram" | .dvitaya => "dvitay"
    | .alpa => "alp" | .ardha => "ardh" | .katipaya => "katipay" | .nema => "nem"
  | .relative w _ _ => match w with
    | .purva => "pūrv" | .para => "par" | .avara => "avar" | .daksina => "dakṣiṇ"
    | .uttara => "uttar" | .apara => "apar" | .adhara => "adhar"
  | .sva _ => "sv"
  | .antara _ => "antar"

def word (s : Stem) : Word := (body s).toList ++ ['a']

inductive Cell where
  | nomPl | dat | abl | loc
  deriving DecidableEq, Repr

def initial : Cell → Sup
  | .nomPl => .direct .nom .pl
  | .dat => .Ne
  | .abl => .Nasi
  | .loc => .Ni

def purpose : Cell → Pronouns.Task
  | .nomPl => .jas
  | _ => .other

def rewrite (s : Stem) (c : Cell) (marked : Bool) : List Ending :=
  rewriteSup .ordinary ⟨word s, if marked then .pronoun else .common, false⟩ (initial c)

/-- Run the actual designation algorithm, then rewrite each licensed branch. -/
def endings (s : Stem) (c : Cell) : List Ending :=
  (outcomes layered (.single s) (purpose c)).flatMap (rewrite s c)

/-- Membership by stem family, regardless of the sense restrictions.
Compare this with B160's independent literal list of strings. -/
def nine : Stem → Bool
  | .core _ | .first _ => false
  | _ => true

theorem nine_iff (s : Stem) : word s ∈ purvaNine ↔ nine s = true := by
  cases s with
  | core w | first w => cases w <;> decide
  | relative w v n =>
    simp only [word, body, nine]
    cases w <;> decide
  | _ => simp only [word, body, nine] <;> decide

def jasOption : Stem → Bool
  | .core _ => false
  | .first _ => true
  | s => s.sarvadi

def obliqueOption : Cell → Bool
  | .abl | .loc => true
  | _ => false

def branches (s : Stem) (c : Cell) : Bool :=
  (c == .nomPl && jasOption s) || (obliqueOption c && nine s && s.sarvadi)

def markedEnding : Cell → Ending
  | .nomPl => .replace "śī"
  | .dat => .replace "smai"
  | .abl => .replace "smāt"
  | .loc => .replace "smin"

def plainEnding : Cell → Ending
  | .nomPl => .keep (.direct .nom .pl)
  | .dat => .replace "ya"
  | .abl => .replace "āt"
  | .loc => .keep .Ni

theorem designation (s : Stem) (c : Cell) :
    outcomes layered (.single s) (purpose c) =
      if c == .nomPl && jasOption s then [true, false] else [s.sarvadi] := by
  cases c with
  | nomPl =>
    rw [layered_fits]
    cases s with
    | core _ | first _ => rfl
    | _ => simp only [purpose, reading, jasOption, beq_self_eq_true, Bool.true_and]
           split <;> simp_all
  | _ => exact single_other s

theorem oneRewrite (s : Stem) (c : Cell) (b : Bool) :
    rewrite s c b =
      if b then
        if obliqueOption c && nine s then [markedEnding c, plainEnding c] else [markedEnding c]
      else [plainEnding c] := by
  have ha : (word s).getLast? = some 'a' := by simp [word]
  cases b <;> cases c <;>
    simp [rewrite, rewriteSup, initial, directEnding, numeralPlural, Kind.pronominal,
      ordinaryOblique, pronounOblique, nine_iff, ha, markedEnding, plainEnding, obliqueOption]

-- connects: Panini.Pronouns | Panini.Batch.B160 | endings_exact | Every licensed designation feeds the affix rewrite, preserving both sources of optionality.
-- coverage: 1.1.27 | endings_exact | Sarvādi membership controls the default ending across the simple masculine short-a sample.
-- coverage: 7.1.12 | endings_exact | Ordinary ablative singular ṅasi becomes āt in the sampled cells.
-- coverage: 7.1.13 | endings_exact | Unmarked dative singular takes ya.
-- coverage: 7.1.14 | endings_exact | Pronominal dative singular takes smai even for the nine.
-- coverage: 7.1.15 | endings_exact | Pronominal smāt and smin are compulsory outside the nine.
-- coverage: 7.1.16 | endings_exact | Only qualified members of the nine add a second ablative or locative choice.
-- coverage: 7.1.17 | endings_exact | Each designated branch replaces masculine short-a jas by śī.
theorem endings_exact (s : Stem) (c : Cell) :
    endings s c =
      if branches s c then [markedEnding c, plainEnding c]
      else [if s.sarvadi then markedEnding c else plainEnding c] := by
  rw [endings, designation]
  cases c <;> cases hm : s.sarvadi <;> cases hn : nine s <;> cases hj : jasOption s <;>
    simp [branches, oneRewrite, obliqueOption, hm, hn, hj]

/-- The chosen scores can be replaced by any other scores satisfying
the nine inequalities, including ones that hide a tie. -/
theorem scores_invariant (p : Priority) (h : Constraints p) (s : Stem) (c : Cell) :
    (outcomes p (.single s) (purpose c)).flatMap (rewrite s c) = endings s c := by
  rw [endings, fits_of_constraints h, layered_fits]

/-- For technical endings in the dative a single gaṇa bit suffices.
The nominative also distinguishes the jas option, and the ablative and
locative need the lexical restriction to the nine. Sarva and possessive
sva witness all three failures despite identical gaṇa membership. -/
theorem membership_suffices_iff (c : Cell) :
    (∃ f : Bool → List Ending, ∀ s : Stem, endings s c = f s.sarvadi) ↔ c = .dat := by
  constructor
  · rintro ⟨f, h⟩
    have eq : endings (.core .sarva) c = endings (.sva .own) c :=
      (h (.core .sarva)).trans (h (.sva .own)).symm
    have test : endings (.core .sarva) c = endings (.sva .own) c ↔ c = .dat := by
      cases c <;> decide
    exact test.mp eq
  · rintro rfl
    refine ⟨fun b => [if b then .replace "smai" else .replace "ya"], fun s => ?_⟩
    rw [endings_exact]
    rfl

/-! ## Display at pause

These are conventional surface realizations of the eight intermediate
endings above in this environment. They replace the final short a too.
This display table compresses marker deletion, vowel changes and final
visarga. No independent derivation of those sound changes is claimed.
The exact list theorem checks that no branch is dropped by the display.
-/

def render (s : Stem) (e : Ending) : Option String :=
  let tail := match e with
    | .replace "śī" | .keep .Ni => some "e"
    | .keep (.direct .nom .pl) => some "āḥ"
    | .replace "smai" => some "asmai"
    | .replace "ya" => some "āya"
    | .replace "smāt" => some "asmāt"
    | .replace "āt" => some "āt"
    | .replace "smin" => some "asmin"
    | _ => none
  tail.map (body s ++ ·)

def forms (s : Stem) (c : Cell) : List String :=
  (endings s c).filterMap (render s)

def markedTail : Cell → String
  | .nomPl => "e" | .dat => "asmai" | .abl => "asmāt" | .loc => "asmin"

def plainTail : Cell → String
  | .nomPl => "āḥ" | .dat => "āya" | .abl => "āt" | .loc => "e"

theorem forms_exact (s : Stem) (c : Cell) :
    forms s c =
      if branches s c then [body s ++ markedTail c, body s ++ plainTail c]
      else [body s ++ (if s.sarvadi then markedTail c else plainTail c)] := by
  rw [forms, endings_exact]
  cases branches s c <;> cases s.sarvadi <;> cases c <;> rfl

theorem distinct_forms (s : Stem) (c : Cell) : (forms s c).Nodup := by
  rw [forms_exact]
  split
  · have h : body s ++ markedTail c ≠ body s ++ plainTail c := by
      intro eq
      have same := congrArg String.toList eq
      change (body s).toList ++ (markedTail c).toList =
        (body s).toList ++ (plainTail c).toList at same
      have bad := List.append_cancel_left same
      have ne : (markedTail c).toList ≠ (plainTail c).toList := by cases c <;> decide
      exact ne bad
    simp [h]
  · simp

theorem mem_forms_iff (s : Stem) (c : Cell) (x : String) :
    x ∈ forms s c ↔
      (x = body s ++ markedTail c ∧ (s.sarvadi = true ∨ branches s c = true)) ∨
      (x = body s ++ plainTail c ∧ (s.sarvadi = false ∨ branches s c = true)) := by
  rw [forms_exact]
  cases branches s c <;> cases s.sarvadi <;> simp

-- connects: Panini.Pronouns | Panini.Batch.B160 | two_forms_iff | Characterizes precisely where the two kinds of optionality survive rendering.
theorem two_forms_iff (s : Stem) (c : Cell) :
    (forms s c).length = 2 ↔
      (c = .nomPl ∧ jasOption s = true) ∨
      ((c = .abl ∨ c = .loc) ∧ nine s = true ∧ s.sarvadi = true) := by
  have iff : (forms s c).length = 2 ↔ branches s c = true := by
    rw [forms_exact]
    cases branches s c <;> simp
  rw [iff]
  cases c <;> simp [branches, obliqueOption]

/-- The sense tag cannot be inferred from spelling even with the cell
fixed in advance. Every one of the four cells distinguishes these uses. -/
theorem spelling_insufficient (c : Cell) :
    ¬ ∃ f : Word → List String, ∀ s, f (word s) = forms s c := by
  rintro ⟨f, h⟩
  have eq : forms (.sva .own) c = forms (.sva .wealth) c :=
    (h (.sva .own)).symm.trans (h (.sva .wealth))
  have ne : forms (.sva .own) c ≠ forms (.sva .wealth) c := by cases c <;> decide
  exact ne eq

/-- Among ordinary gaṇa members the jas-specific option and the later
option for the nine are different. Nema has only the first. -/
theorem contrasts :
    forms (.first .prathama) .nomPl = ["prathame", "prathamāḥ"] ∧
    forms (.first .nema) .nomPl = ["neme", "nemāḥ"] ∧
    forms (.first .prathama) .dat = ["prathamāya"] ∧
    forms (.first .nema) .dat = ["nemasmai"] ∧
    forms (.first .nema) .loc = ["nemasmin"] ∧
    forms (.relative .purva true false) .loc = ["pūrvasmin", "pūrve"] ∧
    forms (.relative .purva true false) .abl = ["pūrvasmāt", "pūrvāt"] ∧
    forms (.relative .uttara true true) .abl = ["uttarāt"] ∧
    forms (.core .ubhaya) .nomPl = ["ubhaye"] := by decide

/-! ## Supplying case and number through 4.1.2

We use the citation returned by B063.attach to find the matching B160.Sup.
No other cells are projected into this four-cell fragment. A missing cell
is represented by none, independently of the analysis of the stem.
-/

def coordinates : Cell → B063.Case × B063.Count
  | .nomPl => (.nom, .pl)
  | .dat => (.dat, .sg)
  | .abl => (.abl, .sg)
  | .loc => (.loc, .sg)

def identify (tag : String) : Option Cell :=
  [Cell.nomPl, .dat, .abl, .loc].find? fun c => (initial c).citation == tag

def attachCell (s : Stem) (k : B063.Case) (n : B063.Count) : Option Cell := do
  let (_, .nominal tag) ← B063.attach k n (.plain (String.mk (word s))) | none
  identify tag

-- connects: Panini.Batch.B063 | Panini.Batch.B160 | attachCell_iff | Attached nominal citation identifies exactly the intended typed input for each of four cells.
-- coverage: 4.1.2 | attachCell_iff | Recognizes jas, ṅe, ṅasi and ṅi in the supplied case and number grid, excluding the other cells.
theorem attachCell_iff (s : Stem) (k : B063.Case) (n : B063.Count) (c : Cell) :
    attachCell s k n = some c ↔ coordinates c = (k, n) := by
  change identify (B063.sup k n) = some c ↔ _
  cases k <;> cases n <;> cases c <;> decide

def formsAt (s : Stem) (k : B063.Case) (n : B063.Count) : Option (List String) :=
  (attachCell s k n).map (forms s)

-- connects: Panini.Batch.B063 | Panini.Pronouns | formsAt_iff | A successful attachment feeds the corresponding designation query and produces exactly its complete list of forms.
theorem formsAt_iff (s : Stem) (k : B063.Case) (n : B063.Count) (xs : List String) :
    formsAt s k n = some xs ↔ ∃ c, coordinates c = (k, n) ∧ forms s c = xs := by
  simp only [formsAt, ← attachCell_iff s]
  cases attachCell s k n <;> simp

theorem attachment_examples :
    formsAt (.relative .purva true false) .nom .pl = some ["pūrve", "pūrvāḥ"] ∧
    formsAt (.relative .purva true false) .dat .sg = some ["pūrvasmai"] ∧
    formsAt (.relative .purva true false) .acc .pl = none ∧
    formsAt (.relative .purva true false) .dat .du = none := by decide

/-! ## Cross-check against the independent B002 analysis

The overlap is for single stems, with no compound layers. B002 has no
entries for anya, katara, ubhaya, carama, alpa, ardha, katipaya, para,
avara, apara or adhara. In the other direction, sama and the covering
thrown over the body have no corresponding Pronouns.Stem. In particular
we do not silently translate that covering as the middle region.

For relatives, a proper name is represented by the ordered name control.
Both ordered and unordered names are blocked by 1.1.34. In B002's sva
tests, sons and cattle determine kin and wealth only when sva itself
denotes them. A possessive modifier uses the 'own' reading in either case.
For these shared entries B002 supplies two comparable masculine queries.
Its feminine dative and diminutive are outside the comparison.
-/

def relative (w : Relative) : B002.Relation → Stem
  | .fixedByLimit => .relative w true false
  | .ordinary => .relative w false false
  | .properName => .relative w true true

def translate : B002.Lexeme → Option Stem
  | .sama _ | .antara .thrownOver => none
  | .sarva => some (.core .sarva)
  | .visva => some (.core .visva)
  | .katama => some (.core .katama)
  | .prathama => some (.first .prathama)
  | .dvitaya => some (.first .dvitaya)
  | .nema => some (.first .nema)
  | .purva r => some (relative .purva r)
  | .daksina r => some (relative .daksina r)
  | .uttara r => some (relative .uttara r)
  | .sva _ true => some (.sva .own)
  | .sva .sons false => some (.sva .kinsman)
  | .sva .cattle false => some (.sva .wealth)
  | .antara .external => some (.antara .external)
  | .antara .aroundBody => some (.antara .lowerGarment)
  | .antara .intervening => some (.antara .middle)

theorem unsupported_iff (w : B002.Lexeme) :
    translate w = none ↔ (∃ b, w = .sama b) ∨ w = .antara .thrownOver := by
  cases w with
  | antara a => cases a <;> simp [translate]
  | sva r b => cases r <;> cases b <;> simp [translate]
  | _ => simp [translate]

/-- Keep unsupported outputs visible as none. This prevents the comparison
from dropping an extra result in the other analysis. -/
def translateOutput : B002.Output → Option Ending
  | .jas => some (.keep (.direct .nom .pl))
  | .shiLong => some (.replace "śī")
  | .ya => some (.replace "ya")
  | .smai => some (.replace "smai")
  | _ => none

-- connects: Panini.Batch.B002 | Panini.Pronouns | shared_endings | The independent lexical choice table and scored designation agree on all shared simple jas and dative inputs.
-- connects: Panini.Batch.B002 | Panini.Batch.B160 | shared_endings | Compare both complete lists of technical endings, retaining every output on each side.
-- coverage: 1.1.33 | shared_endings | Prathama, dvitaya and nema agree at jas but differ on the dative.
-- coverage: 1.1.34 | shared_endings | Pūrva, dakṣiṇa and uttara as ordered terms, ordinary uses or names.
-- coverage: 1.1.35 | shared_endings | Sva with possessive or denoting readings for sons and cattle.
-- coverage: 1.1.36 | shared_endings | Antara in external, lower garment and intervening senses.
theorem shared_endings (w : B002.Lexeme) (s : Stem) (h : translate w = some s) :
    (endings s .nomPl).map some = (B002.outputs w .jas []).map translateOutput ∧
    (endings s .dat).map some = (B002.outputs w .dative []).map translateOutput := by
  cases w with
  | sama _ => contradiction
  | purva r | daksina r | uttara r => cases r <;> cases h <;> decide
  | sva r b => cases r <;> cases b <;> cases h <;> decide
  | antara a => cases a <;> cases h <;> decide
  | _ => cases h <;> decide

end Panini.Integration.PronounEnding
