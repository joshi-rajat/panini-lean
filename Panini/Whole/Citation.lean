import Panini.Whole.CompoundText
import Panini.Certified.UsageConditions

/-!
# Three complete paradigm rows as citation candidates

2.3.62 and 2.3.63 take sound strings for three possible cases as
input. Construct those strings from a single lexical base in SLP1.
Check the base against the IAST stem before adding the selected
ending. A separate final flag codes the visarga outside the inventory
of the lexical transliterator. The comparison stage here is isolated
pronunciation, before any junction with the surrounding text.
-/

namespace Panini.Whole.Citation
open Batch Grammar Integration
open B063 (Case Count)

inductive Slot where
  | means | recipient | genitive
  deriving DecidableEq, Repr

def cas : Slot → Case
  | .means => .instr
  | .recipient => .dat
  | .genitive => .gen

structure Form where
  body : String
  visarga : Bool := false
  deriving DecidableEq, Repr

def Form.raw (x : Form) := x.body.data ++ if x.visarga then ['H'] else []

def Form.read (x : Form) :=
  (Phonemes.slpToIAST? x.body).map fun s => if x.visarga then s ++ "ḥ" else s

def ending (retro : Bool) : Slot → Count → Form
  | .means,.sg => ⟨if retro then "eRa" else "ena",false⟩
  | .means,.pl => ⟨"E",true⟩
  | .recipient,.sg => ⟨"Aya",false⟩
  | .recipient,.pl => ⟨"eBya",true⟩
  | .means,.du | .recipient,.du => ⟨"AByAm",false⟩
  | .genitive,.sg => ⟨"asya",false⟩
  | .genitive,.du => ⟨"ayo",true⟩
  | .genitive,.pl => ⟨if retro then "ARAm" else "AnAm",false⟩

theorem compare (g : Paradigm.Gender) (r : Bool) (t : Slot) (n : Count) :
    (ending r t n).read.toList = Paradigm.tails g r (cas t) n := by
  cases g <;> cases r <;> cases t <;> cases n <;> decide +kernel

structure Lexeme where
  code : String
  stem : String
  gender : Paradigm.Gender

def Valid (l : Lexeme) (b : String) :=
  Phonemes.slpToIAST? l.code = some b ∧ Nominal.BaseOf l.stem b

def parse (l : Lexeme) : Option String := do
  let b ← Phonemes.slpToIAST? l.code
  if Retroflex.base? l.stem = some b then some b else none

theorem parse_iff (l : Lexeme) (b : String) : parse l = some b ↔ Valid l b := by
  unfold parse
  cases q : Phonemes.slpToIAST? l.code with
  | none => simp [Valid,q]
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind,Valid,q,← Nominal.parse_iff]
    split <;> simp_all <;> rintro rfl <;> simp_all

def attach (x : String) (y : Form) : Form := ⟨x ++ y.body,y.visarga⟩

theorem composes {x b : String} (h : Phonemes.slpToIAST? x = some b) (f : Form)
    (a : ∃ y, Phonemes.slpToIAST? f.body = some y) :
    (attach x f).read.toList = f.read.toList.map (b ++ ·) := by
  obtain ⟨y,k⟩ := a
  cases e : f.visarga <;> simp [Form.read,attach,CompoundText.codes h k,k,e,String.append_assoc]

def proposal (l : Lexeme) (b : String) (n : Count) (t : Slot) :=
  attach l.code (ending (Retroflex.nasalAfter b == 'R') t n)

theorem letters (r : Bool) (t : Slot) (n : Count) :
    ∃ y, Phonemes.slpToIAST? (ending r t n).body = some y := by
  rw [← Option.isSome_iff_exists]
  cases r <;> cases t <;> cases n <;> decide +kernel

theorem rendered {l : Lexeme} {b : String} (h : Valid l b) (n : Count) (t : Slot) :
    (proposal l b n t).read.toList = Paradigm.forms b l.gender (cas t) n := by
  rw [proposal,composes h.1 _ (letters ..),compare l.gender]
  rfl

def demand (l : Lexeme) (k : Nat) (t : Slot) : Nominal.Request :=
  ⟨l.stem,l.gender,cas t,k⟩

-- connects: Panini.Grammar.Phonemes | Panini.Whole.Nominal | equivalent | Three generated SLP1 rows with the final visarga flag decode to precisely the actual inflected words at every grammatical number.
theorem equivalent {l : Lexeme} {b : String} {n : Count} {k : Nat}
    (h : Valid l b) (m : Nominal.Numbered k n) (s : Bool) (t : Slot) :
    (proposal l b n t).read.toList = (Nominal.grammar s).outputs (demand l k t) := by
  rw [rendered h,Nominal.agreement]
  simp [demand,Paradigm.derive?,(Nominal.parse_iff ..).mpr h.2,(Nominal.column ..).mpr m]

end Panini.Whole.Citation
