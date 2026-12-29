import Panini.Grammar.Phonemes

/-!
# Devanāgarī in the 3,983-row working edition

The alphabet consists of the existing 46 phones plus nine signs,
including the punctuation that occurs in the source. Consonant letters
carry a short a unless a dependent vowel or virāma follows. This is
a spelling convention, independent of lexical interpretation.
See https://unicode.org/versions/Unicode16.0.0/core-spec/chapter-12/
and https://www.unicode.org/Public/18.0.0/charts/nameslist/0900/

Only the selected orthography is accepted. For example, accents, join
controls, decomposed signs, non-Sanskrit letters and long vocalic l are
outside this convention. No deletion of a final short a is inferred.
The Roman view preserves punctuation, renders ऽ as ’ and does not infer
a pronunciation for the edition's ≍. Only the token representation has
the exact inverse guarantee. IAST without token boundaries is ambiguous.
-/
namespace Panini.Nagari
open Batch Integration
open B163 (Phone)

inductive Sign where
  | space | dash | separator | nasal | dot | visarga | avagraha | three | special
  deriving Repr, DecidableEq

inductive Token where
  | sound (p : Phone)
  | mark (s : Sign)
  deriving Repr, DecidableEq

def plainA : Token := .sound (.listed .a)

def consonant : Token → Bool
  | .mark _ => false
  | .sound p => !B163.vowel p

def roman : Token → String
  | .sound p => Nasal.iast p
  | .mark .space => " "
  | .mark .dash => "-"
  | .mark .separator => ";"
  | .mark .nasal => "m̐"
  | .mark .dot => "ṃ"
  | .mark .visarga => "ḥ"
  | .mark .avagraha => "’"
  | .mark .three => "3"
  | .mark .special => "≍"

def display (xs : List Token) : String := String.join (xs.map roman)

def separate : Token → Char
  | .sound (.listed .a) => 'अ'
  | .sound .aa => 'आ'
  | .sound (.listed .i) => 'इ'
  | .sound .ii => 'ई'
  | .sound (.listed .u) => 'उ'
  | .sound .uu => 'ऊ'
  | .sound (.listed .«ṛ») => 'ऋ'
  | .sound .rr => 'ॠ'
  | .sound (.listed .«ḷ») => 'ऌ'
  | .sound (.listed .e) => 'ए'
  | .sound (.listed .ai) => 'ऐ'
  | .sound (.listed .o) => 'ओ'
  | .sound (.listed .au) => 'औ'
  | .sound (.listed .k) => 'क'
  | .sound (.listed .kh) => 'ख'
  | .sound (.listed .g) => 'ग'
  | .sound (.listed .gh) => 'घ'
  | .sound (.listed .«ṅ») => 'ङ'
  | .sound (.listed .c) => 'च'
  | .sound (.listed .ch) => 'छ'
  | .sound (.listed .j) => 'ज'
  | .sound (.listed .jh) => 'झ'
  | .sound (.listed .«ñ») => 'ञ'
  | .sound (.listed .«ṭ») => 'ट'
  | .sound (.listed .«ṭh») => 'ठ'
  | .sound (.listed .«ḍ») => 'ड'
  | .sound (.listed .«ḍh») => 'ढ'
  | .sound (.listed .«ṇ») => 'ण'
  | .sound (.listed .t) => 'त'
  | .sound (.listed .th) => 'थ'
  | .sound (.listed .d) => 'द'
  | .sound (.listed .dh) => 'ध'
  | .sound (.listed .n) => 'न'
  | .sound (.listed .p) => 'प'
  | .sound (.listed .ph) => 'फ'
  | .sound (.listed .b) => 'ब'
  | .sound (.listed .bh) => 'भ'
  | .sound (.listed .m) => 'म'
  | .sound (.listed .y) => 'य'
  | .sound (.listed .r) => 'र'
  | .sound (.listed .l) => 'ल'
  | .sound (.listed .v) => 'व'
  | .sound (.listed .«ś») => 'श'
  | .sound (.listed .«ṣ») => 'ष'
  | .sound (.listed .s) => 'स'
  | .sound (.listed .h) => 'ह'
  | .mark .space => ' '
  | .mark .dash => '-'
  | .mark .separator => ';'
  | .mark .nasal => 'ँ'
  | .mark .dot => 'ं'
  | .mark .visarga => 'ः'
  | .mark .avagraha => 'ऽ'
  | .mark .three => '३'
  | .mark .special => '≍'

def sign : Token → Option Char
  | .sound .aa => some 'ा'
  | .sound (.listed .i) => some 'ि'
  | .sound .ii => some 'ी'
  | .sound (.listed .u) => some 'ु'
  | .sound .uu => some 'ू'
  | .sound (.listed .«ṛ») => some 'ृ'
  | .sound .rr => some 'ॄ'
  | .sound (.listed .«ḷ») => some 'ॢ'
  | .sound (.listed .e) => some 'े'
  | .sound (.listed .ai) => some 'ै'
  | .sound (.listed .o) => some 'ो'
  | .sound (.listed .au) => some 'ौ'
  | _ => none

inductive Glyph where
  | letter (t : Token)
  | dependent (t : Token)
  | virama
  deriving DecidableEq, Repr

def glyph : Char → Option Glyph
  | 'अ' => some (.letter (.sound (.listed .a)))
  | 'आ' => some (.letter (.sound .aa))
  | 'इ' => some (.letter (.sound (.listed .i)))
  | 'ई' => some (.letter (.sound .ii))
  | 'उ' => some (.letter (.sound (.listed .u)))
  | 'ऊ' => some (.letter (.sound .uu))
  | 'ऋ' => some (.letter (.sound (.listed .«ṛ»)))
  | 'ॠ' => some (.letter (.sound .rr))
  | 'ऌ' => some (.letter (.sound (.listed .«ḷ»)))
  | 'ए' => some (.letter (.sound (.listed .e)))
  | 'ऐ' => some (.letter (.sound (.listed .ai)))
  | 'ओ' => some (.letter (.sound (.listed .o)))
  | 'औ' => some (.letter (.sound (.listed .au)))
  | 'क' => some (.letter (.sound (.listed .k)))
  | 'ख' => some (.letter (.sound (.listed .kh)))
  | 'ग' => some (.letter (.sound (.listed .g)))
  | 'घ' => some (.letter (.sound (.listed .gh)))
  | 'ङ' => some (.letter (.sound (.listed .«ṅ»)))
  | 'च' => some (.letter (.sound (.listed .c)))
  | 'छ' => some (.letter (.sound (.listed .ch)))
  | 'ज' => some (.letter (.sound (.listed .j)))
  | 'झ' => some (.letter (.sound (.listed .jh)))
  | 'ञ' => some (.letter (.sound (.listed .«ñ»)))
  | 'ट' => some (.letter (.sound (.listed .«ṭ»)))
  | 'ठ' => some (.letter (.sound (.listed .«ṭh»)))
  | 'ड' => some (.letter (.sound (.listed .«ḍ»)))
  | 'ढ' => some (.letter (.sound (.listed .«ḍh»)))
  | 'ण' => some (.letter (.sound (.listed .«ṇ»)))
  | 'त' => some (.letter (.sound (.listed .t)))
  | 'थ' => some (.letter (.sound (.listed .th)))
  | 'द' => some (.letter (.sound (.listed .d)))
  | 'ध' => some (.letter (.sound (.listed .dh)))
  | 'न' => some (.letter (.sound (.listed .n)))
  | 'प' => some (.letter (.sound (.listed .p)))
  | 'फ' => some (.letter (.sound (.listed .ph)))
  | 'ब' => some (.letter (.sound (.listed .b)))
  | 'भ' => some (.letter (.sound (.listed .bh)))
  | 'म' => some (.letter (.sound (.listed .m)))
  | 'य' => some (.letter (.sound (.listed .y)))
  | 'र' => some (.letter (.sound (.listed .r)))
  | 'ल' => some (.letter (.sound (.listed .l)))
  | 'व' => some (.letter (.sound (.listed .v)))
  | 'श' => some (.letter (.sound (.listed .«ś»)))
  | 'ष' => some (.letter (.sound (.listed .«ṣ»)))
  | 'स' => some (.letter (.sound (.listed .s)))
  | 'ह' => some (.letter (.sound (.listed .h)))
  | ' ' => some (.letter (.mark .space))
  | '-' => some (.letter (.mark .dash))
  | ';' => some (.letter (.mark .separator))
  | 'ँ' => some (.letter (.mark .nasal))
  | 'ं' => some (.letter (.mark .dot))
  | 'ः' => some (.letter (.mark .visarga))
  | 'ऽ' => some (.letter (.mark .avagraha))
  | '३' => some (.letter (.mark .three))
  | '≍' => some (.letter (.mark .special))
  | 'ा' => some (.dependent (.sound .aa))
  | 'ि' => some (.dependent (.sound (.listed .i)))
  | 'ी' => some (.dependent (.sound .ii))
  | 'ु' => some (.dependent (.sound (.listed .u)))
  | 'ू' => some (.dependent (.sound .uu))
  | 'ृ' => some (.dependent (.sound (.listed .«ṛ»)))
  | 'ॄ' => some (.dependent (.sound .rr))
  | 'ॢ' => some (.dependent (.sound (.listed .«ḷ»)))
  | 'े' => some (.dependent (.sound (.listed .e)))
  | 'ै' => some (.dependent (.sound (.listed .ai)))
  | 'ो' => some (.dependent (.sound (.listed .o)))
  | 'ौ' => some (.dependent (.sound (.listed .au)))
  | '्' => some .virama
  | _ => none

theorem tables (t : Token) :
    glyph (separate t) = some (.letter t) ∧
    (match sign t with
    | none => True
    | some c => glyph c = some (.dependent t) ∧ consonant t = false) := by
  cases t with
  | mark m => cases m <;> exact ⟨rfl,trivial⟩
  | sound p =>
    cases p with
    | listed x => cases x <;> first | exact ⟨rfl,trivial⟩ | exact ⟨rfl,rfl,rfl⟩
    | _ => exact ⟨rfl,rfl,rfl⟩

theorem dependent_iff (p : Phone) :
    (sign (.sound p)).isSome = true ↔ B163.vowel p = true ∧ .sound p ≠ plainA := by
  cases p with
  | listed x => cases x <;> decide
  | _ => decide

def inherent (pending : Bool) : List Token := if pending then [plainA] else []

def readAux (pending : Bool) : List Char → Option (List Token)
  | [] => some (inherent pending)
  | c :: rest =>
    match glyph c with
    | none => none
    | some .virama => if pending then readAux false rest else none
    | some (.dependent t) =>
        if pending then (readAux false rest).map (t :: ·) else none
    | some (.letter t) =>
        (readAux (consonant t) rest).map (fun ts => inherent pending ++ (t :: ts))

def initial (pending : Bool) (t : Token) : List Char :=
  if pending then
    if t = plainA then []
    else match sign t with
    | some c => [c]
    | none => ['्',separate t]
  else [separate t]

def writeAux (pending : Bool) : List Token → List Char
  | [] => if pending then ['्'] else []
  | t :: rest => initial pending t ++ writeAux (consonant t) rest


private theorem add_inherent {cs : List Char} {xs : List Token}
    (h : readAux false cs = some xs) : readAux true cs = some (plainA :: xs) := by
  cases cs with
  | nil => simp [readAux,inherent] at h ⊢; exact h
  | cons c cs =>
    cases hg : glyph c with
    | none => simp [readAux,hg] at h
    | some g =>
      cases g with
      | virama | dependent => simp [readAux,hg] at h
      | letter t =>
        cases hr : readAux (consonant t) cs <;> simp [readAux,hg,hr,inherent] at h ⊢
        exact h

private theorem next (t : Token) (b : Bool) {cs : List Char} {xs : List Token}
    (h : readAux (consonant t) cs = some xs) :
    readAux b (initial b t ++ cs) = some (t :: xs) := by
  obtain ⟨hg,hs⟩ := tables t
  cases b with
  | false => simp [initial,readAux,hg,h,inherent]
  | true =>
    by_cases ha : t = plainA
    · subst t
      simpa [initial] using add_inherent h
    cases he : sign t with
    | none =>
      have vir : glyph '्' = some .virama := rfl
      simp [initial,ha,he,readAux,hg,h,inherent,vir]
    | some c =>
      rw [he] at hs
      change glyph c = some (.dependent t) ∧ consonant t = false at hs
      rw [hs.2] at h
      simp [initial,ha,he,readAux,hs.1,h]

theorem read_write (xs : List Token) (b : Bool) :
    readAux b (writeAux b xs) = some xs := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons t xs ih => exact next t b (ih _)

def render (xs : List Token) := String.mk (writeAux false xs)

/-- Reject noncanonical spellings which would lose information when
vowels are reattached, for example a separate अ after a virāma. -/
def parse (s : String) : Option (List Token) := do
  let xs ← readAux false s.data
  if render xs = s then some xs else none

theorem parse_iff (s : String) (xs : List Token) :
    parse s = some xs ↔ render xs = s := by
  constructor
  · unfold parse
    cases h : readAux false s.data with
    | none => simp
    | some ys =>
      change (if render ys = s then some ys else none) = some xs → _
      split
      · intro hx
        cases Option.some.inj hx
        assumption
      · simp
  · rintro rfl
    simp [parse,render,read_write]

theorem roundtrip (xs : List Token) : parse (render xs) = some xs :=
  (parse_iff _ _).mpr rfl

theorem injective {xs ys : List Token} (e : render xs = render ys) : xs = ys := by
  have h := roundtrip xs
  rw [e,roundtrip,Option.some.injEq] at h
  exact h.symm

theorem uniquely_parsed {s : String} {xs : List Token} (h : parse s = some xs) :
    render xs = s ∧ ∀ ys, render ys = s → ys = xs := by
  have same := (parse_iff _ _).mp h
  exact ⟨same,fun ys he => injective (he.trans same.symm)⟩

theorem text (xs : B163.Stem) :
    display (xs.map Token.sound) = Nasal.spell xs := by
  simp only [display,Nasal.spell,List.map_map]
  rfl


/-- The phone /kh/ and a cluster /k h/ are distinct on the page,
even though a reader of bare Roman letters may see the same string. -/
theorem ambiguity :
    let single := [Token.sound (.listed .kh),plainA]
    let cluster := [Token.sound (.listed .k),.sound (.listed .h),plainA]
    display single = display cluster ∧ render single = "ख" ∧
      render cluster = "क्ह" ∧ parse "ख" ≠ parse "क्ह" := by decide +kernel

theorem malformed :
    parse "ि" = none ∧ parse "ाक" = none ∧ parse "क््" = none ∧
    parse "क्अ" = none ∧ parse "क" = some [.sound (.listed .k),plainA] := by decide +kernel

/-- The existing ambiguity-preserving IAST reader never loses the
original phones, even if they are no longer uniquely determined. -/
-- connects: Panini.Grammar.Phonemes | Panini.Integration.Nasal | readback | For arbitrary strings of ordinary phones, Roman display retains the original list as a reading and canonical Devanāgarī recovers it exactly.
theorem readback (ps : B163.Stem) :
    parse (render (ps.map Token.sound)) = some (ps.map Token.sound) ∧
    ps ∈ Grammar.Phonemes.readIAST (display (ps.map Token.sound)) := by
  exact ⟨roundtrip _,(Grammar.Phonemes.mem_readIAST _ _).mpr (text ps).symm⟩

end Panini.Nagari
