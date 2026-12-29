import Panini.Batch.B008
import Panini.Batch.B031
import Panini.Batch.B032
import Panini.Batch.B053
import Panini.Batch.B063
import Panini.Batch.B123
import Panini.Batch.B153
import Panini.Batch.B178
import Panini.Batch.B179
import Panini.Batch.B180
import Panini.Batch.B187
import Panini.Batch.B192
import Panini.Batch.B194
import Panini.Batch.B200
import Panini.Grammar.VowelJunction

/-!
# A shared suffix analysis for the first prescriptions of chapter three

Rows are one-based positions in the pinned 3983-rule text. The inputs
are parsed occurrences, with inherited san supplied at 3.1.6 and 3.1.7.
We compute the local first-vowel accent before later accent rules. This
is especially important for kāmyac. We follow the Kāśikā on 3.1.9 in
retaining its initial k explicitly. B008 alone implements the regular
initial deletion. These decisions are tested separately.

The lexical san readings are those of the vārttikas at 3.1.5–6. We
select the san path only in those senses, leaving other constructions
open. For nominal wishes the two synthetic branches concern eligible
ordinary short-a objects. We assume the third singular active present
when showing an inflected verb. All final spellings omit pitch.

* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/प्रथमः_पादः
* https://sanskritvidya.com/panini/3/1/1
* https://sanskritvidya.com/panini/3/1/4
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.102.htm
* https://sanskrit.nic.in/msp/upload/digitized_slm_pdf/Prak_Shastri/2nd_year/PS_II_01_patha_8_11.pdf#page=57
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.33.htm
-/

namespace Panini.Derivation.SuffixDomain

open Batch Grammar

inductive Suffix where
  | shortSan | longSan | wishSan | kyac | kamyac | shap | tip | am | action | tap
  deriving DecidableEq, Repr

def Suffix.row : Suffix → Nat
  | .shortSan => 624
  | .longSan => 625
  | .wishSan => 626
  | .kyac => 627
  | .kamyac => 628
  | .shap => 687
  | .tip => 1211
  | .am => 1252
  | .action => 1059
  | .tap => 1254

def Suffix.name : Suffix → String
  | .shortSan | .longSan | .wishSan => "san"
  | .kyac => "kyac"
  | .kamyac => "kāmyac"
  | .shap => "śap"
  | .tip => "tip"
  | .am => B063.sup .acc .sg
  | .action => "a"
  | .tap => "ṭāp"

def Suffix.citation : Suffix → List B008.Phone
  | .shortSan | .longSan | .wishSan =>
    [.c .s, B008.oral .a, .c (.stop .dental .nasal)]
  | .kyac =>
    [.c (.stop .velar .voiceless), .c .y, B008.oral .a, .c (.stop .palatal .voiceless)]
  | .kamyac =>
    [.c (.stop .velar .voiceless), B008.oral .aa, .c (.stop .labial .nasal), .c .y,
      B008.oral .a, .c (.stop .palatal .voiceless)]
  | .shap => [.c .sh, B008.oral .a, .c (.stop .labial .voiceless)]
  | .tip => [.c (.stop .dental .voiceless), B008.oral .i, .c (.stop .labial .voiceless)]
  | .am => [B008.oral .a, .c (.stop .labial .nasal)]
  | .action => [B008.oral .a]
  | .tap => [.c (.stop .retroflex .voiceless), B008.oral .aa, .c (.stop .labial .voiceless)]

def Suffix.vibhakti (a : Suffix) : Bool := a == .tip || a == .am

def Suffix.analysis (a : Suffix) : List B008.Piece :=
  let d := B008.Domain.affix false a.vibhakti
  if a = .kamyac then B008.scan d a.citation else B008.analyse d a.citation

def Suffix.pit (a : Suffix) : Bool :=
  (a.analysis.flatMap B008.Piece.lost).contains (.c (.stop .labial .voiceless))

/-- Only the phones reached after marker loss in this inventory. -/
def toSound : B008.Phone → Option B032.Sound
  | .v .a .. => some (.vowel 'a')
  | .v .aa .. => some (.vowel 'ā')
  | .v .i .. => some (.vowel 'i')
  | .c .s => some (.consonant 's')
  | .c .y => some (.consonant 'y')
  | .c (.stop .velar .voiceless) => some (.consonant 'k')
  | .c (.stop .dental .voiceless) => some (.consonant 't')
  | .c (.stop .labial .nasal) => some (.consonant 'm')
  | _ => none

def Suffix.sounds (a : Suffix) : List B032.Sound :=
  (a.analysis.flatMap B008.Piece.overt).filterMap toSound

def append (b : List B032.Marked) (a : Suffix) : List B032.Marked :=
  B032.attach b a.sounds (a == .am) a.pit

/-- The row and role belong to this occurrence, even when the same
string has been introduced in some other instruction. -/
def place (i : Nat) (r : B031.Role) (b : List B032.Marked) (a : Suffix) :
    Option (List B032.Marked) :=
  if a.name ∈ B031.pratyayas [⟨i, r, a.name⟩] then some (append b a) else none

-- coverage: 3.1.1 | place_iff | A parsed occurrence of a sampled suffix reaches attachment exactly when introduced after the heading within the chapter-three to chapter-five scope.
-- connects: Panini.Batch.B031 | Panini.Batch.B032 | place_iff | The row and role filter governs whether local placement and accent are available at this occurrence.
theorem place_iff (i : Nat) (r : B031.Role) (b : List B032.Marked) (a : Suffix)
    (w : List B032.Marked) :
    place i r b a = some w ↔
      620 < i ∧ i ≤ 2440 ∧ r = .introduce ∧ append b a = w := by
  simp [place, B031.pratyaya_scope, and_assoc, and_left_comm, and_comm, eq_comm]

def Suffix.localPitch : Suffix → B032.Pitch
  | .tip | .shap | .tap | .am => .anudatta
  | _ => .udatta

-- coverage: 3.1.2 | suffix_trace | Placement at the actual row preserves any marked base and puts exactly the surviving suffix sounds after it.
-- coverage: 3.1.3 | suffix_trace | In this initial accent pass san, kyac and kāmyac get a single udātta in the suffix.
-- coverage: 3.1.4 | suffix_trace | Am has the sup exception. The independently detected p marker makes śap, ṭāp and tip low.
-- connects: Panini.Batch.B008 | Panini.Batch.B032 | suffix_trace | Compute the actual marker list and pass its p test to placement on the overt sounds, without losing a surviving phone.
theorem suffix_trace (a : Suffix) (b : List B032.Marked) :
    place a.row .introduce b a = some (append b a) ∧
    (append b a).take b.length = b ∧
    ((append b a).drop b.length).map Prod.fst = a.sounds ∧
    a.sounds.length = (a.analysis.flatMap B008.Piece.overt).length ∧
    (a.pit = true ↔ a = .shap ∨ a = .tip ∨ a = .tap) ∧
    ((append b a).drop b.length).filterMap Prod.snd = [a.localPitch] := by
  have hp := B032.suffix_position b a.sounds (a == .am) a.pit
  refine ⟨(place_iff _ _ _ _ _).mpr ⟨?_, ?_, rfl, rfl⟩, hp.1, hp.2, ?_⟩
  · cases a <;> decide
  · cases a <;> decide
  · simp only [append, B032.attach, List.drop_left]
    cases a <;> decide

def charOf : B032.Sound → Char
  | .consonant c | .vowel c => c

def exponent (a : Suffix) : String :=
  String.mk (((place a.row .introduce [] a).getD []).map (charOf ∘ Prod.fst))

theorem initial_exception :
    exponent .kyac = "ya" ∧ exponent .kamyac = "kāmya" ∧
    B008.surface (.affix false false) Suffix.kamyac.citation =
      [B008.oral .aa, .c (.stop .labial .nasal), .c .y, B008.oral .a] ∧
    append [] .kamyac =
      [(.consonant 'k', none), (.vowel 'ā', some .udatta), (.consonant 'm', none),
       (.consonant 'y', none), (.vowel 'a', none)] := by decide

/-! ## The lexical san series

We pass the root and the marker-free sa together to the chapter-six
copy operation. The reduced copy gets the ordinary san vowel first.
The lengthening of 3.1.6 applies to that copy. The lexical base is
handled separately, including the change of j before s, aspiration
transfer in badh, and internal n before s. We spell the stems at this
boundary, before selection of any personal ending. There is no iṭ here.

* https://sanskritvidya.com/panini/6/1/9
* https://sanskritvidya.com/panini/7/4/62
* https://sanskritvidya.com/panini/7/4/79
* https://sanskritvidya.com/panini/8/2/37
* https://sanskritvidya.com/panini/8/3/24
-/

def block : B032.Root → Option B123.Block
  | .gup => some ⟨[.g], .u, [.p]⟩
  | .tij => some ⟨[.t], .i, [.j]⟩
  | .kit => some ⟨[.k], .i, [.t]⟩
  | .man => some ⟨[.m], .aa, [.n]⟩
  | .badh => some ⟨[.b], .a, [.dh]⟩
  | .dan => some ⟨[.d], .aa, [.n]⟩
  | .shan => some ⟨[.sh], .aa, [.n]⟩
  | .other => none

/-- The sound table, the san context class, and SLP1 agree on the
single-consonant onsets of this inventory. -/
def onset : B123.C → Option (Sound × B180.C × Char)
  | .g => some (.g, .other, 'g')
  | .t => some (.t, .t, 't')
  | .k => some (.k, .other, 'k')
  | .m => some (.m, .m, 'm')
  | .b => some (.b, .b, 'b')
  | .d => some (.d, .d, 'd')
  | .sh => some (.«ś», .sh, 'S')
  | _ => none

def nucleus : B123.V → Option (B179.Vowel × B180.Vowel × Char)
  | .u => some (.u, .u, 'u')
  | .i => some (.i, .i, 'i')
  | .a => some (.a, .a, 'a')
  | .aa => some (.aa, .aa, 'A')
  | _ => none

def coda : B123.C → Option (Sound × Char)
  | .p => some (.p, 'p')
  | .j => some (.j, 'j')
  | .t => some (.t, 't')
  | .n => some (.n, 'n')
  | .dh => some (.dh, 'D')
  | _ => none

def onsetText : Sound → Option String
  | .j => some "j" | .t => some "t" | .c => some "c"
  | .m => some "m" | .b => some "b" | .d => some "d" | .«ś» => some "ś"
  | _ => none

def reduced (b : B123.Block) : List B180.Copy := Id.run do
  let [x] := b.onset | return []
  let [finalC, .s] := b.coda | return []
  let some (initialC, f, _) := onset x | return []
  let some (v, next, _) := nucleus b.vowel | return []
  let some (z, _) := coda finalC | return []
  let cp := B179.reduceCopy .other false ⟨[initialC], v, [z, .s]⟩
  let [repeated] := cp.onset | return []
  let some o := onsetText repeated | return []
  let vowel ← match cp.v with
    | .a => pure B180.Vowel.a
    | .i => pure .i
    | .u => pure .u
    | _ => return []
  return B180.sanStage .san ⟨o, vowel⟩ (.single f) next

def host (b : B123.Block) : B123.Host :=
  .two b.onset b.vowel (b.coda ++ [.s]) .a []

def source (r : B032.Root) : Suffix :=
  if r ∈ [B032.Root.man, .badh, .dan, .shan] then .longSan else .shortSan

def copies (r : B032.Root) : Option B123.Copies := do
  let b ← block r
  guard (exponent (source r) = "sa")
  let .copied z := B123.advance .san (.root 0 (host b)) | none
  return z

def shortCopy (r : B032.Root) : List B180.Copy :=
  (copies r).toList.flatMap fun z => reduced z.first

-- coverage: 6.1.9 | copy_nucleus | For all seven consonant-initial lexical san roots the selected first portion reduces to a single copy.
-- connects: Panini.Batch.B123 | Panini.Batch.B179 | copy_nucleus | Reduce the actual first block, including the final consonant and s in its coda.
-- connects: Panini.Batch.B180 | Panini.Batch.B032 | copy_nucleus | The ordinary san computation independently agrees with the vowel assumed before 3.1.6 lengthening in all seven lexical entries.
theorem copy_nucleus (r : B032.Root) (hr : r ≠ .other) :
    (shortCopy r).map B180.Copy.vowel =
      [if B032.abhyasaVowel r = 'u' then .u else .i] := by
  cases r <;> first | contradiction | decide

/-- The velar and dental outputs below stand before ṣ and s respectively.
A non-num anusvāra is opaque in this test. -/
def cluster (c : Char) : Option String :=
  if c = 'n' then
    if B192.nasals .internal [] .dental (.sib .dental) [.vowel .a] = [.anusvara] then
      some "ṃsa" else none
  else do
    let (x, p, v, asp) ← match c with
      | 'p' => some (Sound.p, B200.Place.labial, false, false)
      | 't' => some (.t, .dental, false, false)
      | 'g' => some (.g, .velar, true, false)
      | 'D' => some (.dh, .dental, true, true)
      | _ => none
    let [.sound _, .sound sib, .sound .a] := B194.inflect .affix [.sound x] [.sound .a] | none
    let initial ← match B200.before p v asp sib with
      | .k => some "k" | .t => some "t" | .p => some "p" | _ => none
    let ending ← match sib with
      | .«ṣ» => some "ṣa" | .s => some "sa" | _ => none
    return initial ++ ending

/-- Interpret only the SLP1 outputs reachable at this stage. -/
def spell : Char → String
  | 'S' => "ś" | 'B' => "bh" | 'A' => "ā"
  | c => String.singleton c

def remainder (z : B123.Copies) : Option String := do
  let [x] := z.second.onset | none
  let [finalC, .s] := z.second.coda | none
  guard (z.pre = [] ∧ z.post = [.vow .a])
  let (_, _, a) ← onset x
  let (_, _, b) ← nucleus z.second.vowel
  let (_, c) ← coda finalC
  let ctx := B187.verb (String.mk [a, b, c])
  let j : B187.Joint := ⟨[a, b], c, ['s', 'a']⟩
  let [last] := B187.finals ctx j | none
  let changed := B187.shift ctx {j with last}
  let tail ← cluster changed.last
  return String.join (changed.lead.map spell) ++ tail

def lexical (r : B032.Root) (s : B032.Sense) : List String := Id.run do
  let some (.san, v) := B032.lexicalSan r s | return []
  let some z := copies r | return []
  let some rest := remainder z | return []
  return (reduced z.first).map fun cp =>
    (if v = 'ī' then (cp.withVowel .ii).text else cp.text) ++ rest

/-- Independent comparison spellings of the derived stems. -/
def stems : B032.Root → List String
  | .gup => ["jugupsa"]
  | .tij => ["titikṣa"]
  | .kit => ["cikitsa"]
  | .man => ["mīmāṃsa"]
  | .badh => ["bībhatsa"]
  | .dan => ["dīdāṃsa"]
  | .shan => ["śīśāṃsa"]
  | .other => []

-- coverage: 3.1.5 | lexical_eq | Only the specified senses of gup, tij and kit yield the three short-copy lexical stems in this branch.
-- coverage: 3.1.6 | lexical_eq | The sense-matched mān, badh, dān and śān branches lengthen the i of the reduced copy, preserving the vowel of the root.
-- connects: Panini.Batch.B032 | Panini.Batch.B123 | lexical_eq | The lexical sense gate determines which doubled san hosts are admitted.
-- connects: Panini.Batch.B187 | Panini.Batch.B194 | lexical_eq | Velarization of final j in tij supplies the trigger for ṣ of the san exponent.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | lexical_eq | Aspiration transfer on the retained portion of badh precedes the change of dh to t before s.
theorem lexical_eq (r : B032.Root) (s : B032.Sense) :
    lexical r s = if B032.sanSense r = some s then stems r else [] := by
  cases r <;> cases s <;> decide

theorem lexical_unique {r t : B032.Root} {s u : B032.Sense} {w : String}
    (h : w ∈ lexical r s) (k : w ∈ lexical t u) : r = t ∧ s = u := by
  rw [lexical_eq] at h k
  split at h <;> try contradiction
  split at k <;> try contradiction
  rename_i hr ht
  have disj : ∀ z ∈ stems r, z ∈ stems t → r = t := by
    cases r <;> cases t <;> decide
  have e := disj w h k
  subst t
  exact ⟨rfl, Option.some.inj (hr.symm.trans ht)⟩

/-! ## Optional desire constructions

Unlike lexical san these choices always include declining the construction.
The analytic option is represented by none. For a verbal base assume
a simple non-desiderative. For a nominal take the bare stem of an ordinary
single subanta, distinct from a phrase. The second participant is the
agent of the desired action or the beneficiary of a desired object. -/

def project : Option B032.Affix → Option (Option B053.Extension)
  | none => some none
  | some .san => some (some .san)
  | some .kyac => some (some .kyac)
  | some .kamyac => some (some .kamyac)
  | _ => none

def menu (b : B032.Base) (r : B032.Role) (i j : Nat) : List (Option B053.Extension) :=
  (B032.choose b r (.wish i j)).filterMap project

-- coverage: 3.1.7 | menu_eq | For simple non-desiderative roots the synthetic san route needs a desired action as object and a common agent. Declining remains available.
-- coverage: 3.1.8 | menu_eq | Kyac occurs in the ordinary single-subanta object branch for oneself. An entire phrase fails this test.
-- coverage: 3.1.9 | menu_eq | Kāmyac is coavailable with kyac in this domain, alongside declining both.
-- connects: Panini.Batch.B032 | Panini.Batch.B053 | menu_eq | Retain the permitted derivational histories as distinct sanādi extensions, without turning analytic alternatives into affixes.
theorem menu_eq (b : B032.Base) (r : B032.Role) (i j : Nat) :
    menu b r i j = if r = .object ∧ i = j then
      match b with
      | .root => [none, some .san]
      | .subanta => [none, some .kyac, some .kamyac]
      | .phrase => [none]
    else [none] := by
  by_cases h : r = .object ∧ i = j <;> cases b <;>
    simp [menu, B032.choose, B032.optional, project, h]

def actionPaths (stem : String) (b : B032.Base) (r : B032.Role) (i j : Nat)
    (f : Bool) (u : B053.Use) : List (B053.Extension × B053.Affix) :=
  (menu b r i j).filterMap fun x => do
    let ext ← x
    let k ← B053.regular f u (.derived stem ext)
    return (ext, k)

-- coverage: 3.3.102 | actions_iff | The selected san, kyac or kāmyac history enables the feminine a override under the B053 meaning conditions. Declining supplies no such history.
-- connects: Panini.Batch.B032 | Panini.Batch.B053 | actions_iff | Both formation of the desiderative and eligibility of the subsequent feminine nominal must succeed for a synthetic path to survive.
theorem actions_iff (stem : String) (b : B032.Base) (r : B032.Role) (i j : Nat)
    (f : Bool) (u : B053.Use) (e : B053.Extension) (k : B053.Affix) :
    (e, k) ∈ actionPaths stem b r i j f u ↔
      some e ∈ menu b r i j ∧ f = true ∧ B053.eligible u = true ∧ k = .a := by
  rw [actionPaths, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | none => contradiction
    | some s =>
      by_cases hf : f = true ∧ B053.eligible u = true
      · simp [B053.regular, B053.selectsA, hf] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hx, hf.1, hf.2, rfl⟩
      · simp [B053.regular, hf] at h
  · rintro ⟨hx, hf, hu, rfl⟩
    exact ⟨some e, hx, by simp [B053.regular, B053.selectsA, hf, hu]⟩

/-- Verify the singular accusative citation, then apply the internal
suP rule in the derived root. The ordinary short-a lemma is b ++ "a".
The input is at the morphological boundary before word-level sandhi. -/
def base (b : String) : Option String := do
  let some (.plain x, .nominal sup) := B063.attach .acc .sg (.plain (b ++ "a")) | none
  guard (sup = Suffix.am.name)
  let inside := B031.internal .inDhatu (.sup .acc .sg)
  return x ++ String.join (inside.visible (exponent .am))

-- coverage: 2.4.71 | base_eq | The singular am of an ordinary desired object loses the entire exponent in the nominal verb.
-- connects: Panini.Batch.B063 | Panini.Batch.B031 | base_eq | The same supplied accusative slot first passes nominal attachment and then undergoes internal luk.
theorem base_eq (b : String) : base b = some (b ++ "a") := by
  change some (b ++ "a" ++ "") = _
  simp

/-- Eligible ordinary wishes only. Hunger, thirst, greed, Vedic and
lexically exceptional readings are outside this renderer. -/
def synthetic (b : String) (e : B053.Extension) : Option String := do
  let x ← base b
  match e with
  | .kyac => return B178.ordinary ⟨String.mk x.data.dropLast, .a⟩ .kyac ++ exponent .kyac
  | .kamyac => return x ++ exponent .kamyac
  | .san => none

-- coverage: 7.4.33 | synthetic_eq | The short final a of the desired noun becomes ī before kyac, while kāmyac retains its initial consonant and the noun retains its a.
-- connects: Panini.Batch.B008 | Panini.Batch.B178 | synthetic_eq | Actual surviving exponents follow the appropriately conditioned base after internal suP loss.
theorem synthetic_eq (b : String) :
    synthetic b .kyac = some (b ++ "īya") ∧
    synthetic b .kamyac = some (b ++ "akāmya") ∧ synthetic b .san = none := by
  simp only [synthetic, base_eq, Option.bind_some]
  change some (B178.ordinary ⟨String.mk (b ++ "a").data.dropLast, .a⟩ .kyac ++ "ya") = _ ∧
    some (b ++ "a" ++ "kāmya") = _ ∧ none = (none : Option String)
  have h : (b ++ "a").data.dropLast = b.data := by
    change (b.data ++ ['a']).dropLast = _
    simp
  rw [h, B178.ordinaryKyacA b |>.1, String.append_assoc, String.append_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-! ## Two continuations of a nominal verb

The present branch assumes regular śap and tip. The action branch takes
the suffix a of 3.3.102, dropping final a of the derived root under
6.4.48. In our kyac case the y follows a vowel. In kāmyac it is internal
to the affix. Neither falls under loss of a consonant-preceded ya affix.
We then check the feminine ṭāp prescription and compute the a + ā
junction. Only the trigger comparison with short a is used from the
SLP1 operation B153.loseA, so all earlier IAST letters are opaque.
-/

def present (x : String) : List String :=
  match x.data.reverse, (exponent .shap).data with
  | 'a' :: cs, ['a'] =>
    VowelJunction.surfaces (String.mk cs.reverse) .internal false .a .a (exponent .tip)
  | _, _ => []

def feminine (x : String) (k : B053.Affix) : List String :=
  if k = .a then
    let before := String.mk (B153.loseA x.data)
    let stem := before ++ exponent .action
    if .extended stem .tap ∈ B063.proposals .feminine (.regular stem []) ∧
        exponent .action = "a" ∧ exponent .tap = "ā" then
      VowelJunction.surfaces before .internal false .a .aa ""
    else []
  else []

private theorem tap (b : String) :
    B063.proposals .feminine (.regular (b ++ "a") []) = [.extended (b ++ "a") .tap] := by
  have last : (b ++ "a").toList.getLast? = some 'a' := by
    change (b.data ++ ['a']).getLast? = _
    simp
  apply (B063.tapShortA _ last _).1
  intro h
  have hs : ∀ w ∈ B063.svasradi, w.toList.getLast? ≠ some 'a' := by decide
  exact hs _ h last

-- coverage: 6.1.97 | continuations | In the supplied present the final a before the surviving a of śap gives one short vowel.
-- connects: Panini.Batch.B153 | Panini.Batch.B063 | continuations | Removing a before the action suffix and adding the new a produces a regular ṭāp input.
-- connects: Panini.Batch.B032 | Panini.Grammar.VowelJunction | continuations | The surviving śap, tip and ṭāp exponents yield different vowel contacts for the two continuations.
theorem continuations (b : String) :
    present (b ++ "a") = [b ++ "ati"] ∧ feminine (b ++ "a") .a = [b ++ "ā"] := by
  have h : (b ++ "a").data.reverse = 'a' :: b.data.reverse := by
    change (b.data ++ ['a']).reverse = _
    simp
  have h' : String.mk (B153.loseA (b ++ "a").data) = b := by
    simp [B153.loseA, h]
  constructor
  · rw [present, h]
    change [String.mk b.data.reverse.reverse ++ "a" ++ "ti"] = _
    rw [List.reverse_reverse, String.append_assoc]
    rfl
  · have ha : exponent .action = "a" := by decide
    have ht : exponent .tap = "ā" := by decide
    simp only [feminine, h', ha, ht, tap, List.mem_singleton, and_self, if_true]
    change [b ++ "ā" ++ ""] = _
    simp

/-- Pair the two continuations of the very same derived root, without
crossing a kyac verb with a kāmyac action noun. The retained declined
option in menu has no synthetic pair. -/
def family (b : String) (r : B032.Role) (i j : Nat) : List (String × String) :=
  (actionPaths (b ++ "a") .subanta r i j true B053.action).flatMap fun path =>
    (synthetic b path.1).toList.flatMap fun x =>
      (present x).flatMap fun verb =>
        (feminine x path.2).map fun noun => (verb, noun)

-- connects: Panini.Batch.B032 | Panini.Batch.B053 | family_eq | The wish test determines two synthetic histories, each retained into its own feminine event noun.
-- connects: Panini.Batch.B178 | Panini.Grammar.VowelJunction | family_eq | The vowel conditioned by kyac survives in both the verb and the action noun, in contrast to the kāmyac pair.
theorem family_eq (b : String) (r : B032.Role) (i j : Nat) :
    family b r i j = if r = .object ∧ i = j then
      [(b ++ "īyati", b ++ "īyā"), (b ++ "akāmyati", b ++ "akāmyā")] else [] := by
  have h : actionPaths (b ++ "a") .subanta r i j true B053.action =
      if r = .object ∧ i = j then [(.kyac, .a), (.kamyac, .a)] else [] := by
    rw [actionPaths, menu_eq]
    split <;> rfl
  rw [family, h]
  split
  · have ky : b ++ "īya" = b ++ "īy" ++ "a" := by rw [String.append_assoc]; rfl
    have ka : b ++ "akāmya" = b ++ "akāmy" ++ "a" := by rw [String.append_assoc]; rfl
    simp only [List.flatMap_cons, List.flatMap_nil, (synthetic_eq b).1, (synthetic_eq b).2.1,
      Option.toList_some, ky, ka, (continuations _).1, (continuations _).2, List.map_cons,
      List.map_nil, List.append_nil, List.cons_append, List.nil_append]
    simp only [String.append_assoc]
    rfl
  · rfl

example :
    family "putr" .object 1 1 =
      [("putrīyati", "putrīyā"), ("putrakāmyati", "putrakāmyā")] ∧
    family "putr" .object 1 2 = [] ∧ family "putr" .agent 1 1 = [] ∧
    menu .phrase .object 1 1 = [none] ∧
    actionPaths "kṛ" .root .object 1 1 true B053.action = [(.san, .a)] ∧
    actionPaths "kṛ" .root .object 1 2 true B053.action = [] ∧
    actionPaths "putra" .subanta .object 1 1 false B053.action = [] := by decide

example :
    lexical .man .jijnasa = ["mīmāṃsa"] ∧ lexical .man .therapy = [] ∧
    lexical .gup .ninda = ["jugupsa"] ∧ lexical .gup .other = [] ∧
    lexical .badh .vairupya = ["bībhatsa"] ∧
    place 624 .base [] .shortSan = none ∧ place 620 .introduce [] .kyac = none ∧
    place 2441 .introduce [] .kamyac = none := by decide

private theorem cancel (b x y : String) (h : b ++ x = b ++ y) : x = y := by
  have hd := congrArg String.data h
  simp only [String.data_append] at hd
  exact congrArg String.mk (List.append_inj_right hd rfl)

/-- For a fixed input each member of the pair determines the other.
In particular the analytic option cannot be misread as a third pair. -/
theorem family_inverse {b v w x y : String} {r : B032.Role} {i j : Nat}
    (hx : (v, x) ∈ family b r i j) (hy : (w, y) ∈ family b r i j) :
    (r = .object ∧ i = j) ∧ (v = w ↔ x = y) := by
  rw [family_eq] at hx hy
  by_cases h : r = .object ∧ i = j
  · refine ⟨h, ?_⟩
    simp [h] at hx hy
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · constructor <;> intro he <;> have hc := cancel _ _ _ he <;> contradiction
    · constructor <;> intro he <;> have hc := cancel _ _ _ he <;> contradiction
    · simp
  · simp [h] at hx

end Panini.Derivation.SuffixDomain
