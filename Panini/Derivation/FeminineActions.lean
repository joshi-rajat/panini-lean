import Panini.Batch.B053
import Panini.Batch.B054
import Panini.Batch.B126
import Panini.Batch.B128
import Panini.Batch.B154
import Panini.Batch.B159
import Panini.Batch.B165
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B176
import Panini.Batch.B200
import Panini.Integration.Retroflex
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction
import Panini.Derivation.Feminine
import Panini.Derivation.WordBoundaries
import Panini.Derivation.SuffixDomain

/-!
# Feminine event nouns, their direct cells and their inverse

For 3.3.98–107 use the Kāśikā's lexical readings, including the three
alternatives for kṛ, the sense qualifications on bhid and chid and
retention of yuc beside aṅ for the cinti group. Roots, meanings, seṭ
status, derived history and the choice of register are supplied.
The ordinary pause forms below omit accent, even when the derivation
retains an accent instruction. A mantra contrast at stem selection
does not turn on Vedic inflection. No later contextual exception is
in force. The lexical vocabulary is a sample, not a gaṇa enumeration.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.103.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.106.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.107.htm
-/

namespace Panini.Derivation.FeminineActions
open Panini.Batch Panini.Grammar Panini.Integration
open B160 (Direct Count)

inductive Affix where
  | ktin | kyap | sha | a | ang | yuc
  deriving DecidableEq, Repr

inductive Class where
  | shortI | longA
  deriving DecidableEq, Repr

def family : Affix → Class
  | .ktin => .shortI
  | _ => .longA

/-- The body omits the final i of ktin or the thematic a before ṭāp. -/
structure Path where
  affix : Affix
  body : String
  tone : B053.Accent := .unmarked
  deriving DecidableEq, Repr

def Path.stem (p : Path) :=
  match family p.affix with
  | .shortI => p.body ++ "i"
  | .longA => Feminine.stem p.body .tap

/-! ## Inflection

Reuse the ordinary āp direct cells of Feminine. For the short i stem
the two as endings require different derivations. Śas allows the long
merger, jas first leaves i + as available for guṇa, then e + a gives aya.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.106.htm .
-/

def finishI : List Char → List String
  | ['i','s'] => Paradigm.pause "is"
  | ['i','m'] => ["im"]
  | ['I'] => ["ī"]
  | ['I','s'] => Paradigm.pause "īs"
  | ['i','a','s'] =>
    (B176.decline (.short "" .i .fem) .jas).flatMap fun e =>
      if e.last = "e" ∧ e.ending = "as" then
        (VowelJunction.surfaces "" .internal false .e .a "s").flatMap Paradigm.pause
      else []
  | _ => []

def iTails (d : Direct) (n : Count) : List String :=
  let e := B160.directEnding ⟨['i'], .common, false⟩ d n
  (Feminine.localSup? e).toList.flatMap fun s =>
    (B128.nominal .i .short s .fem .ordinary).flatMap finishI

def decline (b : String) (c : Class) (d : Direct) (n : Count) : List String :=
  match c with
  | .shortI => (iTails d n).map (b ++ ·)
  | .longA => Feminine.inflect b .tap d n

def tail : Class → Direct → Count → String
  | .shortI, .nom, .sg => "iḥ"
  | .shortI, .acc, .sg => "im"
  | .shortI, _, .du => "ī"
  | .shortI, .nom, .pl => "ayaḥ"
  | .shortI, .acc, .pl => "īḥ"
  | .longA, d, n => Feminine.tail .tap d n

-- connects: Panini.Batch.B128 | Panini.Batch.B176 | cells | With short i, the jas exception feeds guṇa while śas instead leaves long ī plus s.
-- connects: Panini.Derivation.Feminine | Panini.Batch.B128 | cells | Compare ordinary ṭāp cells with the independently computed feminine short i contacts.
theorem cells (b : String) (c : Class) (d : Direct) (n : Count) :
    decline b c d n = [b ++ tail c d n] := by
  cases c with
  | longA => exact Feminine.inflect_eq b .tap d n
  | shortI => cases d <;> cases n <;> rfl

def forms (paths : List Path) (d : Direct) (n : Count) : List String :=
  paths.flatMap fun p => decline p.body (family p.affix) d n

theorem forms_eq (paths : List Path) (d : Direct) (n : Count) :
    forms paths d n = paths.map (fun p => p.body ++ tail (family p.affix) d n) := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    simp [forms, cells] at ih ⊢
    exact ih

/-- Direct duals and ā plurals neutralize the case contrast. -/
def visible (c : Class) (d : Direct) (n : Count) : Option Direct :=
  if n = .du ∨ (n = .pl ∧ c = .longA) then none else some d

structure Analysis where
  body : String
  kind : Class
  number : Count
  row : Option Direct
  deriving DecidableEq, Repr

def parse (w : String) : Option Analysis :=
  match w.data.reverse with
  | 'ḥ' :: 'i' :: b => some ⟨String.mk b.reverse, .shortI, .sg, some .nom⟩
  | 'm' :: 'i' :: b => some ⟨String.mk b.reverse, .shortI, .sg, some .acc⟩
  | 'ī' :: b => some ⟨String.mk b.reverse, .shortI, .du, none⟩
  | 'ḥ' :: 'a' :: 'y' :: 'a' :: b => some ⟨String.mk b.reverse, .shortI, .pl, some .nom⟩
  | 'ḥ' :: 'ī' :: b => some ⟨String.mk b.reverse, .shortI, .pl, some .acc⟩
  | 'ā' :: b => some ⟨String.mk b.reverse, .longA, .sg, some .nom⟩
  | 'm' :: 'ā' :: b => some ⟨String.mk b.reverse, .longA, .sg, some .acc⟩
  | 'e' :: b => some ⟨String.mk b.reverse, .longA, .du, none⟩
  | 'ḥ' :: 'ā' :: b => some ⟨String.mk b.reverse, .longA, .pl, none⟩
  | _ => none

theorem read_back (b : String) (c : Class) (d : Direct) (n : Count) :
    parse (b ++ tail c d n) = some ⟨b, c, n, visible c d n⟩ := by
  cases c <;> cases d <;> cases n <;> simp [parse, tail, Feminine.tail, visible]


/-- Exact ambiguity, even when analyses come from different roots. -/
theorem collision (x y : Path) (d e : Direct) (n m : Count) :
    x.body ++ tail (family x.affix) d n = y.body ++ tail (family y.affix) e m ↔
      x.body = y.body ∧ family x.affix = family y.affix ∧ n = m ∧
        (d = e ∨ n = .du ∨ n = .pl ∧ family x.affix = .longA) := by
  constructor
  · intro h
    have eq := congrArg parse h
    rw [read_back, read_back] at eq
    obtain ⟨b, c, r, a⟩ := Analysis.mk.inj (Option.some.inj eq)
    refine ⟨b, c, r, ?_⟩
    rw [← c, ← r] at a
    unfold visible at a
    split at a
    · exact Or.inr (by assumption)
    · exact Or.inl (Option.some.inj a)
  · rintro ⟨b, c, rfl, h⟩
    rw [← b, ← c]
    rcases h with rfl | rfl | ⟨rfl, a⟩
    · rfl
    · cases family x.affix <;> cases d <;> cases e <;> rfl
    · rw [a]
      cases d <;> cases e <;> rfl

/-- Query the prior list without deduplicating derivational histories. -/
def recover (paths : List Path) (w : String) : List Path :=
  paths.filter fun p =>
    (parse w).any fun a => decide (p.body = a.body ∧ family p.affix = a.kind)

theorem recover_iff (paths : List Path) (p q : Path) (d : Direct) (n : Count) :
    q ∈ recover paths (p.body ++ tail (family p.affix) d n) ↔
      q ∈ paths ∧ q.body = p.body ∧ family q.affix = family p.affix := by
  simp [recover, read_back]

theorem inversion (paths : List Path) (w : String) (d : Direct) (n : Count)
    (h : w ∈ forms paths d n) :
    ∃ p ∈ recover paths w,
      parse w = some ⟨p.body, family p.affix, n, visible (family p.affix) d n⟩ := by
  rw [forms_eq] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, (recover_iff ..).mpr ⟨hp, rfl, rfl⟩, read_back ..⟩

/-! ## The lexical branch

B053 supplies the internal root alternants. We check every stem against
the output class and preserve its accent label, even when not pronounced
in the ordinary citation. A lexical analysis rejected by B053 supplies
no substitute regular candidate in this function.
-/

def from53 : B053.Affix → Option Affix
  | .ktin => some .ktin | .kyap => some .kyap | .sha => some .sha
  | .a => some .a | _ => none

def from54 : B054.Affix → Option Affix
  | .ktin => some .ktin | .kyap => some .kyap | .sha => some .sha
  | .ang => some .ang | .yuc => some .yuc | _ => none

def importForm (x : B053.Form) : Option Path := do
  let k ← from53 x.krt
  let p : Path := ⟨k, String.mk x.stem.data.dropLast, x.tone⟩
  if p.stem = x.stem then some p else none

def lexical (u : B053.Use) (left root : String) (mantra : Bool := false) : List Path :=
  (B053.feminineForms u mantra left root).filterMap importForm

theorem preserved (u : B053.Use) (left root : String) (m : Bool) (p : Path) :
    p ∈ lexical u left root m →
      ∃ x ∈ B053.feminineForms u m left root,
        from53 x.krt = some p.affix ∧ x.stem = p.stem ∧ x.tone = p.tone := by
  intro h
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp h
  refine ⟨x, hx, ?_⟩
  cases ha : from53 x.krt <;> simp [importForm, ha] at e
  obtain ⟨eq, rfl⟩ := e
  exact ⟨rfl, eq.symm, rfl⟩

theorem no_agents (left root : String) (m name : Bool) (d : Direct) (n : Count) :
    forms (lexical ⟨.agent, name⟩ left root m) d n = [] := by
  simp [forms_eq, lexical, B053.no_agent]

/-- The augment belongs to the root. A cited p in kyap survives as a
trigger even when the overt affix is just ya. -/
def withT (r : String) (x : B126.Phone) : String :=
  let aff : B126.Affix := ⟨.krt, [.k, .p], [.p .y, .p .a]⟩
  if B126.beforeKrt [] x aff = [x, .p .t] then r ++ "t" else r

theorem tuk (r : String) (x : B126.Phone) :
    withT r x = if x.short then r ++ "t" else r := by
  simp [withT, B126.beforeKrt]

-- coverage: 3.3.98 | actions | Vraj and yaj event stems carry the suffix accent and ā. The instrumental yaj control is short i.
theorem actions (d : Direct) (n : Count) :
    lexical B053.action "" "vraj" = [⟨.kyap, "vrajy", .suffix⟩] ∧
    forms (lexical B053.action "" "yaj") d n = ["ijy" ++ tail .longA d n] ∧
    forms (lexical ⟨.instrument, true⟩ "" "yaj") d n = ["iṣṭ" ++ tail .shortI d n] := by
  simp only [forms_eq]
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 3.3.99 | naming | The locus sam-aj, two ni histories and bare name bases retain their suffix accent. The short-vowel name stems bear t.
-- connects: Panini.Batch.B053 | Panini.Batch.B126 | naming | Compare three of the nine naming stems with the independently conditioned tuk insertion.
theorem naming :
    B053.nameSamples.map (fun p => lexical ⟨.event, true⟩ p.1 p.2) =
      ["samajy", "niṣady", "nipaty", "many", "vidy", withT "su" (.p .u) ++ "y",
        "śayy", withT "bhṛ" (.p .«ṛ») ++ "y", withT "i" (.p .i) ++ "y"].map
          (fun b => [⟨.kyap, b, .suffix⟩]) ∧
    lexical ⟨.locus, true⟩ "sam" "aj" = [⟨.kyap, "samajy", .suffix⟩] ∧
    lexical ⟨.locus, false⟩ "sam" "aj" = [] ∧ lexical ⟨.locus, true⟩ "ni" "aj" = [] ∧
    lexical B053.action "" "man" = [⟨.ktin, "mat", .initial⟩] := by decide

def kr (name : Bool) := lexical ⟨.event, name⟩ "" "kṛ"

-- coverage: 3.3.100 | alternatives | The three kṛ analyses produce different bodies and preserve two inflection classes.
-- connects: Panini.Batch.B053 | Panini.Batch.B054 | alternatives | Both selectors retain exactly śa, kyap and ktin on their shared kṛ event input.
theorem alternatives (name : Bool) (d : Direct) (n : Count) :
    (kr name).map Path.affix = (B054.feminine .kr).filterMap from54 ∧
    forms (kr name) d n = ["kriy" ++ tail .longA d n,
      (withT "kṛ" (.p .«ṛ») ++ "y") ++ tail .longA d n,
      "kṛt" ++ tail .shortI d n] := by
  rw [forms_eq]
  cases name <;> exact ⟨rfl, rfl⟩

theorem kr_inverse (name : Bool) (p : Path) (hp : p ∈ kr name) (d : Direct) (n : Count) :
    recover (kr name) (p.body ++ tail (family p.affix) d n) = [p] := by
  have fixed : kr name = [⟨.sha,"kriy",.unmarked⟩, ⟨.kyap,"kṛty",.unmarked⟩,
      ⟨.ktin,"kṛt",.unmarked⟩] := by cases name <;> rfl
  rw [fixed] at hp ⊢
  simp at hp
  simp only [recover, read_back]
  rcases hp with rfl | rfl | rfl <;> rfl

-- coverage: 3.3.101 | wish | Śa without yak in ordinary icchā contrasts with mantra iṣṭi. A named instrument also has a ktin analysis.
theorem wish (d : Direct) (n : Count) :
    forms (lexical B053.action "" "iṣ") d n = ["icch" ++ tail .longA d n] ∧
    forms (lexical B053.action "" "iṣ" true) d n =
      forms (lexical ⟨.instrument, true⟩ "" "yaj") d n ∧
    lexical B053.action "" "iṣ" true ≠ lexical ⟨.instrument, true⟩ "" "iṣ" ∧
    forms (lexical B053.action "" "iṣ" true) d n =
      forms (lexical ⟨.instrument, true⟩ "" "iṣ") d n := by
  simp only [forms_eq]
  exact ⟨rfl, rfl, by decide, rfl⟩


/-! ## Derived and heavy bases

The desire branch uses the supplied post-san body cikīrṣ for kṛ and
the two post-derivational bodies putrīy and putrakāmy. It recomputes
the licensing of their formation and of the feminine action noun.
For 3.3.103 take the vārttika on niṣṭhā, using B165's kta test with
the bhāva setting as a probe of iṭ. Restrict this to cases without special
role-sensitive iṭ alternatives. We assume the regular roots here
have unchanged written bodies before a or ti, no intervening operation,
and no lexical override.
https://avg-sanskrit.org/sutras/3-3-103.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.14.htm
-/

def desire (verbal : Bool) (role : B032.Role) (i j : Nat) : List Path :=
  let b := if verbal then B032.Base.root else .subanta
  let root := if verbal then "kṛ" else "putra"
  (SuffixDomain.actionPaths root b role i j true B053.action).filterMap fun entry =>
    match entry with
    | (.san, .a) => some ⟨.a, "cikīrṣ", .unmarked⟩
    | (.kyac, .a) => some ⟨.a, "putrīy", .unmarked⟩
    | (.kamyac, .a) => some ⟨.a, "putrakāmy", .unmarked⟩
    | _ => none

-- coverage: 3.3.102 | desire_eq | On the supplied kṛ and putra bodies only a licensed desiderative history gives the feminine a.
-- connects: Panini.Derivation.SuffixDomain | Panini.Derivation.Feminine | desire_eq | Keep the one san or two nominal desiderative paths through feminine inflection.
theorem desire_eq (v : Bool) (role : B032.Role) (i j : Nat) (d : Direct) (n : Count) :
    forms (desire v role i j) d n = if role = .object ∧ i = j then
      if v then ["cikīrṣ" ++ tail .longA d n]
      else ["putrīy" ++ tail .longA d n, "putrakāmy" ++ tail .longA d n]
    else [] := by
  rw [forms_eq]
  by_cases h : role = .object ∧ i = j <;> cases v <;>
    simp only [desire, SuffixDomain.actionPaths, SuffixDomain.menu_eq, h, ↓reduceIte] <;> rfl

def slp : B126.Phone → Char
  | .p x => B175.code x | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def iast : B126.Phone → String
  | .p x => Visarga.iast x | .aa => "ā" | .ii => "ī" | .uu => "ū" | .rr => "ṝ"

def source (xs : B126.Form) (m : B165.ItMarker) (low : Bool) : B165.Root :=
  B165.root (String.mk (xs.map slp)) m low

def setTest (r : B165.Root) := decide ("ita" ∈ B165.slot r (.kta .bhava))

def simple (xs : B126.Form) (m : B165.ItMarker) (low : Bool) : List Path :=
  let r := source xs m low
  let b := String.join (xs.map iast)
  match WordBoundaries.feminine xs (setTest r) with
  | some .a => [⟨.a, b, .unmarked⟩]
  | some .ktin =>
    if B165.slot r .ktin = ["ti"] then [⟨.ktin, b ++ "t", .unmarked⟩] else []
  | _ => []

-- coverage: 3.3.103 | heavy | The regular a branch requires a heavy vowel, a final consonant and niṣṭhā permitting iṭ.
-- connects: Panini.Batch.B165 | Panini.Derivation.WordBoundaries | heavy | Use a single phoneme sequence for the weight scan and the unprefixed niṣṭhā test.
theorem heavy (xs : B126.Form) (m : B165.ItMarker) (low : Bool) :
    Affix.a ∈ (simple xs m low).map Path.affix ↔
      "ita" ∈ B165.slot (source xs m low) (.kta .bhava) ∧
      B013.Weight.guru ∈ WordBoundaries.scan xs ∧
      ∃ p, xs.getLast? = some p ∧ p.radical ∈ decode .h 14 := by
  have test := WordBoundaries.feminine_iff xs (setTest (source xs m low))
  simp only [setTest, decide_eq_true_eq] at test
  rw [← test]
  unfold simple setTest
  dsimp only
  split <;> simp_all

theorem weight_examples :
    let dip : B126.Form := [.p .d, .ii, .p .p]
    let kund : B126.Form := [.p .k, .p .u, .p .«ṇ», .p .«ḍ»]
    forms (simple dip .longI false) .nom .sg = ["dīptiḥ"] ∧
    forms (simple kund .unmarked false) .nom .sg = ["kuṇḍā"] ∧
    forms (simple [.ii, .p .h] .unmarked false) .acc .sg = ["īhām"] ∧
    forms (simple [.p .n, .ii] .unmarked true) .nom .pl = ["nītayaḥ"] ∧
    setTest (source dip .longI false) = false ∧
    setTest (source dip .unmarked false) = true ∧
    B165.slot (source dip .longI false) .ktin =
      B165.slot (source dip .unmarked false) .ktin := by decide


/-! ## The aṅ and yuc domains

The curādi bodies are supplied at the stage after regular loss of ṇi.
The raised vowels of kṛ and hṛ are computed at the ṇic stage. We retain
the nasalization analysis of yu in yuc, expand it, then retroflex the
nasal when triggered within this word. The final a is set aside for ṭāp.
For dā and dhā only the aṅ branch is spelled here. The unprefixed ktin
control tests the selector without claiming a citation form.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
-/

def niBody : B054.NiRoot → String
  | .cint => "cint" | .puj => "pūj" | .kath => "kath"
  | .kumb => "kumb" | .carc => "carc" | .gan => "gaṇ"
  | .kr => FirstVowel.render (B170.strengthen (.ordinary .nit) "kf".toList)
  | .hr => FirstVowel.render (B170.strengthen (.ordinary .nit) "hf".toList)

def yucBody (b : String) : String :=
  let yu := B159.glideAffix true ['y', 'u']
  let left := b ++ String.mk (yu.take 1)
  let n := if Retroflex.nasalAfter left = 'R' then 'ṇ' else 'n'
  String.mk (left.data ++ n :: (yu.drop 2).dropLast)

theorem expansion (b : String) :
    yucBody b = if Retroflex.nasalAfter (b ++ "a") = 'R' then b ++ "aṇ" else b ++ "an" := by
  change String.mk ((b ++ "a").data ++ [if Retroflex.nasalAfter (b ++ "a") = 'R'
    then 'ṇ' else 'n']) = _
  split <;> simp <;> rfl

-- connects: Panini.Batch.B159 | Panini.Integration.Retroflex | nasal_iff | The n of the ana substitution in yuc retroflexes exactly with a trigger surviving across the intervening a.
theorem nasal_iff (b : String) :
    (yucBody b).data.getLast? = some 'ṇ' ↔ Retroflex.Live (b ++ "a") := by
  rw [expansion, ← Retroflex.live_iff]
  split <;> simp_all

def preverb : B054.Preverb → String
  | .pra => "pra" | .upa => "upa"

def prefixed (p : B054.Preverb) (onset : String) : String :=
  preverb p ++ String.mk (B154.beforeVowel onset.data ⟨['a'], .ngit, true, false⟩)

def dentalContact (left : String) : String :=
  left ++ Visarga.iast (B200.before .dental true false .t) ++ "t"

def spell : B054.Base → B054.Affix → Option String
  | .jr, .ang => some "jar"
  | .trap, .ang => some "trap"
  | .bhid _, .ang => some "bhid"
  | .chid _, .ang => some "chid"
  | .bhid _, .ktin => some (dentalContact "bhi")
  | .chid _, .ktin => some (dentalContact "chi")
  | .da (some p), .ang => some (prefixed p "d")
  | .dha (some p), .ang => some (prefixed p "dh")
  | .ni r, .ang => some (niBody r)
  | .ni r, .yuc => some (yucBody (niBody r))
  | .aas, .yuc => some (yucBody "ās")
  | .sranth, .yuc => some (yucBody "śranth")
  | _, _ => none

def later (b : B054.Base) : List Path :=
  (B054.feminine b).filterMap fun k => do
    let tag ← from54 k
    let body ← spell b k
    return ⟨tag, body, .unmarked⟩

-- coverage: 3.3.104 | sense | Jarā and trapā on the ṣit route. For bhid and chid, the lexical senses switch the exponent and the inflection class together.
-- connects: Panini.Batch.B054 | Panini.Batch.B200 | sense | The ktin alternative in each root has two dental stops while aṅ preserves the voiced stop.
theorem sense (reading : Bool) (d : Direct) (n : Count) :
    (later .jr).map Path.stem = ["jarā"] ∧
    (later .trap).map Path.stem = ["trapā"] ∧
    forms (later (.bhid reading)) d n =
      [if reading then "bhid" ++ tail .longA d n else "bhitt" ++ tail .shortI d n] ∧
    forms (later (.chid reading)) d n =
      [if reading then "chid" ++ tail .longA d n else "chitt" ++ tail .shortI d n] := by
  simp only [forms_eq]
  cases reading <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.106 | preverb_effect | Pra and upa dā and dhā have the aṅ route with ā loss and subsequent feminine ā. The unprefixed controls retain ktin at selection.
-- connects: Panini.Batch.B054 | Panini.Batch.B154 | preverb_effect | The selected ṅ-marked suffix is vowel-initial, so a single thematic vowel reaches the feminine step.
theorem preverb_effect (p : B054.Preverb) (d : Direct) (n : Count) :
    B054.feminine (.da none) = [.ktin] ∧ B054.feminine (.dha none) = [.ktin] ∧
    forms (later (.da (some p))) d n = [preverb p ++ "d" ++ tail .longA d n] ∧
    forms (later (.dha (some p))) d n = [preverb p ++ "dh" ++ tail .longA d n] := by
  simp only [forms_eq]
  cases p <;> exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.105 | ni_paths | Exactly the first five curādi readings of the sample add an aṅ option beside yuc.
-- coverage: 3.3.107 | ni_paths | Yuc survives throughout the ṇi sample and alone supplies the two given simple-root action stems.
-- connects: Panini.Batch.B054 | Panini.Batch.B159 | ni_paths | Each alternative reaching yuc keeps the expanded nasal-bearing ending.
theorem ni_paths (r : B054.NiRoot) :
    later (.ni r) =
      (if B054.cintiGroup r then [⟨.ang, niBody r, .unmarked⟩] else []) ++
      [⟨.yuc, yucBody (niBody r), .unmarked⟩] ∧
    (later .aas).map Path.stem = ["āsanā"] ∧
    (later .sranth).map Path.stem = ["śranthanā"] := by
  cases r <;> exact ⟨rfl, rfl, rfl⟩

theorem yuc_longer (b : String) : b ≠ yucBody b := by
  rw [expansion]
  split <;> intro eq <;> have bad := congrArg (fun x : String => x.data.length) eq <;>
    simp at bad

/-- Even an unknown direct case and count cannot turn an aṅ outcome
into its yuc alternative from the same ṇi base. -/
theorem ang_yuc_disjoint (b : String) (d e : Direct) (n m : Count) :
    b ++ tail .longA d n ≠ yucBody b ++ tail .longA e m := by
  intro h
  have eq := (collision ⟨.ang,b,.unmarked⟩ ⟨.yuc,yucBody b,.unmarked⟩ d e n m).mp h
  exact yuc_longer b eq.1

theorem ni_inverse (r : B054.NiRoot) (p : Path) (hp : p ∈ later (.ni r))
    (d : Direct) (n : Count) :
    recover (later (.ni r)) (p.body ++ tail (family p.affix) d n) = [p] := by
  rw [(ni_paths r).1] at hp ⊢
  have ne := yuc_longer (niBody r)
  cases e : B054.cintiGroup r <;> simp [e] at hp
  · subst p
    simp [recover, read_back]
  · rcases hp with rfl | rfl <;> simp [recover, read_back, ne, Ne.symm ne]


/-! ## Controls across branches -/

theorem sam_aj (u : B053.Use) (left : String) (d : Direct) (n : Count) :
    forms (lexical u left "aj") d n =
      if u.named = true ∧ u.role ≠ .agent ∧ left = "sam"
      then ["samajy" ++ tail .longA d n] else [] := by
  rw [forms_eq]
  by_cases h : u.named = true ∧ u.role ≠ .agent ∧ left = "sam"
  · rw [if_pos h]
    obtain ⟨v,r,rfl⟩ := h
    cases u with
    | mk role named =>
      cases role <;> cases named <;> simp at v r <;> rfl
  · rw [if_neg h]
    have no : B053.kyapTest u left "aj" = false :=
      Bool.eq_false_iff.mpr (mt (B053.named_kyap u left).1.mp h)
    simp [lexical, B053.feminineForms, no, B053.mantraRoots, B053.fixedRoots]

theorem distinct_senses (d e : Direct) (n m : Count) :
    forms (later (.bhid true)) d n ≠ forms (later (.bhid false)) e m ∧
    forms (later (.chid true)) d n ≠ forms (later (.chid false)) e m := by
  have diff (x y : String) : x ++ tail .longA d n ≠ y ++ tail .shortI e m := by
    intro same
    have eq := (collision ⟨.ang,x,.unmarked⟩ ⟨.ktin,y,.unmarked⟩ d e n m).mp same
    exact absurd eq.2.1 (by simp [family])
  simp [(sense true d n).2.2.1, (sense false e m).2.2.1,
    (sense true d n).2.2.2, (sense false e m).2.2.2, diff]

theorem kr_cells :
    forms (kr false) .nom .sg = ["kriyā", "kṛtyā", "kṛtiḥ"] ∧
    forms (kr false) .acc .sg = ["kriyām", "kṛtyām", "kṛtim"] ∧
    forms (kr false) .nom .du = ["kriye", "kṛtye", "kṛtī"] ∧
    forms (kr false) .nom .pl = ["kriyāḥ", "kṛtyāḥ", "kṛtayaḥ"] ∧
    forms (kr false) .acc .pl = ["kriyāḥ", "kṛtyāḥ", "kṛtīḥ"] := by
  simp only [forms_eq]
  decide

theorem controls :
    forms (desire false .object 1 1) .nom .sg = ["putrīyā", "putrakāmyā"] ∧
    forms (desire true .object 1 1) .nom .sg = ["cikīrṣā"] ∧
    forms (desire true .object 1 2) .nom .sg = [] ∧
    forms (desire false .instrument 1 1) .nom .sg = [] ∧
    forms (later (.bhid false)) .nom .sg = ["bhittiḥ"] ∧
    forms (later (.chid true)) .acc .du = ["chide"] ∧
    forms (later (.dha (some .upa))) .acc .sg = ["upadhām"] ∧
    forms (later (.da (some .pra))) .nom .sg = ["pradā"] := by
  simp only [forms_eq]
  decide

theorem ni_examples :
    forms (later (.ni .cint)) .nom .sg = ["cintā", "cintanā"] ∧
    forms (later (.ni .puj)) .acc .sg = ["pūjām", "pūjanām"] ∧
    forms (later (.ni .kath)) .acc .du = ["kathe", "kathane"] ∧
    forms (later (.ni .kumb)) .nom .pl = ["kumbāḥ", "kumbanāḥ"] ∧
    forms (later (.ni .carc)) .nom .sg = ["carcā", "carcanā"] ∧
    forms (later (.ni .kr)) .nom .sg = ["kāraṇā"] ∧
    forms (later (.ni .hr)) .acc .du = ["hāraṇe"] ∧
    forms (later (.ni .gan)) .nom .sg = ["gaṇanā"] := by
  simp only [forms_eq]
  decide

/-- Both histories survive the inverse. Explicit tone instructions are
stored with each analysis, not reconstructed from the spelling. -/
theorem silent_accent :
    let both := lexical B053.action "" "iṣ" true ++ lexical ⟨.instrument, true⟩ "" "iṣ"
    recover both "iṣṭiḥ" = [⟨.ktin,"iṣṭ",.suffix⟩, ⟨.ktin,"iṣṭ",.unmarked⟩] ∧
    recover both "icchā" = [] ∧ parse "kṛtye" = some ⟨"kṛty",.longA,.du,none⟩ ∧
    parse "kṛtayaḥ" = some ⟨"kṛt",.shortI,.pl,some .nom⟩ := by decide

/-- Even on an arbitrary input, a successful parse gives an actual
spelling. In a neutralized row use the nominative representative. -/
theorem parse_sound (w : String) (x : Analysis) (h : parse w = some x) :
    x.body ++ tail x.kind (x.row.getD .nom) x.number = w := by
  unfold parse at h
  split at h <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj h
    apply String.ext
    apply List.reverse_inj.mp
    simp_all [tail, Feminine.tail]

theorem recover_exact (paths : List Path) (w : String) (p : Path) :
    p ∈ recover paths w ↔
      p ∈ paths ∧ ∃ d n, w ∈ decline p.body (family p.affix) d n := by
  constructor
  · intro h
    obtain ⟨hp, test⟩ := List.mem_filter.mp h
    cases e : parse w with
    | none => simp [e] at test
    | some x =>
      simp [e] at test
      exact ⟨hp, x.row.getD .nom, x.number, by
        rw [cells, test.1, test.2, parse_sound w x e]
        exact List.mem_singleton_self _⟩
  · rintro ⟨hp, d, n, h⟩
    rw [cells, List.mem_singleton] at h
    rw [h, recover_iff]
    exact ⟨hp, rfl, rfl⟩

end Panini.Derivation.FeminineActions

