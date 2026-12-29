import Std

/-!
# Restricted derivations for Aṣṭādhyāyī 5.3.40–59

The numbering and inherited terms follow the project's pinned sūtrapāṭha.
Interpretation and examples follow the Kāśikāvṛtti on the individual rules.
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

These operations start with analysed meanings. Lists contain the derivations
contributed by the indicated rules, without ranking the alternatives. Empty
lists say nothing about other derivations. Spellings are unaccented IAST
with no external sandhi. Where relevant the result records an affix or
elision rather than attempting accent, inflection or later substitutions.
-/

namespace Panini.Batch.B111

def offer {α : Type} (p : Prop) [Decidable p] (xs : List α) : List α :=
  if p then xs else []

@[simp] theorem mem_offer {α : Type} {x : α} {p : Prop} [Decidable p] {xs : List α} :
    x ∈ offer p xs ↔ p ∧ x ∈ xs := by
  by_cases h : p <;> simp [offer, h]

/-! ## Directional words

Assume the directional construction and its suffix have already been
licensed. 5.3.39 supplies the corresponding substitutions before asi.
The form retaining avara before astāti is shown after vowel coalescence.
-/

inductive Direction where
  | purva | adhara | avara
  deriving DecidableEq

inductive DirectionalSuffix where
  | asi | astati
  deriving DecidableEq

def shortened : Direction → String
  | .purva => "pur"
  | .adhara => "adh"
  | .avara => "av"

def directional (d : Direction) (s : DirectionalSuffix) : List String :=
  let ending := if s = .astati then "astāt" else "as"
  [shortened d ++ ending] ++ offer (s = .astati ∧ d = .avara) ["avar" ++ ending]

-- coverage: 5.3.40 | astatiCorrespondence | The three substitutions before asi carry over to astāti, obligatorily on pūrva and adhara.
theorem astatiCorrespondence (d : Direction) :
    directional d .asi = [shortened d ++ "as"] ∧
    shortened d ++ "astāt" ∈ directional d .astati ∧
    (d ≠ .avara → directional d .astati = [shortened d ++ "astāt"]) := by
  cases d <;> decide

-- coverage: 5.3.41 | avaraOption | Only avara before astāti also permits a form retaining the r.
theorem avaraOption (d : Direction) (s : DirectionalSuffix) :
    (directional d s).length = 2 ↔ d = .avara ∧ s = .astati := by
  cases d <;> cases s <;> decide

example : directional .avara .astati = ["avastāt", "avarastāt"] ∧
    directional .avara .asi = ["avas"] ∧
    directional .purva .astati = ["purastāt"] ∧
    directional .adhara .astati = ["adhastāt"] := by decide

/-! ## Numeral adverbs

The output count is one of the five cardinals exemplified at 5.3.42.
For material regrouping we follow the Bālamanoramā on 5.3.43, which
allows an increase or decrease in the number of groups. Both senses
feed the same optional replacements as in the Nyāsa on 5.3.44.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.44.htm
-/

inductive Cardinal where
  | eka | dvi | tri | catur | panca
  deriving DecidableEq

def cardinalValue : Cardinal → Nat
  | .eka => 1
  | .dvi => 2
  | .tri => 3
  | .catur => 4
  | .panca => 5

def cardinalStem : Cardinal → String
  | .eka => "eka"
  | .dvi => "dvi"
  | .tri => "tri"
  | .catur => "catur"
  | .panca => "pañca"

inductive NumeralUse where
  | actionManner
  | regroup (initialCount : Nat)
  | bareCount

/-- Original dhā and its replacements dhyamuñ, dhamuñ and edhāc. -/
inductive FoldEnding where
  | dha | dhyamun | dhamun | edhac
  deriving DecidableEq

def alternatives (n : Cardinal) : List FoldEnding :=
  [.dha] ++ offer (n = .eka) [.dhyamun] ++ offer (n = .dvi ∨ n = .tri) [.dhamun, .edhac]

def foldEndings (n : Cardinal) : NumeralUse → List FoldEnding
  | .actionManner => alternatives n
  | .regroup k => offer (0 < k ∧ k ≠ cardinalValue n) (alternatives n)
  | .bareCount => []

/-- Local spelling operations only for the alternatives returned above. -/
def foldForms (n : Cardinal) (u : NumeralUse) : List String :=
  let stem := cardinalStem n
  (foldEndings n u).map fun
    | .dha => stem ++ "dhā"
    | .dhyamun => "ai" ++ stem.drop 1 ++ "dhyam"
    | .dhamun => stem.dropRight 1 ++ "aidham"
    | .edhac => stem.dropRight 1 ++ "edhā"

-- coverage: 5.3.42 | actionMannerDha | Numerals one to five permit dhā for the manner of an action but not bare counting.
theorem actionMannerDha (n : Cardinal) :
    .dha ∈ foldEndings n .actionManner ∧ foldEndings n .bareCount = [] := by
  simp [foldEndings, alternatives]

-- coverage: 5.3.43 | regroupDha | From any positive initial pile count, dhā marks a changed count ending in one through five.
theorem regroupDha (n : Cardinal) (k : Nat) :
    .dha ∈ foldEndings n (.regroup k) ↔ 0 < k ∧ k ≠ cardinalValue n := by
  simp [foldEndings, alternatives]

-- coverage: 5.3.44 | dhyamunIff | Dhyamuñ is optional precisely for eka with either eligible meaning.
theorem dhyamunIff (n : Cardinal) (u : NumeralUse) :
    .dhyamun ∈ foldEndings n u ↔ .dha ∈ foldEndings n u ∧ n = .eka := by
  cases u <;> simp [foldEndings, alternatives]

-- coverage: 5.3.45 | dhamunIff | Dhamuñ is optional precisely for dvi and tri where dhā is licensed.
theorem dhamunIff (n : Cardinal) (u : NumeralUse) :
    .dhamun ∈ foldEndings n u ↔ .dha ∈ foldEndings n u ∧ (n = .dvi ∨ n = .tri) := by
  cases u <;> simp [foldEndings, alternatives]

-- coverage: 5.3.46 | edhacIff | Edhāc is available in exactly the same contexts as dhamuñ, alongside both earlier options.
theorem edhacIff (n : Cardinal) (u : NumeralUse) :
    .edhac ∈ foldEndings n u ↔ .dhamun ∈ foldEndings n u ∧ .dha ∈ foldEndings n u := by
  rw [dhamunIff]
  cases u <;> simp [foldEndings, alternatives, and_assoc, and_left_comm, and_comm]

example : foldForms .eka (.regroup 5) = ["ekadhā", "aikadhyam"] ∧
    foldForms .dvi .actionManner = ["dvidhā", "dvaidham", "dvedhā"] ∧
    foldForms .tri (.regroup 1) = ["tridhā", "traidham", "tredhā"] ∧
    foldForms .panca (.regroup 1) = ["pañcadhā"] ∧
    foldForms .tri (.regroup 3) = [] := by decide

/-! ## Depreciation of the quality that licenses a name

The Kāśikā on 5.3.47 distinguishes incompetence as a grammarian from
poor personal conduct. These two occupations are its examples.
-/

inductive Occupation where
  | grammarian | ritualist
  deriving DecidableEq

inductive Quality where
  | grammar | ritual | conduct
  deriving DecidableEq

def expertise : Occupation → Quality
  | .grammarian => .grammar
  | .ritualist => .ritual

def depreciate (o : Occupation) (criticized : List Quality) : List String :=
  let stem := if o = .grammarian then "vaiyākaraṇa" else "yājñika"
  offer (expertise o ∈ criticized) [stem ++ "pāśa"]

-- coverage: 5.3.47 | relevantCriticism | Pāśap requires disparagement of the defining qualification in two occupational nouns.
theorem relevantCriticism (o : Occupation) (qs : List Quality) :
    (depreciate o qs).length = 1 ↔ expertise o ∈ qs := by
  by_cases h : expertise o ∈ qs <;> simp [depreciate, offer, h]

example : depreciate .grammarian [.conduct] = [] ∧
    depreciate .grammarian [.grammar] = ["vaiyākaraṇapāśa"] ∧
    depreciate .ritualist [.ritual, .conduct] = ["yājñikapāśa"] := by decide

/-! ## Fractions and the use of eka without assistance

Ordinary simplex ordinal bases are represented by their rank, with
dvitīya and tṛtīya as the two tīya bases. We keep an distinct even
where only the accent reveals its presence. For eighths of an animal
we distinguish luk of ña from luk of an. Likewise 5.3.52 has two
possible sources of the same unextended surface stem.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.52.htm
-/

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

inductive OrdinalUse where
  | sequence | share | measure | animalLimb
  deriving DecidableEq

inductive Extension where
  | an | nya | kan | akinic
  deriving DecidableEq

inductive Plan where
  | attach (affix : Extension)
  | luk (affix : Extension)
  deriving DecidableEq

def fractions (k : Nat) (r : Register) (u : OrdinalUse) : List Plan :=
  offer (u ≠ .sequence) <|
    offer (k = 2 ∨ k = 3 ∨ (r = .ordinary ∧ 4 ≤ k ∧ k < 11)) [.attach .an] ++
    offer (r = .ordinary ∧ (k = 6 ∨ k = 8)) (
      [.attach .nya] ++
      offer (k = 6 ∧ u = .measure) [.attach .kan] ++
      offer (k = 8 ∧ u = .animalLimb) [.luk .an, .luk .nya])

-- coverage: 5.3.48 | tiyaShares | Dvitīya and tṛtīya take an for shares in both registers, never for simple succession.
theorem tiyaShares (k : Nat) (h : k = 2 ∨ k = 3) (r : Register) (u : OrdinalUse) :
    fractions k r u = if u = .sequence then [] else [.attach .an] := by
  rcases h with rfl | rfl <;> cases u <;> cases r <;> decide

-- coverage: 5.3.49 | anBoundary | Outside the two tīya ranks the ordinary share derivation takes an from fourth through tenth.
theorem anBoundary (k : Nat) (r : Register) (u : OrdinalUse) :
    .attach .an ∈ fractions k r u ↔
      u ≠ .sequence ∧ (k = 2 ∨ k = 3 ∨ (r = .ordinary ∧ 4 ≤ k ∧ k < 11)) := by
  simp [fractions]

-- coverage: 5.3.50 | additionalNya | In ordinary usage sixth and eighth alone add ña for a share while retaining an.
theorem additionalNya (k : Nat) (r : Register) (u : OrdinalUse) :
    .attach .nya ∈ fractions k r u ↔
      u ≠ .sequence ∧ r = .ordinary ∧ (k = 6 ∨ k = 8) := by
  simp [fractions]

theorem nyaPreservesAn (k : Nat) (r : Register) (u : OrdinalUse)
    (h : .attach .nya ∈ fractions k r u) : .attach .an ∈ fractions k r u := by
  obtain ⟨hu, hr, hk⟩ := (additionalNya k r u).mp h
  exact (anBoundary k r u).mpr ⟨hu, Or.inr (Or.inr ⟨hr, by omega, by omega⟩)⟩

-- coverage: 5.3.51 | matchedShares | Kan belongs to sixth measures and optional luk of either prior affix to eighth animal parts.
theorem matchedShares (k : Nat) (r : Register) (u : OrdinalUse) :
    (.attach .kan ∈ fractions k r u ↔ r = .ordinary ∧ k = 6 ∧ u = .measure) ∧
    (.luk .an ∈ fractions k r u ↔ r = .ordinary ∧ k = 8 ∧ u = .animalLimb) ∧
    (.luk .nya ∈ fractions k r u ↔ .luk .an ∈ fractions k r u) := by
  cases u <;> cases r <;> simp [fractions] <;> omega

example : fractions 6 .ordinary .measure = [.attach .an, .attach .nya, .attach .kan] ∧
    fractions 8 .ordinary .animalLimb =
      [.attach .an, .attach .nya, .luk .an, .luk .nya] ∧
    fractions 8 .ordinary .measure = [.attach .an, .attach .nya] ∧
    fractions 5 .vedic .share = [] ∧ fractions 11 .ordinary .share = [] := by decide

/-- Participants and potential assistants are identified by natural numbers.
The party may have several members. Only help external to it matters. -/
inductive EkaUse where
  | numeral
  | party (members helpers : List Nat)

def solitary : EkaUse → List Plan
  | .numeral => []
  | .party group helpers =>
    offer (group ≠ [] ∧ ∀ h ∈ helpers, h ∈ group)
      [.attach .akinic, .attach .kan, .luk .akinic, .luk .kan]

-- coverage: 5.3.52 | unassistedParty | Eka with no outside assistance licenses ākinic, kan and either luk even for a group.
theorem unassistedParty (group helpers : List Nat) :
    (solitary (.party group helpers) =
      [.attach .akinic, .attach .kan, .luk .akinic, .luk .kan] ↔
      group ≠ [] ∧ ∀ h ∈ helpers, h ∈ group) ∧ solitary .numeral = [] := by
  by_cases h : group ≠ [] ∧ ∀ x ∈ helpers, x ∈ group <;> simp [solitary, offer, h]

example : .attach .akinic ∈ solitary (.party [1, 2] []) ∧
    solitary (.party [1, 2] [3]) = [] := by decide

/-! ## Former attributes and former possession

For a fixed referent, two inventories record attributes, or alternatively
owners, at an earlier time and now. Only cases where the earlier fact has
ceased are modelled. With genitive input, it is the relation to the owner
that has ceased. No claim is made about that person's present existence.
The spelling function assumes ordinary short-a stems and returns the
derived stem before inflection or the formation of a feminine.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.54.htm
-/

inductive FormerSource where
  | attribute
  | owner (genitive : Bool)

def former (source : FormerSource) (stem : String) (past present : List String) :
    List String :=
  offer (stem ∈ past ∧ stem ∉ present) <|
    match source with
    | .attribute => [stem ++ "cara"]
    | .owner true => [stem ++ "cara", stem ++ "rūpya"]
    | .owner false => []

-- coverage: 5.3.53 | formerProperty | A past attribute absent from the current inventory gives a cara stem via caraṭ.
theorem formerProperty (s : String) (past present : List String) :
    former .attribute s past present = [s ++ "cara"] ↔ s ∈ past ∧ s ∉ present := by
  by_cases h : s ∈ past ∧ s ∉ present <;> simp [former, offer, h]

-- coverage: 5.3.54 | formerOwner | Both caraṭ and rūpya are available for the genitive of a previous owner.
theorem formerOwner (s : String) (past present : List String) (g : Bool) :
    former (.owner g) s past present = [s ++ "cara", s ++ "rūpya"] ↔
      g = true ∧ s ∈ past ∧ s ∉ present := by
  cases g <;> by_cases h : s ∈ past ∧ s ∉ present <;> simp [former, offer, h]

example : former .attribute "āḍhya" ["āḍhya"] [] = ["āḍhyacara"] ∧
    former (.owner true) "devadatta" ["devadatta"] ["yajñadatta"] =
      ["devadattacara", "devadattarūpya"] ∧
    former (.owner true) "devadatta" ["devadatta"] ["devadatta"] = [] := by decide

/-! ## Expressions of degree

The semantic input is one score for the focal referent and one per
comparison referent. We restrict to strict superiority over a nonempty
set of rivals. A single rival gives two semantic alternatives, regardless
of the number marked on the accompanying words. A separately expressed
standard of comparison also selects the comparative, even with several
rivals. This follows the Kāśikā and Nyāsa on 5.3.57.

The input classes distinguish ordinary quality terms, ordinary nonquality
nominals such as pācaka, finite verbs, and agent nouns formed with tṛn
or tṛc. The exceptional lexemes of 5.3.60 ff. are outside this model.
Output is at the stage of suffix selection, before e.g. 6.4.154.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.59.htm
-/

inductive Base where
  | quality | otherNominal | finiteVerb | trn | trc
  deriving DecidableEq

/-- tamap, iṣṭhan, tarap and īyasun. -/
inductive DegreeSuffix where
  | tamap | isthan | tarap | iyasun
  deriving DecidableEq

def degrees (r : Register) (b : Base) (separate : Bool) (score : Nat)
    (rivals : List Nat) : List DegreeSuffix :=
  let vowelOption (s : DegreeSuffix) :=
    offer (b = .quality ∨ (r = .vedic ∧ (b = .trn ∨ b = .trc))) [s]
  offer (rivals ≠ [] ∧ ∀ x ∈ rivals, x < score) <|
    if separate = true ∨ rivals.length = 1 then
      .tarap :: vowelOption .iyasun
    else
      .tamap :: vowelOption .isthan

-- coverage: 5.3.55 | nominalHighest | A strict maximum of three or more admits tamap and iṣṭhan on ordinary quality words.
theorem nominalHighest (r : Register) (score : Nat) (rivals : List Nat)
    (many : 2 ≤ rivals.length) (higher : ∀ x ∈ rivals, x < score) :
    degrees r .quality false score rivals = [.tamap, .isthan] := by
  have ne : rivals ≠ [] := by intro he; simp [he] at many
  have multi : rivals.length ≠ 1 := by omega
  simp [degrees, offer, ne, multi]
  exact higher

-- coverage: 5.3.56 | verbalHighest | In the same superlative context a finite verb admits tamap alone.
theorem verbalHighest (r : Register) (score : Nat) (rivals : List Nat)
    (many : 2 ≤ rivals.length) (higher : ∀ x ∈ rivals, x < score) :
    degrees r .finiteVerb false score rivals = [.tamap] := by
  have ne : rivals ≠ [] := by intro he; simp [he] at many
  have multi : rivals.length ≠ 1 := by omega
  simp [degrees, offer, ne, multi]
  exact higher

-- coverage: 5.3.57 | comparativeContext | A pair or separately expressed standard selects tarap and, on quality words, īyasun.
theorem comparativeContext (r : Register) (b : Base) (sep : Bool) (n : Nat)
    (xs : List Nat) :
    (.tarap ∈ degrees r b sep n xs ↔
      (xs ≠ [] ∧ ∀ x ∈ xs, x < n) ∧ (sep = true ∨ xs.length = 1)) ∧
    (.iyasun ∈ degrees r .quality sep n xs ↔ .tarap ∈ degrees r b sep n xs) ∧
    (.tarap ∈ degrees r b sep n xs → .tamap ∉ degrees r b sep n xs) := by
  by_cases h : sep = true ∨ xs.length = 1 <;> simp [degrees, h]

-- coverage: 5.3.58 | vowelRestriction | Among these ordinary bases only quality words allow the vowel-initial degree suffixes.
theorem vowelRestriction (b : Base) (sep : Bool) (n : Nat) (xs : List Nat) :
    (.isthan ∈ degrees .ordinary b sep n xs ∨ .iyasun ∈ degrees .ordinary b sep n xs) ↔
      (xs ≠ [] ∧ ∀ x ∈ xs, x < n) ∧ b = .quality := by
  by_cases h : sep = true ∨ xs.length = 1 <;> simp [degrees, h]

-- coverage: 5.3.59 | vedicAgent | Agent nouns in tṛn and tṛc regain the vowel-initial options in Vedic comparison.
theorem vedicAgent (b : Base) (hb : b = .trn ∨ b = .trc) (r : Register)
    (sep : Bool) (n : Nat) (xs : List Nat) :
    (.isthan ∈ degrees r b sep n xs ∨ .iyasun ∈ degrees r b sep n xs) ↔
      (xs ≠ [] ∧ ∀ x ∈ xs, x < n) ∧ r = .vedic := by
  rcases hb with rfl | rfl <;>
    by_cases h : sep = true ∨ xs.length = 1 <;> simp [degrees, h]

example : degrees .ordinary .quality false 5 [4] = [.tarap, .iyasun] ∧
    degrees .ordinary .quality true 5 [4, 3] = [.tarap, .iyasun] ∧
    degrees .ordinary .quality false 5 [4, 3] = [.tamap, .isthan] ∧
    degrees .ordinary .otherNominal false 5 [4, 3] = [.tamap] ∧
    degrees .ordinary .finiteVerb true 5 [4, 3] = [.tarap] ∧
    degrees .vedic .trc false 5 [4, 3] = [.tamap, .isthan] ∧
    degrees .vedic .trn false 5 [4] = [.tarap, .iyasun] ∧
    degrees .ordinary .quality false 5 [5, 4] = [] ∧
    degrees .ordinary .quality false 5 [] = [] := by decide

end Panini.Batch.B111

