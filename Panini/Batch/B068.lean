import Std

/-!
# Descent and the choice of a patronymic affix, 4.1.91–110

Readings and examples follow the Kāśikāvṛtti ad 4.1.91–110, in particular
the source-stem reading of 93, the feminine treatment in 94, the yuvan
interpretation of 100–101, the split at 104 and the two gaṇas in 108.

* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.91.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.104.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.108.htm
* https://ashtadhyayi.com/sutraani/4/1/107 (Padamañjarī on the ḍhak control)

Scope is affix selection on selected lexical readings. Stems use normalized
lowercase IAST. Names have the established senses of the examples, including
the traditional Bāhu, and Droṇa in the lineage sense. No metaphorical use,
full gaṇa membership, or general resolution of overlapping lists is assumed.
For instance Naḍa and Bida are read as in 99 and 104 respectively. The
double entry of Vataṇḍa is modeled explicitly. Empty output means that
this fragment gives no analysis. Each inner list is one derivational path
in attachment order, before luk. Homophonous affixes remain distinct.
No vṛddhi, accent, inflection, feminine ending or further affix is produced.
-/

namespace Panini.Batch.B068

/-- Affixes with the traditional markers still distinguished. -/
inductive Affix where
  | «aṇ» | «iñ» | «añ» | «yañ» | phak | «phiñ» | «cphañ» | «phañ» | «ḍhak»
  deriving DecidableEq, Repr

inductive Lineage where
  | «bhṛgu» | vatsa | «āgrāyaṇa» | «kauśika» | «āṅgirasa» | other
  deriving DecidableEq, Repr

/-- The particular lineage reading and the brāhmaṇa condition are independent. -/
structure Context where
  line : Lineage := .other
  brahmin : Bool := false
  feminine : Bool := false
  deriving Repr

abbrev Path := List Affix

/-- Local default after choosing the taddhita construction (4.1.83, 95).
Applied only where a more specific provision has not intervened. -/
def regular (s : String) : Affix :=
  if s.toList.getLast? = some 'a' then .«iñ» else .«aṇ»

/-- Cases for which this slice models an unqualified apatya formation.
Putra and duhitṛ enter separately under the anantarāpatya provision of 104. -/
def basic (s : String) : List Affix :=
  match s with
  | "bāhu" | "upabāhu" | "sudhātṛ" => [.«iñ»]
  | "upagu" | "dakṣa" | "garga" | "naḍa" | "kuñja" | "bida" | "darbha"
  | "droṇa" | "parvata" | "jīvanta" => [regular s]
  | _ => []

def direct (s : String) : List Affix :=
  match s with
  | "putra" | "duhitṛ" => [.«añ»]
  | _ => basic s

/-- The ṅ-marked substitute akaṅ replaces the last sound of sudhātṛ
in conjunction with iñ. Its final a is for pronunciation. Keep ak, as
in B003, before subsequent stem phonology. See Bālamanoramā on 4.1.97
https://jainqq.org/pagetext/Siddhanta_Kaumudi_Bal_Manorama/020746/698
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm . -/
def adjustedBase (s : String) (a : Affix) : String :=
  if s = "sudhātṛ" ∧ a = .«iñ» then String.mk (s.toList.dropLast ++ ['a', 'k'])
  else s

/-- Gotra alternatives from the original stem. The paired qualifications
in 102 and 106 do not distribute across both lists. Yaska supplies the
4.1.112 input in the Kāśikā example for 91. -/
def gotra (s : String) (c : Context) : List Affix :=
  match s with
  | "kuñja" | "bradhna" => [.«cphañ»]
  | "naḍa" | "cara" => [.phak]
  | "śaradvat" => if c.line = .«bhṛgu» then [.phak] else [.«añ»]
  | "śunaka" => if c.line = .vatsa then [.phak] else [.«añ»]
  | "darbha" => if c.line = .«āgrāyaṇa» then [.phak] else basic s
  | "droṇa" | "parvata" | "jīvanta" => .phak :: basic s
  | "bida" | "urva" | "harita" | "kindāsa" => [.«añ»]
  | "garga" | "vatsa" => [.«yañ»]
  | "madhu" => if c.brahmin then [.«yañ»] else [regular s]
  | "babhru" => if c.line = .«kauśika» then [.«yañ»] else [regular s]
  | "kapi" => if c.line = .«āṅgirasa» then [.«yañ»] else [.«ḍhak»]
  | "bodha" => if c.line = .«āṅgirasa» then [.«yañ»] else [regular s]
  | "vataṇḍa" => if c.line = .«āṅgirasa» then [.«yañ»] else [.«yañ», .«aṇ»]
  | "aśva" | "aśman" => [.«phañ»]
  | "yaska" => [.«aṇ»]
  | _ => basic s

/-- Called only on a gotra derivation. The two iñ examples are from
Kāśikā 94. Yaska with phiñ is supplied by 4.1.156 as in Kāśikā 91. -/
def youngAfter (s : String) (g : Affix) : Option Affix :=
  match g with
  | .«yañ» | .«iñ» => some .phak
  | .«añ» => if s ∈ ["harita", "kindāsa"] then some .phak else none
  | .phak => if s = "naḍa" then some .«iñ» else none
  | .«aṇ» => if s = "upagu" then some .«iñ» else if s = "yaska" then some .«phiñ» else none
  | _ => none

/-- Distance counts parent-child edges. The request for a yuvan reading
presupposes the external conditions of 4.1.163 ff. A reading of this
kind is considered only beyond the grandchild. A feminine referent
retains the gotra analysis, as in the Kāśikā's division of 94. -/
def paths (s : String) (c : Context) (distance : Nat) (young : Bool) : List Path :=
  match distance with
  | 0 => []
  | 1 => (direct s).map fun a => [a]
  | 2 => (gotra s c).map fun a => [a]
  | _ + 3 =>
    if young && !c.feminine then
      (gotra s c).filterMap fun g => (youngAfter s g).map fun y => [g, y]
    else (gotra s c).map fun a => [a]

inductive Sense where
  | descent (distance : Nat)
  | other
  deriving DecidableEq, Repr

/-- Genitive compatibility and the intended sense are independent inputs.
The optional choice of using a derivative in 4.1.82 is already made. -/
def derive (s : String) (c : Context) (genitive : Bool) (sense : Sense)
    (young : Bool) : List Path :=
  match genitive, sense with
  | true, .descent n => paths s c n young
  | _, _ => []

/-- Elision in 109 applies to the yañ branch of 108. The input is a path
from the selector. An elided path still has an output with its base. -/
def realize (s : String) (c : Context) (p : Path) : String × Path :=
  match p with
  | [] => (s, [])
  | a :: tail =>
    let base := adjustedBase s a
    if s = "vataṇḍa" ∧ c.line = .«āṅgirasa» ∧ c.feminine = true ∧ a = .«yañ» then
      (base, tail)
    else (base, p)

/-- Under 4.1.90–91 the contemplated next affix is vowel-initial and in
the prāg-dīvyatīya domain. Only the second affix of a generated path is
a yuvan affix. We compute just this luk operation on the pre-elision path. -/
def beforeFurther (inDomain vowel : Bool) (p : Path) : List Path :=
  match p with
  | [g, y] =>
    if inDomain && vowel then
      if y = .phak ∨ y = .«phiñ» then [[g], [g, y]] else [[g]]
    else [p]
  | _ => [p]

-- coverage: 4.1.91 | optionalYoungLuk | Optional elision of yuvan phak or phiñ before a vowel-initial prāg-dīvyatīya affix.
theorem optionalYoungLuk (g y : Affix) (domain vowel : Bool) :
    (beforeFurther domain vowel [g, y]).length = 2 ↔
      domain = true ∧ vowel = true ∧ (y = .phak ∨ y = .«phiñ») := by
  cases domain <;> cases vowel <;> cases y <;> simp [beforeFurther]

/-- The phak of Naḍa is a gotra affix. It cannot undergo this yuvan luk. -/
theorem lukExamples :
    (paths "garga" {} 3 true).flatMap (beforeFurther true true) =
      [[.«yañ»], [.«yañ», .phak]] ∧
    (paths "yaska" {} 3 true).flatMap (beforeFurther true true) =
      [[.«aṇ»], [.«aṇ», .«phiñ»]] ∧
    (paths "naḍa" {} 2 false).flatMap (beforeFurther true true) = [[.phak]] ∧
    (paths "naḍa" {} 3 true).flatMap (beforeFurther true true) = [[.phak]] := by
  decide

-- coverage: 4.1.92 | descentRequired | Every derivation in the fragment requires genitive compatibility and positive descent distance.
theorem descentRequired (s : String) (c : Context) (gen young : Bool)
    (sense : Sense) (p : Path) (h : p ∈ derive s c gen sense young) :
    gen = true ∧ ∃ n, sense = .descent (n + 1) := by
  cases gen with
  | false => simp [derive] at h
  | true =>
    cases sense with
    | other => simp [derive] at h
    | descent n =>
      cases n with
      | zero => simp [derive, paths] at h
      | succ n => exact ⟨rfl, n, rfl⟩

theorem upaguExample :
    derive "upagu" {} true (.descent 1) false = [[.«aṇ»]] ∧
    derive "upagu" {} true .other false = [] ∧
    derive "upagu" {} false (.descent 1) false = [] := by decide

-- coverage: 4.1.93 | oneGotraAffix | At every distance from the grandchild onward, each gotra path has one suffix from the initial base.
theorem oneGotraAffix (s : String) (c : Context) (k : Nat) (p : Path) :
    p ∈ paths s c (k + 2) false ↔ ∃ a ∈ gotra s c, [a] = p := by
  cases k <;> simp [paths]

-- coverage: 4.1.94 | youngFromGotra | Exact decomposition into gotra then yuvan for eligible nonfeminines, with feminine reversion to gotra.
theorem youngFromGotra (s : String) (c : Context) (k : Nat) (p : Path) :
    (c.feminine = false →
      (p ∈ paths s c (k + 3) true ↔
        ∃ g ∈ gotra s c, ∃ y, youngAfter s g = some y ∧ [g, y] = p)) ∧
    (c.feminine = true → paths s c (k + 3) true = paths s c 2 false) := by
  constructor <;> intro h <;> simp [paths, h]

theorem noRepeatedYoungSuffix (s : String) (c : Context) (k : Nat) (p : Path)
    (h : p ∈ paths s c (k + 3) true) : p.length ≤ 2 := by
  cases hf : c.feminine with
  | false =>
    obtain ⟨_, _, _, _, rfl⟩ := ((youngFromGotra s c k p).1 hf).mp h
    exact Nat.le_refl 2
  | true =>
    rw [(youngFromGotra s c k p).2 hf] at h
    obtain ⟨_, _, rfl⟩ := (oneGotraAffix s c 0 p).mp h
    exact Nat.le_succ 1

/-- Even an immediate derivation ending in iñ does not suffice to license
the two-affix path. Check all syntactic, depth and gender gates together. -/
theorem twoAffixesIff (s : String) (c : Context) (gen young : Bool)
    (sense : Sense) (g y : Affix) :
    [g, y] ∈ derive s c gen sense young ↔
      gen = true ∧ (∃ k, sense = .descent (k + 3)) ∧ young = true ∧
        c.feminine = false ∧ g ∈ gotra s c ∧ youngAfter s g = some y := by
  cases gen with
  | false => simp [derive]
  | true =>
    cases sense with
    | other => simp [derive]
    | descent n =>
      match n with
      | 0 | 1 | 2 => simp [derive, paths]
      | k + 3 => cases young <;> cases hf : c.feminine <;> simp [derive, paths, hf]

-- coverage: 4.1.95 | shortAFinal | Local iñ override of aṇ for a final short a, contrasted with a long ā.
theorem shortAFinal (xs : List Char) :
    regular (String.mk (xs ++ ['a'])) = .«iñ» ∧
    regular (String.mk (xs ++ ['ā'])) = .«aṇ» := by
  change (if (xs ++ ['a']).getLast? = some 'a' then Affix.«iñ» else .«aṇ») = .«iñ» ∧
    (if (xs ++ ['ā']).getLast? = some 'a' then Affix.«iñ» else .«aṇ») = .«aṇ»
  simp [List.getLast?_concat]

-- coverage: 4.1.96 | bahuExtension | Established Bāhu and Upabāhu receive iñ despite the non-a ending, with Upagu as control.
theorem bahuExtension :
    regular "bāhu" = .«aṇ» ∧ direct "bāhu" = [.«iñ»] ∧
    regular "upabāhu" = .«aṇ» ∧ direct "upabāhu" = [.«iñ»] ∧
    direct "upagu" = [.«aṇ»] := by decide

-- coverage: 4.1.97 | sudhatrReplacement | Sudhātṛ takes iñ and final-ṛ substitution by ak after removing the marker and pronunciation vowel.
theorem sudhatrReplacement :
    (paths "sudhātṛ" {} 1 false).map (realize "sudhātṛ" {}) =
      [("sudhātak", [.«iñ»])] ∧
    adjustedBase "sudhātṛ" .«aṇ» = "sudhātṛ" ∧
    adjustedBase "duhitṛ" .«iñ» = "duhitṛ" := by decide

-- coverage: 4.1.98 | kunjaGotra | Cphañ for Kuñja and Bradhna in gotra, contrasted with Kuñja's immediate iñ.
theorem kunjaGotra (c : Context) :
    paths "kuñja" c 1 false = [[.«iñ»]] ∧
    paths "kuñja" c 2 false = [[.«cphañ»]] ∧
    paths "bradhna" c 2 false = [[.«cphañ»]] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.1.99 | nadaGotra | Naḍa and Cara take gotra phak, with Naḍa's immediate and yuvan formations distinguished.
theorem nadaGotra :
    paths "naḍa" {} 1 false = [[.«iñ»]] ∧
    paths "naḍa" {} 2 false = [[.phak]] ∧
    paths "cara" {} 2 false = [[.phak]] ∧
    paths "naḍa" {} 3 true = [[.phak, .«iñ»]] := by decide

-- coverage: 4.1.100 | haritaAfterAn | Harita and Kindāsa take yuvan phak after gotra añ, with unrelated añ excluded from this provision.
theorem haritaAfterAn :
    paths "harita" {} 2 false = [[.«añ»]] ∧
    paths "harita" {} 3 true = [[.«añ», .phak]] ∧
    paths "kindāsa" {} 3 true = [[.«añ», .phak]] ∧
    youngAfter "bida" .«añ» = none ∧ youngAfter "harita" .«aṇ» = none := by decide

-- coverage: 4.1.101 | phakAfterGotra | For each gotra yañ or iñ path the nonfeminine yuvan extension has exactly phak.
theorem phakAfterGotra (s : String) (c : Context) (k : Nat) (h : c.feminine = false)
    (g y : Affix) (hg : g = .«yañ» ∨ g = .«iñ») :
    [g, y] ∈ paths s c (k + 3) true ↔ g ∈ gotra s c ∧ y = .phak := by
  rw [(youngFromGotra s c k [g, y]).1 h]
  rcases hg with rfl | rfl <;> simp [youngAfter, eq_comm]

theorem daksaAndGarga :
    paths "dakṣa" {} 3 true = [[.«iñ», .phak]] ∧
    paths "dakṣa" { feminine := true } 3 true = [[.«iñ»]] ∧
    paths "garga" {} 3 true = [[.«yañ», .phak]] := by decide

-- coverage: 4.1.102 | pairedPhak | Exact lineage conditions for phak after Śaradvat, Śunaka and Darbha respectively.
theorem pairedPhak (c : Context) :
    (gotra "śaradvat" c = [.phak] ↔ c.line = .«bhṛgu») ∧
    (gotra "śunaka" c = [.phak] ↔ c.line = .vatsa) ∧
    (gotra "darbha" c = [.phak] ↔ c.line = .«āgrāyaṇa») := by
  change ((if c.line = .«bhṛgu» then [Affix.phak] else [.«añ»]) = [.phak] ↔ _) ∧
    ((if c.line = .vatsa then [Affix.phak] else [.«añ»]) = [.phak] ↔ _) ∧
    ((if c.line = .«āgrāyaṇa» then [Affix.phak] else [.«iñ»]) = [.phak] ↔ _)
  cases c.line <;> decide

-- coverage: 4.1.103 | optionalGotraPhak | Both phak and iñ paths for the three listed gotra stems, with no direct phak.
theorem optionalGotraPhak (s : String) (h : s ∈ ["droṇa", "parvata", "jīvanta"]) :
    paths s {} 2 false = [[.phak], [.«iñ»]] ∧ paths s {} 1 false = [[.«iñ»]] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 4.1.104 | bidaSplit | Gotra añ for Bida and Urva versus immediate añ for putra and duhitṛ, with immediate Bida as control.
theorem bidaSplit :
    paths "bida" {} 1 false = [[.«iñ»]] ∧
    paths "bida" {} 2 false = [[.«añ»]] ∧ paths "urva" {} 2 false = [[.«añ»]] ∧
    paths "putra" {} 1 false = [[.«añ»]] ∧ paths "duhitṛ" {} 1 false = [[.«añ»]] ∧
    .«añ» ∉ gotra "putra" {} ∧ .«añ» ∉ gotra "duhitṛ" {} := by decide

-- coverage: 4.1.105 | gargaAtDepth | Gotra yañ for Garga and Vatsa at every gotra depth, with Garga's immediate iñ.
theorem gargaAtDepth (c : Context) (k : Nat) :
    paths "garga" c 1 false = [[.«iñ»]] ∧
    paths "garga" c (k + 2) false = [[.«yañ»]] ∧
    paths "vatsa" c (k + 2) false = [[.«yañ»]] := by
  cases k <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.1.106 | restrictedYanj | Madhu uses the brāhmaṇa condition and Babhru the Kauśika condition independently.
theorem restrictedYanj (c : Context) :
    (gotra "madhu" c = [.«yañ»] ↔ c.brahmin = true) ∧
    (gotra "babhru" c = [.«yañ»] ↔ c.line = .«kauśika») := by
  change ((if c.brahmin then [Affix.«yañ»] else [.«aṇ»]) = [.«yañ»] ↔ _) ∧
    ((if c.line = .«kauśika» then [Affix.«yañ»] else [.«aṇ»]) = [.«yañ»] ↔ _)
  cases c.line <;> cases c.brahmin <;> decide

-- coverage: 4.1.107 | angirasaYanj | Kapi and Bodha have yañ exactly in the Āṅgirasa reading of the sample.
theorem angirasaYanj (c : Context) :
    (gotra "kapi" c = [.«yañ»] ↔ c.line = .«āṅgirasa») ∧
    (gotra "bodha" c = [.«yañ»] ↔ c.line = .«āṅgirasa») := by
  change ((if c.line = .«āṅgirasa» then [Affix.«yañ»] else [.«ḍhak»]) = [.«yañ»] ↔ _) ∧
    ((if c.line = .«āṅgirasa» then [Affix.«yañ»] else [.«iñ»]) = [.«yañ»] ↔ _)
  cases c.line <;> decide

private theorem vatandaCases (c : Context) : gotra "vataṇḍa" c =
    if c.line = .«āṅgirasa» then [.«yañ»] else [.«yañ», .«aṇ»] := rfl

-- coverage: 4.1.108 | vatandaOverlap | Vataṇḍa retains yañ and loses its alternative aṇ precisely in the Āṅgirasa case.
theorem vatandaOverlap (c : Context) :
    .«yañ» ∈ gotra "vataṇḍa" c ∧
    (.«aṇ» ∈ gotra "vataṇḍa" c ↔ c.line ≠ .«āṅgirasa») := by
  rw [vatandaCases]
  cases c.line <;> decide

theorem vatandaLuk (c : Context) :
    ("vataṇḍa", []) ∈ (paths "vataṇḍa" c 2 false).map (realize "vataṇḍa" c) ↔
      c.line = .«āṅgirasa» ∧ c.feminine = true := by
  by_cases h : c.line = .«āṅgirasa» <;> cases hf : c.feminine <;>
    simp [paths, vatandaCases, realize, adjustedBase, h, hf]

-- coverage: 4.1.109 | gotraLukIff | Among all generated gotra paths only feminine Āṅgirasa Vataṇḍa has an elided affix.
theorem gotraLukIff (s : String) (c : Context) (k : Nat) :
    (s, []) ∈ (paths s c (k + 2) false).map (realize s c) ↔
      s = "vataṇḍa" ∧ c.line = .«āṅgirasa» ∧ c.feminine = true := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := List.mem_map.mp h
    obtain ⟨a, _, rfl⟩ := (oneGotraAffix s c k p).mp hp
    simp only [realize] at he
    split at he
    · rename_i cond
      exact ⟨cond.1, cond.2.1, cond.2.2.1⟩
    · simp at he
  · rintro ⟨rfl, hl, hf⟩
    cases k <;> exact (vatandaLuk c).mpr ⟨hl, hf⟩

-- coverage: 4.1.110 | asvaWithoutLineage | Aśva and Aśman select phañ without inheriting the preceding lineage condition.
theorem asvaWithoutLineage (c : Context) :
    paths "aśva" c 2 false = [[.«phañ»]] ∧
    paths "aśman" c 2 false = [[.«phañ»]] ∧ Affix.«phañ» ≠ .«cphañ» ∧ Affix.«phañ» ≠ .phak := by
  exact ⟨rfl, rfl, by decide, by decide⟩

end Panini.Batch.B068
