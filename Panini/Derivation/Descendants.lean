import Panini.Batch.B030
import Panini.Batch.B068
import Panini.Batch.B069
import Panini.Batch.B070
import Panini.Batch.B114
import Panini.Batch.B159
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction
import Panini.Integration.FirstVowel
import Panini.Integration.Retroflex

/-!
# Lineage, generation and the spelling of a patronymic

Unaccented IAST, restricted to the names below and the specific descent
analyses in B068. We start after choosing the taddhita construction.
The ancestry, genitive compatibility and availability of a yuvan reading
are supplied facts. A gap in B068 (e.g. how to continue *every* phak
gotra) leaves no such analysis here. This is a partial generator, so an
empty result does not rule out other Sanskrit formations. Droṇa denotes
the ancient founder in the commentary on 103. The secondary phak after
gotra iñ there is a composition of 101 and 103, not a separate citation
of the same example. No feminine endings or Vedic variants are generated.

Kāśikā and Nyāsa on generation, lexical overrides and paired lineages:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.93.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.99.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.103.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.104.htm
-/

namespace Panini.Derivation.Descendants

open Panini.Batch Panini.Grammar Panini.Integration
open B068 (Affix Lineage Context Path)
open B063 (Count)

def names : List String :=
  ["droṇa", "parvata", "jīvanta", "śaradvat", "śunaka", "darbha",
   "naḍa", "cara", "kuñja", "bradhna", "harita", "kindāsa",
   "bida", "urva", "putra", "duhitṛ", "bāhu", "upabāhu", "sudhātṛ", "upagu"]

/-- Both phak and cphañ have pha after the markers are removed.
B159 operates on SLP1. Only its output is transliterated. -/
def exponent : String := FirstVowel.render (B159.expandInitial ['P', 'a'])

def attach (body : String) : String :=
  let left := body ++ String.mk (exponent.data.take 3)
  if Retroflex.nasalAfter left = 'R' then left ++ "ṇa"
  else body ++ exponent

-- connects: Panini.Batch.B159 | Panini.Integration.Retroflex | attach_iff | The nasal of the expanded suffix is retroflex exactly when a trigger survives the complete left context.
theorem attach_iff (body : String) :
    attach body = body ++ "āyaṇa" ↔ Retroflex.Live (body ++ "āya") := by
  rw [← Retroflex.live_iff]
  change (if Retroflex.nasalAfter (body ++ "āya") = 'R'
    then body ++ "āya" ++ "ṇa" else body ++ "āyana") = _ ↔ _
  rw [String.append_assoc]
  have ne : body ++ "āyana" ≠ body ++ "āyaṇa" := by
    intro h
    have hd := congrArg String.data h
    rw [String.data_append, String.data_append] at hd
    exact (by decide : "āyana".data ≠ "āyaṇa".data) (List.append_cancel_left hd)
  split
  · exact iff_of_true rfl (by assumption)
  · simp_all

def grade (s : String) : String := String.mk (B069.strengthen s.data)

def ayana (s : String) := attach (grade (B070.boundary s .phak))

/-- In this sample final u has guṇa o before either visible vowel.
Let the junction grammar expand that o, retaining the rest of the base. -/
def fromU (s : String) (v : B127.V) : Option String :=
  (VowelJunction.primary .internal .o v).head?.map fun r =>
    r.surface (grade (B069.prepare s .ordinary)) ""

def applyOne (s : String) (a : Affix) : Option String :=
  let w := B068.adjustedBase s a
  match a with
  | .phak | .«cphañ» => some (ayana w)
  | .«iñ» =>
    if w.data.getLast? = some 'u' then fromU w .i else some (B070.render w .inj)
  | .«aṇ» => if w.data.getLast? = some 'u' then fromU w .a else none
  | .«añ» =>
    let base := if w = "duhitṛ" then B069.prepare w .simpleR else w
    some (B070.render base .anj)
  | _ => none

/-- A record retains the suffixes even where their sounds coincide. -/
structure Reading where
  path : Path
  stem : String
  deriving Repr, DecidableEq

def render (s : String) (p : Path) : Option Reading :=
  (p.foldlM applyOne s).map fun w => ⟨p, w⟩

def derive (s : String) (c : Context) (gen : Bool) (d : Nat) (young : Bool) : List Reading :=
  if s ∈ names then
    (B068.derive s c gen (.descent d) young).filterMap (render s)
  else []

theorem rendered (s : String) (c : Context) (gen : Bool) (d : Nat) (young : Bool)
    (p : Path) (w : String) :
    ⟨p, w⟩ ∈ derive s c gen d young ↔
    s ∈ names ∧ p ∈ B068.derive s c gen (.descent d) young ∧
    p.foldlM applyOne s = some w := by
  by_cases h : s ∈ names <;> simp [derive, h, render]

-- coverage: 4.1.93 | gotra | At any depth from two on, a gotra stem has exactly one affix applied to the original ancestor.
theorem gotra (s : String) (c : Context) (k : Nat) (p : Path) (w : String) :
    ⟨p, w⟩ ∈ derive s c true (k + 2) false ↔
    s ∈ names ∧ ∃ g ∈ B068.gotra s c, p = [g] ∧ applyOne s g = some w := by
  rw [rendered, B068.derive, B068.oneGotraAffix]
  constructor
  · rintro ⟨h, ⟨g, hg, rfl⟩, hw⟩
    exact ⟨h, g, hg, rfl, by simpa using hw⟩
  · rintro ⟨h, g, hg, rfl, hw⟩
    exact ⟨h, ⟨g, hg, rfl⟩, by simpa using hw⟩

-- coverage: 4.1.94 | two_steps | Every realized second suffix requires a nonfeminine yuvan request, a licensed gotra and its actual intermediate stem.
theorem two_steps (s : String) (c : Context) (gen young : Bool) (d : Nat)
    (g y : Affix) (w : String) :
    ⟨[g,y], w⟩ ∈ derive s c gen d young ↔
    s ∈ names ∧ gen = true ∧ (∃ k, d = k + 3) ∧ young = true ∧
    c.feminine = false ∧ g ∈ B068.gotra s c ∧ B068.youngAfter s g = some y ∧
    ∃ mid, applyOne s g = some mid ∧ applyOne mid y = some w := by
  rw [rendered, B068.twoAffixesIff]
  cases h : applyOne s g <;> simp [and_assoc, h]


theorem depth (s : String) (c : Context) (k : Nat) :
    derive s c true (k + 2) false = derive s c true 2 false := by
  cases k <;> rfl

theorem feminine (s : String) (c : Context) (k : Nat) (hf : c.feminine = true) :
    derive s c true (k + 3) true = derive s c true 2 false := by
  simp [derive, B068.derive, B068.paths, hf]

def context (l : Lineage := .other) : Context := ⟨l, false, false⟩

/-- Masculine nominative singular for the i and a stems.
The cphañ branch needs a further derivation. Its singular (where ñya
survives) is compared with the number-sensitive program below. -/
def singular (r : Reading) : List String :=
  if r.path = [.«cphañ»] then
    (B114.ownStems (.prior (.cphaNy r.stem))).flatMap fun x =>
      Paradigm.forms (String.mk x.data.dropLast) .masc .nom .sg
  else Paradigm.pause (r.stem ++ "s")

def direct (s : String) : List String :=
  (derive s (context .other) true 1 false).flatMap singular

-- coverage: 4.1.96 | u_final | Bāhu and upabāhu take iñ despite final u. An aṇ control supplies a different vowel to the same internal junction.
-- connects: Panini.Batch.B068 | Panini.Grammar.VowelJunction | u_final | The two selected affixes after final u cause different expansions after guṇa.
theorem u_final :
    (VowelJunction.primary .internal .o .i).map (·.text) = ["avi"] ∧
    (VowelJunction.primary .internal .o .a).map (·.text) = ["ava"] ∧
    direct "bāhu" = ["bāhaviḥ"] ∧ direct "upabāhu" = ["aupabāhaviḥ"] ∧
    direct "upagu" = ["aupagavaḥ"] := by decide

-- coverage: 4.1.97 | replacement | Sudhātṛ takes the final replacement before iñ and retains k in the nominative.
-- connects: Panini.Batch.B068 | Panini.Batch.B070 | replacement | The selected substitute feeds initial vṛddhi. Using the unreplaced stem fails.
theorem replacement :
    B068.adjustedBase "sudhātṛ" .«iñ» = "sudhātak" ∧
    B070.render "sudhātṛ" .inj ≠ "saudhātaki" ∧
    direct "sudhātṛ" = ["saudhātakiḥ"] := by decide

-- coverage: 4.1.104 | bida | Distinguish the gotra restriction on Bida from the anṛṣi cases putra and duhitṛ.
theorem bida (k : Nat) :
    direct "bida" = ["baidiḥ"] ∧
    derive "bida" (context .other) true (k + 2) false = [⟨[.«añ»], "baida"⟩] ∧
    derive "urva" (context .other) true (k + 2) false = [⟨[.«añ»], "aurva"⟩] ∧
    direct "putra" = ["pautraḥ"] ∧ direct "duhitṛ" = ["dauhitraḥ"] := by
  rw [depth, depth "urva" _ k]
  decide

-- coverage: 4.1.99 | nada | Naḍa takes gotra phak, followed by iñ only on the yuvan reading here. Cara illustrates ṇ after r.
theorem nada (k : Nat) :
    direct "naḍa" = ["nāḍiḥ"] ∧
    derive "naḍa" (context .other) true (k + 2) false = [⟨[.phak], "nāḍāyana"⟩] ∧
    derive "naḍa" (context .other) true (k + 3) true = [⟨[.phak, .«iñ»], "nāḍāyani"⟩] ∧
    derive "cara" (context .other) true (k + 2) false = [⟨[.phak], "cārāyaṇa"⟩] := by
  rw [depth, depth "cara" _ k]
  exact ⟨by decide, rfl, rfl, rfl⟩

-- coverage: 4.1.100 | harita | The second suffix is phak on añ gotras of Harita and Kindāsa. The same añ of Bida does not license it.
theorem harita (k : Nat) :
    derive "harita" (context .other) true (k + 3) true =
      [⟨[.«añ», .phak], "hāritāyana"⟩] ∧
    derive "kindāsa" (context .other) true (k + 3) true =
      [⟨[.«añ», .phak], "kaindāsāyana"⟩] ∧
    derive "bida" (context .other) true (k + 3) true = [] := by
  exact ⟨rfl, rfl, rfl⟩

inductive Pair where
  | saradvat | sunaka | darbha
  deriving DecidableEq, Repr

def Pair.name : Pair → String
  | .saradvat => "śaradvat" | .sunaka => "śunaka" | .darbha => "darbha"

def Pair.clan : Pair → Lineage
  | .saradvat => .«bhṛgu» | .sunaka => .vatsa | .darbha => .«āgrāyaṇa»

def Pair.special : Pair → String
  | .saradvat => "śāradvatāyana" | .sunaka => "śaunakāyana" | .darbha => "dārbhāyaṇa"

def Pair.fallback : Pair → Reading
  | .saradvat => ⟨[.«añ»], "śāradvata"⟩
  | .sunaka => ⟨[.«añ»], "śaunaka"⟩
  | .darbha => ⟨[.«iñ»], "dārbhi"⟩

-- coverage: 4.1.102 | paired | All three pairings, including both kinds of fallback. Exchanging the lineages does not exchange the bases.
theorem paired (p : Pair) (line : Lineage) (k : Nat) :
    derive p.name (context line) true (k + 2) false =
      [if line = p.clan then ⟨[.phak], p.special⟩ else p.fallback] := by
  rw [depth]
  cases p <;> cases line <;> rfl

/-- The stem alone recovers the paired lineage precisely on the special branch. -/
theorem recover_clan (p : Pair) (line : Lineage) (k : Nat) :
    p.special ∈ (derive p.name (context line) true (k + 2) false).map Reading.stem ↔
    line = p.clan := by
  have distinct : p.special ≠ p.fallback.stem := by cases p <;> decide
  rw [paired]
  by_cases h : line = p.clan <;> simp [h, distinct]

inductive OptionalBase where
  | drona | parvata | jivanta
  deriving DecidableEq, Repr

def OptionalBase.name : OptionalBase → String
  | .drona => "droṇa" | .parvata => "parvata" | .jivanta => "jīvanta"

def OptionalBase.long : OptionalBase → String
  | .drona => "drauṇāyana" | .parvata => "pārvatāyana" | .jivanta => "jaivantāyana"

def OptionalBase.short : OptionalBase → String
  | .drona => "drauṇi" | .parvata => "pārvati" | .jivanta => "jaivanti"

-- connects: Panini.Batch.B069 | Panini.Batch.B070 | convergence | Both iñ renderers agree. Subsequent phak drops final i and converges with direct attachment.
theorem convergence (b : OptionalBase) :
    B069.render b.name (B069.plain .iNj) = b.short ∧
    B070.render b.name .inj = b.short ∧
    ayana b.short = ayana b.name ∧ ayana b.name = b.long := by
  cases b <;> decide

-- coverage: 4.1.95 | choices | On the three short-a bases iñ occurs alone for immediate descent and remains available in the gotra alternative.
-- coverage: 4.1.103 | choices | The three Droṇa-class names allow both gotra phak and iñ, without extending optional phak to the direct child.
-- coverage: 4.1.101 | choices | A yuvan phak following a gotra iñ yields the same long stem as gotra phak in this sample.
theorem choices (b : OptionalBase) (line : Lineage) (k : Nat) :
    derive b.name (context line) true 1 false = [⟨[.«iñ»], b.short⟩] ∧
    derive b.name (context line) true (k + 2) false =
      [⟨[.phak], b.long⟩, ⟨[.«iñ»], b.short⟩] ∧
    derive b.name (context line) true (k + 3) true =
      [⟨[.«iñ», .phak], b.long⟩] := by
  rw [depth]
  cases b <;> exact ⟨rfl, rfl, rfl⟩


/-- Normalize a family query to one distance for each stage. There is no
claim here that one can recover the precise distance inside a stage. -/
inductive Stage where
  | child | gotra | young
  deriving DecidableEq, Repr

def possibilities (s : String) (line : Lineage) : Stage → List Reading
  | .child => derive s (context line) true 1 false
  | .gotra => derive s (context line) true 2 false
  | .young => derive s (context line) true 3 true

def lookup (s : String) (line : Lineage) (word : String) : List (Stage × Reading) :=
  ([.child, .gotra, .young] : List Stage).flatMap fun t =>
    ((possibilities s line t).filter fun r => decide (word ∈ singular r)).map (t, ·)

theorem lookup_iff (s : String) (line : Lineage) (word : String) (t : Stage) (r : Reading) :
    (t, r) ∈ lookup s line word ↔ r ∈ possibilities s line t ∧ word ∈ singular r := by
  unfold lookup
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨u, _, h⟩
    obtain ⟨x, hx, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simpa using hx
  · rintro ⟨hr, hw⟩
    exact ⟨t, by cases t <;> simp, List.mem_map.mpr ⟨r, by simp [hr, hw], rfl⟩⟩

/-- Recover *all* analyses of each singular for a fixed optional base.
The short form leaves the stage open even though the suffix is known.
The long form leaves both open. -/
theorem ambiguous (b : OptionalBase) (line : Lineage) :
    lookup b.name line (b.long ++ "ḥ") =
      [(.gotra, ⟨[.phak], b.long⟩), (.young, ⟨[.«iñ», .phak], b.long⟩)] ∧
    lookup b.name line (b.short ++ "ḥ") =
      [(.child, ⟨[.«iñ»], b.short⟩), (.gotra, ⟨[.«iñ»], b.short⟩)] := by
  obtain ⟨hd, hg, hy⟩ := choices b line 0
  simp only [lookup, List.flatMap_cons, List.flatMap_nil, possibilities, hd, hg, hy]
  cases b <;> decide

/-- Re-evaluate the ancestry, rather than truncating letters from a
surface form. The further vowel-initial affix itself is not appended. -/
def before (s : String) (r : Reading) (domain vowel : Bool) : List Reading :=
  (B068.beforeFurther domain vowel r.path).filterMap (render s)

-- coverage: 4.1.91 | distinct_futures | Before a further vowel-initial affix in the specified domain, only the yuvan phak of the homophonous pair may disappear.
theorem distinct_futures (b : OptionalBase) (domain vowel : Bool) :
    before b.name ⟨[.phak], b.long⟩ domain vowel = [⟨[.phak], b.long⟩] ∧
    before b.name ⟨[.«iñ», .phak], b.long⟩ domain vowel =
      (if domain && vowel then [⟨[.«iñ»], b.short⟩] else []) ++
        [⟨[.«iñ», .phak], b.long⟩] := by
  cases b <;> cases domain <;> cases vowel <;> exact ⟨rfl, rfl⟩

theorem actual_ambiguity :
    (lookup "droṇa" .other "drauṇāyanaḥ").map (fun q => (q.1, q.2.path)) =
      [(.gotra, [.phak]), (.young, [.«iñ», .phak])] ∧
    lookup "droṇa" .other "drauṇāyaṇaḥ" = [] ∧
    lookup "darbha" .vatsa "dārbhāyaṇaḥ" = [(.young, ⟨[.«iñ», .phak], "dārbhāyaṇa"⟩)] ∧
    lookup "darbha" .«āgrāyaṇa» "dārbhāyaṇaḥ" = [(.gotra, ⟨[.phak], "dārbhāyaṇa"⟩)] := by
  decide


/-- The restriction to gotra in recover_clan matters. Once yuvan is
considered too, the very same spelling can mean the opposite lineage test. -/
theorem darbha_disambiguation (line : Lineage) :
    lookup "darbha" line "dārbhāyaṇaḥ" =
      if line = .«āgrāyaṇa» then [(.gotra, ⟨[.phak], "dārbhāyaṇa"⟩)]
      else [(.young, ⟨[.«iñ», .phak], "dārbhāyaṇa"⟩)] := by
  cases line <;> rfl

/-!
## The history-sensitive cphañ branch

We use the Nyāsa on 4.1.98 for the dual spelling. Ñya is added to the
cphañ derivative and disappears when that derivative itself denotes the
plurality. Masculine nominative only. Three represents all counts ≥ 3
since only this threshold enters the rule.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
-/

def grants (r : Reading) (fem : Bool) : List B114.Grant :=
  let prior := if r.path = [.«cphañ»] then B114.History.cphaNy r.stem else .bare r.stem
  B114.own (.prior prior) fem

-- coverage: 5.3.113 | history | Ñya in this branch requires a cphañ history and nonfeminine use, even for identical visible strings.
-- connects: Panini.Batch.B068 | Panini.Batch.B114 | history | Transfer a cphañ suffix history to the own-sense rule, distinguishing it from phak.
theorem history (r : Reading) (fem : Bool) :
    grants r fem = [⟨113, .nya⟩] ↔ r.path = [.«cphañ»] ∧ fem = false := by
  by_cases hp : r.path = [.«cphañ»] <;> cases fem <;> simp [grants, hp, B114.own]

/-- Used only on the ñya grants returned by grants. -/
def retained (s : String) (g : B114.Grant) (u : B030.Use) : List B030.Taddhita :=
  let role := if g.tadraja then B030.Role.tadraja else .other
  B030.plural s .other role .Nya u []

-- coverage: 5.3.119 | loss | Derive the tadrāja designation from the provenance of the own-sense grant.
-- coverage: 2.4.62 | loss | The ñya so obtained drops exactly for the nonfeminine plurality of the stem itself.
-- connects: Panini.Batch.B114 | Panini.Batch.B030 | loss | The tadrāja status derived from 113 supplies the role for plural luk.
theorem loss (r : Reading) (u : B030.Use) (g : B114.Grant)
    (h : g ∈ grants r (decide (u.gender = .feminine))) :
    g.affix = .nya ∧ g.tadraja = true ∧
    (retained r.stem g u = [] ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine) := by
  unfold grants at h
  have ht := B114.tadraja_partition.2 _ _ g h
  have ha : g.affix = .nya := by
    split at h <;> simp [B114.own] at h
    exact congrArg B114.Grant.affix h.2
  refine ⟨ha, ht, ?_⟩
  unfold retained
  simp only [ht, if_true]
  exact B030.tadrajaPlural _ _ _ _ []

def useOf (n : Count) : B030.Use :=
  ⟨match n with | .sg => 1 | .du => 2 | .pl => 3, .stem, .masculine⟩

def post (r : Reading) (n : Count) : List String :=
  (grants r false).map fun g =>
    if retained r.stem g (useOf n) = [] then r.stem
    else B114.derive r.stem g.affix

theorem post_stems (s : String) (n : Count) :
    post ⟨[.«cphañ»], s⟩ n =
      (if n = .pl then [s] else B114.ownStems (.prior (.cphaNy s))) ∧
    post ⟨[.phak], s⟩ n = [] := by
  cases n <;> exact ⟨rfl, rfl⟩

def cphaForms (s : String) (k : Nat) (n : Count) : List String :=
  let ancestry := derive s (context .other) true (k + 2) false
  (ancestry.flatMap fun r => post r n).flatMap fun w =>
    Paradigm.forms (String.mk w.data.dropLast) .masc .nom n

-- coverage: 4.1.98 | kunja | Kuñja takes iñ for the child and cphañ for gotra, with the ñya continuation only on the latter.
-- connects: Panini.Batch.B068 | Panini.Grammar.Paradigm | kunja | Inflect the derived gotra at all three nominative numbers after deciding which suffix survives.
theorem kunja (k : Nat) :
    direct "kuñja" = ["kauñjiḥ"] ∧
    derive "kuñja" (context .other) true (k + 2) false = [⟨[.«cphañ»], "kauñjāyana"⟩] ∧
    cphaForms "kuñja" k .sg = ["kauñjāyanyaḥ"] ∧
    cphaForms "kuñja" k .du = ["kauñjāyanyau"] ∧
    cphaForms "kuñja" k .pl = ["kauñjāyanāḥ"] ∧
    cphaForms "bradhna" k .sg = ["brādhnāyanyaḥ"] ∧
    cphaForms "bradhna" k .pl = ["brādhnāyanāḥ"] ∧
    cphaForms "naḍa" k .sg = [] := by
  unfold cphaForms
  rw [depth, depth "bradhna" _ k, depth "naḍa" _ k]
  decide

theorem cpha_singular (s : String) :
    singular ⟨[.«cphañ»], s⟩ =
      (post ⟨[.«cphañ»], s⟩ .sg).flatMap (fun w =>
        Paradigm.forms (String.mk w.data.dropLast) .masc .nom .sg) := by
  rw [(post_stems s _).1]
  rfl

theorem kunja_lookup :
    lookup "kuñja" .other "kauñjāyanyaḥ" =
      [(.gotra, ⟨[.«cphañ»], "kauñjāyana"⟩)] ∧
    lookup "kuñja" .other "kauñjāyanaḥ" = [] ∧
    lookup "kuñja" .other "kauñjiḥ" = [(.child, ⟨[.«iñ»], "kauñji"⟩)] ∧
    lookup "naḍa" .other "nāḍāyanaḥ" = [(.gotra, ⟨[.phak], "nāḍāyana"⟩)] ∧
    lookup "naḍa" .other "nāḍāyanyaḥ" = [] := by decide

end Panini.Derivation.Descendants
