import Panini.Batch.B036
import Panini.Batch.B138
import Panini.Batch.B154
import Panini.Batch.B175
import Panini.Derivation.Adverbs
import Panini.Derivation.FirstMember

/-!
# Locative tatpuruṣas with and without an audible first ending

The input is a connected pair in B020 with the lemma, affix identity
and semantic interpretation supplied. Only the cited locative constructions
are at issue. 2.1.44 is treated in FirstMember and 2.1.49 in Coreference.
Failure means no path in this sample. It does not exclude a free phrase,
a different compound analysis or further bahulam examples.

We use the Kāśikā's examples of 2.1.42–48. In particular an obligation
includes a prescription, the heads of 43 take yat, and the listed wholes
in 48 can overlap 47. The optionality of forming a compound is outside
the calculation. Ordinary IAST spellings omit accent. The 6.2.81 site
is returned separately for the listed wholes only.

* https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/प्रथमः_पादः
* https://sanskritvidya.com/panini/6/2/81
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.65.htm
* https://sanskritvidya.com/panini/7/3/84
-/

namespace Panini.Derivation.LocativeCompounds

open Batch Grammar Integration
open B020 (Pair Reading Ending)

/-- Pass the actual exponent ya to the guṇa computation. These two ā-final
roots give final forms using only letters common to SLP1 and IAST. -/
def yatGrade : B175.Affix :=
  { kind := .ardha, first := B036.Affix.yat.residue.toList.head (by decide),
    rest := B036.Affix.yat.residue.toList.tail }

def yatHeads (x : B154.RootA) : List String :=
  if .yat ∈ B036.proposals (.dhatu (x.onset ++ ['A'])) [] then
    (B154.aBases x .yat).map fun mid =>
      String.mk (B175.regular mid .simple yatGrade) ++ B036.Affix.yat.residue
  else []

-- coverage: 6.4.65 | yat_heads | On the given ā-final inventory the stem change preceding yat feeds ī to guṇa.
-- coverage: 7.3.84 | yat_heads | The plain ārdhadhātuka ending changes that intermediate final ī to e before visible ya.
-- connects: Panini.Batch.B036 | Panini.Batch.B154 | yat_heads | The vowel-final yat proposal leads to the pre-guṇa stem selected in chapter six.
-- connects: Panini.Batch.B154 | Panini.Batch.B175 | yat_heads | Every intermediate ī of this inventory grades to e, including dā and gā.
theorem yat_heads (x : B154.RootA) :
    B154.aBases x .yat = [x.onset ++ ['I']] ∧
    yatHeads x = [String.mk (x.onset ++ ['e']) ++ "ya"] := by
  refine ⟨(B154.yat_before_guna x).1, ?_⟩
  have h : B036.Affix.yat ∈ B036.proposals (.dhatu (x.onset ++ ['A'])) [] := by
    cases x <;> decide
  simp only [yatHeads, if_pos h, (B154.yat_before_guna x).1, List.map_cons, List.map_nil]
  rw [B175.regularFinal _ _ _ _ (by decide) (by decide)]
  rfl

def times : List String := ["māsa", "saṃvatsara", "tryaha"]

/-- These are requests for particular compounds, with a fixed semantic
reading for payment or prescribed chanting. The affix argument permits
testing a competing analysis independently of the head spelling. -/
def obligation (p : Pair) : Bool :=
  (times.contains p.first && (yatHeads .da).contains p.second && p.reading == .debt) ||
  (p.first == "pūrvāhṇa" && (yatHeads .ga).contains p.second && p.reading == .injunction)

inductive Rule where
  | crow | required | part | there | censure | listed
  deriving DecidableEq, Repr

def Rule.number : Rule → Nat
  | .crow => 42
  | .required => 43
  | .part => 45
  | .there => 46
  | .censure => 47
  | .listed => 48

def rules : List Rule := [.crow, .required, .part, .there, .censure, .listed]

def censured : List (String × String) :=
  [("udaka", "viśīrṇa"), ("pravāha", "mūtrita"), ("pātra", "samita")]

/-- Scope restrictions for realizable pairs. The whole-expression inventory
and the two semantic classes of disparagement are B020's. -/
def sample (p : Pair) : Rule → Bool
  | .crow => p.first == "tīrtha" && p.ending == .other
  | .required => obligation p
  | .part => p.second == "kṛta" && p.reading == .literal
  | .there => ["bhukta", "kṛta", "pīta"].contains p.second && p.reading == .literal
  | .censure => censured.contains (p.first, p.second)
  | .listed => p.ending == (if p.second = "samita" then .kta else .other)

def select (p : Pair) : List Rule :=
  let ns := B020.grounds p
  rules.filter fun r => ns.contains r.number && sample p r

def blame (p : Pair) : Prop :=
  p.reading = .disparagement ∨ p.reading = .exaggeratedBlame

def applicable (p : Pair) : Rule → Prop
  | .crow => p.first = "tīrtha" ∧ p.ending = .other ∧
      p.second ∈ ["dhvāṅkṣa", "kāka", "vāyasa"] ∧ blame p
  | .required => p.ending = .yat ∧
      ((p.first ∈ times ∧ p.second = "deya" ∧ p.reading = .debt) ∨
       (p.first = "pūrvāhṇa" ∧ p.second = "geya" ∧ p.reading = .injunction))
  | .part => p.first ∈ ["pūrvāhṇa", "aparāhṇa", "pūrvarātra", "apararātra"] ∧
      p.second = "kṛta" ∧ p.ending = .kta ∧ p.reading = .literal
  | .there => p.first = "tatra" ∧ p.second ∈ ["bhukta", "kṛta", "pīta"] ∧
      p.ending = .kta ∧ p.reading = .literal
  | .censure => (p.first, p.second) ∈ censured ∧ p.ending = .kta ∧ blame p
  | .listed => (p.first, p.second) ∈ [("pātra", "samita"), ("pātra", "bahula"),
      ("kūpa", "maṇḍūka"), ("kumbha", "maṇḍūka"), ("geha", "śūra")] ∧
      p.ending = (if p.second = "samita" then .kta else .other) ∧ blame p

-- coverage: 2.1.42 | select_iff | With tīrtha the three crow synonyms require disparagement. A literal bird at the ford gives no ground here.
-- coverage: 2.1.43 | select_iff | Three time expressions with deya in debt and pūrvāhṇa with geya under prescription need the locative and yat.
-- coverage: 2.1.45 | select_iff | Only the four day or night subdivisions in B020 combine by this ground in the literal kṛta sample.
-- coverage: 2.1.46 | select_iff | Tatra with locative force and a kta analysis licenses literal bhukta, kṛta and pīta independently of the day-part condition.
-- coverage: 2.1.47 | select_iff | The three attested pejorative kta pairs here need both a locative and the reading of censure.
-- coverage: 2.1.48 | select_iff | Five whole expressions, including the non-kta pātra plus bahula, require disparagement and resist crossing of the listed pairs.
-- connects: Panini.Batch.B020 | Panini.Batch.B175 | select_iff | The computed guṇa stems deya and geya enter the locative licensing test with a separately verified yat analysis.
theorem select_iff (p : Pair) (r : Rule) :
    r ∈ select p ↔ p.leftCase = .loc ∧ applicable p r := by
  have h : r ∈ rules := by cases r <;> decide
  simp only [select, List.mem_filter, h, true_and, Bool.and_eq_true,
    List.contains_iff_mem]
  cases r with
  | required =>
    rw [Rule.number, B020.obligation]
    have d : yatHeads .da = ["deya"] := by decide
    have g : yatHeads .ga = ["geya"] := by decide
    simp [sample, applicable, obligation, d, g, and_assoc]
    intro _ _ z
    exact z.imp (fun x => x.2.2) (fun x => x.2.2)
  | part =>
    rw [Rule.number, B020.day_part]
    simp [sample, applicable, and_assoc, and_left_comm, and_comm]
  | there =>
    rw [Rule.number, B020.there_kta]
    simp [sample, applicable, and_assoc, and_left_comm, and_comm]
  | censure =>
    rw [Rule.number, B020.disparaging_kta]
    simp [sample, applicable, blame, and_assoc, and_left_comm, and_comm]
  | crow | listed =>
    simp [B020.mem_grounds, B020.caseTest, B020.conditions, B020.locative, B020.contempt,
      sample, applicable, blame, Rule.number, and_assoc, and_left_comm, and_comm]

/-- The first member of 46 comes from a spatial locative in the adverb
model. Test the derived word itself, keeping both kim alternatives. -/
def places (p : Adverbs.Pronoun) (c : Adverbs.SourceCase) : List String :=
  Adverbs.forms p c .place .ordinary .today

def spatial (p : Adverbs.Pronoun) (c : Adverbs.SourceCase) (head : String)
    (k : Ending) : List String :=
  (places p c).filter fun w => (select (B020.pair .loc w head k)).contains .there

-- connects: Panini.Derivation.Adverbs | Panini.Batch.B020 | spatial_iff | Only locative tad supplies tatra for the literal kta construction among the chapter-five pronouns.
theorem spatial_iff (p : Adverbs.Pronoun) (c : Adverbs.SourceCase) (head w : String)
    (k : Ending) :
    w ∈ spatial p c head k ↔ p = .tad ∧ c = .loc ∧ w = "tatra" ∧
      head ∈ ["bhukta", "kṛta", "pīta"] ∧ k = .kta := by
  have ht : "tatra" ∈ places p c ↔ p = .tad ∧ c = .loc := by
    cases p <;> cases c <;> decide
  simp only [spatial, List.mem_filter, List.contains_iff_mem, select_iff, applicable,
    B020.pair, true_and, and_true]
  by_cases hw : w = "tatra" <;> simp [hw, ht, and_assoc]

theorem overlap_iff (p : Pair) :
    .censure ∈ select p ∧ .listed ∈ select p ↔
      p.leftCase = .loc ∧ p.first = "pātra" ∧ p.second = "samita" ∧
      p.ending = .kta ∧ blame p := by
  rw [select_iff, select_iff]
  constructor
  · rintro ⟨⟨hc, h, hk, hb⟩, ⟨_, hm, _, _⟩⟩
    simp [censured] at h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [hx, hy] at hm
    · simp [hx, hy] at hm
    · exact ⟨hc, hx, hy, hk, hb⟩
  · rintro ⟨hc, hx, hy, hk, hb⟩
    simp [applicable, censured, hc, hx, hy, hk, hb]

/-! ## Internal ending and first-member accent

For 6.3.14 we supplement B144's small bahulam sample only at the cited
kṛt examples. For the five lexical wholes of 48 the internal form is
taken from the listed expression. The two maṇḍūka examples have no e.
We never infer a general aluk licence for an arbitrary disparaging use.

The ordinary first input is locative singular of an a-stem. For tatra
the locative is semantic, and the adverb passes through unchanged. The
second input is a short-a stem whose internal sup undergoes luk. All
heads begin with consonants, allowing simple joining in this sample.
-/

inductive Link where
  | bare | retained | adverb
  deriving DecidableEq, Repr

def link (p : Pair) : Link :=
  let rs := select p
  if .there ∈ rs then .adverb
  else if .censure ∈ rs ∨ (.listed ∈ rs ∧ p.second ≠ "maṇḍūka") then .retained
  else .bare

theorem retained_iff (p : Pair) :
    link p = .retained ↔
      .censure ∈ select p ∨ (.listed ∈ select p ∧ p.second ≠ "maṇḍūka") := by
  by_cases h : Rule.there ∈ select p
  · have lit := ((select_iff p .there).mp h).2.2.2.2
    simp [link, h, select_iff, applicable, blame, lit]
  · by_cases k : Rule.censure ∈ select p <;> simp [link, h, k]

/-- The preceding licensing test already assumes a connected pair.
Only the two case slots below enter the first-member and head edits.
The locative slot is bypassed entirely in the adverb branch. -/
def firstSlot : FirstMember.Request :=
  { firstId := 0, headId := 1, edges := [(0, 1)], source := FirstMember.locSg }

def body (s : String) : String := String.mk s.data.dropLast

def left (p : Pair) : String :=
  match link p with
  | .adverb => p.first
  | .bare => FirstMember.firstForm firstSlot (.shortA (body p.first))
      (FirstMember.internal firstSlot.source)
  | .retained => FirstMember.firstForm firstSlot (.shortA (body p.first)) .keep

def right (p : Pair) : String :=
  p.second ++ String.join (FirstMember.tokens firstSlot.lastSup
    (FirstMember.internal firstSlot.lastSup))

def compoundBody (p : Pair) : String := left p ++ body (right p)

theorem right_eq (p : Pair) : right p = p.second := by
  change p.second ++ "" = p.second
  simp

-- coverage: 6.3.14 | censured_locative | The three represented pejorative kta constructions keep the singular locative and realize e. No additional bare alternative is inferred from bahulam.
-- connects: Panini.Batch.B020 | Panini.Derivation.FirstMember | censured_locative | The pejorative licence selects retention of ṅi, realized as e by the first-member derivation.
theorem censured_locative (p : Pair) (h : Rule.censure ∈ select p) :
    link p = .retained ∧ left p = body p.first ++ "e" ∧
    left p = Obliques.form (body p.first) .loc .sg := by
  have hl := (retained_iff p).mpr (.inl h)
  rw [left, hl]
  exact ⟨rfl, (FirstMember.locative_form firstSlot (body p.first) rfl).2⟩

/-- B144 intentionally abstains on these three pairs. The added
locative results are the attested applications of 6.3.14 at 2.1.47. -/
-- connects: Panini.Batch.B144 | Panini.Derivation.FirstMember | added_witnesses | The retained kta examples extend precisely specified entries outside B144's classified sample and use the same locative realization.
theorem added_witnesses (p : Pair) (h : Rule.censure ∈ select p) :
    B144.locative p.first p.second {krtTatpurusa := true} = .unclassified ∧
    left p = FirstMember.firstForm firstSlot (.shortA (body p.first)) .keep := by
  refine ⟨?_, by rw [left, (censured_locative p h).1]⟩
  have hm := ((select_iff _ _).mp h).2.1
  simp [censured] at hm
  rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> decide

private theorem edges (p : Pair) (r : Rule) (h : r ∈ select p) :
    body p.first ++ "a" = p.first ∧ body p.second ++ "a" = p.second ∧
      B144.startsHal p.second = true := by
  have ok := ((select_iff _ _).mp h).2
  cases r with
  | crow =>
    rcases ok with ⟨hx, _, hy, _⟩
    simp at hy
    rcases hy with hy | hy | hy <;> rw [hx, hy] <;> decide
  | required =>
    rcases ok with ⟨_, (⟨hx, hy, _⟩ | ⟨hx, hy, _⟩)⟩
    · simp [times] at hx
      rcases hx with hx | hx | hx <;> rw [hx, hy] <;> decide
    · rw [hx, hy]; decide
  | part =>
    rcases ok with ⟨hx, hy, _, _⟩
    simp at hx
    rcases hx with hx | hx | hx | hx <;> rw [hx, hy] <;> decide
  | there =>
    rcases ok with ⟨hx, hy, _, _⟩
    simp at hy
    rcases hy with hy | hy | hy <;> rw [hx, hy] <;> decide
  | censure =>
    rcases ok with ⟨hm, _, _⟩
    simp [censured] at hm
    rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;> decide
  | listed =>
    rcases ok with ⟨hm, _, _⟩
    simp at hm
    rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rw [hx, hy] <;> decide

theorem joined (p : Pair) (r : Rule) (h : r ∈ select p) :
    B144.startsHal p.second = true ∧
    compoundBody p ++ "a" =
      (if link p = .retained then body p.first ++ "e" else p.first) ++ p.second := by
  obtain ⟨hx, hy, hh⟩ := edges p r h
  refine ⟨hh, ?_⟩
  rw [compoundBody, right_eq, String.append_assoc, hy, left]
  cases link p with
  | bare => exact congrArg (· ++ p.second) hx
  | adverb | retained => rfl

/-- Extend the sampled 6.2.81 lexical inventory of B138 by the
pātresamitādi group. Use its actual vowel index and focus procedures.
This transliteration is only called for pātre, kūpa, kumbha and gehe. -/
def code : List Char → List Char
  | [] => []
  | 'b' :: 'h' :: rest => 'B' :: code rest
  | 'ū' :: rest => 'U' :: code rest
  | 'ā' :: rest => 'A' :: code rest
  | c :: rest => c :: code rest

def initial (s : String) : Option B138.Focus :=
  let slp := String.mk (code s.toList)
  (B138.indexAt (B138.countV slp) .initial).bind (B138.focus slp.toList)

def accent (p : Pair) : Option B138.Focus :=
  if .listed ∈ select p then initial (left p) else none

/-- The listed expression can have an overt e or a bare first member.
In both cases find the actual first vowel of that member in SLP1. -/
-- coverage: 6.2.81 | listed_accent | In the five licensed pātresamitādi wholes, including pātre-samita, the udātta target is the initial vowel of the realized first member.
-- connects: Panini.Batch.B020 | Panini.Batch.B138 | listed_accent | The whole-expression licence supplies an additional group to the initial-site calculation, after locative retention or deletion.
theorem listed_accent (p : Pair) (h : Rule.listed ∈ select p) :
    link p = (if p.second = "maṇḍūka" then .bare else .retained) ∧
    accent p = some (match p.first with
      | "pātra" => (['p'], 'A', ['t', 'r', 'e'])
      | "kūpa" => (['k'], 'U', ['p', 'a'])
      | "kumbha" => (['k'], 'u', ['m', 'B', 'a'])
      | _ => (['g'], 'e', ['h', 'e'])) := by
  obtain ⟨hm, _, hb⟩ := ((select_iff _ _).mp h).2
  have ht : Rule.there ∉ select p := by
    rcases hb with hr | hr <;> simp [select_iff, applicable, hr]
  have hl : link p = (if p.second = "maṇḍūka" then .bare else .retained) := by
    by_cases he : p.second = "maṇḍūka"
    · have hc : Rule.censure ∉ select p := by simp [select_iff, applicable, censured, he]
      simp [link, h, ht, hc, he]
    · simp [he, (retained_iff p).mpr (.inr ⟨h, he⟩)]
  refine ⟨hl, ?_⟩
  rw [accent, if_pos h, left, hl]
  simp at hm
  rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    rw [hx, hy] <;> decide

theorem accent_iff (p : Pair) : (accent p).isSome = true ↔ .listed ∈ select p := by
  by_cases h : Rule.listed ∈ select p
  · simp [(listed_accent p h).2, h]
  · simp [accent, h]

/-! ## External inflection

Use the masculine for the epithets in 42 and 48, including the overlap
with 47. Use the neuter of the cited debt, duty and action expressions
elsewhere. The requested outer number is assumed to suit the intended
referents. In particular the pātre examples are cited in the plural.
No further samāsānta change is assumed. -/

def gender (p : Pair) : Paradigm.Gender :=
  if .crow ∈ select p ∨ .listed ∈ select p then .masc else .neuter

/-- Inflect once, even when the same compound has two grounds. -/
def forms (p : Pair) (c : B063.Case) (n : B063.Count) : List String :=
  if select p = [] then [] else Paradigm.forms (compoundBody p) (gender p) c n

/-- Recover every compatible ground and outer cell for the supplied
lexical analysis. For a fixed compound, repetitions of the same ground
cannot be introduced by the list of possible spellings at pause. -/
def recover (p : Pair) (w : String) : List (Rule × Paradigm.Cell) :=
  (select p).flatMap fun r =>
    (Paradigm.search (compoundBody p) (gender p) w).map (r, ·)

-- connects: Panini.Batch.B020 | Panini.Grammar.Paradigm | recover_iff | An inverse reading requires both a licensed locative construction and the matching outer inflection of the completed compound.
theorem recover_iff (p : Pair) (w : String) (r : Rule) (c : B063.Case) (n : B063.Count) :
    (r, c, n) ∈ recover p w ↔
      (p.leftCase = .loc ∧ applicable p r) ∧ w ∈ forms p c n := by
  rw [← select_iff]
  by_cases h : select p = []
  · simp [recover, h]
  · simp [recover, forms, h, Paradigm.mem_search_iff]

theorem recover_all {p : Pair} {w : String} {c : B063.Case} {n : B063.Count}
    (h : w ∈ forms p c n) :
    recover p w = (select p).flatMap fun r =>
      (Paradigm.readings (gender p) c n).map (r, ·) := by
  unfold forms at h
  split at h
  · contradiction
  · rw [recover, Paradigm.search_exact h]

private def ask (x y : String) (k : Ending) (r : Reading) : Pair :=
  {B020.pair .loc x y k with reading := r}

example :
    forms (ask "tīrtha" "kāka" .other .disparagement) .nom .sg = ["tīrthakākaḥ"] ∧
    forms (ask "tīrtha" "vāyasa" .other .literal) .nom .sg = [] ∧
    forms (ask "māsa" "deya" .yat .debt) .nom .sg = ["māsadeyam"] ∧
    forms (ask "pūrvāhṇa" "geya" .yat .injunction) .nom .sg = ["pūrvāhṇageyam"] ∧
    forms (ask "māsa" "deya" .yat .literal) .nom .sg = [] ∧
    select (ask "māsa" "deya" .nyat .debt) = [] := by decide

example :
    forms (B020.pair .loc "pūrvāhṇa" "kṛta" .kta) .nom .sg = ["pūrvāhṇakṛtam"] ∧
    forms (B020.pair .loc "pūrvarātra" "kṛta" .kta) .nom .sg = ["pūrvarātrakṛtam"] ∧
    forms (B020.pair .loc "tatra" "bhukta" .kta) .nom .sg = ["tatrabhuktam"] ∧
    select (B020.pair .loc "rātri" "kṛta" .kta) = [] ∧
    select (B020.pair .ins "pūrvāhṇa" "kṛta" .kta) = [] ∧
    spatial .kim .loc "kṛta" .kta = [] ∧ spatial .tad .loc "kṛta" .ktavat = [] := by
  decide

example :
    let p := ask "pātra" "samita" .kta .disparagement
    forms p .nom .pl = ["pātresamitāḥ"] ∧
    recover p "pātresamitāḥ" = [(.censure, .nom, .pl), (.listed, .nom, .pl)] ∧
    recover p "pātrasamitāḥ" = [] ∧
    forms (ask "pātra" "bahula" .other .disparagement) .nom .pl = ["pātrebahulāḥ"] ∧
    forms (ask "geha" "śūra" .other .disparagement) .nom .sg = ["geheśūraḥ"] ∧
    forms (ask "kūpa" "maṇḍūka" .other .disparagement) .nom .sg = ["kūpamaṇḍūkaḥ"] ∧
    select (ask "pātra" "śūra" .other .disparagement) = [] := by decide

example :
    let p := ask "udaka" "viśīrṇa" .kta .disparagement
    forms p .nom .sg = ["udakeviśīrṇam"] ∧
    recover p "udakeviśīrṇam" = [(.censure, .nom, .sg), (.censure, .acc, .sg)] ∧
    accent p = none ∧ select {p with reading := .literal} = [] := by decide

end Panini.Derivation.LocativeCompounds
