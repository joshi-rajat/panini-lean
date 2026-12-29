import Std

/-!
# Changes to the abhyāsa and repetition of a complete expression

Sūtra text and numbering, rows 3601–3620 (one-based)
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings and examples follow the Kāśikāvṛtti on 7.4.84–97 and 8.1.1–6
[pp. 108–113](https://www.ebharatisampat.in/pdfs/ebharati-pdf-1614600337Kasika-4-acharya-ramanujadevacharya.pdf#page=108)
and Jinendrabuddhi's [Nyāsa on 7.4](https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/सप्तमोऽध्यायः/चतुर्थः_पादः),
especially the separate scope of 7.4.89 and the vowel loss in gaṇa at 7.4.97.

The first two sections take an already formed, open abhyāsa and an analysed
monosyllabic base. Onsets and codas list consonants, so an aspirate counts as one
segment. Root spellings identify only the named lexical entries. The model
computes local changes before assimilation, subsequent vowel changes, inflection
and surface sandhi. It does not decide whether a root can form an intensive or
a causative. Multiple outputs are alternatives with no priority implied.
-/

namespace Panini.Batch.B181

inductive Vowel where
  | a | longA | i | longI | u | longU | vocalicR | longR | e
  deriving Repr, DecidableEq

def Vowel.text : Vowel → String
  | .a => "a"
  | .longA => "ā"
  | .i => "i"
  | .longI => "ī"
  | .u => "u"
  | .longU => "ū"
  | .vocalicR => "ṛ"
  | .longR => "ṝ"
  | .e => "e"

structure Base where
  onset : List String
  vowel : Vowel
  coda : List String
  deriving Repr, DecidableEq

def Base.text (r : Base) := String.join r.onset ++ r.vowel.text ++ String.join r.coda

structure Copy where
  onset : String
  vowel : Vowel
  deriving Repr, DecidableEq

def Copy.text (x : Copy) := x.onset ++ x.vowel.text

/-! ## 7.4.84–92

Augments are recorded with their markers removed. Thus nuk contributes n,
ruk contributes r, and rīk contributes rī. In the 7.4.86 series daś is the
reading with its nasal already lost. The lexical form sraṃs, etc., retains
the anusvāra. No extension of 7.4.90 to an internal ṛ before a cluster is
attempted. An empty addition means only that this fragment adds nothing.
-/

inductive Intensive where
  | yang | luk
  deriving Repr, DecidableEq

def niRoots : List String :=
  ["vañc", "sraṃs", "dhvaṃs", "bhraṃs", "kas", "pat", "pad", "skand"]

def extraNRoots : List String := ["jap", "jabh", "dah", "daś", "bhañj", "paś"]

def nasalEnd (cs : List String) : Bool :=
  match cs.getLast? with
  | none => false
  | some c => decide (c ∈ ["ṅ", "ñ", "ṇ", "n", "m"])

def car : Base := ⟨["c"], .a, ["r"]⟩
def phal : Base := ⟨["ph"], .a, ["l"]⟩

def additions (m : Intensive) (x : Copy) (r : Base) : List String :=
  match r.vowel with
  | .vocalicR =>
    match r.coda, m with
    | [_], .yang => ["rī"]
    | [_], .luk | [], .luk => ["r", "ri", "rī"]
    | _, _ => [""]
  | _ =>
    if nasalEnd r.coda && decide (x.vowel = .a) then ["n"]
    else if r.text ∈ niRoots then ["nī"]
    else if r.text ∈ extraNRoots ∨ r = car ∨ r = phal then ["n"]
    else [""]

/-- Only the vowel of the **following** root undergoes the substitution. -/
def innerU (r : Base) : Base :=
  match r.vowel with
  | .a => if r = car ∨ r = phal then { r with vowel := .u } else r
  | _ => r

def intensive (m : Intensive) (x : Copy) (r : Base) : List (String × Base) :=
  (additions m x r).map fun aug => (x.text ++ aug, innerU r)

/-- Separate non-intensive window. The affix is supplied after marker deletion. -/
def beforeAffix (r : Base) (aff : List String) : Base × List String :=
  if aff.head? = some "t" then (innerU r, aff) else (r, aff)

-- coverage: 7.4.84 | niSeries | All eight listed roots in both intensive environments receive nī after the supplied copy.
theorem niSeries (m : Intensive) (x : Copy) (r : Base) (h : r ∈ [
    ⟨["v"], .a, ["ñ", "c"]⟩, ⟨["s", "r"], .a, ["ṃ", "s"]⟩,
    ⟨["dh", "v"], .a, ["ṃ", "s"]⟩, ⟨["bh", "r"], .a, ["ṃ", "s"]⟩,
    ⟨["k"], .a, ["s"]⟩, ⟨["p"], .a, ["t"]⟩, ⟨["p"], .a, ["d"]⟩,
    ⟨["s", "k"], .a, ["n", "d"]⟩]) :
    intensive m x r = [(x.text ++ "nī", r)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- coverage: 7.4.85 | nasalCopy | Short a in the copy of a nasal-final a-root receives n in both intensive contexts.
theorem nasalCopy (m : Intensive) (o : String) (onset tail : List String)
    (h : tail.getLast? = some "n" ∨ tail.getLast? = some "m" ∨
      tail.getLast? = some "ṅ" ∨ tail.getLast? = some "ñ" ∨ tail.getLast? = some "ṇ") :
    (intensive m ⟨o, .a⟩ ⟨onset, .a, tail⟩).map Prod.fst = [o ++ "a" ++ "n"] := by
  have hn : nasalEnd tail = true := by
    unfold nasalEnd
    rcases h with h | h | h | h | h <;> rw [h] <;> decide
  simp [intensive, additions, hn, Copy.text, Vowel.text]

theorem nasalBoundaries (m : Intensive) :
    additions m ⟨"t", .i⟩ ⟨["t"], .i, ["n"]⟩ = [""] ∧
    additions m ⟨"b", .longA⟩ ⟨["b"], .longA, ["m"]⟩ = [""] ∧
    additions m ⟨"p", .a⟩ ⟨["p"], .a, ["c"]⟩ = [""] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.86 | extraNSeries | Six named non-nasal endings still give n, taking daś in its reduced spelling.
theorem extraNSeries (m : Intensive) (x : Copy) (r : Base) (h : r ∈ [
    ⟨["j"], .a, ["p"]⟩, ⟨["j"], .a, ["bh"]⟩, ⟨["d"], .a, ["h"]⟩,
    ⟨["d"], .a, ["ś"]⟩, ⟨["bh"], .a, ["ñ", "j"]⟩, ⟨["p"], .a, ["ś"]⟩]) :
    nasalEnd r.coda = false ∧ intensive m x r = [(x.text ++ "n", r)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 7.4.87 | pairedN | car and phal take n after the copy in both intensive environments.
theorem pairedN (m : Intensive) (x : Copy) (r : Base) (h : r = car ∨ r = phal) :
    (intensive m x r).map Prod.fst = [x.text ++ "n"] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 7.4.88 | pairedU | The following a becomes u in car and phal while a in the reduplicative syllable survives.
theorem pairedU (m : Intensive) :
    intensive m ⟨"c", .a⟩ car = [("can", ⟨["c"], .u, ["r"]⟩)] ∧
    intensive m ⟨"p", .a⟩ phal = [("pan", ⟨["ph"], .u, ["l"]⟩)] ∧
    innerU ⟨["ph"], .longA, ["l"]⟩ = ⟨["ph"], .longA, ["l"]⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 7.4.89 | affixT | Without reduplication car and phal change to cur and phul exactly before t-initial affix material.
theorem affixT (r : Base) (h : r = car ∨ r = phal) (s : List String) :
    beforeAffix r s = ({r with vowel := .u}, s) ↔ s.head? = some "t" := by
  unfold beforeAffix
  split
  · rename_i ht
    rcases h with rfl | rfl <;> exact iff_of_true rfl ht
  · rename_i ht
    rcases h with rfl | rfl <;> simp [ht, car, phal]

-- coverage: 7.4.90 | internalR | A single consonant after short ṛ gives rī after the copy in expressed yaṅ.
theorem internalR (x : Copy) (o : List String) (c : String) :
    intensive .yang x ⟨o, .vocalicR, [c]⟩ =
      [(x.text ++ "rī", ⟨o, .vocalicR, [c]⟩)] := by rfl

-- coverage: 7.4.91 | internalRLuk | Elided yaṅ on the same ṛ-upadhā pattern supplies three distinct augment choices.
theorem internalRLuk (x : Copy) (o : List String) (c : String) :
    (intensive .luk x ⟨o, .vocalicR, [c]⟩).map Prod.fst =
      [x.text ++ "r", x.text ++ "ri", x.text ++ "rī"] ∧
    (additions .luk x ⟨o, .vocalicR, [c]⟩).Nodup := by
  exact ⟨rfl, by change (["r", "ri", "rī"] : List String).Nodup; decide⟩

-- coverage: 7.4.92 | finalRLuk | Final short ṛ gives the same three augment choices only in luk, unlike long ṝ in kṝ.
theorem finalRLuk (x : Copy) (o : List String) :
    (intensive .luk x ⟨o, .vocalicR, []⟩).map Prod.fst =
      [x.text ++ "r", x.text ++ "ri", x.text ++ "rī"] ∧
    additions .yang x ⟨o, .vocalicR, []⟩ = [""] ∧
    additions .luk x ⟨["k"], .longR, []⟩ = [""] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 7.4.93–97

The suffix list records derivational order before deletion of ṇic.
`lost` tracks loss of a base vowel, excluding the ordinary deletion of ṇic
itself. The input to the regular calculation is the base at the weight check.
The following vowel is taken to be across its coda, and the next vowel after
the copy is across the root onset. Only the short a → i transfer from 7.4.79
and unchanged i are modelled for san. Cases requiring 7.4.80–81 are excluded.

The special roots use their lexical spelling at lookup, with dṝ and stṝ
following the pinned text. The heavy veṣṭ/ceṣṭ cases enter with a previously
shortened i. The gaṇa entry is gaṇ plus the loss of final a. This distinction
is made explicitly by the Nyāsa on 7.4.96–97.
-/

inductive Affix where
  | nic | cang | other
  deriving DecidableEq, Repr

def light (v : Vowel) (cs : List String) : Bool :=
  decide (v ∈ [.a, .i, .u, .vocalicR] ∧ cs.length < 2)

def asSan (x : Copy) : Copy :=
  if x.vowel = .a then {x with vowel := .i} else x

def canTransfer (chain : List Affix) (lost : Bool) (r : Base) : Bool :=
  decide (chain.take 2 = [.nic, .cang]) && !lost && light r.vowel r.coda

def transfer (chain : List Affix) (lost : Bool) (r : Base) (x : Copy) : Copy :=
  if canTransfer chain lost r then asSan x else x

def regular (chain : List Affix) (lost : Bool) (r : Base) (x : Copy) : Copy :=
  let y := transfer chain lost r x
  if canTransfer chain lost r && light y.vowel r.onset && decide (y.vowel = .i)
  then {y with vowel := .longI}
  else y

def shortARoots := ["smṛ", "dṝ", "tvar", "prath", "mrad", "stṝ", "spaś"]

def aorist (chain : List Affix) (lost : Bool) (r : Base) (x : Copy) : List Copy :=
  if chain.take 2 = [.nic, .cang] then
    if lost then
      if r.text = "gaṇ" then [{x with vowel := .longI}, {x with vowel := .a}] else [x]
    else if r.text ∈ shortARoots then [{x with vowel := .a}]
    else if r.text ∈ ["veṣṭ", "ceṣṭ"] then [{x with vowel := .a}, x]
    else [regular chain lost r x]
  else [x]

-- coverage: 7.4.93 | transferredI | The ordinary san substitution a to i occurs exactly with ṇic then caṅ, retained base vowel and light root syllable.
theorem transferredI (chain : List Affix) (lost : Bool) (r : Base) (o : String) :
    (transfer chain lost r ⟨o, .a⟩).vowel = .i ↔
      chain.take 2 = [.nic, .cang] ∧ lost = false ∧
      r.vowel ∈ [.a, .i, .u, .vocalicR] ∧ r.coda.length < 2 := by
  unfold transfer
  split <;> rename_i h <;> simp [canTransfer, light, and_assoc] at h <;>
    simp [h, asSan, and_assoc]
  exact h

-- coverage: 7.4.94 | regularLength | Lengthening after regular a to i depends independently on root weight and the consonants following the copy.
theorem regularLength (chain : List Affix) (lost : Bool) (r : Base) (o : String) :
    (regular chain lost r ⟨o, .a⟩).vowel = .longI ↔
      canTransfer chain lost r = true ∧ r.onset.length < 2 := by
  cases h : canTransfer chain lost r <;> simp [regular, transfer, h, asSan, light]
  split <;> simp_all

def pac : Base := ⟨["p"], .a, ["c"]⟩

/-- Contrasts the ī in apīpacat with the short i before bhr in abibhrajat
and the unchanged a before a heavy syllable in ararakṣat. -/
theorem weightContrasts (endings : List Affix) :
    aorist (.nic :: .cang :: endings) false pac ⟨"p", .a⟩ = [⟨"p", .longI⟩] ∧
    aorist (.nic :: .cang :: endings) false ⟨["bh","r"], .a, ["j"]⟩ ⟨"b", .a⟩ =
      [⟨"b", .i⟩] ∧
    aorist (.nic :: .cang :: endings) false ⟨["r"], .a, ["k","ṣ"]⟩ ⟨"r", .a⟩ =
      [⟨"r", .a⟩] := by
  exact ⟨rfl, rfl, rfl⟩

theorem missingCausativeContext (chain : List Affix) (lost : Bool) (r : Base) (x : Copy)
    (h : chain.take 2 ≠ [.nic, .cang]) :
    aorist chain lost r x = [x] := by simp [aorist, h]

-- coverage: 7.4.95 | shortAException | The seven lexical entries select short a, excluding long ī even for a light base.
theorem shortAException (r : Base) (x : Copy) (endings : List Affix) (h : r ∈ [
    ⟨["s","m"], .vocalicR, []⟩, ⟨["d"], .longR, []⟩,
    ⟨["t","v"], .a, ["r"]⟩, ⟨["p","r"], .a, ["th"]⟩,
    ⟨["m","r"], .a, ["d"]⟩, ⟨["s","t"], .longR, []⟩,
    ⟨["s","p"], .a, ["ś"]⟩]) :
    aorist (.nic :: .cang :: endings) false r x = [⟨x.onset, .a⟩] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- coverage: 7.4.96 | optionalA | Heavy veṣṭ and ceṣṭ have short a or the previously shortened i despite failing the weight test.
theorem optionalA (o : String) (r : Base) (endings : List Affix)
    (h : r = ⟨["v"], .e, ["ṣ","ṭ"]⟩ ∨ r = ⟨["c"], .e, ["ṣ","ṭ"]⟩) :
    canTransfer (.nic :: .cang :: endings) false r = false ∧
    aorist (.nic :: .cang :: endings) false r ⟨o, .i⟩ = [⟨o, .a⟩, ⟨o, .i⟩] := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 7.4.97 | ganaAlternatives | With base-vowel loss gaṇa still permits ī and a, unlike katha.
theorem ganaAlternatives (endings : List Affix) :
    regular (.nic :: .cang :: endings) true ⟨["g"], .a, ["ṇ"]⟩ ⟨"j", .a⟩ = ⟨"j", .a⟩ ∧
    aorist (.nic :: .cang :: endings) true ⟨["g"], .a, ["ṇ"]⟩ ⟨"j", .a⟩ =
      [⟨"j", .longI⟩, ⟨"j", .a⟩] ∧
    aorist (.nic :: .cang :: endings) true ⟨["k"], .a, ["th"]⟩ ⟨"c", .a⟩ =
      [⟨"c", .a⟩] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## 8.1.1–6

A word is a nonempty input list of syllables in canonical spelling.
A supplied reading selects one of the contexts in 8.1.4–6. The sample
of 8.1.4 is restricted to finite verbs and inflected nominals, omitting
absolutives and subsequent special rules. The meaning and morphological
category are supplied independently of the operation.

For 8.1.5 the option on free pari and the exclusion of compounds follow
the vārttika in the [Kāśikā](https://sanskritlibrary.org/kasikaImages/kasika-p883.pdf)
and the [Nyāsa on 8.1](https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/अष्टमोऽध्यायः/प्रथमः_पादः).
The parameter `opt` chooses whether to exercise that option.
For 8.1.6 we test only syllable count in a Vedic pāda with unchanged
external boundaries. The current count includes one instance of the particle.
The internal a + u in upa + upa gives one vowel in upopa. We account for this
in the count and retain the two original word boundaries in the output.
-/

inductive Accent where
  | udatta | anudatta | svarita
  deriving Repr, DecidableEq

structure Syllable where
  segment : String
  accent : Accent
  deriving Repr, DecidableEq

abbrev Form := List Syllable

def bare (w : Form) : List String := w.map Syllable.segment

def lower (s : Syllable) : Syllable := {s with accent := .anudatta}

structure Token where
  form : Form
  amredita : Bool
  deriving Repr, DecidableEq

def twice (w : Form) : List Token := [⟨w, false⟩, ⟨w.map lower, true⟩]

inductive Category where
  | finite | nominal | particle | other
  deriving Repr, DecidableEq

inductive Reading where
  | ongoing
  | distributed
  | exclusion (compound : Bool)
  | verse (current target : Nat)
  | ordinary
  deriving Repr, DecidableEq

def fillers : List (List String) := [["pra"], ["sam"], ["u","pa"], ["ud"]]

def extraCount (parts : List String) :=
  parts.length - (if parts = ["u","pa"] then 1 else 0)

def repeatWord (k : Category) (u : Reading) (w : Form) (opt : Bool) : Bool :=
  match u with
  | .ongoing => decide (k = .finite)
  | .distributed => decide (k = .nominal)
  | .exclusion compound =>
    decide (k = .particle ∧ bare w = ["pa","ri"] ∧ compound = false ∧ opt = true)
  | .verse n target =>
    decide (k = .particle ∧ bare w ∈ fillers ∧ target = n + extraCount (bare w))
  | .ordinary => false

def emit (k : Category) (u : Reading) (w : Form) (opt : Bool) : List Token :=
  if repeatWord k u w opt then twice w else [⟨w, false⟩]

theorem twoExactly (k : Category) (u : Reading) (w : Form) (opt : Bool) :
    (emit k u w opt).length = 2 ↔ repeatWord k u w opt = true := by
  unfold emit
  split <;> simp_all [twice]

-- coverage: 8.1.1 | wholeExpression | Every doubled result preserves the complete ordered syllable sequence in each of its two copies.
theorem wholeExpression (k : Category) (u : Reading) (w : Form) (opt : Bool)
    (h : (emit k u w opt).length = 2) :
    (emit k u w opt).map (fun t => bare t.form) = [bare w, bare w] := by
  rw [emit, if_pos ((twoExactly k u w opt).mp h)]
  simp [twice, bare, Function.comp_def, lower]

-- coverage: 8.1.2 | secondOnly | Only the second output token receives the āmreḍita designation, and a solitary token never does.
theorem secondOnly (k : Category) (u : Reading) (w : Form) (opt : Bool) :
    (emit k u w opt).map Token.amredita =
      if (emit k u w opt).length = 2 then [false, true] else [false] := by
  unfold emit
  split <;> rfl

-- coverage: 8.1.3 | secondAccent | Every syllable of the second token is anudātta, while all accents of the first token are retained.
theorem secondAccent (k : Category) (u : Reading) (w : Form) (opt : Bool)
    (left right : Token) (h : emit k u w opt = [left,right]) :
    left.form = w ∧ ∀ s ∈ right.form, s.accent = .anudatta := by
  unfold emit at h
  split at h
  · simp only [twice, List.cons.injEq, and_true] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    intro s hs
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
    rfl
  · simp at h

-- coverage: 8.1.4 | ongoingAndDistributed | Ongoing finite action and distributive inflected nouns trigger repetition, with category mismatches excluded in this fragment.
theorem ongoingAndDistributed (k : Category) (w : Form) (opt : Bool) :
    ((emit k .ongoing w opt).length = 2 ↔ k = .finite) ∧
    ((emit k .distributed w opt).length = 2 ↔ k = .nominal) ∧
    emit k .ordinary w opt = [⟨w, false⟩] := by
  simp [twoExactly, repeatWord]
  rfl

-- coverage: 8.1.5 | freePari | The exclusion reading licenses duplication of free pari with the vārttika option, excluding compounds and other particles.
theorem freePari (k : Category) (w : Form) (compound opt : Bool) :
    (emit k (.exclusion compound) w opt).length = 2 ↔
      k = .particle ∧ bare w = ["pa","ri"] ∧ compound = false ∧ opt = true := by
  simp [twoExactly, repeatWord]

theorem gainOne (parts : List String) (h : parts ∈ fillers) : extraCount parts = 1 := by
  simp only [fillers, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

-- coverage: 8.1.6 | verseCompletion | The four particles repeat in a Vedic line exactly one syllable short, including the vowel merger inside upa plus upa.
theorem verseCompletion (k : Category) (w : Form) (n target : Nat) (opt : Bool) :
    (emit k (.verse n target) w opt).length = 2 ↔
      k = .particle ∧ bare w ∈ fillers ∧ target = n + 1 := by
  rw [twoExactly]
  by_cases h : bare w ∈ fillers
  · simp [repeatWord, h, gainOne _ h]
  · simp [repeatWord, h]

theorem metricalBoundaries :
    let upa : Form := [⟨"u", .udatta⟩, ⟨"pa", .anudatta⟩]
    let pari : Form := [⟨"pa", .udatta⟩, ⟨"ri", .anudatta⟩]
    emit .particle (.verse 7 8) upa false = twice upa ∧
    (emit .particle (.verse 6 8) upa false).length = 1 ∧
    (emit .particle (.verse 8 8) upa false).length = 1 ∧
    (emit .particle (.verse 7 8) pari true).length = 1 ∧
    emit .particle (.exclusion false) pari true = twice pari ∧
    (emit .particle (.exclusion true) pari true).length = 1 ∧
    (emit .particle (.exclusion false) pari false).length = 1 := by decide

end Panini.Batch.B181
