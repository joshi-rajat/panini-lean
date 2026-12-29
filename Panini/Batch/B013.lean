import Panini.Table

/-!
# Aṣṭādhyāyī 1.3.93 and 1.4.1–19

The heading texts and inherited terms follow the pinned ashtadhyayi.com
data (1ad4bfdf66bf73763e4be689d37382e46288bfe4). Local readings follow
the Kāśikā and the explanations collected at
https://sanskritvidya.com/hi/panini/1/4 and S. C. Vasu's commentary
as reproduced in Aṣṭādhyāyī Explorer. Specific references appear below.

These are local steps on analysed inputs. We distinguish alternatives in
different derivations from two labels applying together in one derivation.
Lexical and morphological analyses are inputs. No rule here chooses which
suffix ought to be prescribed or computes all subsequent sandhi.
-/

namespace Panini.Batch.B013

/-!
## 1.3.93 लुटि च कॢपः

For unprefixed kḷp, restrict the contexts to luṭ, lṛṭ, lṛṅ, the
desiderative with san, and a present control. The sya and san conditions
continue from 1.3.92. We distinguish the endings by family, before iṭ
or other operations. Only the kartari option is tested here.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.3.93/
-/

inductive KlpContext where
  | lut | lrt | lrn | desiderative | lat
  deriving DecidableEq, Repr

inductive Family where
  | atmanepada | parasmaipada
  deriving DecidableEq, Repr

def KlpContext.hasSya : KlpContext → Bool
  | .lrt | .lrn => true
  | _ => false

def klpFamilies (kartari : Bool) (c : KlpContext) : List Family :=
  let ordinary := [Family.atmanepada]
  if kartari && (c == .lut || c.hasSya || c == .desiderative)
  then ordinary ++ [.parasmaipada]
  else ordinary

-- coverage: 1.3.93 | klp_options | For unprefixed kḷp in five contexts, the kartari option extends to luṭ and both sya contexts as well as san.
theorem klp_options (k : Bool) (c : KlpContext) :
    .atmanepada ∈ klpFamilies k c ∧
    (.parasmaipada ∈ klpFamilies k c ↔ k = true ∧ c ≠ .lat) := by
  cases k <;> cases c <;> decide

/-!
## 1.4.1 and 1.4.10–12. A single weight at the vowel

Vasu on 1.4.1 uses the overlap in the case of a short vowel to illustrate
ekasaṃjñā. The more specific rule excludes the default in that environment.
We compute the competing designations first. Only ordinary short and long
vowels and a pause-free right context are included. The context uses
Śivasūtra representatives, so e.g. an aspirate is one consonant and a
vowel of either length has its vowel representative. No pluta, anusvāra,
visarga, word-final metrical licence or Vedic exception is considered.

* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.1/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.11/
-/

inductive Quantity where
  | short | long
  deriving DecidableEq, Repr

inductive Weight where
  | laghu | guru
  deriving DecidableEq, Repr

def startsCluster : List Sound → Bool
  | x :: z :: _ => decide (x ∈ decode .h 14 ∧ z ∈ decode .h 14)
  | _ => false

def proposedWeights (q : Quantity) (tail : List Sound) : List Weight :=
  (if q == .short then [Weight.laghu] else []) ++
  (if q == .long || startsCluster tail then [Weight.guru] else [])

def weights (q : Quantity) (tail : List Sound) : List Weight :=
  let ws := proposedWeights q tail
  if .guru ∈ ws then ws.erase .laghu else ws

-- coverage: 1.4.1 | one_weight | Competing laghu and guru designations reduce to exactly one in the 1.4.10–12 fragment.
theorem one_weight (q : Quantity) (tail : List Sound) :
    (weights q tail).length = 1 ∧
      (proposedWeights q tail = [.laghu, .guru] → weights q tail = [.guru]) := by
  cases h : startsCluster tail <;> cases q <;> simp [weights, proposedWeights, h]

-- coverage: 1.4.10 | light_iff | A vowel in the two-quantity fragment is light exactly if short without an immediate consonant cluster.
theorem light_iff (q : Quantity) (tail : List Sound) :
    .laghu ∈ weights q tail ↔ q = .short ∧ startsCluster tail = false := by
  cases h : startsCluster tail <;> cases q <;> simp [weights, proposedWeights, h]

-- coverage: 1.4.11 | short_before_cluster | A short vowel is heavy precisely before two consecutive haL sounds, with the rest unrestricted.
theorem short_before_cluster (tail : List Sound) :
    weights .short tail = [.guru] ↔
      ∃ x z rest, tail = x :: z :: rest ∧ x ∈ decode .h 14 ∧ z ∈ decode .h 14 := by
  have reduction : weights .short tail = [.guru] ↔ startsCluster tail = true := by
    cases h : startsCluster tail <;> simp [weights, proposedWeights, h]
  rw [reduction]
  match tail with
  | [] | [_] | _ :: _ :: _ => simp [startsCluster, and_assoc]

-- coverage: 1.4.12 | long_always_heavy | An ordinary long vowel has just guru for every following sequence of represented sounds.
theorem long_always_heavy (tail : List Sound) :
    weights .long tail = [.guru] := by
  simp [weights, proposedWeights]

theorem weight_controls :
    weights .short [.d] = [.laghu] ∧
    weights .short [.k, .«ṣ», .a] = [.guru] ∧
    weights .short [.kh, .a, .t, .r] = [.laghu] := by decide

/-!
## A shared selection of suP endings

Use the original prescriptions and their initial sounds after removal
of it markers, before further replacements. Nominative dual is restricted
to non-neuters. The other selected endings exclude sarvanāmasthāna.
The four ṅit singulars are used again for 1.4.6.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.6/
-/

inductive Sup where
  | nomDu | accPl | instrSg | instrDu | datSg | datPl
  | ablSg | genSg | genPl | locSg | locPl
  deriving DecidableEq, Repr

def Sup.initial : Sup → Sound
  | .nomDu => .au
  | .accPl | .instrSg | .ablSg | .genSg | .genPl => .a
  | .datSg => .e
  | .locSg => .i
  | .instrDu | .datPl => .bh
  | .locPl => .s

def Sup.ngit : Sup → Bool
  | .datSg | .ablSg | .genSg | .locSg => true
  | _ => false

def Sup.plural : Sup → Bool
  | .accPl | .datPl | .genPl | .locPl => true
  | _ => false

/-!
## 1.4.2 विप्रतिषेधे परं कार्यम्

Adopt the traditional later-in-text reading for two independent,
equal-strength prescriptions competing at one site. Indices are distinct
text positions. This does not resolve general rule strength, exceptions
or asiddha interactions. For the ordinary short-a stem use the three
endings bhyām, bhyas and su from the worked example at
https://sanskritvidya.com/hi/panini/1/4/2 (7.3.102 versus 7.3.103).
-/

def preferLater {α : Type} : Option (Nat × α) → Option (Nat × α) → Option (Nat × α)
  | none, r => r
  | l, none => l
  | some l, some r => if l.1 < r.1 then some r else some l

theorem later_in_either_order {α : Type} {i j : Nat} (h : i < j) (a b : α) :
    preferLater (some (i, a)) (some (j, b)) = some (j, b) ∧
    preferLater (some (j, b)) (some (i, a)) = some (j, b) := by
  simp [preferLater, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

inductive Change where
  | lengthen | raise
  deriving DecidableEq, Repr

def lengthening (s : Sup) : Option (Nat × Change) :=
  if s.initial ∈ decode .y 8 then some (102, .lengthen) else none

def raising (s : Sup) : Option (Nat × Change) :=
  if s.plural && decide (s.initial ∈ decode .jh 14) then some (103, .raise) else none

def chosenChange (s : Sup) := (preferLater (lengthening s) (raising s)).map Prod.snd

-- coverage: 1.4.2 | bhyas_conflict | Traditional later rule for competing yaÑ and plural jhaL stem changes at bhyas with two independent controls.
theorem bhyas_conflict :
    lengthening .datPl = some (102, .lengthen) ∧
    raising .datPl = some (103, .raise) ∧
    chosenChange .datPl = some .raise ∧
    (raising .instrDu = none ∧ chosenChange .instrDu = some .lengthen) ∧
    (lengthening .locPl = none ∧ chosenChange .locPl = some .raise) := by decide

/-!
## 1.4.3–9. Nadī and the residue eligible for ghi

The head is the final member in normalized IAST. We read its last letter.
Lexical gender, eligibility for iyaṅ/uvaṅ and compound segmentation are
supplied. Plain strī and sakhi are treated as simple words here. We
include compounds ending in pati with the ordinary masculine reading.
Contextual feminine gender suffices for a short vowel in 1.4.6. The
long-vowel rules use inherently feminine words.

* https://sanskritvidya.com/hi/panini/1/4 (1.4.3–9)
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.3/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.4/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.5/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.7/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.8/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.9/
-/

inductive Gender where
  | fixedFem | contextualFem | other
  deriving DecidableEq, Repr

structure Nominal where
  head : String
  gender : Gender := .other
  iyuv : Bool := false
  preceding : List String := []
  deriving Repr

structure Setting where
  vedic : Bool := false
  governsGenitive : Bool := false
  deriving Repr

inductive IU where
  | short | long | other
  deriving DecidableEq, Repr

def iuFinal (s : String) : IU :=
  match s.toList.getLast? with
  | some 'i' | some 'u' => .short
  | some 'ī' | some 'ū' => .long
  | _ => .other

inductive Force where
  | blocked | optional | obligatory
  deriving DecidableEq, Repr

def nadi (n : Nominal) (s : Sup) : Force :=
  match iuFinal n.head with
  | .long =>
    if n.gender ≠ .fixedFem then .blocked
    else if n.iyuv = true ∧ n.head ≠ "strī" then
      if s = .genPl ∨ s.ngit = true then .optional else .blocked
    else .obligatory
  | .short =>
    if n.gender ≠ .other ∧ s.ngit = true then .optional else .blocked
  | .other => .blocked

/-- Used only in a branch in which nadī has not been assigned. -/
def residualGhi (n : Nominal) (ctx : Setting) : Force :=
  if iuFinal n.head ≠ .short ∨ n.head = "sakhi" then .blocked
  else if n.head = "pati" ∧ n.preceding = [] then
    if ctx.vedic ∧ ctx.governsGenitive then .optional else .blocked
  else .obligatory

inductive Declension where
  | nadi | ghi | neither
  deriving DecidableEq, Repr

def branch (mode : Force) (tag : Declension) (rest : List Declension) :=
  match mode with
  | .blocked => rest
  | .optional => tag :: rest
  | .obligatory => [tag]

/-- Each list element is one separate derivation. -/
def alternatives (n : Nominal) (s : Sup) (ctx : Setting) : List Declension :=
  branch (nadi n s) .nadi (branch (residualGhi n ctx) .ghi [.neither])

/-- The masculine reading of pati prevents the two optional rules from
ever combining to give a third reading. -/
theorem alternatives_distinct (n : Nominal) (s : Sup) (ctx : Setting)
    (masculine : n.head = "pati" → n.gender = .other) :
    (alternatives n s ctx).Nodup ∧ alternatives n s ctx ≠ [] ∧
    (.nadi ∈ alternatives n s ctx → .ghi ∈ alternatives n s ctx →
      alternatives n s ctx = [.nadi, .ghi]) := by
  have incompatible : nadi n s = .optional → residualGhi n ctx = .optional → False := by
    intro hn hg
    unfold residualGhi at hg
    split at hg
    · contradiction
    · split at hg
      next p =>
        have short : iuFinal n.head = .short := by rw [p.1]; rfl
        simp [nadi, short, masculine p.1] at hn
      next => contradiction
  unfold alternatives
  cases hn : nadi n s <;> cases hg : residualGhi n ctx <;>
    first | decide | exact (incompatible hn hg).elim

-- coverage: 1.4.3 | ordinary_long | Ordinary ī or ū stems without iyaṅ or uvaṅ eligibility get nadī exactly with inherent feminine gender.
theorem ordinary_long (n : Nominal) (s : Sup) (ctx : Setting)
    (v : iuFinal n.head = .long) (ordinary : n.iyuv = false) :
    alternatives n s ctx = if n.gender = .fixedFem then [.nadi] else [.neither] := by
  cases g : n.gender <;> simp [alternatives, nadi, residualGhi, branch, v, ordinary, g]

def stri : Nominal := {head := "strī", gender := .fixedFem, iyuv := true}

-- coverage: 1.4.4 | irregular_exclusion | Long feminine iyaṅ or uvaṅ hosts are excluded outside ām and ṅit, while strī retains nadī.
theorem irregular_exclusion (n : Nominal) (s : Sup) (ctx : Setting)
    (v : iuFinal n.head = .long) (g : n.gender = .fixedFem)
    (yes : n.iyuv = true) (other : n.head ≠ "strī")
    (a : s ≠ .genPl) (ng : s.ngit = false) :
    alternatives n s ctx = [.neither] ∧ alternatives stri s ctx = [.nadi] := by
  constructor
  · simp [alternatives, nadi, residualGhi, branch, v, g, yes, other, a, ng]
  · rfl

-- coverage: 1.4.5 | am_optional | Genitive plural ām admits both analyses for the excluded long feminine class, with strī still obligatory.
theorem am_optional (n : Nominal) (ctx : Setting)
    (v : iuFinal n.head = .long) (g : n.gender = .fixedFem)
    (yes : n.iyuv = true) (other : n.head ≠ "strī") :
    alternatives n .genPl ctx = [.nadi, .neither] ∧
    alternatives stri .genPl ctx = [.nadi] := by
  constructor
  · simp [alternatives, nadi, residualGhi, branch, v, g, yes, other]
  · rfl

-- coverage: 1.4.6 | ngit_options | At a selected ṅit ending, a short feminine has both nadī and ghi alternatives, an exceptional long feminine has nadī or neither.
theorem ngit_options (u v : Nominal) (s : Sup) (ctx : Setting)
    (ng : s.ngit = true)
    (us : iuFinal u.head = .short) (uf : u.gender ≠ .other)
    (usak : u.head ≠ "sakhi") (upat : u.head ≠ "pati")
    (vl : iuFinal v.head = .long) (vf : v.gender = .fixedFem)
    (vy : v.iyuv = true) (vstr : v.head ≠ "strī") :
    alternatives u s ctx = [.nadi, .ghi] ∧
    alternatives v s ctx = [.nadi, .neither] := by
  simp [alternatives, nadi, residualGhi, branch, ng, us, uf, usak, upat, vl, vf, vy, vstr]

-- coverage: 1.4.7 | ghi_residue | A regular short i or u stem has only ghi when nonfeminine or before a non-ṅit ending, and simple sakhi is excluded.
theorem ghi_residue (n : Nominal) (s : Sup) (ctx : Setting)
    (v : iuFinal n.head = .short) (sak : n.head ≠ "sakhi") (pat : n.head ≠ "pati")
    (res : n.gender = .other ∨ s.ngit = false) :
    alternatives n s ctx = [.ghi] ∧ alternatives {head := "sakhi"} s ctx = [.neither] := by
  constructor
  · rcases res with h | h <;> simp [alternatives, nadi, residualGhi, branch, v, sak, pat, h]
  · rfl

def pati (prior : List String) : Nominal := {head := "pati", preceding := prior}

-- coverage: 1.4.8 | classical_pati | Outside the Vedic exception, only compounds with final masculine pati get ghi.
theorem classical_pati (prior : List String) (s : Sup) :
    alternatives (pati prior) s {} = if prior = [] then [.neither] else [.ghi] := by
  cases prior <;> rfl

-- coverage: 1.4.9 | vedic_pati | For simple masculine pati, the optional ghi branch requires both Vedic usage and connection with a genitive.
theorem vedic_pati (s : Sup) (v g : Bool) :
    alternatives (pati []) s ⟨v, g⟩ =
      if v ∧ g then [.ghi, .neither] else [.neither] := by
  cases v <;> cases g <;> rfl

theorem nominal_controls :
    alternatives {head := "gaurī", gender := .fixedFem} .nomDu {} = [.nadi] ∧
    alternatives {head := "vadhū", gender := .fixedFem} .genPl {} = [.nadi] ∧
    alternatives {head := "śrī", gender := .fixedFem, iyuv := true} .instrSg {} = [.neither] ∧
    alternatives {head := "bhrū", gender := .fixedFem, iyuv := true} .genPl {} =
      [.nadi, .neither] ∧
    alternatives {head := "mati", gender := .fixedFem} .genPl {} = [.ghi] ∧
    alternatives {head := "dhenu", gender := .fixedFem} .datSg {} = [.nadi, .ghi] ∧
    alternatives (pati ["gaṇa"]) .instrSg {} = [.ghi] := by decide

/-!
## 1.4.13–14. An affix-relative span and the end of a word

The target affix is overt, with the index of the host for which it was
prescribed supplied by the derivation. Part indices count morphological
pieces, not letters. The host and all intervening material are included.
Mere adjacency to another word supplies no licence. The separate pada
test uses the last morphological piece of an already grouped word.

* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.13/
* https://sanskritvidya.com/hi/panini/1/4 (1.4.14)
-/

inductive Ting where
  | tip | vas | ta
  deriving DecidableEq, Repr

inductive Kya where
  | kyac | kyang | kyash
  deriving DecidableEq, Repr

inductive Taddhita where
  | yus | yan | inj | matup | vini | tva
  deriving DecidableEq, Repr

inductive Affix where
  | sup (s : Sup)
  | ting (t : Ting)
  | secondary (d : Taddhita)
  | kya (k : Kya)
  | sya
  deriving DecidableEq, Repr

inductive Piece where
  | base (name : String)
  | augment (name : String)
  | suffix (a : Affix)
  deriving DecidableEq, Repr

def anga (left : List Piece) (right : Piece) (origin : Option Nat) : Option (List Piece) :=
  match right, origin with
  | .suffix _, some i => if i < left.length then some (left.drop i) else none
  | _, _ => none

-- coverage: 1.4.13 | anga_span | The prescribed host and intervening pieces up to the overt affix form the aṅga, excluding earlier material and mere adjacency.
theorem anga_span (outer inside : List Piece) (host : String) (a : Affix) :
    anga (outer ++ .base host :: inside) (.suffix a) (some outer.length) =
      some (.base host :: inside) ∧
    anga (outer ++ .base host :: inside) (.suffix a) none = none ∧
    anga (outer ++ .base host :: inside) (.base "adhunā") (some outer.length) = none := by
  simp [anga, List.drop_left]

def wordPada (word : List Piece) : Bool :=
  match word.getLast? with
  | some (.suffix (.sup _)) | some (.suffix (.ting _)) => true
  | _ => false

-- coverage: 1.4.14 | word_pada_iff | A grouped word passes the overt pada test exactly when it decomposes into earlier pieces and one of the modeled suP or tiṅ endings.
theorem word_pada_iff (word : List Piece) :
    wordPada word = true ↔
      (∃ s before, word = before ++ [.suffix (.sup s)]) ∨
      (∃ t before, word = before ++ [.suffix (.ting t)]) := by
  simp only [← List.getLast?_eq_some_iff]
  unfold wordPada
  cases word.getLast? with
  | none => simp
  | some p =>
    cases p with
    | suffix a => cases a <;> simp
    | _ => simp

/-- The sya extension and the iṭ augment are inside the aṅga of vas.
Appending vas changes the result of the end test. -/
theorem expanded_host :
    let stem : List Piece := [.base "kṛ", .augment "iṭ", .suffix .sya]
    let ending := Piece.suffix (.ting .vas)
    anga stem ending (some 0) = some stem ∧
      wordPada stem = false ∧ wordPada (stem ++ [ending]) = true := by decide

/-!
## 1.4.15–19. Status of the base before the affix

This test targets a different span from the preceding whole-word test.
For the three ky- suffixes an elided case ending is presupposed. The
restriction is to n-final bases. In the svādi range we include the suP
endings above and six taddhitas. The secondary suffixes are represented
by audible initial, final it marker when present, and possessive use.
Only the selected senses of the suffixes are considered. The s-it rule
is an exception to the y/vowel rule, as illustrated by ūrṇā + yus.

* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.15/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.16/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.17/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.18/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/1.4.19/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/5.2.121/ (vini)
-/

inductive Status where
  | pada | bha
  deriving DecidableEq, Repr

structure Features where
  initial : Sound
  finalIt : Option Sound
  possessive : Bool

def Taddhita.features : Taddhita → Features
  | .yus => ⟨.y, some .s, true⟩
  | .yan => ⟨.y, some .«ñ», false⟩
  | .inj => ⟨.i, some .«ñ», false⟩
  | .matup => ⟨.m, some .p, true⟩
  | .vini => ⟨.v, some .i, true⟩
  | .tva => ⟨.t, none, false⟩

def svadiStatus (stem : String) (f : Features) : Status :=
  if f.finalIt = some .s then .pada
  else if f.initial = .y ∨ f.initial ∈ decode .a 4 then .bha
  else if f.possessive = true ∧
      (stem.toList.getLast? = some 't' ∨ stem.toList.getLast? = some 's') then .bha
  else .pada

/-- No output means this fragment assigns neither of these two names.
No selected suP ending has an s marker or the sense of matup. -/
def beforeAffix (stem : String) : Affix → Option Status
  | .kya _ => if stem.toList.getLast? = some 'n' then some .pada else none
  | .sup .nomDu => none
  | .sup s => some (svadiStatus stem ⟨s.initial, none, false⟩)
  | .secondary d => some (svadiStatus stem d.features)
  | _ => none

-- coverage: 1.4.15 | kya_restriction | Before kyac, kyaṅ and kyaṣ with elided suP, only an n-final base retains pada.
theorem kya_restriction (stem : String) (k : Kya) :
    beforeAffix stem (.kya k) = some .pada ↔ ∃ xs, stem.toList = xs ++ ['n'] := by
  simp [beforeAffix, List.getLast?_eq_some_iff]

-- coverage: 1.4.16 | sit_override | The final s marker of yus overrides the y-initial bha condition, unlike yañ.
theorem sit_override (stem : String) :
    Taddhita.yus.features.initial = Taddhita.yan.features.initial ∧
    beforeAffix stem (.secondary .yus) = some .pada ∧
    beforeAffix stem (.secondary .yan) = some .bha := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 1.4.17 | pada_before_sup | In the selected suP fragment, the consonant-initial ordinary cases retain pada and non-neuter nominative dual is excluded.
theorem pada_before_sup (stem : String) (s : Sup) :
    (beforeAffix stem (.sup s) = some .pada ↔
      s = .instrDu ∨ s = .datPl ∨ s = .locPl) ∧
    (beforeAffix stem (.sup s) = none ↔ s = .nomDu) := by
  cases s <;> simp [beforeAffix, svadiStatus, Sup.initial, decode_aC]

-- coverage: 1.4.18 | bha_before_y_or_vowel | Selected vowel-initial suP endings require bha except non-neuter nominative dual, as do yañ and iñ.
theorem bha_before_y_or_vowel (stem : String) (s : Sup) :
    (beforeAffix stem (.sup s) = some .bha ↔
      s ≠ .nomDu ∧ s.initial ∈ decode .a 4) ∧
    beforeAffix stem (.secondary .yan) = some .bha ∧
    beforeAffix stem (.secondary .inj) = some .bha := by
  cases s <;> simp [beforeAffix, svadiStatus, Sup.initial, Taddhita.features, decode_aC]

-- coverage: 1.4.19 | possessive_bha | For matup and possessive vini, bha requires exactly final dental t or s, while abstract tva preserves pada.
theorem possessive_bha (stem : String) :
    let ts := (∃ xs, stem.toList = xs ++ ['t']) ∨ (∃ xs, stem.toList = xs ++ ['s'])
    (beforeAffix stem (.secondary .matup) = some .bha ↔ ts) ∧
    (beforeAffix stem (.secondary .vini) = some .bha ↔ ts) ∧
    beforeAffix stem (.secondary .tva) = some .pada := by
  simp only [← List.getLast?_eq_some_iff]
  by_cases ht : stem.data.getLast? = some 't' <;>
    simp [beforeAffix, svadiStatus, Taddhita.features, decode_aC, ht]

/-- The classification of the left base never cancels the suP-based
classification of the longer expression. -/
theorem two_spans (host : String) (s : Sup) :
    wordPada [.base host, .suffix (.sup s)] = true ∧
    (beforeAffix host (.sup s) = some .bha ↔ s ≠ .nomDu ∧ s.initial ∈ decode .a 4) := by
  refine ⟨(word_pada_iff _).2 ?_, (bha_before_y_or_vowel host s).1⟩
  exact Or.inl ⟨s, [.base host], rfl⟩

theorem boundary_controls :
    beforeAffix "rājan" (.kya .kyac) = some .pada ∧
    beforeAffix "vāc" (.kya .kyang) = none ∧
    beforeAffix "ūrṇā" (.secondary .yus) = some .pada ∧
    beforeAffix "rājan" (.sup .instrDu) = some .pada ∧
    beforeAffix "rājan" (.sup .nomDu) = none ∧
    beforeAffix "śaśin" (.sup .accPl) = some .bha ∧
    wordPada [.base "śaśin", .suffix (.sup .accPl)] = true ∧
    beforeAffix "garut" (.secondary .matup) = some .bha ∧
    beforeAffix "yaśas" (.secondary .vini) = some .bha ∧
    beforeAffix "buddhi" (.secondary .matup) = some .pada := by decide

end Panini.Batch.B013
