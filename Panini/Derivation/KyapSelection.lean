import Panini.Batch.B028
import Panini.Batch.B061
import Panini.Batch.B123
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Derivation.ContextAgreement
import Panini.Derivation.Feminine
import Panini.Derivation.Krtya
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction
import Panini.Pragrhya

/-!
# From competition among ya affixes to the identity of a word

The inputs are already analysed roots, senses, left members and
registers. Only the indicated ya-series readings are compared. Other
kṛtyas, accents, all Vedic variants except as indicated and lexical
supplements outside the cases discussed below are left open. In
particular, a missing special reading makes no general claim that a
string is ungrammatical. Spelling is precomposed IAST at pause, with
SLP1 at some internal interfaces.

Kāśikā on this section, including the Vedic examples at 118
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
-/

namespace Panini.Derivation.KyapSelection

open Batch Grammar
open B037 (Affix Form)

/-- The three taught kṛts have one audible body. Preserve the
indicators for grade, samprasāraṇa and tuk. -/
def affix (a : Affix) : B126.Affix :=
  let parts := B008.analyse (.affix false false) (Krtya.taught a)
  let marks := (parts.flatMap B008.Piece.lost).filterMap Krtya.readSound
  let body := (parts.flatMap B008.Piece.overt).filterMap Krtya.readSound
  ⟨.krt, marks, body.map B126.Phone.p⟩

def body (a : Affix) := String.join (Krtya.tokens (affix a).body)
def kit (a : Affix) := (affix a).markers.contains .k
def grade (a : Affix) : B170.Marker :=
  if (affix a).markers.contains .«ṇ» then .nit else .plain

-- connects: Panini.Derivation.Krtya | Panini.Batch.B008 | marker_agreement | The common marker analysis reproduces every original kṛtya parser result and distinguishes three identical residues.
theorem marker_agreement (r : B037.RRoot) (a : Affix) :
    affix a = Krtya.analysed r a ∧ body a = "ya" ∧
    (kit a = true ↔ a = .kyap) ∧ (grade a = .nit ↔ a = .nyat) := by
  cases r <;> cases a <;> decide

def insert (xs : B126.Form) (a : Affix) : B126.Form :=
  match xs.reverse with
  | [] => []
  | x :: rev => B126.beforeKrt rev.reverse x (affix a)

def realize (left : String) (xs : B126.Form) (a : Affix) : Form :=
  (a, left ++ String.join (Krtya.tokens (insert xs a)) ++ body a)

-- coverage: 6.1.71 | insert_iff | Preservation of the parsed p marker permits an additional t exactly after a short vowel in the kyap path.
-- connects: Panini.Batch.B008 | Panini.Batch.B126 | insert_iff | The retained markers govern tuk on arbitrary nonempty bases of these three kṛt affixes.
theorem insert_iff (pre : B126.Form) (x : B126.Phone) (a : Affix) :
    insert (pre ++ [x]) a = pre ++ [x, .p .t] ↔ x.short = true ∧ a = .kyap := by
  simpa [insert, ← (marker_agreement .kr a).1] using Krtya.tuk_iff pre x .kr a

/-- Restrict inflection to ordinary masculine or neuter short-a cells
with gender supplied from the reading. -/
def inflect (g : Paradigm.Gender) (c : B063.Case) (n : B063.Count) (x : Form) :
    List Form :=
  match x.2.toList.reverse with
  | 'a' :: rev => (Paradigm.forms (String.mk rev.reverse) g c n).map (x.1, ·)
  | _ => []

/-! ## grah, with two independent reasons for kyap

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.119.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.16.htm

Only the preverb is supplied here. The semantic test is on the
right member, so e.g. grāma of grāmagṛhyā is still to be attached.
The independent inputs of B037 allow both tests to be true. Such
combinations describe the logic of the comparison without asserting
attestation of every preverb with every meaning. The term pragṛhya
below is restricted to the cited technical use in pragṛhyaṃ padam.
-/

open B037 (Preverb GrahUse)

def byRegister (p : Preverb) (vedic : Bool) : Bool :=
  vedic && decide (p = .prati ∨ p = .api)

def byMeaning (s : GrahUse) (fem : Bool) : Bool :=
  decide (s = .word ∨ s = .dependent ∨ s = .partisan ∨ (s = .outside ∧ fem = true))

def grahChoice (p : Preverb) (s : GrahUse) (vedic fem : Bool) : Affix :=
  if byRegister p vedic || byMeaning s fem then .kyap
  else if B038.yaChoice p.text "grah" false = some .nyat then .nyat else .yat

def vocalize (a : Affix) (b : B123.Block) :=
  B123.atMarker (if kit a then .kit else .plain) b

/-- Compute two grades on the original grah. The ṇ marker is distinct
from the ṅ that would also license samprasāraṇa. -/
def grahPre (a : Affix) : String :=
  match vocalize a B123.grah with
  | ⟨[.g], .rv, [.h]⟩ => "gṛh"
  | ⟨[.g, .r], .a, [.h]⟩ =>
    String.mk ((B170.strengthen (.ordinary (grade a)) "grah".toList).map
      fun c => if c = 'A' then 'ā' else c)
  | _ => ""

def grah (p : Preverb) (s : GrahUse) (vedic fem : Bool) : Form :=
  let a := grahChoice p s vedic fem
  let w := p.text ++ grahPre a ++ body a
  (a, if fem then Feminine.stem (String.mk w.toList.dropLast) .tap else w)

-- coverage: 3.1.118 | grah_conditions | Vedic usage and either prati or api license kyap even in the ordinary sense, overriding productive ṇyat.
-- coverage: 3.1.119 | grah_conditions | The four semantic grounds are independent of Vedic register and only the outside use depends on the feminine flag.
-- connects: Panini.Batch.B037 | Panini.Batch.B038 | grah_conditions | Independent licensing tests take precedence over the consonant-final grah default.
theorem grah_conditions (p : Preverb) (s : GrahUse) (vedic fem : Bool) :
    grahChoice p s vedic fem = B037.grahAffix p s vedic fem ∧
    (grahChoice p s vedic fem = .kyap ↔
      (vedic = true ∧ (p = .prati ∨ p = .api)) ∨
      s = .word ∨ s = .dependent ∨ s = .partisan ∨ s = .outside ∧ fem = true) ∧
    grahChoice p s vedic fem ≠ .yat := by
  cases p <;> cases s <;> cases vedic <;> cases fem <;> decide

-- coverage: 6.1.16 | grah_grade | The actual k indicator of kyap vocalizes grah to gṛh, while ṇyat gives grāh via penultimate lengthening.
-- connects: Panini.Batch.B123 | Panini.Batch.B170 | grah_grade | Two root operations are selected by the different marker sets recovered from the taught affixes.
theorem grah_grade (a : Affix) :
    grahPre a = (match a with | .kyap => "gṛh" | .nyat => "grāh" | .yat => "grah") ∧
    (vocalize a B123.grah ≠ B123.grah ↔ a = .kyap) := by
  cases a <;> decide

-- connects: Panini.Batch.B037 | Panini.Derivation.Feminine | grah_agreement | Independently selected and graded grah takes the supplied feminine ṭāp precisely on the feminine outputs.
theorem grah_agreement (p : Preverb) (s : GrahUse) (vedic fem : Bool) :
    grah p s vedic fem = B037.grahStem p s vedic fem := by
  have h := grah_conditions p s vedic fem
  unfold grah B037.grahStem
  rw [← h.1]
  cases e : grahChoice p s vedic fem with
  | yat => exact absurd e h.2.2
  | kyap | nyat => cases p <;> cases fem <;> rfl

example : grah .prati .ordinary true false = (.kyap, "pratigṛhya") ∧
    grah .prati .ordinary false false = (.nyat, "pratigrāhya") ∧
    grah .api .ordinary true false = (.kyap, "apigṛhya") ∧
    "grāma" ++ (grah .absent .outside false true).2 = "grāmagṛhyā" ∧
    grah .absent .outside false false = (.nyat, "grāhya") := by decide

/-- The immediate boundary is m before p in pragṛhyam padam or
m before bh in sam plus bhṛ. Both are pada-final m. At neither
site can the special sam + rāj condition intervene. -/
inductive Labial where
  | p | bh
  deriving DecidableEq

def labialBoundary (site : Labial) : List String :=
  let grade := match site with | .p => B192.Grade.tenuis | .bh => .voicedAsp
  let next := match site with | .p => Sound.p | .bh => .bh
  (B192.nasals B192.ordinary [] .labial (.stop .labial grade) []).flatMap fun x =>
    match x with
    | .anusvara => (B200.parasavarna .anusvara next true).filterMap fun
      | .anusvara => some "ṃ"
      | .bare .m => some "m"
      | _ => none
    | _ => []

-- coverage: 8.3.23 | nasal_options | Final m before p or bh gives anusvāra at the two ordinary boundaries.
-- coverage: 8.4.59 | nasal_options | The resulting pada-final anusvāra can remain or yield the labial nasal before p and bh.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | nasal_options | The same labial contact licenses anusvāra and the following homorganic alternative.
theorem nasal_options (site : Labial) : labialBoundary site = ["ṃ", "m"] := by
  cases site <;> decide

def term (vedic : Bool) : List String :=
  (inflect .neuter .nom .sg (grah .pra .word vedic false)).flatMap fun x =>
    match x.2.toList.reverse with
    | 'm' :: rev =>
      (labialBoundary .p).flatMap fun m =>
        (Paradigm.forms "pad" .neuter .nom .sg).map (String.mk rev.reverse ++ m ++ " " ++ ·)
    | _ => []

def describe (w : Pragrhya.Form) (c : Pragrhya.Following) (vedic : Bool) :
    List (Pragrhya.Outcome × String) :=
  (Pragrhya.outcomes w c).flatMap fun o =>
    if o = .plain then [] else (term vedic).map (o, ·)

-- connects: Panini.Batch.B037 | Panini.Grammar.Paradigm | named_term | Pra with the grammatical sense of grah supplies the neuter adjective agreeing with padam.
theorem named_term (vedic : Bool) :
    term vedic = ["pragṛhyaṃ padam", "pragṛhyam padam"] := by
  cases vedic <;> decide

-- connects: Panini.Pragrhya | Panini.Batch.B037 | description_iff | Only the designated readings can be described by the technical pra plus grah form, with both labial spellings.
theorem description_iff (w : Pragrhya.Form) (c : Pragrhya.Following) (vedic : Bool)
    (o : Pragrhya.Outcome) (s : String) :
    (o, s) ∈ describe w c vedic ↔
      Pragrhya.Licensed w c o ∧ o ≠ .plain ∧
      (s = "pragṛhyaṃ padam" ∨ s = "pragṛhyam padam") := by
  simp only [describe, List.mem_flatMap, named_term, Pragrhya.mem_outcomes_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · contradiction
    · rename_i hne
      simp at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hne]
  · rintro ⟨h, ne, hs⟩
    exact ⟨o, h, by simp [ne, hs]⟩

-- coverage: 1.1.11 | dual_term | Among ordinary nominal duals only final ī, ū or e licenses this technical description.
theorem dual_term (xs : List Pragrhya.Phone) (x : Pragrhya.Phone) (c : Pragrhya.Following) :
    (.marked, "pragṛhyaṃ padam") ∈
      describe (.word xs x {ending := .nominalDual}) c false ↔
      x = .longI ∨ x = .longU ∨ x = .listed .e := by
  rw [description_iff, ← Pragrhya.mem_outcomes_iff,
    Pragrhya.dual_iff (Or.inl rfl)]
  simp

example : (describe .un .nonVedicIti false).map Prod.fst =
    [.marked, .marked, .nasalU, .nasalU] ∧ describe .ang .other false = [] := by decide

/-! ## Three sources of a t, and two sources of vṛtya

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.111.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm

The first t below replaces final n. A second t is present in the
lexical root vṛt. The third kind is the tuk of vṛñ or other short
vowel finals. The surface string vṛtya fails to distinguish the
latter two histories. The left nominal at 108 is supplied already
analysed as a suP form with its inflection suppressed.
-/

def actionBody (z : B037.Nominal) : String :=
  let han : B126.Form := [.p .h, .p .a, .p .n]
  let hat := han.dropLast ++ [.p .t]
  let stem := (realize z.full hat .kyap).2
  String.mk stem.toList.dropLast

def action (z : Option B037.Nominal) (preverb bhava : Bool)
    (d : B160.Direct) (n : B160.Count) : List String :=
  match z with
  | none => []
  | some u =>
    if B037.actionForms .han z preverb bhava = [(.kyap, Feminine.stem (actionBody u) .tap)]
    then Feminine.inflect (actionBody u) .tap d n else []

-- coverage: 3.1.108 | action_cells | In the supplied suP plus han domain the bhāva and preverb tests gate n to t, kyap and feminine inflection.
-- connects: Panini.Batch.B037 | Panini.Derivation.Feminine | action_cells | The special han stem is checked against independent ṭāp contraction and inflected in both direct cases.
theorem action_cells (u : B037.Nominal) (preverb bhava : Bool)
    (d : B160.Direct) (n : B160.Count) :
    action (some u) preverb bhava d n =
      if preverb = false ∧ bhava = true
      then [u.full ++ "haty" ++ Feminine.tail .tap d n] else [] := by
  rw [action, Feminine.inflect_eq]
  cases u <;> cases preverb <;> cases bhava <;> rfl

example : action (some .brahma) false true .nom .sg = ["brahmahatyā"] ∧
    action (some .asva) false true .acc .du = ["aśvahatye"] ∧
    action (some .asva) true true .acc .du = [] ∧ action none false true .nom .sg = [] := by
  decide

/-- For śās supply the conditioned śiṣ allomorph. For dṛṅ supply
the āṅ of the example. -/
def listedBase : B037.ListedRoot → B126.Form
  | .iN => [.p .i]
  | .stu => [.p .s, .p .t, .p .u]
  | .sas => [.p .«ś», .p .i, .p .«ṣ»]
  | .vrNj | .vrNg => [.p .v, .p .«ṛ»]
  | .drNg => [.p .d, .p .«ṛ»]
  | .jus => [.p .j, .p .u, .p .«ṣ»]

def listed (r : B037.ListedRoot) : Option Form :=
  if r = .vrNg then none
  else some (realize (if r = .drNg then "ā" else "") (listedBase r) .kyap)

-- coverage: 3.1.109 | listed_agreement | Compute the six cited kyap stems by marker-sensitive tuk, with vṛṅ excluded although its visible base matches vṛñ.
-- connects: Panini.Batch.B037 | Panini.Batch.B126 | listed_agreement | The special selection and a phoneme-level tuk step give the same stems as the local series.
theorem listed_agreement (r : B037.ListedRoot) :
    listed r = B037.listedKyap r ∧
    (listed r ≠ none ∧ insert (listedBase r) .kyap ≠ listedBase r ↔
      r = .iN ∨ r = .stu ∨ r = .vrNj ∨ r = .drNg) := by
  cases r <;> decide

/-- Ordinary necessity with a u-final gives ṇyat in the productive
comparison. The restated kyap in the list protects stu in that very
reading, as the Kāśikā observes at 109. -/
def initialStu (needed : Bool) : Option Form := do
  let a ← B038.yaChoice "" "stu" needed
  let w ← B038.yaStem "" "stu" needed
  let stem := String.mk (w.toList.map fun c => if c = 'A' then 'ā' else c)
  match a with
  | .yat => return (.yat, stem)
  | .nyat => return (.nyat, stem)
  | .kyap => none

def stu (needed : Bool) : List Form :=
  ((listed .stu).orElse (fun _ => initialStu needed)).toList.flatMap (inflect .masc .nom .sg)

-- connects: Panini.Batch.B038 | Panini.Batch.B037 | stu_priority | Both provisional choices on stu yield to the explicit listing, leaving only stutyaḥ.
theorem stu_priority (needed : Bool) :
    initialStu needed = some (if needed then (.nyat, "stāvya") else (.yat, "stavya")) ∧
    stu needed = [(.kyap, "stutyaḥ")] := by
  cases needed <;> decide

/-- A small inverse lexicon. The vṛṅ branch uses the regular ṇyat
calculation only after the more specific affix is excluded. -/
inductive Source where
  | vrNj | vrNg | vrt | vrdh | krp | crt | longKrt
  deriving DecidableEq, Repr

def sourceStems : Source → List Form
  | .vrNj => (listed .vrNj).toList
  | .vrNg =>
    if listed .vrNg = none ∧ B038.yaChoice "" "vf" false = some .nyat then
      let xs := B170.strengthen (.ordinary (grade .nyat)) "vf".toList
      [(.nyat, String.mk (xs.map fun x => if x = 'A' then 'ā' else x) ++ body .nyat)]
    else []
  | .vrt => Krtya.derive (Krtya.base .vrt) .vrt ""
  | .vrdh => Krtya.derive (Krtya.base .vrdh) .vrdh ""
  | .krp => Krtya.derive (Krtya.base .krp) .krp ""
  | .crt => Krtya.derive (Krtya.base .crt) .crt ""
  | .longKrt => Krtya.derive (Krtya.base .longKrt) .longKrt ""

def stemsAt (q : Source) (g : Paradigm.Gender) (c : B063.Case) (n : B063.Count) :=
  (sourceStems q).flatMap (inflect g c n)

-- coverage: 3.1.110 | vrtya_inverse | Lexical vṛñ and eligible vṛt converge in vṛtyam, while vṛdh, both exceptions and the long ṝ control do not.
-- connects: Panini.Derivation.Krtya | Panini.Grammar.Paradigm | vrtya_inverse | An independent listed kyap form and an upadhā route share even inflected readings.
theorem vrtya_inverse (q : Source) :
    ((.kyap, "vṛtyam") ∈ stemsAt q .neuter .nom .sg ↔ q = .vrNj ∨ q = .vrt) ∧
    ((sourceStems q).map Prod.fst = [.nyat] ↔
      q = .vrNg ∨ q = .krp ∨ q = .crt ∨ q = .longKrt) := by
  cases q <;> decide

theorem vrtya_homonym (g : Paradigm.Gender) (c : B063.Case) (n : B063.Count) :
    stemsAt .vrNj g c n = stemsAt .vrt g c n ∧
    insert (listedBase .vrNj) .kyap = Krtya.phones .vrt ∧
    insert (Krtya.phones .vrt) .kyap = Krtya.phones .vrt ∧
    listedBase .vrNj = listedBase .vrNg ∧ sourceStems .vrNj ≠ sourceStems .vrNg :=
  ⟨rfl, rfl, rfl, rfl, by decide⟩

example : stemsAt .vrNg .masc .nom .pl = [(.nyat, "vāryāḥ")] ∧
    stemsAt .krp .neuter .nom .sg = [(.nyat, "kalpyam")] ∧
    stemsAt .longKrt .neuter .nom .sg = [(.nyat, "kīrtyam")] := by decide

/-- Use the final ī of the khan prescription before any generic
y-initial suffix operation on nasal-final bases. -/
def khan : List Form :=
  match B037.khanBase.reverse with
  | "ī" :: "a" :: rev =>
    (B127.realize (String.join rev.reverse) (.internal .short) (.plain .ii) (body .kyap)).map
      (Affix.kyap, ·)
  | _ => []

-- coverage: 3.1.111 | kheya | The final ī replacement in khan supplies the internal a plus ī junction and gives kheya, with no short-vowel tuk.
-- connects: Panini.Batch.B037 | Panini.Batch.B127 | kheya | Ordinary guṇa on the specified replacement recovers the special stem before neuter inflection.
theorem kheya :
    khan = [B037.realize .kyap "" (B037.contractFinal B037.khanBase)] ∧
    khan.flatMap (inflect .neuter .nom .sg) = [(.kyap, "kheyam")] ∧
    insert [.p .kh, .p .e] .kyap = [.p .kh, .p .e] := by decide

/-! ## The two readings of bhṛñ, with and without sam, and pari + mṛj

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.112.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm

The Kāśikā adds the optional sam example to 112. The Nyāsa
there takes it as a non-name case and relates the option to 113.
Use it as a commentary extension, restricted to just this example.
The proper name here is masculine Bhārya. We make no claim about
the separate feminine bhāryā. Preserve morphological alternatives
and the subsequent nasal alternatives separately.
-/

inductive Setting where
  | bareCommon | bareName | samCommon | pariMrj
  deriving DecidableEq, Repr

def routes : Setting → List Affix
  | .bareCommon => [(B037.bhrStem false).1]
  | .bareName => [(B037.bhrStem true).1]
  | .samCommon =>
    let primary := (B037.bhrStem false).1
    if B038.yaChoice "sam" "Bf" false = some .nyat then [primary, .nyat] else [primary]
  | .pariMrj => Krtya.select .mrj

def spell (xs : List Char) : String :=
  String.join (xs.map fun x => match x with
    | 'B' => "bh" | 'f' => "ṛ" | 'A' => "ā" | 'I' => "ī"
    | 'U' => "ū" | 'z' => "ṣ" | _ => String.singleton x)

def bhr (a : Affix) : String :=
  let r := insert [.p .bh, .p .«ṛ»] a
  let phonemes := r.map (Integration.Strong.slp ∘ Krtya.standard)
  spell (B170.strengthen (.ordinary (grade a)) phonemes) ++ body a

def mrj (a : Affix) : String :=
  let c := B173.finalSound
    { body := "mf", last := 'j', affix := if a = .nyat then .nyat else .other, prior := "pari" }
  let core := ['m', 'f', c]
  let graded := if kit a then core else B170.atLeft false B170.grade core
  spell graded ++ body a

def options (q : Setting) : List Form :=
  (routes q).map fun a => (a, if q = .pariMrj then mrj a else bhr a)

-- coverage: 3.1.112 | bhr_paths | In the unprefixed masculine sample distinguish non-name bhṛtya and the name Bhārya, with the commentary option restricted to sam.
-- coverage: 7.2.115 | bhr_paths | The ṇ-marked branch alone grades the final ṛ of bhṛ to ār, while kyap inserts t.
-- connects: Panini.Batch.B037 | Panini.Batch.B170 | bhr_paths | Independently calculate both bhṛ grades and compare them with the special unprefixed forms.
theorem bhr_paths (name : Bool) :
    options (if name then .bareName else .bareCommon) = [B037.bhrStem name] ∧
    options .samCommon = [(.kyap, "bhṛtya"), (.nyat, "bhārya")] := by
  cases name <;> decide

-- coverage: 3.1.113 | mrj_paths | Pari plus mṛj keeps both kyap and ṇyat, giving distinct consonant and vowel outcomes.
-- coverage: 7.2.114 | mrj_paths | The non-kit path of mṛj receives vṛddhi in this direct kṛt comparison.
-- coverage: 7.3.52 | mrj_paths | Only ṇyat licenses j to g among the two selected affixes of mṛj.
-- connects: Panini.Derivation.Krtya | Panini.Batch.B173 | mrj_paths | Reconstruct both outputs of the scheduler, computing the final velar instead of supplying it.
theorem mrj_paths (left : String) :
    (options .pariMrj).map (fun x => (x.1, left ++ x.2)) =
      Krtya.derive (Krtya.base .mrj) .mrj left ∧
    options .pariMrj = [(.kyap, "mṛjya"), (.nyat, "mārgya")] := by
  exact ⟨rfl, by decide⟩

def prior : Setting → List String
  | .bareCommon | .bareName => [""]
  | .samCommon => (labialBoundary .bh).map ("sa" ++ ·)
  | .pariMrj => ["pari"]

def compounds (q : Setting) : List Form :=
  (options q).flatMap fun x => (prior q).map (fun l => (x.1, l ++ x.2))

def nominatives (q : Setting) (n : B063.Count) :=
  (compounds q).flatMap (inflect .masc .nom n)

-- connects: Panini.Batch.B200 | Panini.Grammar.Paradigm | alternative_counts | Only sam has two boundary spellings per affix, independently of the masculine nominative number.
theorem alternative_counts (q : Setting) (n : B063.Count) :
    (nominatives q n).length = (routes q).length * (prior q).length ∧
    ((nominatives q n).map Prod.fst).eraseDups = routes q ∧
    ((nominatives q n).map Prod.snd).Nodup ∧
    ((nominatives q n).length = 4 ↔ q = .samCommon) := by
  cases q <;> cases n <;> decide

example : nominatives .samCommon .pl =
    [(.kyap, "saṃbhṛtyāḥ"), (.kyap, "sambhṛtyāḥ"),
     (.nyat, "saṃbhāryāḥ"), (.nyat, "sambhāryāḥ")] ∧
    nominatives .pariMrj .sg = [(.kyap, "parimṛjyaḥ"), (.nyat, "parimārgyaḥ")] ∧
    (.kyap, "bhṛtyaḥ") ∉ nominatives .bareName .sg := by decide

/-! ## Fixed words and names

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.106.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.15.htm

Use the two speech alternatives of 106, including the restriction
to kyap in the mṛṣā example. For the two solar analyses accept the
lexical modifications in B037. No decision between them is made
from the inflected word.
-/

def speak (u : B037.Nominal) (a : Affix) : List Form :=
  match vocalize a B123.vad with
  | ⟨[], .u, [.d]⟩ =>
    let length := if u = .mrsa then B127.Quantity.long else .short
    (B127.realize u.onset (.internal length) (.plain .u) ("d" ++ body a)).map (a, ·)
  | ⟨[.v], .a, [.d]⟩ => [(a, u.full ++ "vad" ++ body a)]
  | _ => []

def speechForms (u : B037.Nominal) (prefixed : Bool) : List Form :=
  if prefixed then []
  else
    let selected : List Affix := if u = .mrsa then [.kyap] else [.kyap, .yat]
    selected.flatMap (speak u)

-- coverage: 3.1.106 | speech_agreement | Recompute the vad alternation in the given unprefixed suP cases, keeping an empty preverb-blocked branch.
-- coverage: 3.1.114 | speech_agreement | Among the nominal inputs only mṛṣā suppresses the second spelling, leaving mṛṣodya.
-- coverage: 6.1.15 | speech_agreement | Vad gives ud before the parsed kit suffix only, exposing u to guṇa with the left member.
-- connects: Panini.Batch.B037 | Panini.Batch.B123 | speech_agreement | The lexical exception feeds a marker-conditioned vocalization and agrees with the fixed word.
-- connects: Panini.Batch.B123 | Panini.Batch.B127 | speech_agreement | The u of the vocalized base coalesces with the preceding short or long a.
theorem speech_agreement (u : B037.Nominal) (prefixed : Bool) :
    speechForms u prefixed = B037.vadForms (some u) prefixed ∧
    ((speechForms u prefixed).map Prod.fst = [.kyap] ↔ u = .mrsa ∧ prefixed = false) ∧
    speechForms .mrsa false = B037.lexicalSeries .vad .mrsa .speech := by
  cases u <;> cases prefixed <;> decide

example : (speechForms .satya false).flatMap (inflect .neuter .nom .sg) =
    [(.kyap, "satyodyam"), (.yat, "satyavadyam")] ∧
    (speechForms .mrsa false).flatMap (inflect .neuter .nom .sg) =
    [(.kyap, "mṛṣodyam")] := by decide

def sun (r : B037.FixedRoot) (c : B063.Case) (n : B063.Count) :=
  (B037.lexicalSeries r .bare .solar).flatMap (inflect .masc c n)

-- connects: Panini.Batch.B037 | Panini.Grammar.Paradigm | solar_ambiguity | The two lexical solar analyses retain identical spelling throughout the masculine paradigm.
theorem solar_ambiguity (r : B037.FixedRoot) (c : B063.Case) (n : B063.Count) :
    sun .sr c n = sun .longSu c n ∧
    ((.kyap, "sūryaḥ") ∈ sun r .nom .sg ↔ r = .sr ∨ r = .longSu) := by
  exact ⟨rfl, by cases r <;> decide⟩

/-! A second test of the meanings in the lexical analysis. For two
distinct rivers use a constructed dvandva with the masculine name first
and Gaṅgā second. Supply this member order and the lexical genders.
For the stellar names use the existing Tiṣya-synonym test with Punarvasu.
These are productive applications, with no attestation claimed for the
particular river pairs.

* https://avg-sanskrit.org/sutras/2-4-7.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.63.htm
-/

open B037 (NameRoot Denotation Role)

/-- Only masculine river names on the agent reading. The same-gender
control asks whether the river rule alone requires a collective. -/
inductive River where
  | ganga | sona
  deriving DecidableEq

def riverPair (r : NameRoot) (role : Role) (second : River) (c : B063.Case) : List String :=
  (B037.namedKyap r .river role).toList.flatMap fun x =>
    let (base, last, g) := match second with
      | .ganga => ("gaṅg", B007.Vowel.longA, B028.Gender.fem)
      | .sona => ("śoṇ", B007.Vowel.a, B028.Gender.masc)
    let member : B028.Member := ⟨base ++ last.text, .river, g⟩
    let pairs := B028.dvandva ⟨x.2, .river, .masc⟩ member .oneEach
    if pairs = [B028.collective] then
      let stem := B007.realize (.compound (.krt .root) .simple)
        .neuter false .none x.2 (.bare base last)
      (inflect .neuter c .sg (x.1, stem)).map Prod.snd
    else []

-- coverage: 3.1.115 | river_pair | The agentive river names bhidya and uddhya can enter the indicated river collective, excluding the other names and roles.
-- coverage: 2.4.7 | river_pair | The masculine names and feminine Gaṅgā give collective number on the one-of-each analysis.
-- coverage: 1.2.47 | river_pair | The final long ā of Gaṅgā shortens in the resulting neuter compound before direct inflection.
-- connects: Panini.Batch.B037 | Panini.Batch.B028 | river_pair | The named masculine rivers license the mixed-gender dvandva.
-- connects: Panini.Batch.B028 | Panini.Batch.B007 | river_pair | Neuter agreement selects final shortening in the constructed dvandva.
theorem river_pair (r : NameRoot) (role : Role) :
    (riverPair r role .ganga .nom = ["bhidyagaṅgam"] ↔ r = .bhid ∧ role = .agent) ∧
    (riverPair r role .ganga .nom = ["uddhyagaṅgam"] ↔ r = .ujjh ∧ role = .agent) ∧
    riverPair r role .sona .nom = [] := by
  cases r <;> cases role <;> decide

def firstStar (r : NameRoot) (role : Role) : Option ContextAgreement.FirstName := do
  let (_, w) ← B037.namedKyap r .nakshatra role
  if w = ContextAgreement.FirstName.pusya.word then return .pusya
  if w = ContextAgreement.FirstName.siddhya.word then return .siddhya
  none

def stars (r : NameRoot) (role : Role) (vedic : Bool) (sense : B023.Ca) :=
  (firstStar r role).toList.flatMap fun name =>
    ContextAgreement.jointForms vedic (.stars name sense)

-- coverage: 3.1.116 | stellar_number | Only puṣya and siddhya in the locus reading supply the two synonym inputs to the Punarvasu compound.
-- coverage: 1.2.63 | stellar_number | For these kyap names the enumerative and collective compounds differ in the quantity of the last u.
-- connects: Panini.Batch.B037 | Panini.Derivation.ContextAgreement | stellar_number | Feed the two lexical locus readings into a compound, preserve their stems and derive the special dual or collective.
theorem stellar_number (r : NameRoot) (role : Role) (vedic : Bool) (sense : B023.Ca) :
    stars r role vedic sense =
      if (r = .pus ∨ r = .sidh) ∧ role = .locus then
        let left := if r = .pus then "puṣya" else "siddhya"
        match sense with
        | .itaretara => [left ++ "punarvasū"]
        | .samahara => [left ++ "punarvasu"]
        | _ => []
      else [] := by
  cases r <;> cases role <;> cases sense <;>
    simp [stars, firstStar, B037.namedKyap, ContextAgreement.stellar_compound] <;> rfl

example : stars .sidh .locus false .itaretara = ["siddhyapunarvasū"] ∧
    stars .pus .locus false .samahara = ["puṣyapunarvasu"] ∧
    stars .bhid .agent false .itaretara = [] := by decide

/-! ## The three ordered correspondences in 117

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.117.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.125.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.80.htm

Supply the three object classes of the commentary, including pūṅ.
A missing object identifier excludes the patient analysis. The ordinary
controls below have an unrelated object, the same preverb status, and
explicit necessity in the pū example to obtain vipāvya. They do not
attempt a general account of which senses imply necessity.
-/

open B037 (ObjectRoot Referent)

def objectBase : ObjectRoot → B126.Form
  | .pu => [.p .p, .uu]
  | .ni => [.p .n, .ii]
  | .ji => [.p .j, .p .i]

def objectCode (r : ObjectRoot) := (objectBase r).map (Integration.Strong.slp ∘ Krtya.standard)

def patient (r : ObjectRoot) : Referent :=
  match r with | .pu => .munja | .ni => .kalka | .ji => .hali

def withVi (r : ObjectRoot) : Bool := r != .ji
def leftOf (r : ObjectRoot) : String := if withVi r then "vi" else ""

def yatProposed (r : ObjectRoot) (vi : Bool) : Bool :=
  decide (.yat ∈ B036.proposals (.dhatu (objectCode r)) (if vi then ["vi".toList] else []))

def denotesObject (r : ObjectRoot) (id : Option Nat) (x : Form) : Bool :=
  let use : B061.Use := { root := spell (objectCode r), objectId := id }
  decide (.object ∈ B061.readings use (.krtya x.2))

def special (id : Option Nat) (vi : Bool) (r : ObjectRoot) (ref : Referent) : Option Form := do
  guard (yatProposed r vi)
  let x ← B037.objectKyap vi r ref
  guard (denotesObject r id x)
  return realize (if vi then "vi" else "") (objectBase r) x.1

-- coverage: 3.1.117 | patient_iff | Only the ordered root, preverb and patient combinations yield the lexical kyap option, with tuk confined to short i of ji.
-- coverage: 3.4.70 | patient_iff | The three lexical formations require the object reading, so no process-only input licenses them.
-- connects: Panini.Batch.B036 | Panini.Batch.B037 | patient_iff | The lexical pairs override an existing vowel-final yat proposal.
-- connects: Panini.Batch.B061 | Panini.Batch.B037 | patient_iff | Test the object interpretation on the actual selected derivative.
-- connects: Panini.Batch.B037 | Panini.Batch.B126 | patient_iff | Compute vipūya, vinīya and jitya by the same marker-sensitive attachment rule.
theorem patient_iff (id : Option Nat) (vi : Bool) (r : ObjectRoot) (ref : Referent) :
    special id vi r ref =
      (if id.isSome ∧ vi = withVi r ∧ ref = patient r then
        some (.kyap, match r with | .pu => "vipūya" | .ni => "vinīya" | .ji => "jitya")
       else none) ∧
    (insert (objectBase r) .kyap ≠ objectBase r ↔ r = .ji) := by
  cases id <;> cases vi <;> cases r <;> cases ref <;> first | rfl | exact ⟨rfl, by decide⟩

def ordinaryAffix (r : ObjectRoot) : Affix :=
  if B038.yaChoice (leftOf r) (String.mk (objectCode r)) (r == .pu) = some .nyat
  then .nyat else .yat

/-- For the productive ṇyat route compute vṛddhi instead of the
ordinary guṇa. Both calculations precede the test of which y-initial
suffix actually caused that grade. -/
def productiveGrade (r : ObjectRoot) (a : Affix) :=
  if grade a = .nit then B170.strengthen (.ordinary (grade a)) (objectCode r)
  else B175.regular (objectCode r) .simple
    {kind := .ardha, first := 'y', rest := ['a'], mark := if kit a then .kit else .free}

def expand (cause : Option Nat) (idx : Nat) (onset vowel : B126.Phone)
    (a : Affix) : List String :=
  match (affix a).body with
  | y :: t =>
    (B126.junction true ⟨.internal, .root cause, some idx⟩ [onset] vowel y t).map
      (String.join ∘ Krtya.tokens)
  | _ => []

def ordinary (r : ObjectRoot) (cause : Option Nat) (idx : Nat) : List Form :=
  let a := ordinaryAffix r
  let words := match productiveGrade r a with
    | ['p', 'O'] => expand cause idx (.p .p) (.p .au) a
    | ['n', 'e'] => expand cause idx (.p .n) (.p .e) a
    | ['j', 'e'] => expand cause idx (.p .j) (.p .e) a
    | _ => []
  words.map fun w => (a, leftOf r ++ w)

-- coverage: 3.1.125 | productive_grades | With necessity on vi plus pū the productive suffix is ṇyat and the au produced by it gives āv.
-- coverage: 6.1.80 | productive_grades | A matching causal suffix is necessary and sufficient for au to expand in this root example, with two e controls.
-- connects: Panini.Batch.B038 | Panini.Batch.B170 | productive_grades | The u-final necessity choice supplies the marker responsible for au.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | productive_grades | The two i-series roots receive guṇa e that remains unexpanded even before the causal affix.
theorem productive_grades (cause : Option Nat) (idx : Nat) :
    (ordinary .pu cause idx = [(.nyat, "vipāvya")] ↔ cause = some idx) ∧
    ordinary .ni cause idx = [(.yat, "vineya")] ∧
    ordinary .ji cause idx = [(.yat, "jeya")] := by
  have hp : (ordinary .pu cause idx = [(.nyat, "vipāvya")] ↔ cause = some idx) := by
    have hstep : B126.beforeY ⟨.internal, .root cause, some idx⟩ (.p .au) =
        if cause = some idx then [.aa, .p .v] else [.p .au] := by
      by_cases h : cause = some idx <;>
        simp [B126.beforeY, B126.Contact.affixMatches, h] <;> rfl
    change ([(Affix.nyat, "vi" ++ String.join (Krtya.tokens
      (.p .p :: (B126.beforeY ⟨.internal, .root cause, some idx⟩ (.p .au) ++ [.p .y, .p .a]))))] =
      [(.nyat, "vipāvya")] ↔ cause = some idx)
    rw [hstep]
    split
    · rename_i h
      exact iff_of_true (by decide) h
    · rename_i h
      exact iff_of_false (by decide) h
  exact ⟨hp, rfl, rfl⟩

/-- The ordinary control has referent other. A mismatched lexical
analysis cannot be repaired by silently substituting other. -/
def objectStems (id : Option Nat) (r : ObjectRoot) (ref : Referent) : List Form :=
  if ref = .other ∧ yatProposed r (withVi r) then
    (ordinary r (some 0) 0).filter (denotesObject r id)
  else (special id (withVi r) r ref).toList

-- connects: Panini.Batch.B061 | Panini.Batch.B038 | patient_selection | Compare special and productive stems for each object root, rejecting a process or a mispaired lexical object.
theorem patient_selection (id : Option Nat) (r : ObjectRoot) (ref : Referent) :
    (objectStems id r ref).map Prod.fst =
      if id.isSome then
        if ref = patient r then [.kyap]
        else if ref = .other then [if r = .pu then .nyat else .yat]
        else []
      else [] := by
  cases id <;> cases r <;> cases ref <;> rfl

/-- For the lexical examples realize the two regular masculine
thematic object nouns and supply the i-stem nominative haliḥ.
Ordinary control objects are unspecified and receive no spoken
phrase. Keep the adjective's final s visible to the junction step. -/
def patientWords : Referent → List String
  | .munja => Paradigm.forms "muñj" .masc .nom .sg
  | .kalka => Paradigm.forms "kalk" .masc .nom .sg
  | .hali => ["haliḥ"]
  | .other => []

def citation (id : Option Nat) (r : ObjectRoot) (ref : Referent) : List String :=
  (objectStems id r ref).flatMap fun x =>
    let front := String.mk x.2.toList.dropLast
    (Paradigm.joined .masc .nom .sg).flatMap fun ending =>
      (patientWords ref).flatMap (Visarga.pair (front ++ ending))

def cited : ObjectRoot → List String
  | .pu => ["vipūyomuñjaḥ"]
  | .ni => ["vinīyaḥkalkaḥ", "vinīyaẖkalkaḥ"]
  | .ji => ["jityohaliḥ"]

-- connects: Panini.Batch.B037 | Panini.Grammar.Visarga | cited_phrases | The selected lexical object now supplies the following onset for the nominative, including the two variants before kalka.
-- connects: Panini.Grammar.Paradigm | Panini.Grammar.Visarga | cited_phrases | Feed the adjective's pre-pause s and the inflected patient into one external junction.
theorem cited_phrases (id : Option Nat) (r : ObjectRoot) (ref : Referent) :
    citation id r ref = if id.isSome ∧ ref = patient r then cited r else [] := by
  cases id <;> cases r <;> cases ref <;> rfl

example : objectStems (some 4) .ni .other = [(.yat, "vineya")] ∧
    objectStems (some 4) .ni .kalka = [(.kyap, "vinīya")] ∧
    special (some 4) false .ni .kalka = none ∧ citation (some 4) .ni .munja = [] ∧
    citation none .ji .hali = [] := by decide

/-! The next controls request the specific Vedic examples of 123.
They do not suppress or rank other Vedic readings.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.123.htm
-/

def vedicStems (vedic : Bool) (left root : String) : List Form :=
  (B038.vedicSpecial vedic left root).toList.map fun w => (.nyat, spell w.toList)

-- coverage: 3.1.123 | vedic_contrast | In the cited Vedic slots stu and brahma plus vad take ṇyat, distinct from the ordinary kyap or yat paths.
-- connects: Panini.Batch.B038 | Panini.Batch.B037 | vedic_contrast | Compare the two special Vedic formations with actual outputs of both ordinary selectors.
theorem vedic_contrast (vedic needed : Bool) :
    (vedicStems vedic "" "stu" = [(.nyat, "stāvya")] ↔ vedic = true) ∧
    (vedicStems vedic "brahma" "vad" = [(.nyat, "brahmavādya")] ↔ vedic = true) ∧
    (.nyat, "stāvyaḥ") ∉ stu needed ∧
    (.nyat, "brahmavādya") ∉ speechForms .brahma false ∧
    speechForms .brahma false = [(.kyap, "brahmodya"), (.yat, "brahmavadya")] := by
  cases vedic <;> cases needed <;> decide

end Panini.Derivation.KyapSelection
