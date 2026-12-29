import Panini.Batch.B008
import Panini.Batch.B030
import Panini.Batch.B053
import Panini.Batch.B063
import Panini.Batch.B125
import Panini.Batch.B154
import Panini.Batch.B155
import Panini.Batch.B159
import Panini.Batch.B174
import Panini.Batch.B176
import Panini.Derivation.ClassSigns
import Panini.Derivation.ItAugment
import Panini.Derivation.Reduplication
import Panini.Grammar.VowelJunction

/-!
# Affix class at two sites in the same derivation

B063 gives the possible designations. A class controls particular
operations. In the Kāśikā on 3.4.117 a single Vedic liṅ shows effects
of BOTH classes. For that case we retain separate diagnostics and
recover their unique joint explanation. Diagnostic outputs record
the effect of switching one condition, without claiming that every
combination is grammatical. Elsewhere we restrict the Vedic branches
to specified readings. We do not allow arbitrary Vedic substitutions.

We use segmented, identified roots and affixes, omitting accent,
external sandhi and alternatives outside the stated choices. SLP1
inside grade and marker operations is converted to IAST on output.
Our comparisons follow the Kāśikā and Nyāsa on the individual rules.

* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/चतुर्थः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm
-/

namespace Panini.Derivation.AffixClass

open Batch Grammar
open B063 (Class Affix Register)

def spell (xs : List Char) : String :=
  String.join (xs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'F' => "ṝ"
    | 'D' => "dh" | 'T' => "th" | 'B' => "bh" | 'z' => "ṣ" | 'S' => "ś"
    | 'w' => "ṭ" | 'R' => "ṇ" | c => String.singleton c)

/-! ## Recovering a mixed effect from upastheyāma

Take the cited first plural active, upa + sthā + liṅ, on the direct
yāsuṭ branch. This examines two sites on *that* boundary. It does
not supply a class sign on the opposite branch, nor does it model
the separate aṅ examples of 3.1.86. At the first site a marked
ārdhadhātuka enables e. At the second site sārvadhātuka enables the
loss of nonfinal s. We use 3.4.104 for the k reading of yāsuṭ.
Only the cited result is asserted as a Vedic form.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
-/

structure Uses where
  stem : Class
  ending : Class
  deriving Repr, DecidableEq

def probes (reg : Register) (a : Affix) : List Uses :=
  let cs := B063.classes reg a
  cs.flatMap fun x => cs.map (Uses.mk x)

theorem probes_iff (reg : Register) (a : Affix) (u : Uses) :
    u ∈ probes reg a ↔
      u.stem ∈ B063.classes reg a ∧ u.ending ∈ B063.classes reg a := by
  cases u
  simp [probes]

theorem ordinary_uniform (a : Affix) (u : Uses) (h : u ∈ probes .ordinary a) :
    u.stem = u.ending := by
  have pair := (probes_iff ..).mp h
  have small : (B063.classes .ordinary a).length ≤ 1 := by
    cases a with
    | nominal _ => exact Nat.zero_le _
    | otherVerbal name marks => simp only [B063.classes]; split <;> decide
    | ting o _ =>
      cases o with
      | ling s => cases s <;> exact Nat.le_refl _
      | _ => exact Nat.le_refl _
  generalize B063.classes .ordinary a = cs at small pair
  cases cs with
  | nil => simp at pair
  | cons c cs =>
    cases cs <;> simp_all

def lingClass (p : B063.Pada) (s : B063.Sense) (person : B063.Person)
    (n : B063.Count) : Affix :=
  B063.personal .others (.ling s) ⟨p,person,n⟩

def blessing := lingClass .parasmai .blessing .first .pl
def firstPlural := B062.ling .benediction .para .uttama .pl

def endPass (c : Class) (xs : List Char) : List Char :=
  B168.firstPass (if c = .sarvadhatuka then .optative else .benedictive) xs

def sthe (c : Class) : List (List Char) :=
  if c = .ardhadhatuka ∧ firstPlural.affixMark = some .k then
    B154.aBases .stha .lingKit
  else [B154.RootA.stha.onset ++ ['A']]

def test (u : Uses) : List String :=
  let yasma := firstPlural.sounds.map ItAugment.code
  (sthe u.stem).map fun base => "upa" ++ spell (base ++ endPass u.ending yasma)

def explain (r : Register) (w : String) :=
  (probes r blessing).filter fun u => (test u).contains w

-- coverage: 3.4.104 | two_sites | The benedictive yās carries the k qualification needed on the direct ā-final stem.
-- coverage: 6.4.67 | two_sites | The ārdhadhātuka test changes sthā to sthe before this marked liṅ.
-- coverage: 7.2.79 | two_sites | Only the sārvadhātuka test removes the s of yās before the first plural ma.
-- connects: Panini.Batch.B062 | Panini.Batch.B154 | two_sites | The marker of this liṅ supplies the precondition for the e stem.
-- connects: Panini.Batch.B062 | Panini.Batch.B168 | two_sites | The actual first plural augmented ending is yāsma before s deletion.
theorem two_sites (c : Class) :
    firstPlural.affixMark = some .k ∧
    (sthe c = ["sTe".toList] ↔ c = .ardhadhatuka) ∧
    firstPlural.sounds.map ItAugment.code = "yAsma".toList ∧
    (endPass c (firstPlural.sounds.map ItAugment.code) = "yAma".toList ↔
      c = .sarvadhatuka) := by
  cases c <;> decide

-- coverage: 3.4.117 | mixed_iff | The cited upastheyāma requires the Vedic domain and a different class at each of the two operations.
-- connects: Panini.Batch.B063 | Panini.Batch.B154 | mixed_iff | A designation from the Vedic pool is necessary for the simultaneous effects.
-- connects: Panini.Batch.B154 | Panini.Batch.B168 | mixed_iff | The e vowel and missing s together determine the two classes uniquely.
theorem mixed_iff (r : Register) (u : Uses) :
    u ∈ explain r "upastheyāma" ↔
      r = .vedic ∧ u.stem = .ardhadhatuka ∧ u.ending = .sarvadhatuka := by
  cases u with
  | mk x y => cases r <;> cases x <;> cases y <;> decide +kernel

theorem no_uniform_explanation (r : Register) (c : Class) :
    ⟨c,c⟩ ∉ explain r "upastheyāma" := by
  rw [mixed_iff]
  cases c <;> simp

theorem diagnostics :
    explain .vedic "upastheyāma" = [⟨.ardhadhatuka,.sarvadhatuka⟩] ∧
    explain .ordinary "upastheyāma" = [] ∧
    test ⟨.ardhadhatuka,.ardhadhatuka⟩ = ["upastheyāsma"] ∧
    test ⟨.sarvadhatuka,.sarvadhatuka⟩ = ["upasthāyāma"] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-! ## The same ū-final root across five formations

Use the kryādi entries lūñ and pūñ in their ordinary agent uses.
We take the active third singular for the present and the ordinary
liṅ, the middle third singular for the blessing as illustrated in
3.4.116. The liṅ class comparison itself holds in *either* voice.
For comparison we give the infinitive and the stem in tavya, both
without lexical prohibitions of the regular iṭ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
-/

inductive Root where
  | lu | pu
  deriving Repr, DecidableEq

def Root.onset : Root → Char | .lu => 'l' | .pu => 'p'
def Root.initial (r : Root) := String.singleton r.onset
def Root.stem (r : Root) : B174.Stem := ⟨r.initial,'ū',""⟩

inductive Cell where
  | present | optative | wish | infinitive | obligation
  deriving Repr, DecidableEq

def Cell.affix : Cell → Affix
  | .present => B063.personal .others .lat ⟨.parasmai,.third,.sg⟩
  | .optative => lingClass .parasmai .injunction .third .sg
  | .wish => lingClass .atmane .blessing .third .sg
  | .infinitive => .otherVerbal "tumun" ['u','n']
  | .obligation => .otherVerbal "tavya" []

def Cell.raw : Cell → List Char
  | .present => (B061.basic .parasmai .praSg).text.toList
  | .optative => (B062.ling .potential .para .prathama .sg).sounds.map ItAugment.code
  | .wish => ItAugment.lingInput .benediction
  | .infinitive => "tum".toList
  | .obligation => "tavya".toList

def Cell.kind : Cell → Class
  | .present | .optative => .sarvadhatuka
  | _ => .ardhadhatuka

def augment (c : Class) (xs : List Char) : B166.Augment :=
  let kind := if c = .ardhadhatuka then B166.SuffixClass.ardha else .sarva
  B166.usualIt kind (xs.map fun x => spell [x])

/-- A nominal affix such as bhyām on a kvip stem is not in the
remainder under dhātoḥ. The classification step must precede iṭ. -/
def proposed (a : Affix) (ys : List String) :=
  (B063.classes .ordinary a).map fun c =>
    B166.place (B166.usualIt (if c = .ardhadhatuka then .ardha else .sarva) ys) ys

-- coverage: 3.4.114 | scope | The tumun case gets iṭ, but neither nominal bhyām nor tva belongs to the verbal remainder.
-- connects: Panini.Batch.B063 | Panini.Batch.B166 | scope | A val onset by itself gives no iṭ path on a nominal attachment.
theorem scope :
    proposed Cell.infinitive.affix ["t","u","m"] = [["i","t","u","m"]] ∧
    proposed (.nominal "bhyām") ["bh","y","ā","m"] = [] ∧
    proposed (.nominal "tva") ["t","v","a"] = [] ∧
    B166.usualIt .ardha ["bh","y","ā","m"] = .i :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem classes (x : Cell) :
    B063.classes .ordinary x.affix = [x.kind] ∧
    (augment x.kind x.raw = .i ↔ x.kind = .ardhadhatuka) := by
  cases x <;> decide

-- coverage: 3.4.116 | sense | The sense decides the class of liṅ independently of voice, person and number.
theorem sense (p : B063.Pada) (m : B063.Sense) (k : B063.Person) (n : B063.Count) :
    B063.classes .ordinary (lingClass p m k n) =
      [if m = .blessing then .ardhadhatuka else .sarvadhatuka] := by
  cases m <;> rfl

def signs (c : Class) (r : Root) : List B035.Stage :=
  if c = .sarvadhatuka then B035.vikarana .kryadi r.stem.text none .ordinary (.sarva .kartari)
  else []

def short (st : B035.Stage) : Option String :=
  if st.sign = .shna ∧ (ClassSigns.gradeContext st.sign).sarva then
    match st.left.reverse with
    | v :: ys => some (B174.change ⟨String.mk ys.reverse,v,""⟩ {affix := .shna})
    | [] => none
  else none

def active (r : Root) (x : Cell) (c : Class) : List String :=
  let raw := if x = .optative then endPass c x.raw else x.raw
  let mark := if x = .optative then B156.Mark.ngit else .plain
  let e : B156.Ending :=
    ⟨raw.headD ' ',String.mk raw.tail,mark,c == .sarvadhatuka⟩
  ((signs c r).filterMap short).flatMap fun b =>
    (B156.derive (.sna b) e).map fun form => spell form.toList

/-- The iṭ-bearing path grades ū to o. In the middle blessing the
suffixal s sounds survive the first pass. The derivation of the
retroflex pair after i is shared with ItAugment. -/
def unthematic (r : Root) (x : Cell) (c : Class) : List String :=
  let aug := augment c x.raw
  let input := if x = .wish then endPass c x.raw else x.raw
  let ys := ItAugment.insert aug ++ input
  let aff : B175.Affix :=
    {kind := .ardha, first := ys.headD ' ', rest := ys.tail}
  let stem := B175.regular [r.onset,'U'] .simple aff
  let right := if x = .wish then
      ItAugment.agree (ItAugment.retroflex (stem.getLast?.getD 'a')
        (ItAugment.insert aug ++ ItAugment.reduceLing input))
    else ys
  match stem, right with
  | [onset,'o'], 'i' :: rest =>
    VowelJunction.surfaces (String.singleton onset) .internal false .o .i (spell rest)
  | _, _ => []

def realize (r : Root) (x : Cell) (c : Class) : List String :=
  if c = .sarvadhatuka then active r x c else unthematic r x c

def forms (r : Root) (x : Cell) :=
  (B063.classes .ordinary x.affix).flatMap (realize r x)

def Cell.tail : Cell → String
  | .present => "unāti"
  | .optative => "unīyāt"
  | .wish => "aviṣīṣṭa"
  | .infinitive => "avitum"
  | .obligation => "avitavya"

-- coverage: 3.4.113 | nasal | Both the present and optative endings admit the ś-marked class sign. Its own class is checked before shortening.
-- coverage: 3.1.81 | nasal | Śnā occurs with these two kryādi roots in the sārvadhātuka cells only.
-- coverage: 7.3.80 | nasal | The ū of both lūñ and pūñ shortens to u under the selected śnā.
-- connects: Panini.Batch.B035 | Panini.Batch.B174 | nasal | Feed the actual stem and class sign to the shortening operation.
-- connects: Panini.Batch.B063 | Panini.Derivation.ClassSigns | nasal | Two consecutive affix-class tests govern the insertion and the resulting short stem.
theorem nasal (r : Root) (x : Cell) :
    ((signs x.kind r).map B035.Stage.sign =
      if x.kind = .sarvadhatuka then [.shna] else []) ∧
    (signs x.kind r).filterMap short =
      if x.kind = .sarvadhatuka then [r.initial ++ "u"] else [] := by
  cases r <;> cases x <;> exact ⟨rfl,rfl⟩

-- coverage: 6.4.113 | five_cells | The consonant-initial weak optative gives nī before yāt against nā before present ti.
-- coverage: 7.2.35 | five_cells | In the two ordinary kṛt forms and the middle benediction the ārdhadhātuka val onset gives iṭ.
-- coverage: 3.4.116 | five_cells | Form the cited lunīyāt and punīyāt versus laviṣīṣṭa and paviṣīṣṭa using the appropriate voice in each.
-- connects: Panini.Batch.B063 | Panini.Batch.B156 | five_cells | After class selection, the strong and weak nasal stems take their actual terminations.
-- connects: Panini.Batch.B166 | Panini.Derivation.ItAugment | five_cells | The selected iṭ feeds the full sequence of changes inside the benediction ending.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | five_cells | The guṇa outcome controls the av sequence before the augment.
theorem five_cells (r : Root) (x : Cell) :
    forms r x = [r.initial ++ x.tail] := by
  cases r <;> cases x <;> rfl

/-! ## Two different ways of reaching perfect middle endings

The singular examples illustrate how a liṭ substitution retains its
origin even though eś bears ś. For 6.1.45 it is specifically initial
ś that would prevent the change to ā. We take the normalized root into
the copy step, then retain the actual k decision and ending class at
the ā-deletion site.

The two Vedic plurals have an intervening śnu. Following the Kāśikā
on 6.1.8 we double only at direct liṭ here. For the Vedic plural query
failure means that this śnu reading is unavailable. Ordinary perfect
plurals of these roots are outside that query.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.87.htm
-/

def lit (n : B063.Count) : Affix :=
  B063.personal .others .lit ⟨.atmane,.third,n⟩

def esh := B061.middle .lit .praSg
def ire := B061.middle .lit .praPl

inductive Cluster where
  | glai | mlai
  deriving Repr, DecidableEq

def Cluster.initial : Cluster → B123.C | .glai => .g | .mlai => .m

def Cluster.onset (x : Cluster) := [x.initial,.l]
def Cluster.bare (x : Cluster) : B125.Stem :=
  ⟨spell (x.onset.map (B175.code ∘ Reduplication.consonant)),"ai",""⟩

def perfectInput (x : Cluster) : List B123.Block :=
  let b := x.bare
  let env := if esh.leftIt = "ś" then B125.Ending.shap else .litEsh
  ((B125.lexicalA b env).apply b b.longA).map fun s =>
    ⟨x.onset, if s.nucleus = "ā" then .aa else .ai, []⟩

def singular (c : Class) (x : Cluster) : List String :=
  (perfectInput x).filterMap fun b =>
    let pair := B123.double (.one b)
    let copy := B179.reduceCopy .other false (Reduplication.inputCopy pair.first)
    let root := Reduplication.inputCopy pair.second
    match copy.v, root.v with
    | .a, .aa =>
      let status := B005.lit ⟨root.onset,.«ā»,[]⟩ esh.pit
      let endg : B154.Ending :=
        ⟨esh.text.toList,if status = .kit then .kit else .plain,c == .ardhadhatuka,false⟩
      let base := B154.beforeVowel (root.onset.map B175.code) endg
      some (spell (copy.onset.map B175.code ++ ['a'] ++ base) ++ esh.text)
    | _, _ => none

def usualLit (x : Cluster) :=
  (B063.classes .ordinary (lit .sg)).flatMap fun c => singular c x

-- coverage: 3.4.81 | retained_origin | The singular eś and plural irec keep their original liṭ classification.
-- coverage: 3.4.115 | retained_origin | Reading perfect eś as an independent verbal śit would incorrectly change the class.
-- connects: Panini.Batch.B061 | Panini.Batch.B063 | retained_origin | The same overt e and final ś marker do not recover liṭ status without the source of the replacement.
theorem retained_origin :
    esh.citation = "eś" ∧ ire.citation = "irec" ∧
    B063.classes .ordinary (lit .sg) = [.ardhadhatuka] ∧
    B063.classes .ordinary (lit .pl) = [.ardhadhatuka] ∧
    B063.classes .ordinary (.otherVerbal esh.text esh.rightIt.toList) =
      [.sarvadhatuka] := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 6.1.45 | singular_iff | Final ś of eś does not prevent the lexical ai to ā operation in glai and mlai.
-- coverage: 6.4.64 | singular_iff | The k-treated eś causes loss of ā in the ārdhadhātuka class and fails on the class-switch probe.
-- coverage: 3.4.115 | singular_iff | The ordinary direct perfect yields jagle or mamle only with ārdhadhātuka.
-- connects: Panini.Batch.B125 | Panini.Batch.B179 | singular_iff | The normalized nucleus reaches the consonant and vowel reductions of the copy.
-- connects: Panini.Batch.B005 | Panini.Batch.B154 | singular_iff | The non-pit perfect ending's effective k marking and the class jointly license ā deletion.
theorem singular_iff (x : Cluster) (c : Class) :
    perfectInput x = [⟨x.onset,.aa,[]⟩] ∧
    usualLit x = [if x = .glai then "jagle" else "mamle"] ∧
    (singular c x = usualLit x ↔ c = .ardhadhatuka) := by
  cases x <;> cases c <;> decide +kernel

inductive Press where
  | su | viShru
  deriving Repr, DecidableEq

def middleStages (x : Press) (c : Class) : List B035.Stage :=
  if c = .sarvadhatuka then
    match x with
    | .su => B035.vikarana .svadi "su" none .ordinary (.sarva .kartari)
    | .viShru => B035.vikarana .bhvadi "śru" (some "vi") .ordinary (.sarva .kartari)
  else []

def middlePlural (reg : Register) (x : Press) : List (Class × String) :=
  (B063.classes reg (lit .pl)).flatMap fun c =>
    (middleStages x c).flatMap fun st =>
      if st.sign = .shnu then
        let cs := st.left.map fun ch => match ch with
          | 'ś' => 'S' | 'ṛ' => 'f' | ch => ch
        let s := if c = .sarvadhatuka then B155.Series.sarvadhatuka else .lit
        let pre := if x = .viShru then "vi" else ""
        (B155.verbalU .shnu cs s ire.text.toList).map fun ys =>
          (c, pre ++ spell (ClassSigns.retroflex ys) ++ ire.text)
      else []

-- coverage: 3.4.117 | vedic_perfect | Only the Vedic sārvadhātuka reading of irec supports this śnu route to sunvire and viśṛṇvire.
-- coverage: 3.1.74 | vedic_perfect | The śru input changes to śṛ when it receives śnu on the Vedic perfect path.
-- coverage: 6.4.87 | vedic_perfect | The u of the inserted śnu is realized as v before the vowel of irec.
-- connects: Panini.Batch.B063 | Panini.Batch.B035 | vedic_perfect | The exceptional class licenses a sign that separates liṭ from the root.
-- connects: Panini.Batch.B061 | Panini.Batch.B155 | vedic_perfect | A vowel-initial whole-ending substitute causes the śnu glide.
theorem vedic_perfect (reg : Register) (x : Press) (c : Class) (w : String) :
    (c,w) ∈ middlePlural reg x ↔ reg = .vedic ∧ c = .sarvadhatuka ∧
      w = (if x = .su then "sunvire" else "viśṛṇvire") := by
  have h : middlePlural reg x = if reg = .vedic then
      [(.sarvadhatuka, if x = .su then "sunvire" else "viśṛṇvire")] else [] := by
    cases reg <;> cases x <;> rfl
  rw [h]
  split <;> simp_all

/-! ## Svastaye

We take the Kāśikā's spelling with su and the Nyāsa's feminine
event noun from as. The ordinary class is a comparison calculation
at the same local site, not an etymological claim about every noun
in -bhūti. B030 has no separate ktin constructor. Extend only main
as to a class argument and verify agreement on its entire old domain.
Select just the ghi alternative for the cited dative. We do not
predict other forms of this lexeme.

* https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/तृतीयोऽध्यायः/चतुर्थः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

def asMain : Class → B030.Root
  | .sarvadhatuka => .asMain | .ardhadhatuka => .bhU

-- coverage: 2.4.52 | as_agrees | For nonauxiliary as the extended rule agrees for every old following affix regardless of later suffixes.
-- connects: Panini.Batch.B063 | Panini.Batch.B030 | as_agrees | The following class is sufficient for the substitution on main as in this domain.
theorem as_agrees (f : B030.Following) (tail : List B030.Following) :
    let c := match f with
      | .sarva => Class.sarvadhatuka
      | .ardha _ => Class.ardhadhatuka
    B030.choices .asMain (f :: tail) = some [asMain c] := by
  cases f <;> rfl

def ktin : List B008.Phone :=
  [.c (.stop .velar .voiceless), .c (.stop .dental .voiceless),
    B008.oral .i, .c (.stop .dental .nasal)]

def ktinParts := B008.analyse (.affix false false) ktin
def ktinAffix : Affix :=
  .otherVerbal "ktin" ((ktinParts.flatMap B008.Piece.lost).filterMap fun
    | .c (.stop .velar .voiceless) => some 'k'
    | .c (.stop .dental .nasal) => some 'n'
    | _ => none)

def ti : String := String.join ((ktinParts.flatMap B008.Piece.overt).map fun
  | .c (.stop .dental .voiceless) => "t" | .v .i _ false => "i" | _ => "")

def nounBases (fem : Bool) (c : Class) : List String :=
  if B053.regular fem B053.action (.simple [.short,.consonant] false) = some .ktin then
    match asMain c with
    | .asMain => VowelJunction.surfaces "s" .internal false .u .a ("s" ++ ti)
    | .bhU => ["subhū" ++ ti]
    | _ => []
  else []

def ghi (stem : String) : List String :=
  match stem.toList.reverse with
  | 'i' :: rev =>
    let b := String.mk rev.reverse
    (B176.decline (.short b .i .fem) (.ngit .dat)).flatMap fun f =>
      if f.last = "e" ∧ f.aug = "" ∧ f.ending = "e" then
        VowelJunction.surfaces f.base .internal false .e .e ""
      else []
  | _ => []

def dative (reg : Register) (fem : Bool) : List (Class × String) :=
  (B063.classes reg ktinAffix).flatMap fun c =>
    ((nounBases fem c).flatMap ghi).map (c, ·)

-- coverage: 3.3.94 | svasti | The feminine event reading permits ktin in the simple as example and the nonfeminine control cannot use that route.
-- coverage: 3.4.117 | svasti | The -ti noun retains as exactly on the Vedic sārvadhātuka branch, yielding the cited svastaye.
-- coverage: 7.3.111 | svasti | The selected ghi dative grades i to e before the final e and gives surface -aye.
-- connects: Panini.Batch.B008 | Panini.Batch.B063 | svasti | Ktin retains k and n as markers without a ś marker and needs the Vedic extension for this reading.
-- connects: Panini.Batch.B053 | Panini.Batch.B176 | svasti | The feminine event noun supplies the short i for the selected dative.
-- connects: Panini.Batch.B176 | Panini.Grammar.VowelJunction | svasti | The graded i of the dative gives an e + e junction.
theorem svasti (reg : Register) (fem : Bool) (c : Class) :
    ktinAffix = .otherVerbal "ktin" ['k','n'] ∧ ti = "ti" ∧
    nounBases true .sarvadhatuka = ["svasti"] ∧
    nounBases true .ardhadhatuka = ["subhūti"] ∧
    ((c,"svastaye") ∈ dative reg fem ↔
      reg = .vedic ∧ fem = true ∧ c = .sarvadhatuka) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  cases reg <;> cases fem <;> cases c <;> decide +kernel

/-! ## Vardhantu versus the regular expectation vardhayantu

We supply the causative of vṛdh before third plural active loṭ.
The Kāśikā explains the shorter form by deletion of ṇi. We can test
exactly how much this observation tells us. Compare an immediately
following ārdhadhātuka ending with an intervening śap that itself
receives the exceptional designation. These are *diagnoses* of the
local effects at issue. We do not assert that the passage authorizes
two independent full derivations. No iṭ is assumed at either a onset.

B153's regular ṇi model does not name śap or loṭ. We check the
class-dependent extension against its non-iṭ ṇvul and tip controls,
outside the specific exceptions such as lyap.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
-/

def ni : Class → List Char
  | .ardhadhatuka => []
  | .sarvadhatuka => ['i']

-- coverage: 6.4.51 | ni_agrees | In the regular control with ṇvul the non-iṭ ārdhadhātuka deletes ṇi, unlike the personal tip control.
-- connects: Panini.Batch.B063 | Panini.Batch.B153 | ni_agrees | Compare class-dependent deletion with the earlier ṇvul and tip operations at an arbitrary regular base.
theorem ni_agrees (xs : List Char) :
    (B063.classes .ordinary (.otherVerbal "ṇvul" ['ṇ','u','l'])).map ni =
      B153.niParts (.regular xs) .nvul {} ∧
    (B063.classes .ordinary Cell.present.affix).map ni =
      B153.niParts (.regular xs) .tip {} := ⟨rfl,rfl⟩

def vardh := B175.regular "vfD".toList .simple { kind := .ardha, first := 'i' }

def imperative := B063.personal .others .lot B063.jhi
def shap : Affix := .otherVerbal "śap" (ClassSigns.marks .shap)

structure Contact where
  ending : Class
  nextToNi : Class
  deriving DecidableEq, Repr

def diagnosticsFor (reg : Register) : List Contact :=
  (B063.classes reg imperative).flatMap fun c =>
    if c = .sarvadhatuka then
      (B035.vikarana .bhvadi (spell (vardh ++ ['i'])) none .ordinary (.sarva .kartari)).flatMap
        fun st => if st.sign = .shap then
          (B063.classes reg shap).map (Contact.mk c) else []
    else [⟨c,c⟩]

def growth (q : Contact) : List String :=
  let base := vardh ++ ni q.nextToNi
  let raw := (B062.imperative .ordinary .para .prathama .pl).body.map ItAugment.code
  match B159.jhEdit (.simple base) raw with
  | 'a' :: cs =>
    if q.ending = .ardhadhatuka then [spell (base ++ 'a' :: cs)]
    else
      let context := {ClassSigns.gradeContext .shap with
        kind := if q.nextToNi = .ardhadhatuka then .ardha else .sarvaOther}
      let strong := B175.regular base .simple context
      let sign := B035.body .shap
      let joined := match strong.reverse with
        | 'e' :: rest => VowelJunction.surfaces (spell rest.reverse) .internal false .e .a ""
        | _ => [spell strong ++ sign]
      joined.flatMap fun st =>
        VowelJunction.surfaces (st.dropRight 1) .internal false .a .a (spell cs)
  | _ => []

def restore (reg : Register) (w : String) :=
  (diagnosticsFor reg).filter fun q => (growth q).contains w

-- coverage: 3.4.117 | growth_inverse | The Vedic vardhantu diagnoses an ārdhadhātuka adjacent to ṇi. The local observation does not fix the outer class.
-- coverage: 7.1.3 | growth_inverse | Loṭ jhu contributes antu after the ordinary single base in both lengths of the cited comparison.
-- connects: Panini.Batch.B063 | Panini.Batch.B159 | growth_inverse | The immediate neighbor of ṇi can change class while the plural ending keeps its ant substitution.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | growth_inverse | When i survives, grade and the junctions predict the Kāśikā's regular expectation with ay.
theorem growth_inverse (reg : Register) (q : Contact) (w : String) :
    q ∈ restore reg w ↔
      (q.ending = .sarvadhatuka ∧ q.nextToNi = .sarvadhatuka ∧ w = "vardhayantu") ∨
      (reg = .vedic ∧ q.nextToNi = .ardhadhatuka ∧ w = "vardhantu") := by
  have paths : q ∈ diagnosticsFor reg ↔
      (q.ending = .sarvadhatuka ∧ q.nextToNi = .sarvadhatuka) ∨
      (reg = .vedic ∧ q.nextToNi = .ardhadhatuka) := by
    cases q with
    | mk a b => cases reg <;> cases a <;> cases b <;> decide +kernel
  simp only [restore,List.mem_filter,paths,List.contains_iff]
  constructor
  · rintro ⟨⟨h,j⟩|⟨h,j⟩,hw⟩
    · left
      refine ⟨h,j,?_⟩
      cases q with
      | mk a b =>
        change a = _ at h
        change b = _ at j
        subst a b
        exact List.mem_singleton.mp (show w ∈ ["vardhayantu"] from hw)
    · right
      refine ⟨h,j,?_⟩
      cases q with
      | mk a b =>
        change b = _ at j
        subst b
        cases a <;> exact List.mem_singleton.mp (show w ∈ ["vardhantu"] from hw)
  · rintro (⟨h,j,rfl⟩|⟨h,j,rfl⟩)
    · refine ⟨Or.inl ⟨h,j⟩,?_⟩
      cases q with
      | mk a b => simp at h j; subst a b; decide
    · refine ⟨Or.inr ⟨h,j⟩,?_⟩
      cases q with
      | mk a b => simp at j; subst b; cases a <;> decide

/-! ## Inverting the ordinary ū series

A learner has an unaccented spelling but no supplied root or indication
of whether a personal ending or a nonfinite suffix was used. Since one
query asks for a tavya stem, this is a comparison of the five stated
outputs and not a parser restricted to complete finite verbs.
-/

def cells : List Cell := [.present,.optative,.wish,.infinitive,.obligation]
def entries : List (Root × Cell) :=
  [Root.lu,.pu].flatMap fun r => cells.map (r, ·)

def analyze (w : String) : List (Root × Cell × Class) :=
  (entries.filter fun (r,x) => (forms r x).contains w).flatMap fun (r,x) =>
    (B063.classes .ordinary x.affix).map (r,x,·)

theorem analyze_iff (w : String) (r : Root) (x : Cell) (c : Class) :
    (r,x,c) ∈ analyze w ↔ w ∈ forms r x ∧ c = x.kind := by
  have mem : (r,x) ∈ entries := by cases r <;> cases x <;> decide
  simp [analyze,(classes _).1]
  constructor
  · rintro ⟨a,b,⟨_,hw⟩,rfl,rfl,hc⟩
    exact ⟨hw,hc⟩
  · rintro ⟨hw,hc⟩
    exact ⟨r,x,⟨mem,hw⟩,rfl,rfl,hc⟩

theorem word_recovers (r s : Root) (x y : Cell) :
    r.initial ++ x.tail = s.initial ++ y.tail ↔ r = s ∧ x = y := by
  cases r <;> cases s <;> cases x <;> cases y <;> decide

theorem round_trip (r s : Root) (x y : Cell) (c : Class)
    (w : String) (hw : w ∈ forms r x) :
    (s,y,c) ∈ analyze w ↔ s = r ∧ y = x ∧ c = x.kind := by
  rw [five_cells,List.mem_singleton] at hw
  rw [analyze_iff,five_cells,List.mem_singleton,hw,word_recovers]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,rfl⟩
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem read_controls :
    analyze "lunīyāt" = [(.lu,.optative,.sarvadhatuka)] ∧
    analyze "paviṣīṣṭa" = [(.pu,.wish,.ardhadhatuka)] ∧
    analyze "lavitum" = [(.lu,.infinitive,.ardhadhatuka)] ∧
    analyze "lūnīyāt" = [] ∧ analyze "lunītum" = [] ∧
    middlePlural .ordinary .su = [] ∧
    restore .ordinary "vardhantu" = [] ∧
    restore .vedic "vardhantu" =
      [⟨.sarvadhatuka,.ardhadhatuka⟩,⟨.ardhadhatuka,.ardhadhatuka⟩] ∧
    restore .vedic "vardhayantu" = [⟨.sarvadhatuka,.sarvadhatuka⟩] := by
  repeat' first | apply And.intro | decide +kernel

end Panini.Derivation.AffixClass
