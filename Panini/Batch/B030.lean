import Std

/-!
# Pāṇini 2.4.47–66 — local root replacement and two kinds of luk

The sūtra numbers follow rows 581–600 of the pinned panini-3983.json.
Readings and contrasts follow the Kāśikāvṛtti of Jayāditya and Vāmana on
these sūtras, in the Sanskrit Documents edition. For example, see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.47.htm
and the pages with the other sūtra numbers in that directory.

The inputs are analysed morphemes. The model selects root tokens or deletes
one affix token before any phonological implementation. It does not derive
the availability of an affix, lexical sense, inflection, accent or sandhi.
-/

namespace Panini.Batch.B030

/-! ## Verbal substitutions

The first intended suffix and, for ṇi, its immediate successor are visible.
The ārdhadhātuka domain of 2.4.35 is supplied by the input. Liṭ, luṅ and
lṛṅ stand for the corresponding intended formations. Markers distinguish
iṇ from iṅ and gāṅ from an unmarked gā. The original preverbs are retained.

The as auxiliary in the periphrastic perfect is treated separately, as in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.52.htm .
For cakṣiṅ we confine attention to ordinary telling and the khyāñ reading.
For aj we use selected examples including the kyap and tumun qualifications
in https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.56.htm .
Yu in 2.4.57 is lyuṭ, following the Kāśikā on that sūtra.
-/

inductive Root where
  | iNMotion | iNBodhana | iNg | asMain | asAux | brU | cakshing | aj
  | gam | gANg | bhU | vac | khyAJ | vI
  deriving DecidableEq

inductive Ardha where
  | san | ni | cang | lit | lung | lrng | ghanj | ap | kyap | lyut
  | aniyar | nvul | tumun
  deriving DecidableEq

inductive Following where
  | sarva
  | ardha (a : Ardha)
  deriving DecidableEq

/-- A supported input gives every local alternative, including retention
when optional. `none` marks a question outside the selected fragment. -/
def choices (r : Root) : List Following → Option (List Root)
  | [] | .sarva :: _ => some [r]
  | .ardha a :: more =>
    match r with
    | .iNMotion => if a = .san then some [.gam] else none
    | .iNBodhana => if a = .san then some [r] else none
    | .iNg =>
      match a with
      | .san => some [.gam]
      | .lit => some [.gANg]
      | .lung | .lrng => some [.gANg, r]
      | .ni =>
        match more with
        | .ardha .san :: _ | .ardha .cang :: _ => some [.gANg, r]
        | _ => some [r]
      | _ => some [r]
    | .asMain => some [.bhU]
    | .asAux => if a = .lit then some [r] else none
    | .brU => some [.vac]
    | .cakshing =>
      if a = .lit then some [.khyAJ, r] else some [.khyAJ]
    | .aj =>
      match a with
      | .ghanj | .ap | .kyap => some [r]
      | .lyut | .tumun => some [.vI, r]
      | .aniyar | .nvul => some [.vI]
      | _ => none
    | _ => none

structure Verb where
  preverbs : List String
  root : Root
  following : List Following
  deriving DecidableEq

def rewriteVerb (v : Verb) : Option (List Verb) :=
  (choices v.root v.following).map fun rs =>
    rs.map fun r => {v with root := r}

theorem preservesContext (v out : Verb) (forms : List Verb)
    (ok : rewriteVerb v = some forms) (member : out ∈ forms) :
    out.preverbs = v.preverbs ∧ out.following = v.following := by
  unfold rewriteVerb at ok
  cases h : choices v.root v.following with
  | none => simp [h] at ok
  | some rs =>
    simp [h] at ok
    subst forms
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact ⟨rfl, rfl⟩

theorem sarvaBlocks (r : Root) (tail : List Following) :
    choices r (.sarva :: tail) = some [r] := rfl

-- coverage: 2.4.47 | desiderativeSense | Direct san replaces motion iṇ by gam and retains iṇ in the bodhana reading.
theorem desiderativeSense (tail : List Following) :
    choices .iNMotion (.ardha .san :: tail) = some [.gam] ∧
    choices .iNBodhana (.ardha .san :: tail) = some [.iNBodhana] :=
  ⟨rfl, rfl⟩

-- coverage: 2.4.48 | studyDesiderative | Direct san gives gam for iṅ while bare causative ṇi does not.
theorem studyDesiderative (tail : List Following) :
    choices .iNg (.ardha .san :: tail) = some [.gam] ∧
    choices .iNg [.ardha .ni] = some [.iNg] := ⟨rfl, rfl⟩

-- coverage: 2.4.49 | studyPerfect | In the liṭ formation iṅ must become marked gāṅ with all surrounding material preserved.
theorem studyPerfect (ps : List String) (tail : List Following) :
    rewriteVerb ⟨ps, .iNg, .ardha .lit :: tail⟩ =
      some [⟨ps, .gANg, .ardha .lit :: tail⟩] := rfl

-- coverage: 2.4.50 | studyOptional | Both gāṅ and retention of iṅ are available before luṅ or lṛṅ.
theorem studyOptional (a : Ardha) (h : a = .lung ∨ a = .lrng)
    (tail : List Following) :
    choices .iNg (.ardha a :: tail) = some [.gANg, .iNg] := by
  rcases h with rfl | rfl <;> rfl

-- coverage: 2.4.51 | causativeLookahead | With ṇi after iṅ, precisely an immediately following san or caṅ enables optional gāṅ.
theorem causativeLookahead (tail : List Following) :
    choices .iNg (.ardha .ni :: tail) = some [.gANg, .iNg] ↔
    tail.head? = some (.ardha .san) ∨ tail.head? = some (.ardha .cang) := by
  cases tail with
  | nil => decide
  | cons x xs =>
    cases x with
    | sarva => simp [choices]
    | ardha a => cases a <;> simp [choices]

example : choices .iNg [.ardha .ni, .ardha .lit, .ardha .san] = some [.iNg] := rfl

-- coverage: 2.4.52 | beSubstitution | Main as becomes bhū for each modelled ārdhadhātuka, with auxiliary as retained in the perfect.
theorem beSubstitution (a : Ardha) (tail : List Following) :
    choices .asMain (.ardha a :: tail) = some [.bhU] ∧
    choices .asAux (.ardha .lit :: tail) = some [.asAux] := ⟨rfl, rfl⟩

-- coverage: 2.4.53 | speakSubstitution | Every represented ārdhadhātuka replaces brū by vac without disturbing preverbs or suffixes.
theorem speakSubstitution (ps : List String) (a : Ardha) (tail : List Following) :
    rewriteVerb ⟨ps, .brU, .ardha a :: tail⟩ =
      some [⟨ps, .vac, .ardha a :: tail⟩] := rfl

-- coverage: 2.4.54 | tellSubstitution | Ordinary telling cakṣiṅ takes khyāñ for the represented nonperfect ārdhadhātukas.
theorem tellSubstitution (a : Ardha) (h : a ≠ .lit) (tail : List Following) :
    choices .cakshing (.ardha a :: tail) = some [.khyAJ] := by
  simp [choices, h]

-- coverage: 2.4.55 | tellPerfect | Only liṭ permits retention alongside khyāñ in this cakṣiṅ fragment.
theorem tellPerfect (a : Ardha) (tail : List Following) :
    choices .cakshing (.ardha a :: tail) = some [.khyAJ, .cakshing] ↔
    a = .lit := by
  by_cases h : a = .lit <;> simp [choices, h]

-- coverage: 2.4.56 | driveContrast | Aj takes vī before anīyar and ṇvul, stays before ghañ and ap, and has the Kāśikā kyap and tumun qualifications.
theorem driveContrast (tail : List Following) :
    choices .aj (.ardha .aniyar :: tail) = some [.vI] ∧
    choices .aj (.ardha .nvul :: tail) = some [.vI] ∧
    choices .aj (.ardha .ghanj :: tail) = some [.aj] ∧
    choices .aj (.ardha .ap :: tail) = some [.aj] ∧
    choices .aj (.ardha .kyap :: tail) = some [.aj] ∧
    choices .aj (.ardha .tumun :: tail) = some [.vI, .aj] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 2.4.57 | driveLyuT | Lyuṭ licenses both vī and retained aj in the same derivational context.
theorem driveLyuT (ps : List String) (tail : List Following) :
    rewriteVerb ⟨ps, .aj, .ardha .lyut :: tail⟩ =
      some [⟨ps, .vI, .ardha .lyut :: tail⟩,
            ⟨ps, .aj, .ardha .lyut :: tail⟩] := rfl

/-! ## 2.4.58–61. The outer suffix denoting a young descendant

The inner gotra suffix is a distinct position in the chain. For example,
2.4.58 can remove the iñ of the son after the ṇya of the father's gotra.
Paila's phiñ in 2.4.59 and the eastern phak of 2.4.60 go beyond aṇ/iñ.
See the Kāśikā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.58.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.59.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.60.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.61.htm .

Names are uninflected lower-case IAST. The gaṇa lists below are samples.
Unlisted members, disputed extensions and alternative analyses are excluded
from this fragment. Origin.east means Prācya excluding the separately
labelled Bharatas, following the distinction in the Kāśikā on 2.4.66.
-/

inductive Taddhita where
  | aN | iJ | aJ | yaJ | Nya | phiJ | phak | dhak
  deriving DecidableEq

inductive Origin where
  | east | bharata | other
  deriving DecidableEq

inductive Lineage where
  | warrior | seer | other
  deriving DecidableEq

structure Gotra where
  name : String
  inner : Taddhita
  lineage : Lineage
  origin : Origin

inductive OuterReading where
  | young | other
  deriving DecidableEq

/-- Delete just the focused token. The rest of the derivation is opaque. -/
def luk (test : Bool) (a : Taddhita) (rest : List Taddhita) : List Taddhita :=
  if test then rest else a :: rest

theorem luk_iff (test : Bool) (a : Taddhita) (rest : List Taddhita) :
    luk test a rest = rest ↔ test = true := by
  have ne : a :: rest ≠ rest := by
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  cases test <;> simp [luk, ne]

def markedJ : List Taddhita := [.aJ, .yaJ, .phiJ, .iJ]

def paila : List String := ["paila", "sātyaki", "sātyakāmi", "daivi"]

def taulvali : List String := ["taulvali", "dhāraṇi", "rāvaṇi", "pāraṇi"]

def byLineage (g : Gotra) (a : Taddhita) : Bool :=
  decide ((a = .aN ∨ a = .iJ) ∧
    (g.inner = .Nya ∨ g.lineage = .warrior ∨ g.lineage = .seer ∨ g.inner ∈ markedJ))

def afterGotra (g : Gotra) (meaning : OuterReading) (a : Taddhita)
    (rest : List Taddhita) : List Taddhita :=
  let eastern := decide (g.inner = .iJ ∧ g.origin = .east ∧ g.name ∉ taulvali)
  let remove := decide (meaning = .young) &&
    (byLineage g a || decide (g.name ∈ paila) || eastern)
  g.inner :: luk remove a rest

-- coverage: 2.4.58 | youngerSuffix | After ṇya, Kṣatriya, seer or represented ñit gotras, young aṇ or iñ alone is elided.
theorem youngerSuffix (g : Gotra) (a : Taddhita) (rest : List Taddhita)
    (suffix : a = .aN ∨ a = .iJ)
    (source : g.inner = .Nya ∨ g.lineage = .warrior ∨ g.lineage = .seer ∨
      g.inner ∈ markedJ) :
    afterGotra g .young a rest = g.inner :: rest ∧
    afterGotra g .other a rest = g.inner :: a :: rest := by
  have h : byLineage g a = true := decide_eq_true ⟨suffix, source⟩
  simp [afterGotra, h, luk]

-- coverage: 2.4.59 | pailaExtension | Sampled Paila stems lose their youth suffix even beyond the aṇ and iñ pair.
theorem pailaExtension (g : Gotra) (h : g.name ∈ paila)
    (a : Taddhita) (rest : List Taddhita) :
    afterGotra g .young a rest = g.inner :: rest := by
  simp [afterGotra, h, luk]

example (r : Origin) : afterGotra ⟨"paila", .aN, .other, r⟩ .young .phiJ [] =
    [.aN] := pailaExtension _ (by simp [paila]) _ _

-- coverage: 2.4.60 | easternYouth | After an iñ gotra outside the sampled lists, the young phak drops exactly in the eastern non-Bharata class.
theorem easternYouth (g : Gotra) (ig : g.inner = .iJ)
    (notPaila : g.name ∉ paila) (notTaulvali : g.name ∉ taulvali)
    (rest : List Taddhita) :
    afterGotra g .young .phak rest = .iJ :: rest ↔ g.origin = .east := by
  simp [afterGotra, byLineage, ig, notPaila, notTaulvali, luk_iff]

-- coverage: 2.4.61 | taulvaliException | Four Taulvali stems block the expected eastern loss of young phak after iñ.
theorem taulvaliException (s : String) (h : s ∈ taulvali) (rest : List Taddhita) :
    afterGotra ⟨s, .iJ, .other, .east⟩ .young .phak rest = .iJ :: .phak :: rest := by
  have disjoint : s ∉ paila := by
    simp [taulvali] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  simp [afterGotra, byLineage, h, disjoint, luk]

example : afterGotra ⟨"pānnāgāri", .iJ, .other, .east⟩ .young .phak [] = [.iJ] := by
  decide

example : afterGotra ⟨"dākṣi", .iJ, .other, .other⟩ .young .phak [] =
    [.iJ, .phak] := by decide

/-! ## 2.4.62–66. The suffix of a plural nominal

Now luk targets the suffix of the plural stem itself. The caller supplies
the tadrāja designation or the sense of descent. Number attributed to an
external referent (as in priya-vāṅgāḥ) fails the tenaiva condition. The
Yaska list is sampled. The Atri list represents all six named bases.
Special compounds and exceptions from 2.4.67 onward are outside the domain.

See the Kāśikā on
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.63.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.64.htm ,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.65.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.66.htm .
For 2.4.66 we restrict the statement to nonfeminines. We read bahvac as
at least three vowel nuclei, consistently with the disyllabic exclusions.
-/

inductive Role where
  | tadraja | gotra | other
  deriving DecidableEq

inductive Bearer where
  | stem | external
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

structure Use where
  count : Nat
  bearer : Bearer
  gender : Gender

def yaska : List String := ["yaska", "labhya", "duhya"]

def atri : List String := ["atri", "bhṛgu", "kutsa", "vasiṣṭha", "gotama", "aṅgiras"]

/-- Unaccented IAST in normalized, precomposed characters. Each diphthong
ai or au contributes one nucleus. No hiatus between its two letters. -/
def nuclei : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: more | 'a' :: 'u' :: more => nuclei more + 1
  | c :: more => nuclei more + if "aāiīuūṛṝḷḹeo".toList.contains c then 1 else 0

def pluralClass (s : String) (o : Origin) (role : Role) (a : Taddhita) : Bool :=
  match role with
  | .tadraja => true
  | .other => false
  | .gotra =>
    decide (s ∈ yaska) || decide (a = .yaJ ∨ a = .aJ) || decide (s ∈ atri) ||
    decide (a = .iJ ∧ 3 ≤ nuclei s.toList ∧ (o = .east ∨ o = .bharata))

def plural (s : String) (o : Origin) (role : Role) (a : Taddhita)
    (u : Use) (rest : List Taddhita) : List Taddhita :=
  let proper := decide (3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine)
  luk (proper && pluralClass s o role a) a rest

theorem pluralCriterion (s : String) (o : Origin) (role : Role) (a : Taddhita)
    (u : Use) (rest : List Taddhita) (h : pluralClass s o role a = true) :
    plural s o role a u rest = rest ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine := by
  simp [plural, luk_iff, h]

-- coverage: 2.4.62 | tadrajaPlural | A supplied tadrāja suffix drops precisely for the stem's own nonfeminine plurality.
theorem tadrajaPlural (s : String) (o : Origin) (a : Taddhita) (u : Use)
    (rest : List Taddhita) :
    plural s o .tadraja a u rest = rest ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine :=
  pluralCriterion _ _ _ _ _ _ rfl

-- coverage: 2.4.63 | yaskaPlural | Gotra derivatives of Yaska, Labhya and Duhya inherit the number, bearer and gender restrictions.
theorem yaskaPlural (s : String) (h : s ∈ yaska) (o : Origin) (a : Taddhita)
    (u : Use) (rest : List Taddhita) :
    plural s o .gotra a u rest = rest ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine :=
  pluralCriterion _ _ _ _ _ _ (by simp [pluralClass, h])

-- coverage: 2.4.64 | markedPlural | Gotra yañ and añ share the plural restrictions irrespective of region or base in this fragment.
theorem markedPlural (s : String) (o : Origin) (a : Taddhita)
    (h : a = .yaJ ∨ a = .aJ) (u : Use) (rest : List Taddhita) :
    plural s o .gotra a u rest = rest ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine :=
  pluralCriterion _ _ _ _ _ _ (by simp [pluralClass, h])

-- coverage: 2.4.65 | seerPlural | The six named bases beginning with Atri lose the gotra suffix under the same three plural restrictions.
theorem seerPlural (s : String) (h : s ∈ atri) (o : Origin) (a : Taddhita)
    (u : Use) (rest : List Taddhita) :
    plural s o .gotra a u rest = rest ↔
      3 ≤ u.count ∧ u.bearer = .stem ∧ u.gender ≠ .feminine :=
  pluralCriterion _ _ _ _ _ _ (by simp [pluralClass, h])

-- coverage: 2.4.66 | longStemPlural | Outside the two base lists, nonfeminine gotra iñ needs an intrinsic plural, three vowel nuclei and Prācya or Bharata origin.
theorem longStemPlural (s : String) (hy : s ∉ yaska) (ha : s ∉ atri)
    (o : Origin) (u : Use) (hu : u.gender ≠ .feminine) (rest : List Taddhita) :
    plural s o .gotra .iJ u rest = rest ↔
      (3 ≤ u.count ∧ u.bearer = .stem) ∧
      3 ≤ nuclei s.toList ∧ (o = .east ∨ o = .bharata) := by
  simp [plural, luk_iff, pluralClass, hy, ha, hu]

/-- A Bharata example separating 2.4.60 from 2.4.66. The young descendant
keeps the outer phak. The gotra plural loses the inner iñ. -/
theorem arjunaContrast :
    afterGotra ⟨"ārjuni", .iJ, .other, .bharata⟩ .young .phak [] = [.iJ, .phak] ∧
    plural "arjuna" .bharata .gotra .iJ ⟨3, .stem, .masculine⟩ [] = [] := by
  decide

example : nuclei "kaurava".toList = 3 ∧ nuclei "paila".toList = 2 := by decide

example : plural "vaṅga" .other .tadraja .aJ ⟨5, .external, .masculine⟩ [] =
    [.aJ] := by decide

example : plural "yaska" .other .other .aN ⟨5, .stem, .masculine⟩ [] = [.aN] := by
  decide

example : plural "garga" .other .gotra .yaJ ⟨2, .stem, .masculine⟩ [] = [.yaJ] := by
  decide

example : plural "atri" .other .gotra .dhak ⟨4, .stem, .feminine⟩ [] = [.dhak] := by
  decide

example : plural "hastidāsa" .other .gotra .iJ ⟨5, .stem, .masculine⟩ [] = [.iJ] := by
  decide

end Panini.Batch.B030
