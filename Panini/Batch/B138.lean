import Std

/-!
# 6.2.78–97 · Locating udātta in a compound's first member

The input consists of analyzed members **before** boundary sandhi, in SLP1.
For example, `"AmalakI"` has four vowels, and `"vfdDa"` has two. The
operation computes a zero-based vowel index and then isolates the actual
vowel in the first member. A missing result means no assignment by this
fragment. It leaves the general compound accent and other rules open.

* [Text and inherited headings, entries 62078–62097](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt)
* [Kāśikāvṛtti on 6.2.78–97](https://sa.wikisource.org/wiki/काशिकावृत्तिः/षष्टोध्यायः)
  supplies the examples, contrasts, and readings of the lexical lists.
* [Siddhāntakaumudī, svaraprakriyā](https://ashtadhyayi.com/kaumudi/70)
  and [6.2.83, discussion of bahvac](https://www.sanskritdictionary.com/panini/6-2-83).
* [Kāśikā and Nyāsa, 6.2.90](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.90.htm)
  and [6.2.91](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.91.htm)
  on carrying forward the mahā/nava exception and reading madra, aśma
  both separately and in combination.

Assume ordinary, well-formed cases of the analyzed constructions below.
The semantic reading and derivational structure are supplied. The lexica
for sound roots, gaṇas and quality words are restricted to the indicated
spellings/readings. No inference of a derivation from surface spelling, no
Chāndasa additions, no treatment of competing rules outside this interval,
and no post-sandhi pitch adjustment such as 8.2.6 in guḍodaka.
-/

namespace Panini.Batch.B138

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def nuclei (x : String) : List Char := x.toList.filter isVowel

def countV (x : String) : Nat := (nuclei x).length

/-- Test the actual final segment. A long vowel before a consonant
does not qualify as a long ending. -/
def endsIn (x chars : String) : Bool :=
  match x.toList.getLast? with
  | some c => chars.toList.contains c
  | none => false

inductive Reading where
  | ordinary | comparison | residents | group | owner
  | northern | central | eastern
  | entirety | relative | name | age | admixture | sacrifice
  deriving DecidableEq, Repr

/-- Right member as a lexical stem, a ṇini derivative, or a collective
compound with its own two members. Preverbs are listed in surface order. -/
inductive Right where
  | stem (form : String)
  | nini (root : String) (preverbs : List String)
  | collective (modifier head : String)
  deriving Repr

inductive Site where
  | skip | initial | penultimate | final
  deriving DecidableEq, Repr

def initialIf (b : Bool) : Site := if b then .initial else .skip

theorem initialIf_iff (b : Bool) : initialIf b = .initial ↔ b = true := by
  cases b <;> decide

/-- Small root lexicon for 6.2.80. In particular ud + car and abhi +
vi + ā + hṛ can denote utterance without car or hṛ being a sound root. -/
def soundRoot (r : String) := ["kruS", "ru", "nad", "nard", "jalp"].contains r

/-- A sample of the paired entries of 6.2.81. Entries overlapping the
ritual analysis of 6.2.97 are excluded from this sample. -/
def listedPair (x y : String) : Bool :=
  [("yukta", "Arohin"), ("Agata", "yoDin"), ("Agata", "vaYcin"),
   ("kzIra", "hotf"), ("BaginI", "Bartf"), ("SaRa", "pAda"),
   ("sama", "pAda")].contains (x, y)

def jaSite (x : String) : Site :=
  if 3 ≤ countV x then .penultimate
  else initialIf (endsIn x "AIUFXeEoO" || ["kASa", "tuza", "BrAzwra", "vawa"].contains x)

/-- Sample from the ghoṣa list. We use the Kāśikā reading allowing
inhabitants in settlement names, e.g. dākṣi-ghoṣa. -/
def ghosha (y : String) : Bool :=
  ["Goza", "kawa", "palvala", "hrada", "badarI", "piNgala", "piSaNga",
   "rakzA", "aSvatTa", "tfRa", "SAlmalI", "muni", "prekzA", "kUwa"].contains y

def chatri (x : String) : Bool :=
  ["CAtri", "Eli", "BARqi", "vyAqi", "ApiSali", "gomi"].contains x

def karkyadi (x : String) : Bool :=
  ["karkI", "maGI", "makarI", "karkanDU", "SamI", "karIra", "kawuka",
   "kurala", "badara"].contains x

def maladi (x : String) : Bool :=
  ["mAlA", "SAlA", "SoRA", "drAkzA", "kzOmA", "kzAmA", "kAYcI",
   "eka", "kAma"].contains x

/-- The first vowel criterion of 1.1.73, plus e/o in the eastern
place-name setting of 1.1.75. Other grounds for vṛddha are excluded. -/
def vrddha (x : String) (use : Reading) : Bool :=
  match (nuclei x).head? with
  | none => false
  | some v => "AEO".toList.contains v || (use == .eastern && "eo".toList.contains v)

def regularPrastha (x : String) (use : Reading) : Bool :=
  !vrddha x use && !karkyadi x

/-- mahā is the form used at the compound boundary. -/
def cityExclusion (x : String) : Bool := x == "mahA" || x == "nava"

def armaBase (x : String) : Bool :=
  !cityExclusion x && endsIn x "aA" && (countV x == 2 || countV x == 3)

def armaExceptions : List String :=
  ["BUta", "aDika", "saYjIva", "madra", "aSma", "madrASma", "kajjala"]

def earlier (x y : String) (use : Reading) : Site :=
  if y == "pAla" then initialIf (["go", "tanti", "yava"].contains x)
  else if y == "ja" then jaSite x
  else if y == "grAma" then initialIf (use != .residents)
  else if y == "SAlA" then initialIf (chatri x)
  else if y == "prasTa" then initialIf (regularPrastha x use || maladi x)
  else if y == "nagara" then initialIf (!cityExclusion x && use != .northern)
  else if y == "arma" then initialIf (armaBase x && !armaExceptions.contains x)
  else initialIf (ghosha y || listedPair x y)

/-- The five applications of the heading antaḥ. Here a rātra collective
counts as a dvigu only with one of the modeled numeral modifiers. -/
def underAntah (x : String) (r : Right) (use : Reading) : Bool :=
  match r with
  | .stem y =>
    (["Sveta", "kfzRa", "mahat"].contains y && x == "sarva" && use == .entirety) ||
    (["giri", "nikAya"].contains y && use == .name) ||
    (y == "kumArI" && use == .age) ||
    (y == "udaka" && use == .admixture)
  | .collective m h =>
    ["tri", "sapta"].contains m && h == "rAtra" && use == .sacrifice
  | .nini .. => false

def site (x : String) (r : Right) (use : Reading) : Site :=
  if underAntah x r use then .final
  else match r with
  | .stem y => earlier x y use
  | .nini root _ => initialIf (use != .comparison || soundRoot root)
  | .collective .. => .skip

def indexAt (n : Nat) : Site → Option Nat
  | .skip => none
  | .initial => if 0 < n then some 0 else none
  | .penultimate => if 3 ≤ n then some (n - 2) else none
  | .final => if 0 < n then some (n - 1) else none

def accent (x : String) (r : Right) (use : Reading := .ordinary) : Option Nat :=
  indexAt (countV x) (site x r use)

theorem accent_in_bounds {x : String} {r : Right} {u : Reading} {i : Nat}
    (h : accent x r u = some i) : i < countV x := by
  unfold accent at h
  generalize site x r u = s at h
  cases s <;> simp [indexAt] at h <;> omega

/-- A concrete focus decomposes the unaltered input into everything
before the udātta, its vowel and everything after it. -/
abbrev Focus := List Char × Char × List Char

def focus : List Char → Nat → Option Focus
  | [], _ => none
  | c :: cs, i =>
    if isVowel c && i == 0 then some ([], c, cs)
    else (focus cs (if isVowel c then i - 1 else i)).map
      (fun t => (c :: t.1, t.2))

def locate (x : String) (r : Right) (use : Reading := .ordinary) : Option Focus :=
  (accent x r use).bind (focus x.toList)

theorem focus_total (cs : List Char) (i : Nat) (h : i < (cs.filter isVowel).length) :
    ∃ a v b, focus cs i = some (a, v, b) ∧ cs = a ++ v :: b ∧
      isVowel v = true ∧ (a.filter isVowel).length = i := by
  induction cs generalizing i with
  | nil => simp at h
  | cons c cs ih =>
    cases hc : isVowel c with
    | false =>
      simp [hc] at h
      obtain ⟨a, v, b, ha, hb, hv, hi⟩ := ih i h
      exact ⟨c :: a, v, b, by simp [focus, hc, ha], by simp [hb], hv, by simp [hc, hi]⟩
    | true =>
      cases i with
      | zero => exact ⟨[], c, cs, by simp [focus, hc], rfl, hc, rfl⟩
      | succ i =>
        simp [hc] at h
        obtain ⟨a, v, b, ha, hb, hv, hi⟩ := ih i h
        exact ⟨c :: a, v, b, by simp [focus, hc, ha], by simp [hb], hv, by simp [hc, hi]⟩

theorem locate_correct {x : String} {r : Right} {u : Reading} {i : Nat}
    (h : accent x r u = some i) :
    ∃ a v b, locate x r u = some (a, v, b) ∧ x.toList = a ++ v :: b ∧
      isVowel v = true ∧ (a.filter isVowel).length = i := by
  unfold locate
  rw [h]
  exact focus_total x.toList i (accent_in_bounds h)

/-! ### Initial accent, and the special case before ja -/

-- coverage: 6.2.78 | palaDomain | Exact first-member domain of the pāla branch on ordinary lexical stems.
theorem palaDomain (x : String) :
    site x (.stem "pAla") .ordinary = .initial ↔ x ∈ ["go", "tanti", "yava"] := by
  change initialIf (["go", "tanti", "yava"].contains x) = .initial ↔ _
  rw [initialIf_iff]
  simp

example : accent "go" (.stem "pAla") = some 0 ∧
    accent "vatsa" (.stem "pAla") = none ∧ accent "go" (.stem "rakza") = none := by
  decide

-- coverage: 6.2.79 | ordinaryNini | Every vocalic first member before analyzed ṇini outside comparison.
theorem ordinaryNini (x r : String) (ps : List String) (u : Reading)
    (hu : u ≠ .comparison) (hv : 0 < countV x) :
    accent x (.nini r ps) u = some 0 := by
  change indexAt (countV x) (initialIf (u != .comparison || soundRoot r)) = _
  simp [initialIf, hu, indexAt, hv]

-- coverage: 6.2.80 | comparisonNini | In comparisons only a sound root qualifies, independently of preverbs.
theorem comparisonNini (x r : String) (ps : List String) (hv : 0 < countV x) :
    accent x (.nini r ps) .comparison = some 0 ↔ soundRoot r = true := by
  change indexAt (countV x) (initialIf (soundRoot r)) = some 0 ↔ _
  cases soundRoot r <;> simp [initialIf, indexAt, hv]

example : accent "puzpa" (.nini "hf" []) = some 0 ∧
    accent "uzwra" (.nini "kruS" []) .comparison = some 0 ∧
    accent "siMha" (.nini "nard" ["vi"]) .comparison = some 0 ∧
    accent "gardaBa" (.nini "car" ["ud"]) .comparison = none ∧
    accent "kokila" (.nini "hf" ["aBi", "vi", "A"]) .comparison = none := by
  decide

-- coverage: 6.2.81 | pairedForms | Fixed yukta-ārohin and other paired entries, excluding crossed pairs.
theorem pairedForms :
    accent "yukta" (.stem "Arohin") = some 0 ∧
    accent "kzIra" (.stem "hotf") = some 0 ∧
    accent "BaginI" (.stem "Bartf") = some 0 ∧
    accent "kzIra" (.stem "Bartf") = none ∧
    accent "BaginI" (.stem "hotf") = none := by decide

-- coverage: 6.2.82 | shortJa | Before ja with fewer than three vowels, test the actual ending or lexical exceptions.
theorem shortJa (x : String) (h : countV x < 3) :
    site x (.stem "ja") .ordinary = .initial ↔
      endsIn x "AIUFXeEoO" = true ∨ x ∈ ["kASa", "tuza", "BrAzwra", "vawa"] := by
  change jaSite x = .initial ↔ _
  unfold jaSite
  rw [if_neg (Nat.not_le.mpr h), initialIf_iff]
  simp

-- coverage: 6.2.83 | manyJa | Three or more first-member vowels select the penultimate even with a long final vowel.
theorem manyJa (x : String) (h : 3 ≤ countV x) :
    accent x (.stem "ja") = some (countV x - 2) := by
  change indexAt (countV x) (jaSite x) = _
  simp [jaSite, indexAt, h]

example : accent "kuwI" (.stem "ja") = some 0 ∧
    accent "tuza" (.stem "ja") = some 0 ∧
    accent "dagDa" (.stem "ja") = none ∧
    accent "vaqavA" (.stem "ja") = some 1 ∧
    locate "AmalakI" (.stem "ja") = some ("Amal".toList, 'a', "kI".toList) := by
  decide

/-! ### Place and settlement expressions -/

-- coverage: 6.2.84 | gramaReading | Inhabitant readings excluded before grāma while group and owner readings qualify.
theorem gramaReading (x : String) (u : Reading) :
    site x (.stem "grAma") u = .initial ↔ u ≠ .residents := by
  change initialIf (u != .residents) = .initial ↔ _
  simp [initialIf]

-- coverage: 6.2.85 | residentContrast | Ghoṣa and kaṭa allow dākṣi on the reading without the grāma restriction.
theorem residentContrast :
    accent "malla" (.stem "grAma") .group = some 0 ∧
    accent "deva" (.stem "grAma") .owner = some 0 ∧
    accent "dAkzi" (.stem "grAma") .residents = none ∧
    accent "dAkzi" (.stem "Goza") .residents = some 0 ∧
    accent "dAkzi" (.stem "kawa") .residents = some 0 := by decide

-- coverage: 6.2.86 | shalaPairs | Chātri and Vyāḍi before śālā with both lexical and right-member controls.
theorem shalaPairs :
    accent "CAtri" (.stem "SAlA") = some 0 ∧
    accent "vyAqi" (.stem "SAlA") = some 0 ∧
    accent "deva" (.stem "SAlA") = none ∧
    accent "CAtri" (.stem "pAla") = none := by decide

-- coverage: 6.2.87 | prasthaOrdinary | Outside mālādi, both the first-vowel and karkyādi conditions must pass.
theorem prasthaOrdinary (x : String) (u : Reading) (hm : maladi x = false) :
    site x (.stem "prasTa") u = .initial ↔ vrddha x u = false ∧ karkyadi x = false := by
  change initialIf (regularPrastha x u || maladi x) = .initial ↔ _
  simp [hm, initialIf, regularPrastha]

example : accent "indra" (.stem "prasTa") = some 0 ∧
    accent "suvarRa" (.stem "prasTa") = some 0 ∧
    accent "dAkzi" (.stem "prasTa") = none ∧
    accent "karkI" (.stem "prasTa") = none := by decide

-- coverage: 6.2.88 | prasthaRestored | Māla-list overrides for both ordinary vṛddhi and eastern e/o.
theorem prasthaRestored :
    regularPrastha "mAlA" .ordinary = false ∧
    accent "mAlA" (.stem "prasTa") = some 0 ∧
    regularPrastha "eka" .eastern = false ∧
    accent "eka" (.stem "prasTa") .eastern = some 0 ∧
    regularPrastha "SoRA" .eastern = false ∧
    accent "SoRA" (.stem "prasTa") .eastern = some 0 := by decide

-- coverage: 6.2.89 | nagaraDomain | Northern setting and both compound stem exclusions before nagara.
theorem nagaraDomain (x : String) (u : Reading) :
    site x (.stem "nagara") u = .initial ↔ x ≠ "mahA" ∧ x ≠ "nava" ∧ u ≠ .northern := by
  change initialIf (!cityExclusion x && u != .northern) = .initial ↔ _
  simp [initialIf, cityExclusion, and_assoc]

example : accent "suhma" (.stem "nagara") .eastern = some 0 ∧
    accent "virAwa" (.stem "nagara") .central = some 0 ∧
    accent "nadI" (.stem "nagara") .northern = none := by decide

-- coverage: 6.2.90 | armaShape | The two or three vowel condition, a/ā ending and inherited mahā/nava restrictions.
theorem armaShape (x : String) (h : armaExceptions.contains x = false) :
    site x (.stem "arma") .ordinary = .initial ↔
      x ≠ "mahA" ∧ x ≠ "nava" ∧ endsIn x "aA" = true ∧ (countV x = 2 ∨ countV x = 3) := by
  change initialIf (armaBase x && !armaExceptions.contains x) = .initial ↔ _
  rw [initialIf_iff, h]
  simp [armaBase, cityExclusion, and_assoc]

example : accent "gupta" (.stem "arma") = some 0 ∧
    accent "kukkuwa" (.stem "arma") = some 0 ∧
    accent "bfhat" (.stem "arma") = none ∧
    accent "kapiYjala" (.stem "arma") = none ∧
    accent "mahA" (.stem "arma") = none ∧
    accent "nava" (.stem "arma") = none := by decide

-- coverage: 6.2.91 | armaBlocked | All seven boundary forms pass the shape test but lose the initial accent assignment.
theorem armaBlocked :
    ["BUta", "aDika", "saYjIva", "madra", "aSma", "madrASma", "kajjala"].map
      (fun x => (armaBase x, accent x (.stem "arma"))) = List.replicate 7 (true, none) := by
  decide

/-! ### The heading antaḥ and its first five applications -/

theorem initial_ne_final (b : Bool) : initialIf b ≠ .final := by
  cases b <;> decide

theorem ja_ne_final (x : String) : jaSite x ≠ .final := by
  unfold jaSite
  split
  · decide
  · exact initial_ne_final _

theorem earlier_ne_final (x y : String) (u : Reading) : earlier x y u ≠ .final := by
  unfold earlier
  repeat' first | exact initial_ne_final _ | exact ja_ne_final _ | split

/-- Distinguish the site prescribed from its index. For a monosyllable
both initial and final accent happen to give zero. -/
theorem final_iff (x : String) (r : Right) (u : Reading) :
    site x r u = .final ↔ underAntah x r u = true := by
  unfold site
  split
  · simp_all
  · cases r <;> simp_all [earlier_ne_final, initial_ne_final]

-- coverage: 6.2.92 | antahLastVowel | Every licensed case of 6.2.93–97 with a vocalic first member focuses its last vowel.
theorem antahLastVowel (x : String) (r : Right) (u : Reading)
    (ha : underAntah x r u = true) (hx : 0 < countV x) :
    accent x r u = some (countV x - 1) ∧
    ∃ a v b, locate x r u = some (a, v, b) ∧ x.toList = a ++ v :: b ∧
      isVowel v = true ∧ b.filter isVowel = [] := by
  have hi : accent x r u = some (countV x - 1) := by
    simp [accent, site, ha, indexAt, hx]
  obtain ⟨a, v, b, hf, hw, hv, hlen⟩ := locate_correct hi
  refine ⟨hi, a, v, b, hf, hw, hv, ?_⟩
  have hc : countV x = (a.filter isVowel).length + ((b.filter isVowel).length + 1) := by
    unfold countV nuclei
    rw [hw]
    simp [hv]
  have hz : (b.filter isVowel).length = 0 := by omega
  simpa using hz

/-- The four lexical contexts have different semantic gates even when
the two readings would target exactly the same physical vowel. -/
theorem lexicalFinalDomains (x : String) (u : Reading) :
    (site x (.stem "Sveta") u = .final ↔ x = "sarva" ∧ u = .entirety) ∧
    (site x (.stem "giri") u = .final ↔ u = .name) ∧
    (site x (.stem "nikAya") u = .final ↔ u = .name) ∧
    (site x (.stem "kumArI") u = .final ↔ u = .age) ∧
    (site x (.stem "udaka") u = .final ↔ u = .admixture) := by
  simp [final_iff, underAntah]

-- coverage: 6.2.93 | completeQuality | Sarva with complete whiteness or blackness versus relative and material readings.
theorem completeQuality :
    accent "sarva" (.stem "Sveta") .entirety = some 1 ∧
    accent "sarva" (.stem "kfzRa") .entirety = some 1 ∧
    accent "sarva" (.stem "Sveta") .relative = none ∧
    accent "sarva" (.stem "sOvarRa") .entirety = none ∧
    accent "parama" (.stem "Sveta") .entirety = none := by decide

-- coverage: 6.2.94 | namedEntities | Giri and nikāya receive the preceding final accent only in the naming use.
theorem namedEntities :
    accent "aYjanA" (.stem "giri") .name = some 2 ∧
    accent "mORqi" (.stem "nikAya") .name = some 1 ∧
    accent "aYjanA" (.stem "giri") .ordinary = none ∧
    accent "brAhmaRa" (.stem "nikAya") .ordinary = none ∧
    accent "parama" (.stem "giri") .ordinary = none := by decide

-- coverage: 6.2.95 | ageBeforeKumari | Age readings before kumārī focus the last vowel, including before final t.
theorem ageBeforeKumari :
    accent "vfdDa" (.stem "kumArI") .age = some 1 ∧
    locate "jarat" (.stem "kumArI") .age = some ("jar".toList, 'a', ['t']) ∧
    accent "parama" (.stem "kumArI") = none ∧
    accent "jarat" (.stem "giri") .age = none := by decide

-- coverage: 6.2.96 | mixedWater | Guḍa and tila mixtures before udaka contrasted with pure water at different temperatures.
theorem mixedWater :
    locate "guqa" (.stem "udaka") .admixture = some ("guq".toList, 'a', []) ∧
    accent "tila" (.stem "udaka") .admixture = some 1 ∧
    accent "SIta" (.stem "udaka") = none ∧
    accent "uzRa" (.stem "udaka") = none := by decide

-- coverage: 6.2.97 | ritualRatra | A collective rātra second member needs both a modeled numeral and a sacrificial reading.
theorem ritualRatra (x m : String) (u : Reading) :
    site x (.collective m "rAtra") u = .final ↔ m ∈ ["tri", "sapta"] ∧ u = .sacrifice := by
  simp [site, underAntah]

example : accent "garga" (.collective "tri" "rAtra") .sacrifice = some 1 ∧
    accent "kusuravinda" (.collective "sapta" "rAtra") .sacrifice = some 4 ∧
    accent "bilva" (.collective "sapta" "rAtra") = none ∧
    accent "ati" (.stem "rAtra") .sacrifice = none := by decide

end Panini.Batch.B138
