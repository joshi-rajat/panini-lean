import Panini.Grammar.Phonemes
import Panini.Initial
import Panini.Batch.B078
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B160

/-!
# Reference to phones in suffix selection

Work in the shared 46 unaccented, non-pluta phones. A row number
disambiguates the end marker in a pratyāhāra. The aṆ of 1.1.69 uses
the second Ṇ. Only lengths represented by this alphabet are expanded.
Vocalic ṛ and ḷ stay distinct, without the optional joint treatment.
B004 supplies separate evidence about accent and nasality on a, i, u.
No segment is decoded from an IAST substring.

We apply tadanta only in indicated environments. In particular the
grammar's restrictions on compounds and individual suffix prescriptions
are not inferred from a string suffix test. The śaiṣika context and the
absence of competing special provisions are inputs. For prācām we adopt
the eastern-territory reading, without optional proper name labels.

Sources include the Kāśikā on these rules, especially the second Ṇ,
the at of ato bhisa ais, and the final u class in the geographic rules.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.69.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.71.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.72.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.75.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.9.htm
-/

namespace Panini.Derivation.SoundReference

open Batch Grammar Integration
open B163 (Phone Stem)

/-- For class use, a listed representative in the second aṆ reaches
its other represented quantities. At this resolution tapara and an
output citation agree. Their finer readings differ in B004. -/
def mention (mode : B004.Usage) (x y : Phone) : Bool :=
  decide (x = y) ||
    (decide (mode = .className) && decide (x = .listed y.base) &&
      decide (y.base ∈ decode .a 6))

theorem listed_class (x : Sound) (y : Phone) :
    mention .className (.listed x) y = decide (x = y.base) := by
  cases y with
  | listed z => simp [mention, Phone.base]; exact fun h _ => h
  | _ => cases x <;> decide

/-- A u-marked stop names its entire row of homorganic stops, including
the nasal. The input carries the u marking, unlike a plain letter. -/
def udit (x : Sound) (p : Phone) : Bool :=
  decide (x ∈ [Sound.k, .c, .«ṭ», .t, .p]) && Initial.savarna x p.base

-- connects: Panini.Initial | Panini.Grammar.Phonemes | udit_groups | Exact expansion of all five stop designators in the independent full phone inventory.
-- coverage: 1.1.69 | udit_groups | The five u-marked stop designators reach their five-member classes, while bare k rejects kh.
theorem udit_groups :
    Phonemes.phones.filter (udit .k) = [.listed .«ṅ», .listed .gh, .listed .g, .listed .kh, .listed .k] ∧
    Phonemes.phones.filter (udit .c) = [.listed .«ñ», .listed .jh, .listed .j, .listed .ch, .listed .c] ∧
    Phonemes.phones.filter (udit .«ṭ») = [.listed .«ṇ», .listed .«ḍh», .listed .«ḍ», .listed .«ṭh», .listed .«ṭ»] ∧
    Phonemes.phones.filter (udit .t) = [.listed .n, .listed .dh, .listed .d, .listed .th, .listed .t] ∧
    Phonemes.phones.filter (udit .p) = [.listed .m, .listed .bh, .listed .b, .listed .ph, .listed .p] ∧
    mention .className (.listed .k) (.listed .kh) = false := by decide

def group (start : Sound) (stop : Marker) (row : Nat) (p : Phone) : Bool :=
  decide (row ∈ possibleRows start stop) &&
    (decode start row).any (fun x => mention .className (.listed x) p)

-- coverage: 1.1.71 | group_iff | A resolved technical citation covers a phone precisely when the designated row has the given marker and its interval contains the phone's representative.
-- connects: Panini.Table | Panini.Batch.B163 | group_iff | Validate both marker and occurrence while including every represented quantity.
theorem group_iff (start : Sound) (stop : Marker) (row : Nat) (p : Phone) :
    group start stop row p = true ↔
      row ∈ markerRows stop ∧
      ∃ i, sounds.idxOf start ≤ i ∧ i < rowEnd row ∧ sounds[i]? = some p.base := by
  simp only [group, List.any_eq_true, listed_class, Bool.and_eq_true, decide_eq_true_eq,
    mem_possibleRows, exists_eq_right, mem_decode_iff]
  constructor
  · rintro ⟨⟨hm, _⟩, h⟩
    exact ⟨hm, h⟩
  · rintro ⟨hm, i, h₁, h₂, h₃⟩
    exact ⟨⟨hm, Nat.lt_of_le_of_lt h₁ h₂⟩, i, h₁, h₂, h₃⟩

theorem two_readings :
    possibleRows .a .«Ṇ» = [1, 6] ∧
    group .a .«Ṇ» 1 .rr = false ∧ group .a .«Ṇ» 6 .rr = true ∧
    group .a .«Ṇ» 4 .rr = false ∧ group .a .C 4 .rr = true ∧
    group .a .C 4 (.listed .c) = false := by decide

def highOral (f : B004.Family) : B004.Vocal := ⟨f, .short, .high, false⟩

def representative : B004.Family → Phone
  | .a => .listed .a
  | .i => .listed .i
  | .u => .listed .u

def realized (f : B004.Family) (long : Bool) : Phone :=
  if long then match f with
    | .a => .aa
    | .i => .ii
    | .u => .uu
  else representative f

-- coverage: 1.1.69 | quantity_bridge | For a, i, u class references, both ordinary lengths and any represented pitch or nasality are covered.
-- coverage: 1.1.70 | quantity_bridge | The short tapara reading retains pitch and nasal variation at the cited duration alone.
-- connects: Panini.Batch.B004 | Panini.Batch.B163 | quantity_bridge | Duration decisions survive erasure of accent and nasality for class and tapara readings.
theorem quantity_bridge (x y : B004.Family) (long : Bool) (a : B004.Accent) (n : Bool) :
    let v : B004.Vocal := ⟨y, if long then .long else .short, a, n⟩
    mention .className (representative x) (realized y long) =
      B004.covers .className (highOral x) v ∧
    mention .tapara (representative x) (realized y long) =
      B004.covers .tapara (highOral x) v := by
  cases x <;> cases y <;> cases long <;> exact ⟨rfl, rfl⟩

/-- A prescribed sound requires its own accent and nasality here, so
erasing those distinctions would collapse a genuine contrast. -/
theorem prescription_contrast (f : B004.Family) (a : B004.Accent) (n : Bool) :
    let v : B004.Vocal := ⟨f, .short, a, n⟩
    B004.covers .tapara (highOral f) v = true ∧
    (B004.covers .prescribed (highOral f) v = true ↔ a = .high ∧ n = false) ∧
    mention .className (representative f) (realized f true) = true ∧
    mention .prescribed (representative f) (realized f true) = false := by
  cases f <;> cases a <;> cases n <;> decide

/-- A tadanta check here can include the qualifying phone on its own. -/
def ending (test : Phone → Bool) (xs : Stem) : Bool := xs.getLast?.any test

-- coverage: 1.1.72 | ending_iff | In contexts explicitly using tadanta, test the final qualified phone, including the singleton, irrespective of earlier matches.
theorem ending_iff (test : Phone → Bool) (xs : Stem) :
    ending test xs = true ↔ ∃ front p, xs = front ++ [p] ∧ test p = true := by
  constructor
  · rw [← List.reverse_reverse xs]
    cases xs.reverse with
    | nil => simp [ending]
    | cons p ps =>
      simp only [List.reverse_cons]
      intro h
      exact ⟨ps.reverse, p, rfl, by simpa [ending] using h⟩
  · rintro ⟨front, p, rfl, hp⟩
    simp [ending, hp]

-- coverage: 7.1.9 | bhis_iff | Exactly the tapara short-a ending licenses ais in the ordinary common-noun input to B160.
-- connects: Panini.Batch.B160 | Panini.Integration.Nasal | bhis_iff | The typed final-phone test agrees on every stem with inspection of the last IAST character, including multicharacter phones.
theorem bhis_iff (xs : Stem) (neuter : Bool) :
    B160.rewriteSup .ordinary ⟨(Nasal.spell xs).toList, .common, neuter⟩ .bhis =
      [.replace "ais"] ↔ ending (mention .tapara (.listed .a)) xs = true := by
  rw [B160.ordinaryAisIff, ← List.reverse_reverse xs]
  cases xs.reverse with
  | nil => decide
  | cons p ps =>
    rw [List.reverse_cons, Phonemes.spell_append]
    have h : (Nasal.spell [p]).data ≠ [] := by
      cases p with
      | listed z => cases z <;> decide
      | _ => decide
    simp [ending, String.toList, List.getLast?_append, h]
    cases p with
    | listed z => cases z <;> decide
    | _ => decide

def code (xs : Stem) := xs.map Strong.slp

def firstVowel (xs : Stem) := xs.find? (group .a .C 4)

def grade (p : Phone) := mention .tapara .aa p || group .ai .C 4 p

def eO (p : Phone) := group .e .«Ṅ» 3 p

theorem first_code (xs : Stem) :
    (firstVowel xs).map Strong.slp = (code xs).find? B004.vowel := by
  have ac (p : Phone) : group .a .C 4 p = B163.vowel p := by
    cases p with
    | listed z => cases z <;> decide
    | _ => decide
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [firstVowel, code, List.map_cons, List.find?_cons,
      (Phonemes.vowel_agreement p).2.2, ac] at *
    cases B163.vowel p <;> simp [ih]

theorem grade_code (p : Phone) :
    grade p = ['A', 'E', 'O'].contains (Strong.slp p) ∧
    eO p = ['e', 'o'].contains (Strong.slp p) := by
  cases p with
  | listed z => cases z <;> decide
  | _ => decide

-- coverage: 1.1.73 | grade_first | Locate the first ac with quantity extension, then test tapara ā or aiC. No later grade can change the decision.
-- connects: Panini.Table | Panini.Batch.B004 | grade_first | Reconstruct both independent first-vowel labels from marker-validated phone classes.
theorem grade_first (xs : Stem) :
    (firstVowel xs).any grade = B004.initialGrade (code xs) ∧
    (firstVowel xs).any eO = B004.initialEng (code xs) := by
  unfold B004.initialGrade B004.initialEng
  rw [← first_code]
  cases firstVowel xs with
  | none => exact ⟨rfl, rfl⟩
  | some p => exact grade_code p

theorem first_char (s : B078.Stem) :
    (B078.vowels s).head? = s.find? B004.vowel := by
  change (s.filter B004.vowel).head? = _
  induction s with
  | nil => rfl
  | cons x xs ih =>
    cases h : B004.vowel x <;> simp [h, ih]

theorem ordinary (s : B078.Stem) (a : B078.Area) :
    B078.vrddha s a = (B004.initialGrade s ||
      (decide (a = .eastern) && B004.initialEng s)) := by
  unfold B078.vrddha B004.initialGrade B004.initialEng
  rw [first_char]
  cases s.find? B004.vowel with
  | none => simp
  | some x => simp [Bool.eq_iff_iff]

def region : B078.Area → B004.Region
  | .eastern => .east
  | _ => .elsewhere

def sense : B078.Area → B004.Sense
  | .nonPlace => .other
  | _ => .territory

/-- Keep the teaching citation for lexical reference. Dropping its markers
to get a phonological form can obscure the honorific of 1.1.74. -/
def label (name : B004.Citation) (xs : Stem) (a : B078.Area) : Bool :=
  (firstVowel xs).any grade || B004.tyadadi.contains name ||
    (decide (a = .eastern) && (firstVowel xs).any eO)

-- coverage: 1.1.74 | label_correct | Lexical membership in the marked tyadādi list gives vṛddha independently of the first vowel.
-- coverage: 1.1.75 | label_correct | Restrict the additional first eṄ test to eastern territories, with other nonplaces represented under sense other.
-- connects: Panini.Batch.B004 | Panini.Batch.B078 | label_correct | The two first-vowel tests plus the marked lexical entry give exactly B004's vṛddha classification in each shared geographical context.
theorem label_correct (name : B004.Citation) (xs : Stem) (a : B078.Area)
    (aligned : code xs = B004.pronounced name) :
    label name xs a = B004.vrddha name (region a) (sense a) ∧
    label name xs a =
      (B078.vrddha (code xs) a || B004.tyadadi.contains name) := by
  rw [label, (grade_first xs).1, (grade_first xs).2, ordinary, aligned]
  constructor
  · cases a <;> rfl
  · ac_rfl

/-! ## One restricted śaiṣika decision

Outside place names we use 4.2.114 and the personal exception 4.2.115.
For places, overlay only the final u rule of 4.2.119–120. A lexical
tyadādi reading is outside this territorial branch. Ignore all other
special designations and exceptions. A failed alignment, a vowelless
citation and an unsupported overlap all return the empty list. -/

def uEnd := ending (mention .className (.listed .u))

theorem u_end_iff (xs : Stem) :
    uEnd xs = true ↔ (code xs).getLast? ∈ [some 'u', some 'U'] := by
  rw [← List.reverse_reverse xs]
  cases xs.reverse with
  | nil => decide
  | cons p ps =>
    simp [code, uEnd, ending]
    cases p with
    | listed z => cases z <;> decide
    | _ => decide

def suitable (name : B004.Citation) (xs : Stem) (a : B078.Area) : Bool :=
  decide (code xs = B004.pronounced name) && (firstVowel xs).isSome &&
    (decide (a = .nonPlace) || !B004.tyadadi.contains name)

def options (name : B004.Citation) (xs : Stem) (a : B078.Area) :
    List B078.Affix :=
  if suitable name xs a then
    if B004.tyadadi.contains name ∧ code xs = "Bavat".toList then [.Thak, .chas]
    else if a ≠ .nonPlace ∧ uEnd xs = true ∧
        (a ≠ .eastern ∨ label name xs a = true) then [.ThaY]
    else if label name xs a then [.cha] else [.aN]
  else []

theorem suitable_iff (name : B004.Citation) (xs : Stem) (a : B078.Area) :
    suitable name xs a = true ↔
      code xs = B004.pronounced name ∧ (firstVowel xs).isSome = true ∧
        (a = .nonPlace ∨ B004.tyadadi.contains name = false) := by
  simp [suitable, and_assoc]

theorem accepted (name : B004.Citation) (xs : Stem) (a : B078.Area) :
    options name xs a ≠ [] ↔ suitable name xs a = true := by
  unfold options
  split
  · split <;> try split <;> try split
    all_goals simp [*]
  · simp [*]

-- coverage: 4.2.114 | suffix_agreement | Ordinary vṛddha gives cha and the default gives aṇ unless the honorific or geographic provision supervenes.
-- coverage: 4.2.119 | suffix_agreement | Final u or ū on non-eastern territory names gives ṭhañ without the grade requirement.
-- coverage: 4.2.120 | suffix_agreement | Eastern territory names require both the final u class and the vṛddha label for ṭhañ.
-- connects: Panini.Batch.B004 | Panini.Batch.B078 | suffix_agreement | Recover the exact B078 alternatives from the checked phonological and lexical tests, including the marked honorific.
theorem suffix_agreement (name : B004.Citation) (xs : Stem) (a : B078.Area)
    (h : suitable name xs a = true) :
    options name xs a =
      if a = .nonPlace then B078.personal (code xs) (B004.tyadadi.contains name)
      else B078.uForm (code xs) a := by
  have ⟨aligned, _, domain⟩ := (suitable_iff name xs a).mp h
  rw [options, h, if_pos rfl, (label_correct name xs a aligned).2]
  simp only [u_end_iff]
  by_cases non : a = .nonPlace
  · subst a
    cases B004.tyadadi.contains name <;> simp [B078.personal, B078.basic]
  · have no := domain.resolve_left non
    simp only [no]
    simp [non, B078.uForm, B078.basic]

-- coverage: 4.2.115 | honorific_iff | Both alternatives together recover precisely the marked lexical honorific and the non-place reading.
theorem honorific_iff (name : B004.Citation) (xs : Stem) (a : B078.Area)
    (h : suitable name xs a = true) :
    options name xs a = [.Thak, .chas] ↔
      a = .nonPlace ∧ name = B004.honorific := by
  have ⟨aligned, _, domain⟩ := (suitable_iff name xs a).mp h
  rw [suffix_agreement name xs a h]
  split
  · rename_i non
    rw [B078.bhavatPair, aligned]
    simp only [non, true_and, List.contains_iff]
    constructor
    · rintro ⟨mem, pron⟩
      simp [B004.tyadadi, B004.honorific] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
    · rintro rfl
      exact ⟨by decide, rfl⟩
  · rename_i place
    unfold B078.uForm
    split <;> simp [place]
    unfold B078.basic
    split <;> simp

-- coverage: 1.1.75 | territory_change | On the same territorial citation, determine exactly when the area changes the affix, distinguishing the two effects of final u.
theorem territory_change (name : B004.Citation) (xs : Stem)
    (h : suitable name xs .eastern = true) :
    options name xs .eastern ≠ options name xs .otherPlace ↔
      if uEnd xs then label name xs .eastern = false
      else (firstVowel xs).any eO = true := by
  have ⟨aligned, ok, domain⟩ := (suitable_iff _ _ _).mp h
  have no := domain.resolve_left (by decide)
  have h' : suitable name xs .otherPlace = true :=
    (suitable_iff _ _ _).mpr ⟨aligned, ok, .inr no⟩
  have diff : label name xs .eastern ≠ label name xs .otherPlace ↔
      (firstVowel xs).any eO = true := by
    rw [(label_correct _ _ .eastern aligned).1,
        (label_correct _ _ .otherPlace aligned).1, (grade_first xs).2, aligned]
    simp [region, sense, B004.eastern_contrast, show name ∉ B004.tyadadi by simpa using no]
  rw [options, options, h, h']
  simp only [no]
  cases hu : uEnd xs
  · rw [← diff]
    cases label name xs .eastern <;> cases label name xs .otherPlace <;> simp
  · cases label name xs .eastern <;> simp

/-- The external entry point consumes the marked citation itself. An
unencodable sound is rejected, with no partial parsing. -/
def select (name : B004.Citation) (a : B078.Area) : List B078.Affix :=
  match Phonemes.readSLP? (String.mk (B004.pronounced name)) with
  | none => []
  | some xs => options name xs a

theorem selection (name : B004.Citation) (xs : Stem) (a : B078.Area)
    (aligned : code xs = B004.pronounced name) :
    select name a = options name xs a := by
  have h : Phonemes.slp xs = String.mk (B004.pronounced name) :=
    congrArg String.mk aligned
  rw [select, (Phonemes.readSLP_iff _ _).mpr h]

theorem recover (name : B004.Citation) (a : B078.Area)
    (h : select name a ≠ []) :
    ∃ xs, suitable name xs a = true ∧
      ∀ ys, code ys = B004.pronounced name → ys = xs := by
  unfold select at h
  split at h
  · contradiction
  · rename_i xs hx
    refine ⟨xs, (accepted _ _ _).mp h, ?_⟩
    intro ys hy
    exact Phonemes.slp_injective
      ((congrArg String.mk hy).trans ((Phonemes.readSLP_iff _ _).mp hx).symm)

/-! ## From cha to the derived stem

For the regular bha branch ending in the a or i family only, feed the
actual choice to 6.4.148 and the affix-initial expansion of 7.1.2.
This assumes no further change to the remaining stem, including special
y deletion, substitutions of pronoun bases or lexical exceptions.
We leave the two distinct affixes of the honorific unexpanded. -/

def drops (p : Phone) :=
  mention .className (.listed .a) p || mention .className (.listed .i) p

def iya : Stem := [.ii, .listed .y, .listed .a]

def chaStem? (name : B004.Citation) (a : B078.Area) (xs : Stem) : Option Stem :=
  if .cha ∈ options name xs a ∧ ending drops xs = true then
    let base := B158.aiEdit (.tad .other) (code xs)
    let affix := B159.expandInitial ['C', 'a']
    Phonemes.readSLP? (String.mk (base ++ affix))
  else none

theorem drop_chars (p : Phone) :
    drops p = (B158.sl "aAiI").contains (Strong.slp p) := by
  cases p with
  | listed z => cases z <;> decide
  | _ => decide

-- coverage: 6.4.148 | regular_cha | A licensed ordinary cha derivation removes the last a, ā, i or ī from the bha stem, retaining all preceding phones.
-- coverage: 7.1.2 | regular_cha | Apply the affix-initial ch expansion to cha and decode the complete resulting stem in the shared alphabet.
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | regular_cha | The deletion followed by expansion and decoding yields the original prefix plus īya.
theorem regular_cha (name : B004.Citation) (a : B078.Area) (front : Stem) (p : Phone)
    (hp : drops p = true) :
    chaStem? name a (front ++ [p]) =
      if .cha ∈ options name (front ++ [p]) a then some (front ++ iya) else none := by
  have hd := (B158.ai_loss (code front) (Strong.slp p) ((drop_chars p).symm.trans hp)
    .other).1
  have he : ending drops (front ++ [p]) = true := by simp [ending, hp]
  have co : code (front ++ [p]) = code front ++ [Strong.slp p] := by simp [code]
  unfold chaStem?
  simp only [he, and_true, co, hd]
  split
  · apply (Phonemes.readSLP_iff _ _).mpr
    simp [Phonemes.slp, code]
    rfl
  · rfl

-- connects: Panini.Batch.B078 | Panini.Grammar.Phonemes | cha_inverse | An output recovers a licensed cha choice, a matching final phone and the complete unchanged preceding stem.
theorem cha_inverse (name : B004.Citation) (a : B078.Area) (xs out : Stem) :
    chaStem? name a xs = some out ↔
      .cha ∈ options name xs a ∧
      ∃ front p, xs = front ++ [p] ∧ drops p = true ∧ out = front ++ iya := by
  constructor
  · intro h
    have gate : .cha ∈ options name xs a ∧ ending drops xs = true := by
      unfold chaStem? at h
      split at h
      · assumption
      · contradiction
    obtain ⟨front, p, rfl, hp⟩ := (ending_iff drops xs).mp gate.2
    rw [regular_cha _ _ _ _ hp, if_pos gate.1] at h
    exact ⟨gate.1, front, p, rfl, hp, (Option.some.inj h).symm⟩
  · rintro ⟨hc, front, p, rfl, hp, rfl⟩
    rw [regular_cha _ _ _ _ hp, if_pos hc]

/-- Once a regular īya stem is used as an ordinary common noun, its own
short a now qualifies before bhis, independently of the deleted quantity.
This conclusion concerns the ending substitution before sandhi. -/
-- coverage: 7.1.9 | derived_bhis | Every successful regular īya stem licenses ais before ordinary bhis, including those with long ā in the input.
-- connects: Panini.Batch.B159 | Panini.Batch.B160 | derived_bhis | The final short a left by affix-initial expansion becomes the qualifying locus for ordinary instrumental plural substitution.
theorem derived_bhis (name : B004.Citation) (a : B078.Area) (xs out : Stem)
    (h : chaStem? name a xs = some out) (neuter : Bool) :
    B160.rewriteSup .ordinary ⟨(Nasal.spell out).toList, .common, neuter⟩ .bhis =
      [.replace "ais"] := by
  obtain ⟨_, front, p, _, _, rfl⟩ := (cha_inverse _ _ _ _).mp h
  rw [bhis_iff, ending_iff]
  exact ⟨front ++ [.ii, .listed .y], .listed .a, by simp [iya], rfl⟩

theorem lexical_controls :
    B004.pronounced B004.honorific = B004.pronounced (B004.bare "Bavat") ∧
    select B004.honorific .nonPlace = [.Thak, .chas] ∧
    select (B004.bare "Bavat") .nonPlace = [.aN] ∧
    select (B004.bare "tad") .nonPlace = [.cha] ∧
    select B004.honorific .eastern = [] ∧
    select (B004.bare "kr") .nonPlace = [] ∧
    select (B004.bare "a?") .nonPlace = [] := by decide

/-- The artificial final ū of nāpitavāstū isolates quantity. Geographic
changes of the same word are counterfactual tests of the conditions. -/
theorem geographic_controls :
    select (B004.bare "mallavAstu") .eastern = [.aN] ∧
    select (B004.bare "mallavAstu") .otherPlace = [.ThaY] ∧
    select (B004.bare "nApitavAstu") .eastern = [.ThaY] ∧
    select (B004.bare "nApitavAstU") .eastern = [.ThaY] ∧
    select (B004.bare "gonarda") .eastern = [.cha] ∧
    select (B004.bare "gonarda") .otherPlace = [.aN] := by decide

theorem stem_examples :
    let sala : Stem := [.listed .«ś», .aa, .listed .l, .aa]
    let gonarda : Stem := [.listed .g, .listed .o, .listed .n, .listed .a,
      .listed .r, .listed .d, .listed .a]
    (chaStem? (B004.bare "SAlA") .nonPlace sala).map Nasal.spell = some "śālīya" ∧
    (chaStem? (B004.bare "gonarda") .eastern gonarda).map Nasal.spell =
      some "gonardīya" ∧
    chaStem? (B004.bare "gonarda") .otherPlace gonarda = none ∧
    chaStem? (B004.bare "gonarda") .eastern sala = none ∧
    B160.rewriteSup .ordinary ⟨(Nasal.spell sala).toList, .common, false⟩ .bhis ≠
      [.replace "ais"] := by decide

end Panini.Derivation.SoundReference
