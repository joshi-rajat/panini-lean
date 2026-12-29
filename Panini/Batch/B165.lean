import Panini.Table

/-!
# 7.2.2–21. Suffix boundaries, vowel strengthening and the augment iṭ

The sūtras and anuvṛtti are from the pinned ashtadhyayi-com data
(1ad4bfdf66bf73763e4be689d37382e46288bfe4, sutraani/data.txt).
The main commentary used throughout is Jinendrabuddhi's Nyāsa, ad 7.2.2–21,
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/सप्तमोऽध्यायः/द्वितीयः_पादः .
Compare the Kāśikā and Siddhānta Kaumudī on adjacency and precedence
at https://sanskritvidya.com/panini/7/2/2 and the Kāśikā on
[7.2.9](https://sanskritvidya.com/panini/7/2/9),
[7.2.10](https://sanskritvidya.com/panini/7/2/10),
[7.2.15](https://sanskritvidya.com/panini/7/2/15) and
[7.2.20](https://sanskritvidya.com/panini/7/2/20).

Strings are SLP1. One letter is one segment. Inputs are segmented, with
markers and accent supplied separately. We assume the root, the suffix
and its use have been selected by other rules. We calculate local changes,
without deriving lexical entries, judging which pairs are possible, or
performing the rest of the derivation.
-/

namespace Panini.Batch.B165

/-- Spell the representatives in the shared Śivasūtra table. -/
def letter : Sound → Char
  | .a => 'a' | .i => 'i' | .u => 'u' | .«ṛ» => 'f' | .«ḷ» => 'x'
  | .e => 'e' | .o => 'o' | .ai => 'E' | .au => 'O'
  | .h => 'h' | .y => 'y' | .v => 'v' | .r => 'r' | .l => 'l'
  | .«ñ» => 'Y' | .m => 'm' | .«ṅ» => 'N' | .«ṇ» => 'R' | .n => 'n'
  | .jh => 'J' | .bh => 'B' | .gh => 'G' | .«ḍh» => 'Q' | .dh => 'D'
  | .j => 'j' | .b => 'b' | .g => 'g' | .«ḍ» => 'q' | .d => 'd'
  | .kh => 'K' | .ph => 'P' | .ch => 'C' | .«ṭh» => 'W' | .th => 'T'
  | .c => 'c' | .«ṭ» => 'w' | .t => 't' | .k => 'k' | .p => 'p'
  | .«ś» => 'S' | .«ṣ» => 'z' | .s => 's'

def startsIn (sounds : List Sound) (s : String) : Bool :=
  match s.toList with
  | c :: _ => (sounds.map letter).contains c
  | [] => false

/-- An operation may be required, excluded or optional. Keep both outcomes
explicit in the last case. -/
inductive Choice where
  | omit | apply | either
  deriving DecidableEq, Repr

def choose {α : Type} (x y : α) : Choice → List α
  | .omit => [x]
  | .apply => [y]
  | .either => [x, y]

theorem choice_membership {α : Type} (x y z : α) (c : Choice) :
    z ∈ choose x y c ↔ (z = x ∧ c ≠ .apply) ∨ (z = y ∧ c ≠ .omit) := by
  cases c <;> simp [choose]

/-!
## The last vowel of the aṅga before sic with parasmaipada endings

For 7.2.2–7 the input splits at the last vowel. The right part contains
only consonants. The cases with empty right part are for iK-final stems.
The output spells the aṅga immediately after deciding vṛddhi. In particular,
blocking it on div leaves div here, before guṇa gives dev. No augment,
personal ending, internal sandhi or guṇa is performed in this operation.
-/

inductive Formation where
  | plain | ni | eMarker
  deriving DecidableEq, Repr

structure Base where
  left : String
  vowel : Char
  right : String
  kind : Formation := .plain
  deriving DecidableEq, Repr

def Base.stem (b : Base) : String := b.left ++ String.singleton b.vowel ++ b.right

def grade : Char → String
  | 'a' | 'A' => "A"
  | 'i' | 'I' | 'e' | 'E' => "E"
  | 'u' | 'U' | 'o' | 'O' => "O"
  | 'f' | 'F' => "Ar"
  | 'x' => "Al"
  | c => String.singleton c

def Base.strong (b : Base) : String := b.left ++ grade b.vowel ++ b.right

/-- The final h, m, y test concerns the last letter, while the l, r test
in 7.2.2 concerns the *entire* string after the vowel. -/
def barred (b : Base) : Bool :=
  b.kind != .plain ||
  ["kzaR", "Svas", "jAgf", "Svi"].contains b.stem ||
  match b.right.toList.getLast? with
  | some c => ['h', 'm', 'y'].contains c
  | none => false

def sicChoice (b : Base) (hasIt : Bool) : Choice :=
  if !hasIt then .apply
  else if barred b then .omit
  else if b.stem == "UrRu" then .either
  else if b.right.isEmpty then .apply
  else if (b.vowel == 'a' && (b.right == "l" || b.right == "r")) ||
          b.stem == "vad" || b.stem == "vraj" then .apply
  else if b.vowel == 'a' && startsIn (decode .h 14) b.left &&
          b.right.length == 1 then .either
  else .omit

def sic (b : Base) (hasIt : Bool) : List String :=
  choose b.stem b.strong (sicChoice b hasIt)

theorem sic_only_changes_vowel (b : Base) (i : Bool) (w : String) (h : w ∈ sic b i) :
    ∃ middle, (middle = String.singleton b.vowel ∨ middle = grade b.vowel) ∧
      w = b.left ++ middle ++ b.right := by
  rcases (choice_membership _ _ _ _).mp h with ⟨eq, _⟩ | ⟨eq, _⟩
  · exact ⟨_, Or.inl rfl, eq⟩
  · exact ⟨_, Or.inr rfl, eq⟩

def simple (l : String) (v : Char) (r : String) : Base := ⟨l, v, r, .plain⟩

-- coverage: 7.2.2 | immediate_liquids | In parasmaipada sic, short a immediately before sole final r or l strengthens even with iṭ. Clusters are contrasted.
theorem immediate_liquids (i : Bool) :
    sic (simple "kz" 'a' "r") i = ["kzAr"] ∧
    sic (simple "jv" 'a' "l") i = ["jvAl"] ∧
    sic (simple "Sv" 'a' "ll") true = ["Svall"] ∧
    sic (simple "v" 'a' "Br") true = ["vaBr"] := by
  cases i <;> decide

-- coverage: 7.2.3 | consonant_grade | Parasmaipada sic without iṭ strengthens a final syllable in closed stems. Vad and vraj retain mandatory strengthening with iṭ.
theorem consonant_grade (l : String) (v : Char) (r : String) :
    sic (simple l v r) false = [l ++ grade v ++ r] ∧
    sic (simple "v" 'a' "d") true = ["vAd"] ∧
    sic (simple "vr" 'a' "j") true = ["vrAj"] ∧
    sic (simple "B" 'i' "d") false = ["BEd"] := by
  exact ⟨rfl, by decide⟩

-- coverage: 7.2.4 | it_cancels_closed_grade | In parasmaipada sic, iṭ cancels consonant-final vṛddhi on div and muṣ but leaves a vowel-final control unaffected.
theorem it_cancels_closed_grade :
    sic (simple "d" 'i' "v") false = ["dEv"] ∧
    sic (simple "d" 'i' "v") true = ["div"] ∧
    sic (simple "m" 'u' "z") true = ["muz"] ∧
    sic (simple "l" 'U' "") true = ["lO"] := by decide

-- coverage: 7.2.5 | block_before_augmented_sic | The h m y finals, named roots and ṇi or e-marked bases resist vṛddhi before iṭ-sic in the parasmaipada.
theorem block_before_augmented_sic (l r : String) (v : Char) :
    sic ⟨l, v, r, .eMarker⟩ true = [l ++ String.singleton v ++ r] ∧
    sic ⟨l, v, r, .ni⟩ true = [l ++ String.singleton v ++ r] ∧
    sic (simple "gr" 'a' "h") true = ["grah"] ∧
    sic (simple "v" 'a' "m") true = ["vam"] ∧
    sic (simple "vy" 'a' "y") true = ["vyay"] ∧
    sic (simple "kz" 'a' "R") true = ["kzaR"] ∧
    sic (simple "Sv" 'a' "s") true = ["Svas"] ∧
    sic (simple "jAg" 'f' "") true = ["jAgf"] ∧
    sic (simple "Sv" 'i' "") true = ["Svi"] := by
  exact ⟨rfl, rfl, by decide⟩

-- coverage: 7.2.6 | urnu_alternation | For ūrṇu before parasmaipada sic the option to keep u is conditioned on iṭ.
theorem urnu_alternation (i : Bool) :
    "UrRO" ∈ sic (simple "UrR" 'u' "") i ∧
    ("UrRu" ∈ sic (simple "UrR" 'u' "") i ↔ i = true) := by
  cases i <;> decide

-- coverage: 7.2.7 | light_a | With iṭ in parasmaipada sic, kaṇ and raṇ allow both grades, unlike vowel-initial aṭ, clustered takṣ and non-a div.
theorem light_a :
    sic (simple "k" 'a' "R") true = ["kaR", "kAR"] ∧
    sic (simple "r" 'a' "R") true = ["raR", "rAR"] ∧
    sic (simple "" 'a' "w") true = ["aw"] ∧
    sic (simple "t" 'a' "kz") true = ["takz"] ∧
    sic (simple "d" 'i' "v") true = ["div"] := by decide

/-- On ordinary closed stems away from the obligatory liquids and the
listed special roots, the choice is binary exactly for a light a after
a consonantal start with augmented sic. All other inputs in this class
have just one branch. The one-letter test uses SLP1, so that e.g. kh
counts as one consonant. -/
theorem two_grades_iff (b : Base) (i : Bool)
    (closed : b.right.isEmpty = false)
    (hl : b.right ≠ "l") (hr : b.right ≠ "r")
    (hu : b.stem ≠ "UrRu") (hv : b.stem ≠ "vad") (hj : b.stem ≠ "vraj") :
    (sic b i).length = 2 ↔ i = true ∧ barred b = false ∧
      b.vowel = 'a' ∧ startsIn (decode .h 14) b.left = true ∧ b.right.length = 1 := by
  have h₁ : (b.right == "l") = false := by simp [hl]
  have h₂ : (b.right == "r") = false := by simp [hr]
  have h₃ : (b.stem == "UrRu") = false := by simp [hu]
  have h₄ : (b.stem == "vad") = false := by simp [hv]
  have h₅ : (b.stem == "vraj") = false := by simp [hj]
  simp only [sic, sicChoice, closed, h₁, h₂, h₃, h₄, h₅, Bool.and_false,
    Bool.false_or, Bool.false_eq_true, if_false]
  cases i <;> cases barred b <;> simp [choose, and_assoc]
  by_cases h : b.vowel = 'a' ∧ startsIn (decode .h 14) b.left = true ∧
      b.right.length = 1
  · rw [if_pos h]
    exact iff_of_true rfl h
  · rw [if_neg h]
    exact iff_of_false (by simp) h

/-!
## 7.2.8–17 and 19. The iṭ slot

The suffix inventory is restricted to consonant-initial candidates for iṭ.
The affirmative default stands for the input from 7.2.35. We calculate
only the augment followed by the suffix, with no sound changes. Thus
the iṭ decision for a kta suffix returns ta, ita or both. The model
omits later overrides such as 7.2.49 on san, and the grahādi qualification
of 7.2.9. The lit fragment uses only va and ma. Following the Nyāsa we
treat 7.2.13 as delimiting the earlier prohibitions, excluding kṛ with suṭ.

Marker letters are separated before the upadeśa vowel count, and
preverbs never count as part of the root. For 7.2.15 we implement the
u-marker case of 7.2.56 and the ū-marker case of 7.2.44. No general
oracle for optional iṭ is assumed. The effects on niṣṭhā include
the narrower reading for dhṛṣ and śas under 7.2.19.
-/

inductive ItMarker where
  | unmarked | longA | longI | shortU | longU
  deriving DecidableEq, Repr

structure Root where
  form : String
  marker : ItMarker := .unmarked
  anudatta : Bool := false
  preverb : String := ""
  deriving DecidableEq, Repr

def root (s : String) (m : ItMarker := .unmarked) (low : Bool := false) : Root :=
  ⟨s, m, low, ""⟩

inductive Role where
  | agent | patient | bhava | inception
  deriving DecidableEq, Repr

inductive Sense where
  | other | mantha | mind | darkness | attached | indistinct | tone
  | effortless | excessive | impudence | stout | strong | lord
  deriving DecidableEq, Repr

inductive LitEnding where
  | va | ma
  deriving DecidableEq, Repr

inductive Suffix where
  | varac | ra | manin | naN
  | ktin | ktic | tun | ztran | tan | kthan | ksi | ksu | saran | kan | sa
  | trc | ktva | kta (role : Role) | ktavatu
  | san | lit (ending : LitEnding) (sut : Bool)
  deriving DecidableEq, Repr

/-- Realization after removing the indicatory letters. -/
def Suffix.body : Suffix → String
  | .varac => "vara" | .ra => "ra" | .manin => "man" | .naN => "na"
  | .ktin | .ktic => "ti" | .tun => "tu" | .ztran => "tra"
  | .tan | .kta _ => "ta" | .kthan => "Ta"
  | .ksi => "si" | .ksu => "su" | .saran => "sara" | .kan => "ka"
  | .sa | .san => "sa" | .trc => "tf" | .ktva => "tvA" | .ktavatu => "tavat"
  | .lit .va _ => "va" | .lit .ma _ => "ma"

def Suffix.krt : Suffix → Bool
  | .san | .lit .. => false
  | _ => true

def Suffix.nistha : Suffix → Bool
  | .kta _ | .ktavatu => true
  | _ => false

def Suffix.kit : Suffix → Bool
  | .kta _ | .ktavatu | .ktva | .ktin | .ktic | .kthan | .ksi | .ksu => true
  | _ => false

/-- Both the kṛt status and the distinction between Uṇādi tan and kta
matter after marker elision. -/
def krtBar (a : Suffix) : Bool :=
  a.krt && (startsIn (decode .v 10) a.body ||
    (!a.nistha &&
     ["ti", "tu", "tra", "ta", "Ta", "si", "su", "sara", "ka", "sa"].contains a.body))

def shortRepresentative : Char → Char
  | 'A' => 'a' | 'I' => 'i' | 'U' => 'u' | 'F' => 'f' | 'X' => 'x'
  | c => c

def vowels (s : String) : List Char :=
  s.toList.filter fun c => ((decode .a 4).map letter).contains (shortRepresentative c)

def eka (r : Root) : Bool := (vowels r.form).length == 1

def uk (r : Root) : Bool :=
  match r.form.toList.getLast? with
  | none => false
  | some c => ((decode .u 2).map letter).contains (shortRepresentative c)

def lexicalBar (r : Root) : Bool := eka r && r.anudatta

def kitBar (r : Root) : Bool := r.form == "Sri" || (eka r && uk r)

def sanBar (r : Root) : Bool := ["grah", "guh"].contains r.form || (eka r && uk r)

def litBar (r : Root) (sut : Bool) : Bool :=
  (r.form == "kf" && !sut) ||
  ["sf", "Bf", "vf", "stu", "dru", "sru", "Sru"].contains r.form

/-- This is the ktvā subcase of optional iṭ that feeds 7.2.15. -/
def optionalElsewhere (r : Root) : Bool :=
  r.marker == .shortU || r.marker == .longU

def nisthaChoice (r : Root) (use : Role) (s : Sense) : Choice :=
  if ["Dfz", "Sas"].contains r.form then
    if s == .impudence then .omit else .apply
  else if r.form == "Svi" || r.marker == .longI || optionalElsewhere r then .omit
  else if r.marker == .longA then
    if use == .bhava || use == .inception then .either else .omit
  else .apply

/-- The priority of lit is intentional. It restricts even the prohibition
based on the root's accent. The separate kta nipātanas follow below. -/
def itChoice (r : Root) (a : Suffix) (s : Sense) : Choice :=
  match a with
  | .lit _ sut => if litBar r sut then .omit else .apply
  | .san => if lexicalBar r || sanBar r then .omit else .apply
  | _ =>
    if krtBar a || lexicalBar r || (a.kit && kitBar r) then .omit
    else match a with
      | .kta use => nisthaChoice r use s
      | .ktavatu => nisthaChoice r .agent s
      | .ktva => if optionalElsewhere r then .either else .apply
      | _ => .apply

def slot (r : Root) (a : Suffix) (s : Sense := .other) : List String :=
  choose a.body ("i" ++ a.body) (itChoice r a s)

theorem slot_membership (r : Root) (a : Suffix) (s : Sense) (w : String) :
    w ∈ slot r a s ↔
    (w = a.body ∧ itChoice r a s ≠ .apply) ∨
    (w = "i" ++ a.body ∧ itChoice r a s ≠ .omit) :=
  choice_membership _ _ _ _

-- coverage: 7.2.8 | vash_krt | Four kṛt examples starting within vaŚ reject iṭ for any root, but va and ma of liṭ are outside this kṛt test.
theorem vash_krt (r : Root) :
    slot r .varac = ["vara"] ∧ slot r .ra = ["ra"] ∧
    slot r .manin = ["man"] ∧ slot r .naN = ["na"] ∧
    krtBar (.lit .va false) = false ∧ krtBar (.lit .ma false) = false := by
  exact ⟨rfl, rfl, rfl, rfl, by decide⟩

-- coverage: 7.2.9 | ten_shapes | Ten named kṛt shapes suppress iṭ outside the grahādi exceptions. Identical phonetic ta in kta and sa in san are distinguished.
theorem ten_shapes (r : Root) :
    slot r .ktin = ["ti"] ∧ slot r .ktic = ["ti"] ∧
    slot r .tun = ["tu"] ∧ slot r .ztran = ["tra"] ∧
    slot r .tan = ["ta"] ∧ slot r .kthan = ["Ta"] ∧
    slot r .ksi = ["si"] ∧ slot r .ksu = ["su"] ∧
    slot r .saran = ["sara"] ∧ slot r .kan = ["ka"] ∧
    slot r .sa = ["sa"] ∧ slot (root "has") (.kta .bhava) = ["ita"] ∧
    krtBar .san = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

-- coverage: 7.2.10 | accent_and_count | For tṛc the augment is excluded exactly for one low vowel in the root after marker separation, independent of preverb.
theorem accent_and_count (r : Root) :
    slot r .trc = ["tf"] ↔ (vowels r.form).length = 1 ∧ r.anudatta = true := by
  have criterion : lexicalBar r = true ↔
      (vowels r.form).length = 1 ∧ r.anudatta = true := by simp [lexicalBar, eka]
  rw [← criterion]
  simp only [slot, itChoice, show krtBar .trc = false by decide, Suffix.kit,
    Bool.false_and, Bool.false_or, Bool.or_false]
  cases lexicalBar r <;> decide

theorem accent_controls :
    slot ⟨"kf", .unmarked, true, "upa"⟩ .trc = ["tf"] ∧
    slot (root "lU") .trc = ["itf"] ∧
    slot (root "jAgf" .unmarked true) .trc = ["itf"] := by decide

-- coverage: 7.2.11 | kit_filter | Monovocalic śri and uK-final roots exclude iṭ before kta. Tṛc and the two-vowel control test the boundaries.
theorem kit_filter :
    slot (root "Sri") (.kta .patient) = ["ta"] ∧
    slot (root "lU") (.kta .patient) = ["ta"] ∧
    slot (root "tF") (.kta .patient) = ["ta"] ∧
    slot (root "ru") (.kta .patient) = ["ta"] ∧
    slot (root "Sri") .trc = ["itf"] ∧
    kitBar (root "jAgf") = false := by decide

-- coverage: 7.2.12 | san_extension | San excludes iṭ for grah and guh as well as mono-uK roots. The śri exception to kit does not transfer here.
theorem san_extension :
    slot (root "grah") .san = ["sa"] ∧
    slot (root "guh" .longU) .san = ["sa"] ∧
    slot (root "ru") .san = ["sa"] ∧
    sanBar (root "Sri") = false ∧
    slot (root "grah") .ktva = ["itvA"] := by decide

-- coverage: 7.2.13 | perfect_restriction | With liṭ va or ma, kṛ without suṭ and the seven remaining listed roots reject iṭ. An unlisted anudātta root does not.
theorem perfect_restriction (e : LitEnding) :
    (["kf", "sf", "Bf", "vf", "stu", "dru", "sru", "Sru"].map
      (fun s => slot (root s) (.lit e false))) =
      List.replicate 8 [(Suffix.lit e false).body] ∧
    slot (root "kf" .unmarked true) (.lit e true) = ["i" ++ (Suffix.lit e true).body] ∧
    slot (root "pac" .unmarked true) (.lit e false) = ["i" ++ (Suffix.lit e false).body] := by
  cases e <;> decide

-- coverage: 7.2.14 | nistha_only | Śvi and ī-marked dīp reject iṭ with both niṣṭhā suffixes, in contrast to tṛc.
theorem nistha_only :
    slot (root "Svi") (.kta .patient) = ["ta"] ∧
    slot (root "Svi") .ktavatu = ["tavat"] ∧
    slot (root "dIp" .longI) (.kta .agent) = ["ta"] ∧
    slot (root "dIp" .longI) .ktavatu = ["tavat"] ∧
    slot (root "dIp" .longI) .trc = ["itf"] := by decide

-- coverage: 7.2.15 | optional_to_negative | Udit vṛdh and ūdit guh permit both ktvā boundaries and only the unaugmented niṣṭhā boundaries.
theorem optional_to_negative :
    slot (root "vfD" .shortU) .ktva = ["tvA", "itvA"] ∧
    slot (root "vfD" .shortU) (.kta .agent) = ["ta"] ∧
    slot (root "vfD" .shortU) .ktavatu = ["tavat"] ∧
    slot (root "guh" .longU) .ktva = ["tvA", "itvA"] ∧
    slot (root "guh" .longU) (.kta .patient) = ["ta"] ∧
    slot (root "guh" .longU) .ktavatu = ["tavat"] := by decide

/-- The two ktvā boundaries really must be available. Either the lexical
bar or the kit bar independently removes the option. -/
theorem ktva_pair_iff (r : Root) :
    slot r .ktva = ["tvA", "itvA"] ↔
      lexicalBar r = false ∧ kitBar r = false ∧ optionalElsewhere r = true := by
  simp only [slot, itChoice, Suffix.kit, Suffix.body, show krtBar .ktva = false by decide]
  cases lexicalBar r <;> cases kitBar r <;> cases optionalElsewhere r <;> decide

/-- Outside the two cases governed by 7.2.19, the presence of both
ktvā outputs forces a unique non-augmented output at each niṣṭhā
boundary. This implication makes no assumption about the root's marker. -/
theorem ktva_pair_forces_nistha (r : Root) (use : Role) (s : Sense)
    (hd : r.form ≠ "Dfz") (hs : r.form ≠ "Sas")
    (both : slot r .ktva = ["tvA", "itvA"]) :
    slot r (.kta use) s = ["ta"] ∧ slot r .ktavatu s = ["tavat"] := by
  obtain ⟨hl, hk, ho⟩ := (ktva_pair_iff r).mp both
  have no (a : Role) : nisthaChoice r a s = .omit := by
    simp [nisthaChoice, hd, hs, ho]
  have nk : krtBar (.kta use) = false := by rfl
  simp [slot, itChoice, hl, hk, nk, show krtBar .ktavatu = false by decide, no,
    choose, Suffix.body]

-- coverage: 7.2.16 | adit_restriction | Ā-marked śvas and vam reject iṭ for agentive niṣṭhā. This marker alone does not block tṛc.
theorem adit_restriction :
    slot (root "Svas" .longA) (.kta .agent) = ["ta"] ∧
    slot (root "vam" .longA) .ktavatu = ["tavat"] ∧
    slot (root "Svas" .longA) .trc = ["itf"] := by decide

-- coverage: 7.2.17 | adit_option | In the ā-marked mid example the kta boundary permits iṭ exactly in bhāva and inception uses.
theorem adit_option (use : Role) :
    "ta" ∈ slot (root "mid" .longA) (.kta use) ∧
    ("ita" ∈ slot (root "mid" .longA) (.kta use) ↔
     use = .bhava ∨ use = .inception) := by
  cases use <;> decide

-- coverage: 7.2.19 | impudence_limits_blocking | For dhṛṣ and śas the restriction to impudence supersedes the general ā-marker and optional-iṭ rules at the kta boundary.
theorem impudence_limits_blocking (s : Sense) :
    (slot (root "Dfz" .longA) (.kta .agent) s = ["ta"] ↔ s = .impudence) ∧
    (slot (root "Sas" .shortU) (.kta .patient) s = ["ta"] ↔ s = .impudence) := by
  cases s <;> decide

/-!
## Semantically restricted kta forms

See the Kāśikā at https://sanskritvidya.com/panini/7/2/18 and
https://sanskritvidya.com/panini/7/2/21, together with 7.2.20 above.
The sense is that of the resulting word, not an incidental argument.
We keep the b-spelling of bāḍha in the source, and follow the vṛh / vṛṃh
analysis of parivṛḍha. These are lexical tail replacements (nipātana),
not general sandhi rules. In the absence of a replacement the output is
the ordinary, still unadjusted, kta junction as in the previous section.
The examples contrast forms where this suffices to show the distinction.
-/

/-- Remove a number of segments at the end of the root, then attach
the exceptional ending. The preverb is kept outside the operation. -/
structure TailEdit where
  remove : Nat
  ending : String
  deriving DecidableEq, Repr

def fixedEnd (r : Root) (s : Sense) : Option TailEdit :=
  match r.preverb, r.form, s with
  | "", "kzuB", .mantha => some ⟨1, "bDa"⟩
  | "", "svan", .mind | "", "Dvan", .darkness => some ⟨2, "Anta"⟩
  | "", "lag", .attached => some ⟨0, "na"⟩
  | "", "mlecC", .indistinct => some ⟨3, "izwa"⟩
  | "vi", "reB", .tone => some ⟨2, "ibDa"⟩
  | "", "PaR", .effortless => some ⟨2, "ARwa"⟩
  | "", "bAh", .excessive => some ⟨1, "Qa"⟩
  | "", "dfh", .strong | "", "dfh", .stout
  | "pari", "vfh", .lord => some ⟨1, "Qa"⟩
  | "", "dfMh", .strong | "", "dfMh", .stout
  | "pari", "vfMh", .lord => some ⟨2, "Qa"⟩
  | _, _, _ => none

def ktaForms (r : Root) (s : Sense) : List String :=
  let stems := match fixedEnd r s with
    | some e => [r.form.dropRight e.remove ++ e.ending]
    | none => (slot r (.kta .patient) s).map fun t => r.form ++ t
  stems.map fun w => r.preverb ++ w

theorem kta_preserves_preverb (r : Root) (s : Sense) (w : String)
    (h : w ∈ ktaForms r s) : ∃ stem, w = r.preverb ++ stem := by
  obtain ⟨stem, _, eq⟩ := List.mem_map.mp h
  exact ⟨stem, eq.symm⟩

theorem unique_fixed_form (r : Root) (s : Sense) (e : TailEdit)
    (h : fixedEnd r s = some e) (w : String) :
    w ∈ ktaForms r s ↔ w = r.preverb ++ (r.form.dropRight e.remove ++ e.ending) := by
  simp [ktaForms, h]

-- coverage: 7.2.18 | paired_participles | Eight sense-conditioned kta tail replacements from segmented roots, including the vi preverb on rebh and controls with exchanged meanings.
theorem paired_participles :
    ktaForms (root "kzuB") .mantha = ["kzubDa"] ∧
    ktaForms (root "svan") .mind = ["svAnta"] ∧
    ktaForms (root "Dvan") .darkness = ["DvAnta"] ∧
    ktaForms (root "lag") .attached = ["lagna"] ∧
    ktaForms (root "mlecC") .indistinct = ["mlizwa"] ∧
    ktaForms {root "reB" with preverb := "vi"} .tone = ["viribDa"] ∧
    ktaForms (root "PaR") .effortless = ["PARwa"] ∧
    ktaForms (root "bAh") .excessive = ["bAQa"] ∧
    ktaForms (root "svan") .darkness = ["svanita"] ∧
    ktaForms (root "Dvan") .mind = ["Dvanita"] ∧
    ktaForms (root "kzuB") .other = ["kzuBita"] := by decide

-- coverage: 7.2.20 | drdha_senses | Both dṛh and dṛṃh yield dṛḍha exactly in the stout and strong senses in this kta model.
theorem drdha_senses (s : Sense) :
    (ktaForms (root "dfh") s = ["dfQa"] ↔ s = .stout ∨ s = .strong) ∧
    (ktaForms (root "dfMh") s = ["dfQa"] ↔ s = .stout ∨ s = .strong) := by
  cases s <;> decide

-- coverage: 7.2.21 | lord_with_pari | Both vṛh and vṛṃh with pari yield parivṛḍha only for the lord sense. The same ending is absent without pari.
theorem lord_with_pari (s : Sense) :
    (ktaForms {root "vfh" with preverb := "pari"} s = ["parivfQa"] ↔ s = .lord) ∧
    (ktaForms {root "vfMh" with preverb := "pari"} s = ["parivfQa"] ↔ s = .lord) ∧
    fixedEnd (root "vfh") s = none ∧ fixedEnd (root "vfMh") s = none := by
  cases s <;> decide

end Panini.Batch.B165
