import Std

/-!
# Aṣṭādhyāyī 7.3.24–43, local changes to the aṅga

The source is the batch 172 sūtra list and the Kāśikāvṛtti ad 7.3.24–43,
especially its examples and counterexamples. The Kāśikā is available at
https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/तृतीयः_पादः
and in individual entries such as
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.27.htm
and
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.39.htm .

Strings use SLP1, one character per sound. Thus A is ā, E is ai, O is au,
Y is ñ, R is ṇ, D is dh, B is bh, S is ś, z is ṣ, and P is ph.
All computations stop at the indicated morphological stage. Compound
boundaries, the relevant lexical senses, the teaching accent and the
suffix are inputs. We do not determine whether a suffix may be introduced,
attach its surface form, derive the input allomorphs, or inflect the result.
-/
namespace Panini.Batch.B172

/-! ## Two-member nominal bases

For the illustrated taddhitas we start from first-vowel vṛddhi
(7.2.117 and 7.2.118) and determine which members to target. The domain
excludes other exceptional compounds. First nuclei are restricted to the
a, i and u series, including their guṇa and vṛddhi grades. -/

def vowel (c : Char) : Bool :=
  "aAiIuUeEoO".toList.contains c

def strong : Char → Char
  | 'a' | 'A' => 'A'
  | 'i' | 'I' | 'e' | 'E' => 'E'
  | 'u' | 'U' | 'o' | 'O' => 'O'
  | c => c

def gradeFirst : List Char → List Char
  | [] => []
  | c :: cs => if vowel c then strong c :: cs else c :: gradeFirst cs

theorem grade_length (w : List Char) : (gradeFirst w).length = w.length := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    unfold gradeFirst
    split <;> simp [ih]

/-- A consonantal onset is preserved and the scan terminates at the first vowel. -/
theorem grade_at_nucleus (onset rest : List Char) (v : Char)
    (hc : ∀ c ∈ onset, vowel c = false) (hv : vowel v = true) :
    gradeFirst (onset ++ v :: rest) = onset ++ strong v :: rest := by
  induction onset with
  | nil => simp [gradeFirst, hv]
  | cons c cs ih =>
    have h : vowel c = false := hc c (by simp)
    have hcs : ∀ x ∈ cs, vowel x = false :=
      fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp [gradeFirst, h, ih hcs]

inductive Setting where
  | ordinary | easternPlace | measure | negative | derivedWithDhak
  deriving DecidableEq

structure Compound where
  left : String
  right : String
  setting : Setting

/-- Representative ṇit, ñit and kit suffixes, plus an unmarked control. -/
inductive Nominal where
  | aR | iY | WaY | Wak | Dak | zyaY | unmarked
  deriving DecidableEq

inductive Site where
  | neither | first | second | both
  deriving DecidableEq

/-- Keeping the targets distinguishes strengthening an existing ā from
blocking strengthening, a distinction made by the Nyāsa ad 7.3.27–28. -/
def targets (c : Compound) (a : Nominal) : List Site :=
  if a = .unmarked then [.neither]
  else if c.setting = .easternPlace ∧ c.right = "nagara" then [.both]
  else if ["jaNgala", "Denu", "valaja"].contains c.right then [.first, .both]
  else if c.left = "arDa" ∧ c.setting = .measure then
    if c.right.toList.find? vowel = some 'a' then [.neither, .first]
    else [.second, .both]
  else if (c.left = "pra" ∧ c.right = "vAhaRa" ∧ a = .Dak) ∨
      ((c.left = "pra" ∨ c.left = "prA") ∧
        c.right = "vAhaReya" ∧ c.setting = .derivedWithDhak) then
    [.second, .both]
  else if c.setting = .negative ∧
      ["Suci", "ISvara", "kzetrajYa", "kuSala", "nipuRa"].contains c.right then
    [.second, .both]
  else if c.setting = .negative ∧ ["yaTAtaTa", "yaTApura"].contains c.right then
    [.first, .second]
  else [.first]

def render (c : Compound) : Site → String × String
  | .neither => (c.left, c.right)
  | .first => (String.mk (gradeFirst c.left.toList), c.right)
  | .second => (c.left, String.mk (gradeFirst c.right.toList))
  | .both => (String.mk (gradeFirst c.left.toList), String.mk (gradeFirst c.right.toList))

def pairs (c : Compound) (a : Nominal) : List (String × String) :=
  (targets c a).map (render c)

/-- Each environment admits one target or two distinct alternatives.
Different targets can still coincide in spelling on an already long vowel. -/
theorem target_options (c : Compound) (a : Nominal) :
    (targets c a).Nodup ∧ (targets c a).length ∈ [1, 2] := by
  unfold targets
  repeat (any_goals split)
  all_goals decide

theorem unmarked_unchanged (c : Compound) :
    pairs c .unmarked = [(c.left, c.right)] := by
  simp [pairs, targets, render]

theorem member_lengths (c : Compound) (a : Nominal) (w : String × String)
    (hw : w ∈ pairs c a) :
    w.1.toList.length = c.left.toList.length ∧
    w.2.toList.length = c.right.toList.length := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
  cases s <;> simp [render, grade_length]

-- coverage: 7.3.24 | eastern_nagara | Both members grade for eastern Suhma and Puṇḍra with nagara, only the first for northern Madra.
theorem eastern_nagara :
    pairs ⟨"suhma", "nagara", .easternPlace⟩ .aR = [("sOhma", "nAgara")] ∧
    pairs ⟨"puRqra", "nagara", .easternPlace⟩ .aR = [("pORqra", "nAgara")] ∧
    pairs ⟨"madra", "nagara", .ordinary⟩ .aR = [("mAdra", "nagara")] := by
  decide

-- coverage: 7.3.25 | optional_second | Obligatory first and optional second vṛddhi for the three named finals before aṇ.
theorem optional_second :
    pairs ⟨"kuru", "jaNgala", .ordinary⟩ .aR =
      [("kOru", "jaNgala"), ("kOru", "jANgala")] ∧
    pairs ⟨"viSva", "Denu", .ordinary⟩ .aR =
      [("vESva", "Denu"), ("vESva", "DEnu")] ∧
    pairs ⟨"suvarRa", "valaja", .ordinary⟩ .aR =
      [("sOvarRa", "valaja"), ("sOvarRa", "vAlaja")] := by
  decide

-- coverage: 7.3.26 | half_measure | Ardha plus droṇa before ṭhañ grades droṇa and optionally ardha, with a nonmeasure control.
theorem half_measure :
    pairs ⟨"arDa", "droRa", .measure⟩ .WaY =
      [("arDa", "drORa"), ("ArDa", "drORa")] ∧
    pairs ⟨"arDa", "kroSa", .ordinary⟩ .WaY = [("ArDa", "kroSa")] := by
  decide

-- coverage: 7.3.27 | short_measure | Short a as the first nucleus of the measure blocks only second-member grade, unlike ā.
theorem short_measure :
    pairs ⟨"arDa", "prasTa", .measure⟩ .WaY =
      [("arDa", "prasTa"), ("ArDa", "prasTa")] ∧
    pairs ⟨"arDa", "kaMsa", .measure⟩ .WaY =
      [("arDa", "kaMsa"), ("ArDa", "kaMsa")] ∧
    targets ⟨"arDa", "KArI", .measure⟩ .WaY = [.second, .both] := by
  decide

/-- Uniform interaction of 7.3.26 and 7.3.27, away from the three
lexical finals of 7.3.25. Only short a disables grade in the measure. -/
theorem measure_options (m : String) (a : Nominal) (ha : a ≠ .unmarked)
    (hm : m ∉ ["jaNgala", "Denu", "valaja"]) :
    pairs ⟨"arDa", m, .measure⟩ a =
      if m.toList.find? vowel = some 'a' then [("arDa", m), ("ArDa", m)]
      else [("arDa", String.mk (gradeFirst m.toList)),
            ("ArDa", String.mk (gradeFirst m.toList))] := by
  have ht : targets ⟨"arDa", m, .measure⟩ a =
      if m.toList.find? vowel = some 'a' then [.neither, .first]
      else [.second, .both] := by
    simp at hm
    simp [targets, ha, hm]
  unfold pairs
  rw [ht]
  split <;> rfl

-- coverage: 7.3.28 | pravahana_dhak | The ḍhak context requires grade on vāhaṇa and allows either grade of pra.
theorem pravahana_dhak :
    targets ⟨"pra", "vAhaRa", .ordinary⟩ .Dak = [.second, .both] ∧
    pairs ⟨"pra", "vAhaRa", .ordinary⟩ .Dak =
      [("pra", "vAhaRa"), ("prA", "vAhaRa")] ∧
    targets ⟨"pra", "vAhaRa", .ordinary⟩ .iY = [.first] := by
  decide

-- coverage: 7.3.29 | outer_taddhita | Optional grade of pra is renewed before iñ on the weak ḍhak derivative.
theorem outer_taddhita :
    targets ⟨"pra", "vAhaReya", .derivedWithDhak⟩ .iY = [.second, .both] ∧
    pairs ⟨"pra", "vAhaReya", .derivedWithDhak⟩ .iY =
      [("pra", "vAhaReya"), ("prA", "vAhaReya")] ∧
    targets ⟨"pra", "vAhaReya", .ordinary⟩ .iY = [.first] := by
  decide

/-- Feed the two choices of pra from 7.3.28 into 7.3.29 with the given
ḍhak allomorph vāhaṇeya. A choice to leave prā alone cannot shorten it. -/
theorem iterated_dhak :
    ((pairs ⟨"pra", "vAhaRa", .ordinary⟩ .Dak).map fun w =>
      pairs ⟨w.1, "vAhaReya", .derivedWithDhak⟩ .iY) =
    [[("pra", "vAhaReya"), ("prA", "vAhaReya")],
     [("prA", "vAhaReya"), ("prA", "vAhaReya")]] := by
  decide

/-- The negative particle is supplied after its a/an alternation. -/
def negative (right : String) : Compound :=
  ⟨if right.toList.head?.any vowel then "an" else "a", right, .negative⟩

-- coverage: 7.3.30 | negative_grades | The five listed second members all grade, with optional grade of the negative particle.
theorem negative_grades :
    pairs (negative "Suci") .aR = [("a", "SOci"), ("A", "SOci")] ∧
    pairs (negative "ISvara") .zyaY = [("an", "ESvara"), ("An", "ESvara")] ∧
    pairs (negative "kzetrajYa") .zyaY = [("a", "kzEtrajYa"), ("A", "kzEtrajYa")] ∧
    pairs (negative "kuSala") .aR = [("a", "kOSala"), ("A", "kOSala")] ∧
    pairs (negative "nipuRa") .aR = [("a", "nEpuRa"), ("A", "nEpuRa")] := by
  decide

-- coverage: 7.3.31 | negative_alternation | Before ṣyañ exactly one member grades with yathātatha or yathāpura after nañ.
theorem negative_alternation :
    pairs (negative "yaTAtaTa") .zyaY = [("A", "yaTAtaTa"), ("a", "yATAtaTa")] ∧
    pairs (negative "yaTApura") .zyaY = [("A", "yaTApura"), ("a", "yATApura")] := by
  decide

/-! ## Verbal bases

The inputs are stems at the point of applying the local operations.
The verbal environment distinguishes the two exceptions for han, two
sample marked kṛts, the causative, and controls. Nominal aṇ does not count
as a suffix prescribed after the root (Kāśikā ad 7.3.32). We include only
the a → ā upadhā change of 7.2.116 so that its inhibition can be tested.
The teaching accent concerns the root, before any subsequent accent changes.
The 7.3.34 domain excludes additional vārttika cases such as kam and vam.
Consonant-final vadh here is the independent root of the Kāśikā ad 7.3.35.
-/

inductive Affix where
  | ciR | Ral | Ric | Rvul | GaY | kta | nominalAR
  deriving DecidableEq

def Affix.markedVerbal : Affix → Bool
  | .nominalAR | .kta => false
  | _ => true

def Affix.cinOrMarkedKrt : Affix → Bool
  | .ciR | .Rvul | .GaY => true
  | _ => false

def blocked (root : String) (a : Affix) (udatta : Bool) : Bool :=
  a.cinOrMarkedKrt &&
    ((udatta && root.toList.getLast? == some 'm' && root != "Acam") ||
     root == "jan" || root == "vaD")

def lengthenUpadha (xs : List Char) : List Char :=
  match xs.reverse with
  | x :: 'a' :: pre => (x :: 'A' :: pre).reverse
  | _ => xs

def base (root : String) (a : Affix) (udatta : Bool) : List Char :=
  if a.markedVerbal && !blocked root a udatta then lengthenUpadha root.toList
  else root.toList

theorem grade_penult (pre : List Char) (last : Char) :
    lengthenUpadha (pre ++ ['a', last]) = pre ++ ['A', last] := by
  simp [lengthenUpadha]

/-- Augments join the preceding stem. A substitution consumes its final
sound. The two edits are distinguished even when they contribute the same p. -/
inductive Edit where
  | keep
  | augment (sound : Char)
  | substitute (sound : Char)
  deriving DecidableEq

def perform (w : List Char) : Edit → List Char
  | .keep => w
  | .augment x => w ++ [x]
  | .substitute x => w.dropLast ++ [x]

theorem distinct_edits (pre : List Char) (old new : Char) :
    perform (pre ++ [old]) (.substitute new) = pre ++ [new] ∧
    perform (pre ++ [old]) (.augment new) = pre ++ [old, new] ∧
    perform (pre ++ [old]) (.substitute new) ≠
      perform (pre ++ [old]) (.augment new) := by
  simp [perform]

/-- Relevant senses are supplied only where the lexical contrast exists.
For bhī, direct fear means that the causative agent is the cause of fear. -/
inductive Sense where
  | ordinary | shaking | meltingFat | directFear | motion
  deriving DecidableEq

/-- Restricted to the indicated four non-ā stems and the ā-final
examples. The derivations of knūy and kṣmāy are outside this fragment. -/
def usualCausative (r : String) : List Edit :=
  if ["f", "hrI", "vlI", "rI"].contains r || r.toList.getLast? == some 'A'
  then [.augment 'p']
  else [.keep]

/-- The list for yuk includes pā in the sense of drinking. It excludes
protective pā and the ve homonymy problem. The supplied vā is the stem
of 7.3.38. For lī and bhī, any prior change to lā and bhā is supplied
explicitly. The unaugmented lī alternative awaits later vowel changes. -/
def causative (r : String) (m : Sense) : List Edit :=
  if ["SA", "CA", "sA", "hvA", "vyA", "pA"].contains r then [.augment 'y']
  else if r = "vA" ∧ m = .shaking then [.augment 'j']
  else if r = "lI" ∧ m = .meltingFat then .augment 'n' :: usualCausative r
  else if r = "lA" ∧ m = .meltingFat then .augment 'l' :: usualCausative r
  else if r = "BI" ∧ m = .directFear then [.augment 'z']
  else if r = "sPAy" then [.substitute 'v']
  else if r = "Sad" ∧ m ≠ .motion then [.substitute 't']
  else if r = "ruh" then [.substitute 'p', .keep]
  else usualCausative r

theorem usual_single (r : String) : (usualCausative r).length = 1 := by
  unfold usualCausative
  split <;> rfl

/-- The only branching edits in this causative fragment are precisely
the two senses of optionality in 7.3.39 and 7.3.43. -/
theorem causative_options (r : String) (m : Sense) :
    (causative r m).length = 2 ↔
      r = "ruh" ∨ ((r = "lI" ∨ r = "lA") ∧ m = .meltingFat) := by
  constructor
  · intro h
    unfold causative at h
    repeat (any_goals split at h)
    all_goals simp [usual_single] at h
    · have hs : r = "lI" ∧ m = .meltingFat := by assumption
      exact .inr ⟨.inl hs.1, hs.2⟩
    · have hs : r = "lA" ∧ m = .meltingFat := by assumption
      exact .inr ⟨.inr hs.1, hs.2⟩
    · exact .inl (by assumption)
  · rintro (h | ⟨h | h, hm⟩)
    · subst r
      cases m <;> decide
    · subst r m
      decide
    · subst r m
      decide

def edits (r : String) (a : Affix) (m : Sense) : List Edit :=
  if a.cinOrMarkedKrt && r.toList.getLast? == some 'A' then [.augment 'y']
  else if r = "han" ∧ a.markedVerbal ∧ a ≠ .ciR ∧ a ≠ .Ral then [.substitute 't']
  else if a = .Ric then causative r m
  else [.keep]

/-- Intermediate spellings. For example, hAt precedes the separate h → gh
change. Likewise rup and ruh precede guṇa of u. Final-vowel vṛddhi and
the other operations needed for the full causative are outside the model. -/
def forms (r : String) (a : Affix) (m : Sense := .ordinary)
    (udatta : Bool := false) : List String :=
  (edits r a m).map fun e => String.mk (perform (base r a udatta) e)

theorem kta_control (r : String) (m : Sense) (u : Bool) :
    forms r .kta m u = [r] := by
  simp [forms, edits, base, Affix.markedVerbal, Affix.cinOrMarkedKrt, perform]

-- coverage: 7.3.32 | han_exceptions | The n of han changes to t with ṇic, ṇvul and ghañ, with ciṇ, ṇal and a nominal suffix excluded.
theorem han_exceptions :
    forms "han" .Ric = ["hAt"] ∧ forms "han" .Rvul = ["hAt"] ∧
    forms "han" .GaY = ["hAt"] ∧ forms "han" .ciR = ["hAn"] ∧
    forms "han" .Ral = ["hAn"] ∧ forms "han" .nominalAR = ["han"] := by
  decide

-- coverage: 7.3.33 | long_a_yuk | Any ā-final input receives a stem-final y with ciṇ or either sampled marked kṛt.
theorem long_a_yuk (r : String) (a : Affix) (m : Sense) (u : Bool)
    (hr : r.toList.getLast? = some 'A') (ha : a.cinOrMarkedKrt = true) :
    forms r a m u = [String.mk (base r a u ++ ['y'])] := by
  simp only [forms, edits, ha, hr]
  simp [perform]

theorem da_contrast :
    forms "dA" .ciR = ["dAy"] ∧ forms "dA" .Rvul = ["dAy"] ∧
    forms "dA" .Ral = ["dA"] ∧ forms "dA" .Ric = ["dAp"] := by
  decide

-- coverage: 7.3.34 | udatta_m | For the sampled ciṇ and kṛt environments an udātta m-final other than ācam preserves the upadhā.
theorem udatta_m (r : String) (a : Affix)
    (hr : r.toList.getLast? = some 'm') (hne : r ≠ "Acam")
    (ha : a.cinOrMarkedKrt = true) :
    base r a true = r.toList := by
  simp only [base, blocked, ha, hr]
  simp [hne]

theorem m_counterexamples :
    forms "Sam" .Rvul .ordinary true = ["Sam"] ∧
    forms "tam" .ciR .ordinary true = ["tam"] ∧
    forms "Acam" .Rvul .ordinary true = ["AcAm"] ∧
    forms "yam" .Rvul .ordinary false = ["yAm"] ∧
    forms "paW" .Rvul .ordinary true = ["pAW"] ∧
    forms "Sam" .Ral .ordinary true = ["SAm"] := by
  decide

-- coverage: 7.3.35 | jan_vadh | The jan and independent vadh stems retain short a before ciṇ and ṇvul, with perfect ṇal as control.
theorem jan_vadh :
    forms "jan" .ciR = ["jan"] ∧ forms "vaD" .ciR = ["vaD"] ∧
    forms "jan" .Rvul = ["jan"] ∧ forms "vaD" .Rvul = ["vaD"] ∧
    forms "jan" .Ral = ["jAn"] := by
  decide

-- coverage: 7.3.36 | puk_examples | Ṛ, hrī, vlī, rī and the ā-final examples receive p before ṇic prior to other grading.
theorem puk_examples :
    forms "f" .Ric = ["fp"] ∧ forms "hrI" .Ric = ["hrIp"] ∧
    forms "vlI" .Ric = ["vlIp"] ∧ forms "rI" .Ric = ["rIp"] ∧
    forms "dA" .Ric = ["dAp"] ∧ forms "DA" .Ric = ["DAp"] ∧
    forms "sTA" .Ric = ["sTAp"] ∧ forms "hrI" .kta = ["hrI"] := by
  decide

-- coverage: 7.3.37 | yuk_over_puk | Six selected ā stems use y in place of the default p before ṇic, including pā for drinking.
theorem yuk_over_puk :
    forms "SA" .Ric = ["SAy"] ∧ forms "CA" .Ric = ["CAy"] ∧
    forms "sA" .Ric = ["sAy"] ∧ forms "hvA" .Ric = ["hvAy"] ∧
    forms "vyA" .Ric = ["vyAy"] ∧ forms "pA" .Ric = ["pAy"] ∧
    forms "DA" .Ric = ["DAp"] := by
  decide

-- coverage: 7.3.38 | shaking_va | Shaking selects the j augment of vā before ṇic, with p outside that sense.
theorem shaking_va :
    forms "vA" .Ric .shaking = ["vAj"] ∧ forms "vA" .Ric = ["vAp"] ∧
    forms "vA" .ciR .shaking = ["vAy"] := by
  decide

-- coverage: 7.3.39 | melting_alternatives | In the fat-melting sense lī optionally adds n and lā may add l instead of p before ṇic.
theorem melting_alternatives :
    forms "lI" .Ric .meltingFat = ["lIn", "lI"] ∧
    forms "lA" .Ric .meltingFat = ["lAl", "lAp"] ∧
    forms "lI" .Ric = ["lI"] ∧ forms "lA" .Ric = ["lAp"] := by
  decide

-- coverage: 7.3.40 | immediate_fear | Only direct fear with the ī allomorph of bhī admits ṣ in this causative contrast.
theorem immediate_fear :
    forms "BI" .Ric .directFear = ["BIz"] ∧
    forms "BI" .Ric = ["BI"] ∧ forms "BA" .Ric .directFear = ["BAp"] := by
  decide

-- coverage: 7.3.41 | sphay_substitution | Ṇic replaces the final y of sphāy by v, preserving stem length.
theorem sphay_substitution :
    forms "sPAy" .Ric = ["sPAv"] ∧ forms "sPAy" .kta = ["sPAy"] ∧
    "sPAyv" ∉ forms "sPAy" .Ric := by
  decide

-- coverage: 7.3.42 | shad_motion | For śad before ṇic the motion reading retains d, all other represented readings have t.
theorem shad_motion (m : Sense) :
    forms "Sad" .Ric m = [if m = .motion then "SAd" else "SAt"] := by
  cases m <;> decide

-- coverage: 7.3.43 | ruh_choices | Before ṇic the final h of ruh may become p or remain h, with no p augmentation.
theorem ruh_choices :
    forms "ruh" .Ric = ["rup", "ruh"] ∧ "ruhp" ∉ forms "ruh" .Ric ∧
    forms "ruh" .kta = ["ruh"] := by
  decide

end Panini.Batch.B172
