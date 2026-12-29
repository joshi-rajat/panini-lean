import Std

/-!
# Stem operations at Aṣṭādhyāyī 7.2.102–118 and 7.3.1–3

The words are lists of SLP1 sounds. In particular E and O are each one
sound (ai, au), f is ṛ, F is ṝ, S is ś, z is ṣ and w is ṭ. The alphabet
here omits vocalic l, accents and pluta. The output is the **stem at the
operation in question**. Suffix selection, later vowel junctions, and
tripādī changes are external unless specifically implemented.

Readings and exemplars come from the Kāśikā on these rules, especially the
restriction through dvi, the blocking m in idam and the first-vowel
priority in jāgata. See also the Bālamanoramā on the feminine in 7.2.110,
the Nyāsa on the size of the replacement in 7.3.2 and the analysis of
asmai in R. Rajpopat, *In Pāṇini We Trust*, §2.7. For the v example
at 7.3.3 I use Vasu's svaśva → sauvaśva, retaining initial s.
* https://sa.wikisource.org/wiki/काशिका/सप्तमोऽध्यायः/द्वितीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.3.htm
* https://vedicreader.com/v/s/7.3.3
* https://api.repository.cam.ac.uk/server/api/core/bitstreams/4f4bd11c-da22-4baf-84c8-d4ed1ba19a4f/content
-/

namespace Panini.Batch.B170

abbrev Sounds := List Char

def vocalic (c : Char) : Bool := "aAiIuUfFeEoO".toList.contains c

inductive CaseName where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive NumName where
  | sg | du | pl
  deriving DecidableEq, Repr

structure Slot where
  cas : CaseName
  num : NumName
  deriving DecidableEq, Repr

def Slot.su (s : Slot) : Bool := s.cas == .nom && s.num == .sg

/-- Āp spans precisely the five rows from the instrumental onwards. -/
def Slot.ap (s : Slot) : Bool := s.cas != .nom && s.cas != .acc

/-- Initial segment at the point of testing, in the masculine pronoun
sample. The oblique substitutions (ina, smai, smāt, sya, smin, sām)
are supplied. For the direct cases the distinction relevant here is
just that none of these suffixes begins with t or h. -/
def Slot.initial (s : Slot) : Char :=
  match s.cas, s.num with
  | .nom, .sg => 's'
  | .nom, .du | .acc, .du => 'O'
  | .nom, .pl => 'I'
  | .acc, _ => 'a'
  | .ins, .sg => 'i'
  | .gen, .du | .loc, .du => 'o'
  | .ins, _ | .dat, .du | .dat, .pl | .abl, .du | .abl, .pl => 'B'
  | _, _ => 's'

inductive DentalBase where
  | tyad | tad | yad | etad | adas
  deriving DecidableEq, Repr

inductive Lexeme where
  | dental (d : DentalBase)
  | idam | dvi | bhavat
  deriving DecidableEq, Repr

def Lexeme.sounds : Lexeme → Sounds
  | .dental .tyad => "tyad".toList
  | .dental .tad => "tad".toList
  | .dental .yad => "yad".toList
  | .dental .etad => "etad".toList
  | .dental .adas => "adas".toList
  | .idam => "idam".toList
  | .dvi => "dvi".toList
  | .bhavat => "Bavat".toList

inductive Reading where
  | principal | name | subordinate
  deriving DecidableEq, Repr

/-- A replacement of the final sound in the displayed nonempty stems.
The only junctions evaluated here are a+a and a+au (6.1.97, 6.1.88). -/
def setFinal (w : Sounds) (c : Char) : Sounds :=
  let front := w.dropLast
  if front.getLast? == some 'a' && (c == 'a' || c == 'O') then
    front.dropLast ++ [c]
  else front ++ [c]

/-- A first pass. A zero ending here means luk, not merely an inaudible
ending that still conditions stem work. -/
def tyadBase (w : Lexeme) (r : Reading) (present : Bool) : Sounds :=
  if present && r == .principal && w != .bhavat then setFinal w.sounds 'a'
  else w.sounds

-- coverage: 7.2.102 | finalA_iff | The seven sampled tyad through dvi bases change exactly with a live ending and principal reading. Bhavat is excluded.
theorem finalA_iff (w : Lexeme) (r : Reading) (b : Bool) :
    tyadBase w r b ≠ w.sounds ↔ b = true ∧ r = .principal ∧ w ≠ .bhavat := by
  cases w with
  | dental d => cases d <;> cases r <;> cases b <;> decide
  | _ => cases r <;> cases b <;> decide

theorem finalA_examples :
    tyadBase (.dental .etad) .principal true = "eta".toList ∧
    tyadBase .dvi .principal true = "dva".toList ∧
    tyadBase .idam .principal false = "idam".toList := by decide

/-- The non-nominal suffixes in this sample have vibhakti status by
5.3.1. Their licensing is external. Ha is the Vedic example. -/
inductive KimEnding where
  | absent | nominal (s : Slot) | tasil | tral | ha | atLoc | da
  deriving DecidableEq, Repr

def KimEnding.onset : KimEnding → Option Char
  | .absent => none
  | .nominal s => some s.initial
  | .tasil | .tral => some 't'
  | .ha => some 'h'
  | .atLoc => some 'a'
  | .da => some 'd'

/-- The substitute kva is shown before final a deletion in 6.4.148. -/
def interrogative (e : KimEnding) : Sounds :=
  match e.onset with
  | none => "kim".toList
  | some c =>
    if e == .atLoc then "kva".toList
    else if c == 't' || c == 'h' then "ku".toList
    else "ka".toList

-- coverage: 7.2.103 | kim_nominal | Ka replaces kim across the present masculine nominal slots in this sample.
theorem kim_nominal (s : Slot) : interrogative (.nominal s) = "ka".toList := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.2.104 | ku_iff | On the given vibhakti sample only tasil, tral and ha select ku.
theorem ku_iff (e : KimEnding) :
    interrogative e = "ku".toList ↔ e = .tasil ∨ e = .tral ∨ e = .ha := by
  cases e with
  | nominal s => rw [kim_nominal]; simp
  | _ => decide

-- coverage: 7.2.105 | kva_iff | At selects kva by affix identity, distinguished from accusative am with the same initial vowel.
theorem kva_iff (e : KimEnding) :
    interrogative e = "kva".toList ↔ e = .atLoc := by
  cases e with
  | nominal s => rw [kim_nominal]; simp
  | _ => decide

theorem kim_controls :
    KimEnding.atLoc.onset = (KimEnding.nominal ⟨.acc, .sg⟩).onset ∧
    interrogative .absent = "kim".toList ∧ interrogative .da = "ka".toList := by
  decide

def sForDental (x : Char) : Char := if x == 't' || x == 'd' then 's' else x

def nonfinalS (w : Sounds) : Sounds := w.dropLast.map sForDental ++ w.getLast?.toList

theorem nonfinalS_preserves_last (xs : Sounds) (z : Char) :
    nonfinalS (xs ++ [z]) = xs.map sForDental ++ [z] := by
  simp [nonfinalS]

/-- Keep the original slot for the su test after lopa on adas.
The second projection records a retained ending, before later rules.
Etad here precedes ṣatva. Adas outside su precedes 8.2.80–81. -/
def dentalForm (d : DentalBase) (s : Slot) : Sounds × Option Slot :=
  let base := Lexeme.dental d
  let elide := s.su && d == .adas
  let w := if elide then setFinal base.sounds 'O' else tyadBase base .principal true
  (if s.su then nonfinalS w else w, if elide then none else some s)

-- coverage: 7.2.106 | dental_su | The su-conditioned operation changes nonfinal dental stops on four bases and preserves final stops.
theorem dental_su (s : Slot) :
    ((dentalForm .tad s).1 = "sa".toList ↔ s = ⟨.nom, .sg⟩) ∧
    (dentalForm .tyad ⟨.nom, .sg⟩).1 = "sya".toList ∧
    (dentalForm .etad ⟨.nom, .sg⟩).1 = "esa".toList ∧
    (dentalForm .adas ⟨.nom, .sg⟩).1 = "asO".toList ∧
    nonfinalS "tad".toList = "sad".toList := by
  refine ⟨?_, by decide⟩
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.2.107 | adas_au_lopa | Plain adas receives au and loses su together, retaining the condition for dental replacement.
theorem adas_au_lopa (s : Slot) :
    dentalForm .adas s =
      if s = ⟨.nom, .sg⟩ then ("asO".toList, none) else ("ada".toList, some s) := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

inductive Gender where
  | masc | fem | neut
  deriving DecidableEq, Repr

/-- Just before dental or initial replacement. A live su blocks the
a substitution by replacing the final m with m. -/
def idamFinal (s : Slot) : Sounds :=
  if s.su then setFinal Lexeme.idam.sounds 'm' else tyadBase .idam .principal true

/-- The neuter has su-luk. In the other genders su conditions the
substitution even though s will later disappear by 6.1.68. -/
def idamNom (g : Gender) : Sounds :=
  let base := idamFinal ⟨.nom, .sg⟩
  match g with
  | .masc => "ay".toList ++ base.drop 2
  | .fem => base.take 1 ++ ['y'] ++ base.drop 2
  | .neut => tyadBase .idam .principal false

/-- Input is the a-stem intermediate ida or idaka. The entire id is
deleted when a consonant-initial āp ending follows plain ida. -/
def idamNonSu (ap : Bool) (initial : Char) (base : Sounds) : Sounds :=
  if ap && !base.contains 'k' then
    if vocalic initial then "an".toList ++ base.drop 2 else base.drop 2
  else base.take 1 ++ ['m'] ++ base.drop 2

def idamMasc (s : Slot) : Sounds :=
  if s.su then idamNom .masc else idamNonSu s.ap s.initial (idamFinal s)

-- coverage: 7.2.108 | idam_block | A live nominative singular protects final m from the ordinary a step across the masculine slots.
theorem idam_block (s : Slot) :
    idamFinal s = (if s = ⟨.nom, .sg⟩ then "idam".toList else "ida".toList) ∧
    (idamFinal s ≠ tyadBase .idam .principal true ↔ s = ⟨.nom, .sg⟩) := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.2.109 | ima_iff | Masculine ima results precisely in the dual and plural nominative and all accusative slots.
theorem ima_iff (s : Slot) :
    idamMasc s = "ima".toList ↔
      (s.cas = .nom ∧ s.num ≠ .sg) ∨ s.cas = .acc := by
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.2.110 | iyam_iff | In this three-gender su sample the dental becomes y with i retained only in the feminine.
theorem iyam_iff (g : Gender) : idamNom g = "iyam".toList ↔ g = .fem := by
  cases g <;> decide

-- coverage: 7.2.111 | ayam_iff | Whole id becomes ay in masculine su, with feminine and neuter controls.
theorem ayam_iff (g : Gender) : idamNom g = "ayam".toList ↔ g = .masc := by
  cases g <;> decide

theorem neuter_luk : idamNom .neut = "idam".toList := by decide

def anSlot (s : Slot) : Prop :=
  s = ⟨.ins, .sg⟩ ∨ s = ⟨.gen, .du⟩ ∨ s = ⟨.loc, .du⟩

-- coverage: 7.2.112 | ana_iff | Plain masculine idam selects an exactly in instrumental singular and genitive or locative dual under the supplied onsets.
theorem ana_iff (s : Slot) : idamMasc s = "ana".toList ↔ anSlot s := by
  unfold anSlot
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

-- coverage: 7.2.113 | id_lopa_iff | The remaining twelve masculine oblique slots select deletion of the whole id before consonants.
theorem id_lopa_iff (s : Slot) :
    idamMasc s = "a".toList ↔ s.cas ≠ .nom ∧ s.cas ≠ .acc ∧ ¬anSlot s := by
  unfold anSlot
  obtain ⟨c, n⟩ := s
  cases c <;> cases n <;> decide

/-- Akac blocks both of the āp-specific alternatives for every onset. -/
theorem akac_control (x : Char) :
    idamNonSu true x (setFinal "idakam".toList 'a') = "imaka".toList := by
  rfl

/-- Using the unsubstituted vowel would incorrectly predict an-. -/
theorem dative_order :
    idamMasc ⟨.dat, .sg⟩ ++ "smE".toList = "asmE".toList ∧
    idamNonSu true 'e' "ida".toList = "ana".toList := by decide

/-! ## Vṛddhi targets

The remaining rules act on lists of arbitrary length. Inputs have already
been analysed for it markers (including any transferred marker status).
No guṇa fallback or other competing rules are run. The ṛ case includes
the following r (1.1.51). -/

def grade (c : Char) : Sounds :=
  match c with
  | 'a' | 'A' => ['A']
  | 'i' | 'I' | 'e' | 'E' => ['E']
  | 'u' | 'U' | 'o' | 'O' => ['O']
  | 'f' | 'F' => ['A', 'r']
  | _ => [c]

/-- Single final vowel or short penultimate a before a consonant.
A cluster of two final consonants is not a qualifying environment. -/
def atRight (w : Sounds) : Sounds :=
  match w.reverse with
  | [] => []
  | c :: rest =>
    if vocalic c then rest.reverse ++ grade c
    else match rest with
      | 'a' :: front => front.reverse ++ ['A', c]
      | _ => w

/-- Separate the initial consonants from the vowel and its continuation. -/
def splitFirst : Sounds → Sounds × Sounds
  | [] => ([], [])
  | c :: w =>
    if vocalic c then ([], c :: w)
    else
      let r := splitFirst w
      (c :: r.1, r.2)

def Onset (xs : Sounds) : Prop := ∀ c ∈ xs, vocalic c = false

theorem splitFirst_spec (xs : Sounds) (v : Char) (ys : Sounds)
    (hx : Onset xs) (hv : vocalic v = true) :
    splitFirst (xs ++ v :: ys) = (xs, v :: ys) := by
  induction xs with
  | nil => simp [splitFirst, hv]
  | cons c cs ih =>
    have h := hx c (by simp)
    have hcs : Onset cs := fun x hmem => hx x (List.mem_cons_of_mem _ hmem)
    simp [splitFirst, h, ih hcs]

/-- The flag reports a pada boundary immediately before the targeted
first vowel. A preceding y or v can then trigger augmentation instead.
Other boundary configurations and internal compound targets are outside
this analysis. -/
def atLeft (padaBoundary : Bool) (f : Char → Sounds) (w : Sounds) : Sounds :=
  let (pre, rest) := splitFirst w
  match rest with
  | [] => w
  | c :: tail =>
    match (if padaBoundary then pre.getLast? else none) with
    | some 'y' => pre.dropLast ++ ['E', 'y', c] ++ tail
    | some 'v' => pre.dropLast ++ ['O', 'v', c] ++ tail
    | _ => pre ++ f c ++ tail

theorem atLeft_spec (xs : Sounds) (v : Char) (ys : Sounds) (f : Char → Sounds)
    (hx : Onset xs) (hv : vocalic v = true) :
    atLeft false f (xs ++ v :: ys) = xs ++ f v ++ ys := by
  simp [atLeft, splitFirst_spec xs v ys hx hv]

/-- Exact uncombined bases, using citation dityavāṭ for the operation
on its first vowel. The subsequent weak form of the final member in
dātyauham is outside this model. -/
def takesLongA (w : Sounds) : Bool :=
  ["devikA", "SiMSapA", "dityavAw", "dIrGasatra", "Sreyas"].contains (String.mk w)

/-- Use the single-t mitrayu of the commentary. No other ya or yu
ending triggers this operation. -/
def takesIya (w : Sounds) : Bool :=
  ["kekaya", "mitrayu", "pralaya"].contains (String.mk w)

def secondary (padaBoundary : Bool) (w : Sounds) : Sounds :=
  let f := if takesLongA w then (fun _ : Char => ['A']) else grade
  let v := atLeft padaBoundary f w
  if takesIya w then v.dropLast.dropLast ++ "iya".toList else v

inductive Marker where
  | nyit | nit | kit | plain
  deriving DecidableEq, Repr

def Marker.isNasal : Marker → Bool
  | .nyit | .nit => true
  | _ => false

/-- The special root branch is limited to direct, unblocked dental
suffixes such as tumun, tavya and tṛc in the mṛj examples.
Ordinary here excludes taddhitas and the special mṛj context. -/
inductive Attachment where
  | dentalRoot
  | ordinary (m : Marker)
  | taddhita (m : Marker) (padaBoundary : Bool)
  deriving DecidableEq, Repr

def strengthen (a : Attachment) (w : Sounds) : Sounds :=
  match a with
  | .dentalRoot => if w == "mfj".toList then atLeft false grade w else w
  | .ordinary m => if m.isNasal then atRight w else w
  | .taddhita m b => if m.isNasal || m == .kit then secondary b w else w

-- coverage: 7.2.114 | mrj_root | Direct dental root suffixes give intermediate mārj, with non-root and different-root controls.
theorem mrj_root :
    strengthen .dentalRoot "mfj".toList = "mArj".toList ∧
    strengthen (.ordinary .plain) "mfj".toList = "mfj".toList ∧
    strengthen .dentalRoot "sfj".toList = "sfj".toList ∧
    strengthen (.ordinary .plain) "kaMsaparimfj".toList = "kaMsaparimfj".toList := by
  decide

theorem only_mrj_in_dental_branch (w : Sounds) :
    strengthen .dentalRoot w ≠ w ↔ w = "mfj".toList := by
  by_cases h : w = "mfj".toList
  · subst w
    decide
  · change w ≠ ['m', 'f', 'j'] at h
    simp [strengthen, h]

-- coverage: 7.2.115 | marked_final | Any final vowel of the sample alphabet undergoes vrddhi before ordinary nyit or nit affixes.
theorem marked_final (xs : Sounds) (v : Char) (m : Marker)
    (hm : m = .nyit ∨ m = .nit) (hv : vocalic v = true) :
    strengthen (.ordinary m) (xs ++ [v]) = xs ++ grade v := by
  rcases hm with h | h <;> subst m <;>
    simp [strengthen, Marker.isNasal, atRight, hv]

-- coverage: 7.2.116 | marked_penultimate | A short a just before the last consonant becomes long with either ordinary nasal marker.
theorem marked_penultimate (xs : Sounds) (c : Char) (m : Marker)
    (hm : m = .nyit ∨ m = .nit) (hc : vocalic c = false) :
    strengthen (.ordinary m) (xs ++ ['a', c]) = xs ++ ['A', c] := by
  rcases hm with h | h <;> subst m <;>
    simp [strengthen, Marker.isNasal, atRight, hc]

theorem right_edge_controls :
    strengthen (.ordinary .nit) "saKi".toList = "saKE".toList ∧
    strengthen (.ordinary .nyit) "kf".toList = "kAr".toList ∧
    strengthen (.ordinary .nit) "pac".toList = "pAc".toList ∧
    strengthen (.ordinary .nit) "Bid".toList = "Bid".toList ∧
    strengthen (.ordinary .nit) "takz".toList = "takz".toList := by
  decide

-- coverage: 7.2.117 | marked_initial | For ordinary unlisted taddhita bases without an intervening boundary, only the first vowel receives vrddhi.
theorem marked_initial (xs : Sounds) (v : Char) (ys : Sounds) (m : Marker)
    (hm : m = .nyit ∨ m = .nit)
    (hx : Onset xs) (hv : vocalic v = true)
    (ha : takesLongA (xs ++ v :: ys) = false)
    (hi : takesIya (xs ++ v :: ys) = false) :
    strengthen (.taddhita m false) (xs ++ v :: ys) = xs ++ grade v ++ ys := by
  rcases hm with h | h <;> subst m <;>
    simp [strengthen, Marker.isNasal, secondary, ha, hi, atLeft_spec xs v ys grade hx hv]

/-- The middle two cases exhibit a conflict with the final-vowel and
penultimate-a operations, respectively. -/
theorem site_priority :
    strengthen (.taddhita .nyit false) "garga".toList = "gArga".toList ∧
    strengthen (.taddhita .nit false) "upagu".toList = "Opagu".toList ∧
    strengthen (.taddhita .nit false) "jagat".toList = "jAgat".toList ∧
    strengthen (.ordinary .nit) "jagat".toList = "jagAt".toList := by
  decide

-- coverage: 7.2.118 | kit_scope | A kit taddhita has the same strengthening as nit across this model while ordinary kit does not strengthen.
theorem kit_scope (w : Sounds) (b : Bool) :
    strengthen (.taddhita .kit b) w = strengthen (.taddhita .nit b) w ∧
    strengthen (.ordinary .kit) w = w ∧
    strengthen (.taddhita .plain b) w = w ∧
    strengthen (.taddhita .kit false) "naqa".toList = "nAqa".toList := by
  exact ⟨rfl, rfl, rfl, by decide⟩

theorem secondary_active (m : Marker) (hm : m ≠ .plain) (b : Bool) (w : Sounds) :
    strengthen (.taddhita m b) w = secondary b w := by
  cases m <;> first | contradiction | rfl

-- coverage: 7.3.1 | devikadi_override | For each of five citation forms a marked taddhita forces initial long a instead of ordinary ai.
theorem devikadi_override (m : Marker) (hm : m ≠ .plain) :
    strengthen (.taddhita m false) "devikA".toList = "dAvikA".toList ∧
    strengthen (.taddhita m false) "SiMSapA".toList = "SAMSapA".toList ∧
    strengthen (.taddhita m false) "dityavAw".toList = "dAtyavAw".toList ∧
    strengthen (.taddhita m false) "dIrGasatra".toList = "dArGasatra".toList ∧
    strengthen (.taddhita m false) "Sreyas".toList = "SrAyas".toList ∧
    atLeft false grade "devikA".toList = "dEvikA".toList := by
  simp only [secondary_active m hm]
  decide

/-- Raw iya precedes a+i → e. The examples include both terminal ya and
terminal yu, with an unlisted ya-final control. -/
-- coverage: 7.3.2 | iya_replacement | Three listed stems receive iya for the final y-initial portion alongside the initial grade change.
theorem iya_replacement (m : Marker) (hm : m ≠ .plain) :
    strengthen (.taddhita m false) "kekaya".toList = "kEkaiya".toList ∧
    strengthen (.taddhita m false) "mitrayu".toList = "mEtraiya".toList ∧
    strengthen (.taddhita m false) "pralaya".toList = "prAlaiya".toList ∧
    strengthen (.taddhita m false) "malaya".toList = "mAlaya".toList := by
  simp only [secondary_active m hm]
  decide

theorem onset_snoc {xs : Sounds} {c : Char} (hx : Onset xs) (hc : vocalic c = false) :
    Onset (xs ++ [c]) := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact hx x h
  · rw [List.mem_singleton.mp h]
    exact hc

-- coverage: 7.3.3 | boundary_augments | At a supplied pada edge before the first vowel, ai before y or au before v preserves the following vowel and rest.
theorem boundary_augments (xs : Sounds) (c : Char) (ys : Sounds)
    (hx : Onset xs) (hc : vocalic c = true) :
    atLeft true grade ((xs ++ ['y']) ++ c :: ys) = xs ++ ['E', 'y', c] ++ ys ∧
    atLeft true grade ((xs ++ ['v']) ++ c :: ys) = xs ++ ['O', 'v', c] ++ ys := by
  have hy : Onset (xs ++ ['y']) := onset_snoc hx (by decide)
  have hv : Onset (xs ++ ['v']) := onset_snoc hx (by decide)
  constructor
  · unfold atLeft
    rw [splitFirst_spec _ _ _ hy hc]
    simp
  · unfold atLeft
    rw [splitFirst_spec _ _ _ hv hc]
    simp

/-- The phonological condition alone is insufficient. A stem-initial y
without a preceding pada, or y after an earlier vowel, receives no
augment. The v example has supplied su + aśva → svaśva. -/
theorem boundary_controls :
    strengthen (.taddhita .nit true) "vyasana".toList = "vEyasana".toList ∧
    strengthen (.taddhita .nit true) "vyAkaraRa".toList = "vEyAkaraRa".toList ∧
    strengthen (.taddhita .nit true) "svaSva".toList = "sOvaSva".toList ∧
    strengthen (.taddhita .kit false) "yazwi".toList = "yAzwi".toList ∧
    strengthen (.taddhita .nyit false) "daDyaSva".toList = "dADyaSva".toList ∧
    strengthen (.taddhita .plain true) "vyasana".toList = "vyasana".toList := by
  decide

end Panini.Batch.B170
