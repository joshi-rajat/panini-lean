import Std

/-!
# Root substitutions and saṃprasāraṇa in 6.1.21–40

Source text and continuations follow the pinned ashtadhyayi-com data.
The interpretive reference is the Kāśikā on 6.1, especially the contrasts
with and without a preverb and the distinction between 6.1.30 and 6.1.32.

* https://ashtadhyayi.com/kashika/22
* https://ashtadhyayi.com/sutraani/6/1/22
* https://ashtadhyayi.com/sutraani/6/1/28
* https://ashtadhyayi.com/sutraani/6/1/31

Inputs have been segmented and the roots, markers, meanings and affixes
identified. Strings use IAST. Outputs are intermediate root shapes local
to these rules, unless marked otherwise. An unchanged root means this
pass does nothing. Other rules, e.g. independent triggers of vocalization,
vowel lengthening, niṣṭhā consonant changes, and ordinary reduplicant
simplification are outside the calculation. Lists of alternatives have
the unchanged option first when both are licensed.
-/
namespace Panini.Batch.B124

/-! ## A single cluster before a vowel

Use 1.1.45 for the correspondences and include the coalescence of 6.1.108.
The cluster consists of contiguous, eligible glides. Process the right
end first. A successful conversion to its right blocks the next glide.
See Kāśikā on 6.1.37 for vyadh, vyac, and vyeñ.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.45.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.108/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.37.htm
-/

inductive Glide where
  | y | v | r | l
  deriving DecidableEq, Repr

def Glide.sound : Glide → String
  | .y => "y" | .v => "v" | .r => "r" | .l => "l"

def Glide.ik : Glide → String
  | .y => "i" | .v => "u" | .r => "ṛ" | .l => "ḷ"

def reduceCluster : List Glide → Option String
  | [] => none
  | g :: gs =>
    match reduceCluster gs with
    | none => some g.ik
    | some s => some (g.sound ++ s)

def vocalize (onset : String) (gs : List Glide) (vowel coda : String) : String :=
  onset ++ (reduceCluster gs).getD vowel ++ coda

def spell : List Glide → String
  | [] => ""
  | g :: gs => g.sound ++ spell gs

-- coverage: 6.1.37 | cluster_final | Only the rightmost of contiguous eligible glides vocalizes before a vowel.
theorem cluster_final (prior : List Glide) (last : Glide) :
    reduceCluster (prior ++ [last]) =
      some (spell prior ++ last.ik) := by
  induction prior with
  | nil => simp [reduceCluster, spell]
  | cons g gs ih =>
    simp only [List.cons_append, reduceCluster, ih, spell, String.append_assoc]

theorem vy_examples :
    vocalize "" [.v, .y] "a" "dh" = "vidh" ∧
    vocalize "" [.v, .y] "a" "c" = "vic" ∧
    vocalize "" [.v, .y] "e" "" = "vi" ∧
    vocalize "" [.v, .y] "e" "" ≠ "ui" := by decide

/-! ## Morphological environments

Only the first affix is inspected except for an explicit two-affix
test. The affix list is ordered outwards from the root. In this model
niṣṭhā comprises kta and ktavatU (1.1.26).
-/

inductive Affix where
  | kta | ktavat | ktin | lit | yang | ni | san | cang | other
  deriving DecidableEq, Repr

def nistha : Affix → Bool
  | .kta | .ktavat => true
  | _ => false

def litYang : Affix → Bool
  | .lit | .yang => true
  | _ => false

inductive Preverb where
  | pra | sam | prati | abhi | ava | ang
  deriving DecidableEq, Repr

def sphay (a : Affix) : String :=
  if nistha a then "sphī" else "sphāy"

-- coverage: 6.1.22 | sphay_iff | Whole-root sphī for both niṣṭhā affixes, excluding ktin and the other represented affixes.
theorem sphay_iff (a : Affix) :
    sphay a = "sphī" ↔ a = .kta ∨ a = .ktavat := by
  cases a <;> decide

/-- The two roots have already converged to styā. The preverb sequence
is given in word order, on the pra-initial reading of the Kāśikā.
This permits pra-sam-styā and distinguishes sam-styā.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.23.htm -/
def stya (ps : List Preverb) (a : Affix) : String :=
  if nistha a && ps.head? == some .pra then vocalize "st" [.y] "ā" ""
  else "styā"

-- coverage: 6.1.23 | stya_pra | Vocalization of styā with initial pra even across sam, tested against bare sam.
theorem stya_pra (ps : List Preverb) (a : Affix) (h : nistha a = true) :
    stya (.pra :: ps) a = "sti" ∧ stya [.sam] a = "styā" ∧
    stya (.pra :: ps) .ktin = "styā" := by
  unfold stya
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

inductive Sense where
  | solidification | touch | other
  deriving DecidableEq, Repr

/-- At most one preverb. In 6.1.26 the option holds even in the two
senses of 6.1.24 (ubhayatra-vibhāṣā). See also
https://avg-sanskrit.org/sutras/6-1-24.html and
https://ashtadhyayi.github.io/suutra/6.1/6.1.25/ -/
def shya (p : Option Preverb) (s : Sense) (a : Affix) : List String :=
  let reduced := vocalize "ś" [.y] "ā" ""
  if !nistha a then ["śyā"]
  else if p == some .abhi || p == some .ava then ["śyā", reduced]
  else if p == some .prati || s == .solidification || s == .touch then [reduced]
  else ["śyā"]

-- coverage: 6.1.24 | shya_bare | Unprefixed śyā yields only śi precisely in either specified sense with niṣṭhā.
theorem shya_bare (s : Sense) (a : Affix) :
    shya none s a = ["śi"] ↔
      (s = .solidification ∨ s = .touch) ∧ (a = .kta ∨ a = .ktavat) := by
  cases s <;> cases a <;> decide

-- coverage: 6.1.25 | shya_prati | Single prati extends obligatory vocalization to other senses under niṣṭhā.
theorem shya_prati (s : Sense) (a : Affix) (h : nistha a = true) :
    shya (some .prati) s a = ["śi"] ∧ shya none .other a = ["śyā"] := by
  unfold shya
  rw [h]
  exact ⟨rfl, rfl⟩

-- coverage: 6.1.26 | shya_option | Among single preverbs abhi and ava alone allow both choices in every sense under niṣṭhā.
theorem shya_option (p : Option Preverb) (s : Sense) (a : Affix) :
    shya p s a = ["śyā", "śi"] ↔
      nistha a = true ∧ (p = some .abhi ∨ p = some .ava) := by
  unfold shya
  cases nistha a
  · simp
  · cases p with
    | none => cases s <;> decide
    | some v => cases v <;> cases s <;> decide

/-! The Kāśikā construes the apparent options of 6.1.27 and 6.1.28
as conditioned alternatives. The next two computations implement that
reading only. For 6.1.27 compare the contrasting examples of milk and
gruel and the double causative. For 6.1.28 use the exception for āṅ
in connection with andhu and ūdhas.

* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.27/
* https://ashtadhyayi.github.io/sutra-details/?sutra=6.1.28
-/

inductive Food where
  | milk | oblation | gruel
  deriving DecidableEq, Repr

/-- śrā in the cooking sense. Return only the special kta stem,
leaving the derivation of all regular alternatives to other rules. -/
def cooked (food : Food) (causatives : Nat) (a : Affix) : Option String :=
  if a == .kta && food != .gruel && causatives < 2 then
    some (vocalize "ś" [.r] "ā" "" ++ "ta")
  else none

-- coverage: 6.1.27 | cooked_iff | Special śṛta for milk and oblation with kta, excluding gruel and a second causative.
theorem cooked_iff (food : Food) (n : Nat) (a : Affix) :
    cooked food n a = some "śṛta" ↔
      a = .kta ∧ (food = .milk ∨ food = .oblation) ∧ n ≤ 1 := by
  have hn : n < 2 ↔ n ≤ 1 := by omega
  cases food <;> simp [cooked, hn, vocalize, reduceCluster, Glide.ik]

inductive Referent where
  | well | udder | other
  deriving DecidableEq, Repr

def pyay (p : Option Preverb) (r : Referent) (a : Affix) : String :=
  if litYang a then "pī"
  else if nistha a && (p.isNone || (p == some .ang && r != .other)) then "pī"
  else "pyāy"

-- coverage: 6.1.28 | pyay_nistha | For niṣṭhā, pī on bare pyāy and the āṅ exception for a well or udder.
theorem pyay_nistha (p : Option Preverb) (r : Referent) (a : Affix)
    (h : nistha a = true) :
    pyay p r a = "pī" ↔
      p = none ∨ (p = some .ang ∧ (r = .well ∨ r = .udder)) := by
  have hl : litYang a = false := by cases a <;> first | rfl | contradiction
  unfold pyay
  rw [hl, h]
  cases p with
  | none => cases r <;> decide
  | some v => cases v <;> cases r <;> decide

-- coverage: 6.1.29 | pyay_lit_yang | Liṭ and yaṅ both impose pī without the niṣṭhā restrictions on preverb and referent.
theorem pyay_lit_yang (p : Option Preverb) (r : Referent) :
    pyay p r .lit = "pī" ∧ pyay p r .yang = "pī" ∧
    pyay (some .pra) .other .kta = "pyāy" := ⟨rfl, rfl, rfl⟩

/-! ## Bases for reduplication

For śvi, the Kāśikā on 6.1.30 explicitly excludes independent
vocalization of the reduplicant when the root is left unchanged.
The change to hve takes place before doubling. In 6.1.32 the repeated
word saṃprasāraṇa stops the inheritance of optionality from 6.1.31.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.30.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.32.htm
  (the page covers 6.1.32 and 6.1.33)
-/

def niSanCang : List Affix → Bool
  | .ni :: .san :: _ | .ni :: .cang :: _ => true
  | _ => false

def shvi (a : Affix) (rest : List Affix) : List String :=
  if litYang a || niSanCang (a :: rest)
  then ["śvi", vocalize "ś" [.v] "i" ""]
  else ["śvi"]

def hve (a : Affix) (rest : List Affix) : String :=
  if litYang a || a == .san || niSanCang (a :: rest)
  then vocalize "h" [.v] "e" ""
  else "hve"

/-- Model the two raw copies before their subsequent independent changes. -/
def copies (s : String) : String × String := (s, s)

-- coverage: 6.1.30 | shvi_joint | Liṭ and yaṅ allow both śvi and śu before doubling, never a mixed pair of raw copies.
theorem shvi_joint (rest : List Affix) :
    (shvi .lit rest).map copies = [("śvi", "śvi"), ("śu", "śu")] ∧
    ("śu", "śvi") ∉ (shvi .lit rest).map copies ∧
    shvi .yang rest = ["śvi", "śu"] := by
  change _ ∧ ("śu", "śvi") ∉ [("śvi", "śvi"), ("śu", "śu")] ∧ _
  exact ⟨rfl, by decide, rfl⟩

-- coverage: 6.1.31 | shvi_after_ni | Following ṇi the śu option requires san or caṅ immediately next.
theorem shvi_after_ni (rest : List Affix) :
    "śu" ∈ shvi .ni rest ↔ rest.head? = some .san ∨ rest.head? = some .cang := by
  cases rest with
  | nil => decide
  | cons f fs =>
    cases f <;> simp [shvi, litYang, niSanCang, vocalize, reduceCluster, Glide.ik]

-- coverage: 6.1.32 | hve_after_ni | The two ṇi sequences obligatorily select hu and diverge from the optional behavior of śvi.
theorem hve_after_ni (rest : List Affix) :
    hve .ni (.san :: rest) = "hu" ∧ hve .ni (.cang :: rest) = "hu" ∧
    shvi .ni (.san :: rest) = ["śvi", "śu"] ∧
    shvi .ni (.cang :: rest) = ["śvi", "śu"] ∧
    hve .ni (.other :: .san :: rest) = "hve" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.33 | hve_before_doubling | Direct liṭ, yaṅ and san take hu as input to both copies, with an intervening nontrigger excluded.
theorem hve_before_doubling (rest : List Affix) :
    copies (hve .lit rest) = ("hu", "hu") ∧
    copies (hve .yang rest) = ("hu", "hu") ∧
    copies (hve .san rest) = ("hu", "hu") ∧
    hve .other (.san :: rest) = "hve" := by
  cases rest <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Vedic evidence and the two occurrences of cāyaḥ kī

Bahulam is represented here by specific contexts from the Kāśikā.
This small sample does not predict which choices are possible throughout
the Veda. In particular it does not turn every Vedic input into free
variation. The present of hve is restricted to the two cited first-person
singular environments. For cāy compare the perfect in us with nicāyya.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.21.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.34.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.36.htm
-/

inductive Register where
  | classical | vedic
  deriving DecidableEq, Repr

/-- For the first-person singular present of hve, śap deletion is an
input. Return the root before further operations such as uvaṅ in huve.
Unsupported combinations of voice and śap are left unclassified. -/
def vedicCall (middle retainsShap : Bool) : Option String :=
  if middle && !retainsShap then some (vocalize "h" [.v] "e" "")
  else if !middle && retainsShap then some "hve"
  else none

-- coverage: 6.1.34 | vedic_call_contrast | Vocalized root in Vedic huve and unchanged root in hvayāmi, restricted to cited present environments.
theorem vedic_call_contrast :
    vedicCall true false = some "hu" ∧ vedicCall false true = some "hve" ∧
    vedicCall true true = none := by decide

/-- The ending flag distinguishes the perfect plural in us. The two
other contexts tested here are yaṅ and the -ya of nicāyya. -/
def cay (r : Register) (a : Affix) (usEnding : Bool) : String :=
  if a == .yang || (r == .vedic && a == .lit && usEnding) then "kī"
  else "cāy"

-- coverage: 6.1.21 | cay_intensive | Cāy gives kī unconditionally before yaṅ, unlike a non-Vedic perfect.
theorem cay_intensive (r : Register) :
    cay r .yang false = "kī" ∧ cay .classical .lit true = "cāy" := by
  cases r <;> decide

-- coverage: 6.1.35 | cay_vedic | In the Vedic examples the liṭ us context admits kī where the -ya of nicāyya retains cāy.
theorem cay_vedic (r : Register) :
    (cay r .lit true = "kī" ↔ r = .vedic) ∧
    cay .vedic .other false = "cāy" := by
  cases r <;> decide

/-- One nipātana from 6.1.36. The third-person singular perfect base
tyāja is supplied after grading and inflection. The ordinary simplified
copy is ta. The Vedic variant vocalizes the y of the copy only. -/
def tyajPerfect (r : Register) (graded : String) : String :=
  let abhyasa := if r == .vedic then vocalize "t" [.y] "a" "" else "ta"
  abhyasa ++ graded

-- coverage: 6.1.36 | tyaj_copy_only | Vedic tityāja versus classical tatyāja with the graded base kept intact.
theorem tyaj_copy_only (graded : String) :
    tyajPerfect .vedic graded = "ti" ++ graded ∧
    tyajPerfect .classical graded = "ta" ++ graded ∧
    tyajPerfect .vedic "tyāja" = "tityāja" ∧
    tyajPerfect .classical "tyāja" = "tatyāja" := ⟨rfl, rfl, rfl, rfl⟩

/-! ## The perfect of veñ and its substitute vay

The input specifies which branch of 2.4.41 is being used. Following
the Kāśikā and Nyāsa, the general triggers under consideration are
6.1.15–17. Test both members of the reduplication before later grading
or deletion. The list of candidate glides in vay is a list of sites
in v-a-y, **not** a consonant cluster. The ban on vocalizing y and the
option to replace y by v are separate operations.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.38.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.40.htm
-/

inductive Weave where
  | vay | ven
  deriving DecidableEq, Repr

inductive Member where
  | copy | root
  deriving DecidableEq, Repr

inductive PerfectEnding where
  | nal | thal | atus | us
  deriving DecidableEq, Repr

def PerfectEnding.kit : PerfectEnding → Bool
  | .atus | .us => true
  | .nal | .thal => false

/-- General perfect triggers before the prohibitions. -/
def candidates (w : Weave) (m : Member) (e : PerfectEnding) : List Glide :=
  if m == .copy || e.kit then
    match w with
    | .vay => [.v, .y]
    | .ven => [.v]
  else []

def permitted (w : Weave) (m : Member) (e : PerfectEnding) : List Glide :=
  (candidates w m e).filter fun g => !(w == .ven || g == .y)

/-- Initial consonant and vowel of the specified member at this stage.
Any final y of the copy is left out in anticipation of its simplification.
The final glide of the root is handled separately. -/
def weaveHead (w : Weave) (m : Member) (e : PerfectEnding) : String :=
  let ac := if w == .ven then "e" else "a"
  if (permitted w m e).contains .v then vocalize "" [.v] ac ""
  else "v" ++ ac

-- coverage: 6.1.38 | vay_sites | Perfect vay excludes y but permits v in the copy and, with kit, in the root.
theorem vay_sites (m : Member) (e : PerfectEnding) :
    .y ∉ permitted .vay m e ∧
    (.v ∈ permitted .vay m e ↔ m = .copy ∨ e.kit = true) ∧
    weaveHead .vay .copy e = "u" := by
  cases m <;> cases e <;> decide

/-- Join the two initial portions, merging u + u. Return the cores
before grading or endings. Only a kit ending can vary the last glide. -/
def vayCores (e : PerfectEnding) : List String :=
  let left := weaveHead .vay .copy e
  let right := weaveHead .vay .root e
  let body := if left == "u" && right == "u" then "ū" else left ++ right
  let glides : List Glide := if e.kit then [.y, .v] else [.y]
  glides.map fun g => body ++ g.sound

-- coverage: 6.1.39 | vay_alternation | Optional final v in the kit perfect cores for atus and us, absent with ṇal and thal.
theorem vay_alternation (e : PerfectEnding) :
    (vayCores e = ["ūy", "ūv"] ↔ e.kit = true) ∧
    (vayCores e = ["uvay"] ↔ e.kit = false) := by
  cases e <;> decide

theorem vay_dual_and_plural :
    (vayCores .atus).map (· ++ "atuḥ") = ["ūyatuḥ", "ūvatuḥ"] ∧
    (vayCores .us).map (· ++ "uḥ") = ["ūyuḥ", "ūvuḥ"] := by decide

-- coverage: 6.1.40 | ven_both | Unreplaced veñ blocks both copy and root vocalization even where the earlier rules supplied a candidate.
theorem ven_both (m : Member) (e : PerfectEnding) :
    (candidates .ven m e = [.v] ↔ m = .copy ∨ e.kit = true) ∧
    permitted .ven m e = [] ∧ weaveHead .ven m e = "ve" ∧
    weaveHead .ven .copy e ≠ weaveHead .vay .copy e := by
  cases m <;> cases e <;> decide

end Panini.Batch.B124
