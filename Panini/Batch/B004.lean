import Std

/-!
# Boundary checks at the end of 1.1 and the first five atideśas of 1.2

The sūtrapāṭha is the project's pinned data, entries 61–80.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The inputs to these small independent checks are already segmented. Words are
lists of valid unaccented SLP1 sounds, one character per sound, including
aspirates and diphthongs. The separate vowel experiment explicitly represents
pitch, nasality and length. No parsing or general ordering of rules is assumed.
Each reference below is to the Kāśikā on the indicated sūtra unless noted.
-/

namespace Panini.Batch.B004

abbrev Form := List Char

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

/-!
### Reading the right edge

The Nyāsa on 1.2.5 applies tadantavidhi to saṃyoga. An internal cluster
therefore does not by itself exclude kit, and a vowel-final root is admitted.
We cross-check the two-sound test against a scan from the last vowel.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.64.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.65.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.72.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
-/

def scanTi : Form → Option Form
  | [] => none
  | c :: cs => if vowel c then some [c] else (scanTi cs).map (c :: ·)

def ti (w : Form) : Option Form := (scanTi w.reverse).map List.reverse

def penult (w : Form) : Option Char := w.reverse[1]?

def finalCluster (w : Form) : Bool :=
  w.getLast?.any (fun c => !vowel c) && (penult w).any (fun c => !vowel c)

theorem scanTi_nonempty {w t : Form} (h : scanTi w = some t) : 0 < t.length := by
  cases w with
  | nil => contradiction
  | cons c cs =>
    cases hv : vowel c <;> cases hs : scanTi cs <;>
      simp [scanTi, hv, hs] at h <;> subst t <;> simp

theorem scanTi_coda (pre : Form) (v : Char) (hv : vowel v = true)
    (cs : Form) (hc : ∀ c ∈ cs, vowel c = false) :
    scanTi (cs ++ v :: pre) = some (cs ++ [v]) := by
  induction cs with
  | nil => simp [scanTi, hv]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    simp [scanTi, hc.1, ih hc.2]

-- coverage: 1.1.64 | ti_final_cluster | The ṭi includes a full consonant coda and detects a final cluster by length.
theorem ti_final_cluster {w t : Form} (h : ti w = some t) :
    finalCluster w = true ↔ 2 < t.length := by
  unfold ti at h
  unfold finalCluster penult
  rw [← List.head?_reverse]
  generalize w.reverse = r at h ⊢
  match r with
  | [] => contradiction
  | [c] =>
    cases hc : vowel c <;> simp [scanTi, hc] at h <;> subst t <;> simp
  | c :: d :: cs =>
    cases hc : vowel c
    · cases hd : vowel d
      · cases hs : scanTi cs with
        | none => simp [scanTi, hc, hd, hs] at h
        | some z =>
          have hn := scanTi_nonempty hs
          simp [scanTi, hc, hd, hs] at h
          subst t
          simp [hc, hd, hn]
      · simp [scanTi, hc, hd] at h
        subst t
        simp [hc, hd]
    · simp [scanTi, hc] at h
      subst t
      simp [hc]

/-- Exactly one consonant follows the last vowel. The two independently
computed positions agree even when the preceding string contains other vowels. -/
-- coverage: 1.1.65 | penult_starts_ti | The penultimate vowel starts ṭi before one consonant, including aspirates.
theorem penult_starts_ti (pre : Form) (v c : Char)
    (hv : vowel v = true) (hc : vowel c = false) :
    penult (pre ++ [v, c]) = some v ∧ ti (pre ++ [v, c]) = some [v, c] := by
  simp [penult, ti, List.reverse_cons, scanTi, hv, hc]

-- coverage: 1.1.72 | cluster_only_at_end | A saṃyoga qualifier in 1.2.5 checks the final pair regardless of earlier clusters.
theorem cluster_only_at_end (pre : Form) (x y : Char) :
    finalCluster (pre ++ [x, y]) = true ↔ vowel x = false ∧ vowel y = false := by
  simp [finalCluster, penult, List.reverse_cons, and_comm]

theorem aspirate_and_cluster :
    ti "buD".toList = some "uD".toList ∧ penult "buD".toList = some 'u' ∧
    ti "Dvans".toList = some "ans".toList ∧ penult "Dvans".toList = some 'n' ∧
    finalCluster "Dvans".toList = true ∧ finalCluster "Dvan".toList = false ∧
    ti "st".toList = none := by decide

/-!
### Adjacency and the five affix rules

The locative check isolates the short i/u cases of iko yaṇ aci, with the
right vowel taken to be dissimilar. No other sandhi or blocking rule is run.
The ablative check below instead concerns adjacent grammatical constituents.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.66.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.67.htm

In 1.2.1 we sample kuṭ and puṭ from kuṭādi and distinguish the replacement
of iṅ from the unrelated root gāṅ. vij and ūrṇu denote the specified roots
only. iṭ is an analysed initial augment. Bare i is separately representable.
Affix class and original it-markers are inputs. The outputs record only
properties conferred here. Later exceptions and affix selection are external.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.2.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.3.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
-/

def glide (left right : Form) : Form :=
  if right.head?.any vowel then
    match left.getLast? with
    | some 'i' => left.dropLast ++ ['y']
    | some 'u' => left.dropLast ++ ['v']
    | _ => left
  else left

-- coverage: 1.1.66 | locative_blocker | Only an adjacent right vowel enables the short i to y test on the left.
theorem locative_blocker (pre post : Form) (c : Char) (hc : vowel c = false) :
    glide (pre ++ ['i']) ('a' :: post) = pre ++ ['y'] ∧
    glide (pre ++ ['i']) (c :: 'a' :: post) = pre ++ ['i'] := by
  have ha : vowel 'a' = true := by decide
  simp [glide, ha, hc]

theorem locative_forms :
    glide "maDu".toList "idam".toList = "maDv".toList ∧
    glide "agnicit".toList "atra".toList = "agnicit".toList := by decide

inductive It where
  | palatalN | retroflexN | p | k | g | velarN
  deriving DecidableEq, Repr

inductive Kind where
  | sarvadhatuka | lit | other
  deriving DecidableEq, Repr

inductive Front where
  | itAugment | ordinary (c : Char)
  deriving DecidableEq, Repr

def Front.sound : Front → Char
  | .itAugment => 'i'
  | .ordinary c => c

structure Affix where
  kind : Kind
  front : Front
  marks : List It := []
  deriving DecidableEq, Repr

structure Root where
  form : Form
  replacesIng : Bool := false
  deriving DecidableEq, Repr

inductive Part where
  | root (r : Root)
  | intervening
  deriving DecidableEq, Repr

def preceding (left : List Part) : Option Root :=
  match left.getLast? with
  | some (.root r) => some r
  | _ => none

def rootGroup (r : Root) : Bool :=
  (r.replacesIng && r.form == "gA".toList) ||
    r.form == "kuw".toList || r.form == "puw".toList

def fromGroup (left : List Part) (a : Affix) : Bool :=
  (preceding left).any rootGroup &&
    !(a.marks.contains .palatalN || a.marks.contains .retroflexN)

def withIt (left : List Part) (a : Affix) (name : Form) : Bool :=
  (preceding left).any (fun r => r.form == name) && a.front == .itAugment

def fromSarva (a : Affix) : Bool := a.kind == .sarvadhatuka && !a.marks.contains .p

def requiredNg (left : List Part) (a : Affix) : Bool :=
  fromGroup left a || withIt left a "vij".toList || fromSarva a

def asK (left : List Part) (a : Affix) : Bool :=
  a.kind == .lit && !a.marks.contains .p &&
    (preceding left).any (fun r => !finalCluster r.form)

structure Transfer where
  kit : Bool
  ngit : Bool
  deriving DecidableEq, Repr

def readings (left : List Part) (a : Affix) : List Transfer :=
  let k := asK left a
  if requiredNg left a then [⟨k, true⟩]
  else if withIt left a "UrRu".toList then [⟨k, true⟩, ⟨k, false⟩]
  else [⟨k, false⟩]

-- coverage: 1.1.67 | intervening_part | A separated root cannot license 1.2.1–3 or 1.2.5, while 1.2.4 remains.
theorem intervening_part (pre : List Part) (r : Root) (a : Affix) :
    readings (pre ++ [.root r, .intervening]) a = [⟨false, fromSarva a⟩] := by
  cases h : fromSarva a <;>
    simp [readings, requiredNg, asK, fromGroup, withIt, preceding, h]

-- coverage: 1.2.1 | group_effect | The iṅ replacement gāṅ and two kuṭādi roots confer ṅit unless ñit or ṇit.
theorem group_effect (pre : List Part) (r : Root) (a : Affix) :
    fromGroup (pre ++ [.root r]) a = true ↔
      ((r.replacesIng = true ∧ r.form = "gA".toList) ∨
        r.form = "kuw".toList ∨ r.form = "puw".toList) ∧
      .palatalN ∉ a.marks ∧ .retroflexN ∉ a.marks := by
  simp [fromGroup, rootGroup, preceding, or_assoc]

def nonSarva (f : Front) (ms : List It := []) : Affix := ⟨.other, f, ms⟩

theorem homonym_and_exclusions :
    readings [.root ⟨"gA".toList, true⟩] (nonSarva (.ordinary 's')) = [⟨false, true⟩] ∧
    readings [.root ⟨"gA".toList, false⟩] (nonSarva (.ordinary 's')) = [⟨false, false⟩] ∧
    readings [.root ⟨"puw".toList, false⟩] (nonSarva .itAugment) = [⟨false, true⟩] ∧
    readings [.root ⟨"kuw".toList, false⟩] (nonSarva .itAugment [.retroflexN]) =
      [⟨false, false⟩] ∧
    readings [.root ⟨"kuw".toList, false⟩] (nonSarva .itAugment [.palatalN]) =
      [⟨false, false⟩] := by decide

-- coverage: 1.2.2 | vij_requires_augment | After vij an ordinary initial i and the iṭ augment differ despite equal sound.
theorem vij_requires_augment (pre : List Part) (ms : List It) :
    let left := pre ++ [.root ⟨"vij".toList, false⟩]
    Front.itAugment.sound = (Front.ordinary 'i').sound ∧
      readings left (nonSarva .itAugment ms) = [⟨false, true⟩] ∧
      readings left (nonSarva (.ordinary 'i') ms) = [⟨false, false⟩] := by
  have h : rootGroup ⟨['v', 'i', 'j'], false⟩ = false := by decide
  have hk : (Kind.other == Kind.lit) = false := by decide
  simp [Front.sound, readings, asK, requiredNg, fromGroup, preceding, withIt,
    h, hk, nonSarva, fromSarva]

-- coverage: 1.2.3 | exactly_two_readings | The ūrṇu option gives two readings with iṭ when no other rule requires ṅit.
theorem exactly_two_readings (left : List Part) (a : Affix) :
    (readings left a).length = 2 ↔
      (preceding left).any (fun r => r.form == "UrRu".toList) = true ∧
      a.front = .itAugment ∧ requiredNg left a = false := by
  change _ ↔ (preceding left).any (fun r => r.form == ['U', 'r', 'R', 'u']) = true ∧ _
  cases h : requiredNg left a <;>
    cases g : (preceding left).any (fun r => r.form == ['U', 'r', 'R', 'u']) <;>
    cases hf : a.front <;> simp [readings, withIt, g, h, hf]

-- coverage: 1.2.4 | sarva_even_without_root | Sārvadhātuka without p takes ṅit independently of the preceding constituents.
theorem sarva_even_without_root (left : List Part) (f : Front) (ms : List It)
    (h : .p ∉ ms) :
    readings left ⟨.sarvadhatuka, f, ms⟩ = [⟨false, true⟩] ∧
    readings [] ⟨.sarvadhatuka, f, .p :: ms⟩ = [⟨false, false⟩] := by
  simp [readings, requiredNg, asK, fromSarva, h, withIt, fromGroup, preceding]

-- coverage: 1.2.5 | perfect_by_ti | On a root with a vowel, liṭ acquires kit iff p is absent and ṭi has one or two sounds.
theorem perfect_by_ti (pre : List Part) (r : Root) (t : Form) (ht : ti r.form = some t)
    (f : Front) (ms : List It) :
    asK (pre ++ [.root r]) ⟨.lit, f, ms⟩ = true ↔
      .p ∉ ms ∧ 0 < t.length ∧ t.length ≤ 2 := by
  have hh := ti_final_cluster ht
  have hp : 0 < t.length := by
    unfold ti at ht
    cases h : scanTi r.form.reverse with
    | none => simp [h] at ht
    | some z =>
      simp [h] at ht
      subst t
      simpa using scanTi_nonempty h
  have h : finalCluster r.form = false ↔ t.length ≤ 2 := by
    rw [← Bool.not_eq_true, hh, Nat.not_lt]
  simp [asK, preceding, h, hp]

theorem perfect_controls :
    let a := Affix.mk .lit (.ordinary 'a') []
    asK [.root ⟨"Bid".toList, false⟩] a = true ∧
    asK [.root ⟨"Bid".toList, false⟩] { a with marks := [.p] } = false ∧
    asK [.root ⟨"kf".toList, false⟩] a = true ∧
    asK [.root ⟨"Dvans".toList, false⟩] a = false := by decide

/-- Diagnostic consequences for an independently licensed guṇa of i or u,
before any further operation on e or o. See 1.1.5 and Nyāsa on 1.2.2–5.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.5/ -/
def grade (a : Affix) (p : Transfer) (c : Char) : Char :=
  if p.kit || p.ngit || a.marks.any (fun m => m == .k || m == .g || m == .velarN) then c
  else if c == 'i' then 'e' else if c == 'u' then 'o' else c

def gradePaths (w : String) (a : Affix) (c : Char) : List Char :=
  (readings [.root ⟨w.toList, false⟩] a).map fun p => grade a p c

theorem grade_controls :
    gradePaths "kuw" (nonSarva .itAugment) 'u' = ['u'] ∧
    gradePaths "vij" (nonSarva .itAugment) 'i' = ['i'] ∧
    gradePaths "vij" (nonSarva (.ordinary 'a')) 'i' = ['e'] ∧
    gradePaths "UrRu" (nonSarva .itAugment) 'u' = ['u', 'o'] ∧
    gradePaths "UrRu" (nonSarva (.ordinary 'a')) 'u' = ['o'] ∧
    gradePaths "Bid" ⟨.lit, .ordinary 'a', []⟩ 'i' = ['i'] ∧
    gradePaths "Bid" ⟨.lit, .ordinary 'a', [.p]⟩ 'i' = ['e'] := by decide

/-!
### What counts as a terminal marker?

Here 1.1.71 acts on *affixes*, beyond the Śivasūtra table. The first seven
endings suffice to distinguish the final ṭ in auṭ from the initial ṭ in ṭā.
Markers in the teaching are supplied. The scan fails if no endpoint exists.
https://brijs.github.io/ashtadhyayi-explorer/sutra/4.1.2/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.71.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.68.htm
-/

inductive UnitSound where
  | said (c : Char)
  | marked (c : Char)
  deriving DecidableEq, Repr

abbrev Citation := List UnitSound

def bare (s : String) : Citation := s.toList.map .said

def pronounced (x : Citation) : Form :=
  x.filterMap fun u => match u with
    | .said c => some c
    | .marked _ => none

def su : Citation := [.said 's', .marked 'u']
def au : Citation := [.said 'O']
def jas : Citation := [.marked 'j', .said 'a', .said 's']
def am : Citation := [.said 'a', .said 'm']
def aut : Citation := [.said 'O', .marked 'w']
def shas : Citation := [.marked 'S', .said 'a', .said 's']
def ta : Citation := [.marked 'w', .said 'A']
def nominalStart : List Citation := [su, au, jas, am, aut, shas, ta]

def throughMarker (m : Char) : List Citation → Option (List Citation)
  | [] => none
  | x :: xs => if x.getLast? == some (.marked m) then some [x]
      else (throughMarker m xs).map (x :: ·)

-- coverage: 1.1.71 | sut_endpoint | suṬ stops at the terminal ṭ of auṭ and never at an initial marker in ṭā.
theorem sut_endpoint (later : List Citation) :
    throughMarker 'w' (nominalStart ++ later) = some [su, au, jas, am, aut] ∧
    throughMarker 'w' [su, au, jas, am, shas, ta] = none ∧
    pronounced jas = pronounced shas := by
  exact ⟨rfl, rfl, rfl⟩

inductive Mention where
  | literal (s : String)
  | sut

def refers : Mention → Citation → Bool
  | .literal s, x => x == bare s
  | .sut, x => (throughMarker 'w' nominalStart).any (·.contains x)

/-- The lexical citation agni excludes other words for fire. The technical
expression suṬ denotes its members and separates two homophonous endings. -/
-- coverage: 1.1.68 | lexical_and_technical | Agni excludes its synonyms, and technical suṬ distinguishes jas from śas.
theorem lexical_and_technical :
    refers (.literal "agni") (bare "agni") = true ∧
    refers (.literal "agni") (bare "jvalana") = false ∧
    refers (.literal "agni") (bare "pAvaka") = false ∧
    refers .sut jas = true ∧ refers .sut shas = false ∧
    refers .sut (bare "suw") = false := by decide

/-!
### Recovering an elided suffix

The input singles out a nonempty deleted block. We query *only* information
recoverable by pratyayalakṣaṇa, never what surviving material might license
in its own right. In particular a remaining fragment invalidates that source
of information. A ślu-specific reduplication trigger is separate from the
ordinary aṅga operation that śap could have conditioned.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.61.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.62.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.63.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.75.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.10.htm
-/

inductive Lumat where
  | luk | shlu | lup
  deriving DecidableEq, Repr

inductive Lost where
  | sup (name : Citation)
  | shap
  deriving DecidableEq, Repr

structure Deletion where
  affix : Option Lost
  before : Form
  first : Char
  more : Form
  after : Form
  prescription : Option Lumat
  deriving DecidableEq, Repr

def Deletion.original (d : Deletion) : Form := d.before ++ (d.first :: d.more) ++ d.after

def Deletion.surface (d : Deletion) : Form := d.before ++ d.after

theorem nonempty_loss (d : Deletion) : d.surface.length < d.original.length := by
  simp only [Deletion.surface, Deletion.original, List.length_append, List.length_cons]
  omega

def Deletion.whole (d : Deletion) : Option Lost :=
  if d.surface.isEmpty then d.affix else none

def Deletion.name (d : Deletion) : Option Lumat :=
  if d.whole.isSome then d.prescription else none

def Deletion.anga (d : Deletion) : Option Lost :=
  if d.name.isSome then none else d.whole

def Deletion.padaBySup (d : Deletion) : Bool :=
  match d.whole with
  | some (.sup _) => true
  | _ => false

def Deletion.shluCopy (d : Deletion) : Bool := d.name == some .shlu

inductive Conjugation where
  | adadi | juhotyadi

def loseShap (cl : Conjugation) : Deletion :=
  ⟨some .shap, [], 'a', [], [], some (match cl with
    | .adadi => .luk
    | .juhotyadi => .shlu)⟩

-- coverage: 1.1.61 | shap_has_distinct_losses | Equal zero exponents of śap differ as to reduplication after ślu versus luk.
theorem shap_has_distinct_losses :
    let a := loseShap .adadi
    let b := loseShap .juhotyadi
    a.surface = b.surface ∧ a.anga = none ∧ b.anga = none ∧
      a.shluCopy = false ∧ b.shluCopy = true := by decide

theorem named_loss_iff (d : Deletion) (k : Lumat) :
    d.name = some k ↔
      d.before = [] ∧ d.after = [] ∧ d.affix.isSome = true ∧ d.prescription = some k := by
  by_cases hb : d.before = [] <;> by_cases ha : d.after = [] <;>
    cases he : d.affix <;> simp [Deletion.name, Deletion.whole, Deletion.surface, hb, ha, he]

-- coverage: 1.1.62 | whole_sup_only | Only complete sup loss recovers a pada trigger through pratyayalakṣaṇa.
theorem whole_sup_only (d : Deletion) :
    d.padaBySup = true ↔ d.before = [] ∧ d.after = [] ∧ ∃ s, d.affix = some (.sup s) := by
  by_cases hb : d.before = [] <;> by_cases ha : d.after = [] <;>
    simp [Deletion.padaBySup, Deletion.whole, Deletion.surface, hb, ha]
  cases d.affix with
  | none => simp
  | some x => cases x <;> simp

-- coverage: 1.1.63 | anga_recovery | Plain loss recovers the original suffix for aṅga tests, all three named losses block that source.
theorem anga_recovery (d : Deletion) (x : Lost) :
    d.anga = some x ↔ d.before = [] ∧ d.after = [] ∧
      d.affix = some x ∧ d.prescription = none := by
  by_cases hb : d.before = [] <;> by_cases ha : d.after = [] <;>
    cases he : d.affix <;> cases hp : d.prescription <;>
    simp [Deletion.anga, Deletion.name, Deletion.whole, Deletion.surface, hb, ha, he, hp]

/-- Deletion of final s only, with a retained, is a counterfactual control.
Whole loss can also leave a word-level condition without an aṅga trigger. -/
theorem partial_control :
    let part : Deletion := ⟨some (.sup jas), ['a'], 's', [], [], none⟩
    let all : Deletion := ⟨some (.sup jas), [], 'a', ['s'], [], some .luk⟩
    part.padaBySup = false ∧ all.padaBySup = true ∧ all.anga = none ∧
      ({all with prescription := none} : Deletion).anga = some (.sup jas) ∧
      ({all with affix := none} : Deletion).name = none := by decide

/-!
### Savarṇa and duration

We enumerate three undisputed aṆ vowel families only. A plain class citation,
a t-bounded citation and a sound prescribed as an output give three different
extensions. A t-bounded citation keeps accentual and nasal variants.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.69.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
-/

inductive Family where
  | a | i | u
  deriving DecidableEq, Repr

inductive Duration where
  | short | long | pluta
  deriving DecidableEq, Repr

inductive Accent where
  | high | low | svarita
  deriving DecidableEq, Repr

structure Vocal where
  family : Family
  duration : Duration
  accent : Accent
  nasal : Bool
  deriving DecidableEq, Repr

inductive Usage where
  | className | tapara | prescribed
  deriving DecidableEq, Repr

def covers (u : Usage) (x y : Vocal) : Bool :=
  match u with
  | .className => x.family == y.family
  | .tapara => x.family == y.family && x.duration == y.duration
  | .prescribed => x == y

def variants (f : Family) : List Vocal :=
  ([.short, .long, .pluta] : List Duration).flatMap fun d =>
    ([.high, .low, .svarita] : List Accent).flatMap fun a =>
      [⟨f, d, a, false⟩, ⟨f, d, a, true⟩]

theorem variants_exact (f : Family) (v : Vocal) :
    v ∈ variants f ↔ v.family = f := by
  obtain ⟨g, d, a, n⟩ := v
  cases d <;> cases a <;> cases n <;> simp [variants]

-- coverage: 1.1.69 | vowel_extensions | The class citation of short oral high u reaches 18 variants, a prescribed u only itself.
theorem vowel_extensions :
    let u : Vocal := ⟨.u, .short, .high, false⟩
    let vs := variants .u
    vs.Nodup ∧ (vs.filter (covers .className u)).length = 18 ∧
    vs.filter (covers .prescribed u) = [u] ∧
    covers .className u ⟨.i, .short, .high, false⟩ = false := by decide

-- coverage: 1.1.70 | tapara_six | Tapara keeps six pitch and nasal variants at precisely the cited duration.
theorem tapara_six (x : Vocal) :
    ((variants x.family).filter (covers .tapara x)).length = 6 ∧
    ∀ y : Vocal, y ∈ (variants x.family).filter (covers .tapara x) ↔
      y.family = x.family ∧ y.duration = x.duration := by
  constructor
  · obtain ⟨f, d, a, n⟩ := x
    cases f <;> cases d <;> rfl
  · intro y
    rw [List.mem_filter, variants_exact]
    by_cases h : y.family = x.family
    · simp [covers, h]
      exact eq_comm
    · simp [h]

/-!
### First vowel versus lexical and geographical information

For the twelve tyadādi entries we distinguish the taught bhavatu̐ from
unmarked bhavat. Place names have separate region and denotation inputs.
This follows the geographical reading of prācām, excluding additional
optional designations in the vārttikas on proper names and compound gotras.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm
https://ashtadhyayi.com/sutraani/1/1/74
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.75.htm
-/

def honorific : Citation := bare "Bavat" ++ [.marked 'u']

def tyadadi : List Citation :=
  ["tyad", "tad", "yad", "etad", "idam", "adas", "eka", "dvi", "yuzmad",
    "asmad", "kim"].map bare ++ [honorific]

inductive Region where
  | east | elsewhere
  deriving DecidableEq, Repr

inductive Sense where
  | territory | river | other
  deriving DecidableEq, Repr

def initialGrade (w : Form) : Bool :=
  (w.find? vowel).any fun v => ['A', 'E', 'O'].contains v

def initialEng (w : Form) : Bool :=
  (w.find? vowel).any fun v => ['e', 'o'].contains v

def vrddha (name : Citation) (area : Region) (sense : Sense) : Bool :=
  initialGrade (pronounced name) || tyadadi.contains name ||
    (area == .east && sense == .territory && initialEng (pronounced name))

theorem first_vowel_stable (cs rest : Form) (c : Char)
    (hc : ∀ x ∈ cs, vowel x = false) (hv : vowel c = true) :
    (cs ++ c :: rest).find? vowel = some c := by
  induction cs with
  | nil => simp [hv]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at hc
    simp [hc.1, ih hc.2]

-- coverage: 1.1.73 | initial_grade_only | A later ā cannot rescue first a and later vowels cannot undo first ā, ai or au.
theorem initial_grade_only (cs rest : Form) (hc : ∀ x ∈ cs, vowel x = false) :
    initialGrade (cs ++ 'a' :: 'A' :: rest) = false ∧
    initialGrade (cs ++ 'A' :: rest) = true ∧
    initialGrade (cs ++ 'E' :: rest) = true ∧
    initialGrade (cs ++ 'O' :: rest) = true := by
  simp [initialGrade, first_vowel_stable cs ('A' :: rest) 'a' hc (by decide),
    first_vowel_stable cs rest 'A' hc (by decide),
    first_vowel_stable cs rest 'E' hc (by decide),
    first_vowel_stable cs rest 'O' hc (by decide)]

-- coverage: 1.1.74 | same_pronunciation | The marked tyadādi honorific survives the lexical test where bare bhavat fails.
theorem same_pronunciation :
    pronounced honorific = pronounced (bare "Bavat") ∧
    vrddha honorific .elsewhere .other = true ∧
    vrddha (bare "Bavat") .elsewhere .other = false ∧
    vrddha (bare "etad") .elsewhere .other = true ∧
    vrddha (bare "tvatputra") .elsewhere .other = false := by decide

/-- No classifier of unmarked sounds alone gives both outcomes in this model. -/
theorem pronunciation_insufficient :
    ¬ ∃ test : Form → Bool, ∀ x : Citation,
      test (pronounced x) = vrddha x .elsewhere .other := by
  rintro ⟨test, h⟩
  obtain ⟨hp, yes, no, _⟩ := same_pronunciation
  have contradiction := h honorific
  rw [hp, h, yes, no] at contradiction
  contradiction

-- coverage: 1.1.75 | eastern_contrast | Changing just the region changes the result precisely for territorial e/o names outside tyadādi.
theorem eastern_contrast (x : Citation) (s : Sense) :
    vrddha x .east s ≠ vrddha x .elsewhere s ↔
      s = .territory ∧ initialEng (pronounced x) = true ∧ x ∉ tyadadi := by
  have excl : initialEng (pronounced x) = true → initialGrade (pronounced x) = false := by
    unfold initialEng initialGrade
    cases (pronounced x).find? vowel with
    | none => simp
    | some c =>
      simp
      rintro (rfl | rfl) <;> decide
  cases he : initialEng (pronounced x) with
  | false => simp [vrddha, he]
  | true =>
    have hr : (Sense.river == Sense.territory) = false := by decide
    have ho : (Sense.other == Sense.territory) = false := by decide
    cases s <;> simp [vrddha, he, excl he, hr, ho]

theorem geographical_controls :
    vrddha (bare "Bojakawa") .east .territory = true ∧
    vrddha (bare "gonarda") .east .territory = true ∧
    vrddha (bare "devadatta") .elsewhere .territory = false ∧
    vrddha (bare "gomatI") .east .river = false ∧
    vrddha (bare "sake") .east .territory = false := by decide

end Panini.Batch.B004
