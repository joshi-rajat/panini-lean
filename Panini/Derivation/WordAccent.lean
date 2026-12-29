import Panini.Grammar.Phonemes
import Panini.Batch.B130
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Batch.B133

/-!
# Independent accent on overt derivatives

Input consists of the realized stem before the suffix, the underlying base
label needed for 6.1.213–214, and one of B132's overt affixes. We assume
a coherent analysis at the stage where their supplied allomorphs simply
concatenate. This is an accent pass. It does not select affixes, derive
base alternations, apply sandhi, or infer a root from its surface form.

The B163 sound list preserves consonants, vowel quantity and the distinction
between a diphthong and two neighboring vowels. SLP1 suffix spelling comes
from B132. Every vowel gets exactly one annotation. Low represents lack of
an independent accent, with no claim about subsequent dependent svarita,
deaccentuation, recitation, or other accent rules.

The Kāśikā on 6.1.158, 185, 193–197, 200 and 213–214 gives the scope,
including the exceptional initial udātta in place of suffix svarita and
the simultaneous peaks in kartavai. See
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
and https://sanskritdictionary.com/panini/6-1-196 .
-/

namespace Panini.Derivation.WordAccent

open Batch Integration Grammar
open B163 (Phone Stem vowel)
open B132 (Tone Pattern Affix)

abbrev Reading := List (Phone × Option Tone)

def width (xs : Stem) : Nat := (xs.filter vowel).length

theorem width_append (xs ys : Stem) : width (xs ++ ys) = width xs + width ys := by
  simp [width]

def erase (w : Reading) : Stem := w.map Prod.fst
def contour (w : Reading) : Pattern := w.filterMap Prod.snd
def aligned (w : Reading) : Prop := ∀ x ∈ w, x.2.isSome = vowel x.1

/-- Strict attachment consumes one tone per vowel and none per consonant.
Too many and too few tones both result in failure. -/
def attach : Stem → Pattern → Option Reading
  | [], [] => some []
  | [], _ :: _ => none
  | x :: xs, ts =>
    if vowel x then
      match ts with
      | [] => none
      | t :: rest => (attach xs rest).map ((x, some t) :: ·)
    else (attach xs ts).map ((x, none) :: ·)

theorem attach_iff (xs : Stem) (ts : Pattern) (w : Reading) :
    attach xs ts = some w ↔ erase w = xs ∧ contour w = ts ∧ aligned w := by
  induction xs generalizing ts w with
  | nil => cases w <;> cases ts <;> simp [attach, erase, contour, aligned]
  | cons x xs ih =>
    cases w with
    | nil =>
      cases ts <;> cases h : vowel x <;> simp [attach, h, erase]
    | cons y ys =>
      rcases y with ⟨z, t⟩
      by_cases he : z = x
      · subst z
        cases h : vowel x <;> cases t <;> cases ts <;>
          simp [attach, h, ih, erase, contour, aligned,
            and_assoc, and_left_comm, and_comm] <;> intros <;> exact eq_comm
      · cases h : vowel x <;> cases ts <;>
          simp [attach, h, erase, he, Ne.symm he]

theorem attach_domain (xs : Stem) (ts : Pattern) :
    (∃ w, attach xs ts = some w) ↔ ts.length = width xs := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp [attach, width]
  | cons x xs ih =>
    have hw : width (x :: xs) = if vowel x then width xs + 1 else width xs := by
      cases h : vowel x <;> simp [width, h]
    rw [hw]
    cases h : vowel x <;> cases ts <;> simp [attach, h, ih] <;> rw [exists_comm] <;> simp [ih]

/-- A projection from full phonological readings and its inverse. -/
theorem inverse (w : Reading) : attach (erase w) (contour w) = some w ↔ aligned w := by
  simp [attach_iff]

theorem many_iff (xs : Stem) (ps : List Pattern) (w : Reading) :
    w ∈ ps.filterMap (attach xs) ↔ erase w = xs ∧ aligned w ∧ contour w ∈ ps := by
  simp only [List.mem_filterMap, attach_iff]
  constructor
  · rintro ⟨p, hp, he, hc, ha⟩
    exact ⟨he, ha, hc.symm ▸ hp⟩
  · rintro ⟨he, ha, hp⟩
    exact ⟨_, hp, he, rfl, ha⟩

theorem preserve_options (xs : Stem) (ps : List Pattern)
    (h : ∀ p ∈ ps, p.length = width xs) :
    (ps.filterMap (attach xs)).map contour = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨w, hw⟩ := (attach_domain xs p).mpr (h p (by simp))
    have hc := ((attach_iff _ _ _).mp hw).2.1
    rw [List.filterMap_cons, hw]
    simp only [List.map_cons, hc, ih (fun q hq => h q (by simp [hq]))]

/-! ## Realized affixes -/

def suffix (a : Affix) : Stem := (Phonemes.readSLP? a.pair.2).getD []

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B132 | suffix_read | The SLP1 of each overt affix decodes, with iṭ included for augmented thal and ai a single vowel in tavai.
theorem suffix_read (a : Affix) :
    Phonemes.readSLP? a.pair.2 = some (suffix a) ∧
    Phonemes.slp (suffix a) = a.pair.2 ∧
    0 < width (suffix a) := by
  cases a with
  | thal it => cases it <;> decide
  | _ => decide

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B131 | nuclei_eq | The SLP1 peak tier uses precisely the shared thirteen vowels, in phone order.
theorem nuclei_eq (xs : Stem) :
    B131.nuclei (Phonemes.slp xs) = (xs.filter vowel).map Strong.slp := by
  have eq (p : Phone) : B131.isVowel (Strong.slp p) = vowel p := by
    cases p with
    | listed x => cases x <;> decide
    | _ => decide
  change (xs.map Strong.slp).filter B131.isVowel = _
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hv : vowel x <;> simp [eq, hv, ih]

theorem nuclei_count (xs : Stem) : B132.nuclei (Phonemes.slp xs) = width xs := by
  change (B131.nuclei (Phonemes.slp xs)).length = _
  rw [nuclei_eq, List.length_map]
  rfl

theorem suffix_count (a : Affix) : B132.nuclei a.pair.2 = width (suffix a) := by
  have h := nuclei_count (suffix a)
  rwa [(suffix_read a).2.1] at h

/-! ## Override of suffix svarita

B133 counts characters, explicitly excluding diphthongs. We identify the
precise discrepancy. Use the literal B133 yat test on its domain and the
same two-vowel condition counted in phones for words with ai or au.
The lexical ṇyat branch depends only on the underlying root label. -/

def diphthong (x : Phone) : Bool := x == .listed .ai || x == .listed .au

-- connects: Panini.Batch.B133 | Panini.Grammar.Phonemes | iast_count | Filtering IAST characters instead of segmented phones adds one spurious vowel per genuine diphthong and no others.
theorem iast_count (xs : Stem) :
    (B133.nuclei (Nasal.spell xs).data).length = width xs + (xs.filter diphthong).length := by
  have one (p : Phone) : (B133.nuclei (Nasal.spell [p]).data).length =
      width [p] + ([p].filter diphthong).length := by
    cases p with
    | listed x => cases x <;> decide
    | _ => decide
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change (B133.nuclei (Nasal.spell ([p] ++ ps)).data).length =
      width ([p] ++ ps) + (([p] ++ ps).filter diphthong).length
    rw [Phonemes.spell_append, String.data_append, B133.nucleiAppend,
      List.length_append, one, ih, width_append, List.filter_append, List.length_append]
    omega

def initial (base : String) (xs : Stem) : Affix → Bool
  | .yat =>
    let word := xs ++ suffix .yat
    if (word.filter diphthong).isEmpty then
      B133.derivative base (Nasal.spell word) .yat == [0]
    else decide (base ≠ "nau" ∧ width word = 2)
  | .nyat => B133.derivative base (Nasal.spell (xs ++ suffix .nyat)) .nyat == [0]
  | _ => false

theorem yat_initial (base : String) (xs : Stem) :
    initial base xs .yat = true ↔ base ≠ "nau" ∧ width xs = 1 := by
  have h : width (xs ++ suffix .yat) = width xs + 1 := by
    rw [width_append]
    rfl
  unfold initial
  dsimp only
  split
  · rename_i he
    have hempty := List.isEmpty_iff.mp he
    rw [beq_iff_eq, B133.yatPrecisely]
    change base ≠ "nau" ∧ (B133.nuclei (Nasal.spell (xs ++ suffix .yat)).data).length = 2 ↔ _
    simp [iast_count, hempty, h]
  · simp [h]

theorem nyat_initial (base : String) (xs : Stem) :
    initial base xs .nyat = true ↔ base ∈ ["īḍ", "vand", "vṛṅ", "śaṃs", "duh"] := by
  simp only [initial, beq_iff_eq, B133.derivative]
  split <;> simp_all

def toSeat : Tone → B130.Tone
  | .low => .anudatta
  | .udatta => .udatta
  | .svarita => .svarita

def fromSeat : B130.Tone → Tone
  | .anudatta => .low
  | .udatta => .udatta
  | .svarita => .svarita

def replacePeak (word : Stem) (old : Pattern) : Pattern :=
  let seats := (B131.nuclei (Phonemes.slp word)).zip (old.map toSeat)
  (B130.place .acute 0 seats).map (fun s => fromSeat s.2)

-- coverage: 6.1.158 | replace_peak | On an aligned nonempty vowel tier one initial udātta clears every earlier accent, including svarita.
-- connects: Panini.Batch.B130 | Panini.Batch.B131 | replace_peak | Apply the single-accent operation to the actual SLP1 vowels, independently of intervening consonants and old tones.
theorem replace_peak (word : Stem) (old : Pattern) (h : old.length = width word)
    (hne : 0 < width word) :
    replacePeak word old = B132.acute 0 (width word - 1) := by
  let vs := (B131.nuclei (Phonemes.slp word)).zip (old.map toSeat)
  have hs : vs.length = width word := by
    simp [vs, nuclei_eq, h, width]
  have lowered (ts : List B130.Seat) :
      (ts.map B130.lower).map (fun s => fromSeat s.2) = B132.lows ts.length := by
    induction ts with
    | nil => rfl
    | cons s ss ih =>
      change .low :: (ss.map B130.lower).map (fun s => fromSeat s.2) = _
      rw [ih]
      rfl
  change (B130.place .acute 0 vs).map (fun s => fromSeat s.2) = _
  rw [← hs] at hne ⊢
  cases hv : vs with
  | nil => simp [hv] at hne
  | cons v rest =>
    rw [B130.place, List.map_cons, lowered]
    rfl

/-! ## All alternatives of the overt affix inventory -/

private theorem marker_length (k n : Nat) (c : String) (hn : 0 < n) :
    (B132.byMarker k n c).length = k + 1 + n := by
  unfold B132.byMarker
  split <;> simp [B132.acute, B132.lows] <;> omega

private theorem derive_length (k : Nat) (a : Affix) (p : Pattern) (hp : p ∈ B132.derive k a) :
    p.length = k + 1 + width (suffix a) := by
  have ordinary (a : Affix) :
      (B132.byMarker k (B132.nuclei a.pair.2) a.pair.1).length = k + 1 + width (suffix a) := by
    rw [suffix_count, marker_length _ _ _ (suffix_read a).2.2]
  cases a with
  | namul =>
    by_cases h : k = 0
    · simp [B132.derive, h] at hp
      subst p
      subst k
      exact marker_length 0 1 "Ramul" (by decide)
    · simp [B132.derive, h] at hp
      rcases hp with rfl | rfl
      · rw [(B132.one_peak _ _).1, suffix_count]
        omega
      · exact ordinary .namul
  | thal i =>
    cases i
    · simp [B132.derive] at hp
      subst p
      exact ordinary (.thal false)
    · have wn : width (suffix (.thal true)) = 2 := by decide
      have cnt : B132.nuclei (Affix.thal true).pair.2 = 2 := by decide
      have ho := ordinary (.thal true)
      rw [cnt, wn] at ho
      rw [wn]
      by_cases h : k = 0 <;> simp [B132.derive, h, cnt] at hp
      · subst k
        rcases hp with rfl | rfl | rfl
        · exact ho
        · rfl
        · rfl
      · rcases hp with rfl | rfl | rfl | rfl
        · rw [(B132.one_peak _ _).1]
          omega
        · exact ho
        · exact (B132.one_peak _ _).1
        · exact (B132.one_peak _ _).1
  | tavai =>
    simp [B132.derive] at hp
    subst p
    rw [show width (suffix .tavai) = 2 by decide]
    simp [B132.lows]
  | _ =>
    simp [B132.derive] at hp
    subst p
    apply ordinary

/-- A stem without a vowel lies outside the k+1 domain of B132. -/
def patterns (base : String) (xs : Stem) (a : Affix) : List Pattern :=
  if width xs = 0 then [] else
    let old := B132.derive (width xs - 1) a
    if initial base xs a then old.map (replacePeak (xs ++ suffix a)) else old

def readings (base : String) (xs : Stem) (a : Affix) : List Reading :=
  (patterns base xs a).filterMap (attach (xs ++ suffix a))

private theorem initial_only (base : String) (xs : Stem) (a : Affix)
    (h : initial base xs a = true) : a = .yat ∨ a = .nyat := by
  cases a <;> simp_all [initial]

-- connects: Panini.Batch.B130 | Panini.Batch.B132 | resolved | The exception replaces the old suffix mark by one initial peak. Every other decision retains the full original list.
theorem resolved (base : String) (xs : Stem) (a : Affix) (k : Nat) (hw : width xs = k + 1) :
    patterns base xs a =
      if initial base xs a then [B132.acute 0 (k + width (suffix a))] else B132.derive k a := by
  simp only [patterns, hw, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  split
  · rename_i h
    have one : ∃ p, B132.derive k a = [p] := by
      rcases initial_only base xs a h with rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := one
    have hl : p.length = width (xs ++ suffix a) := by
      rw [width_append, hw]
      exact derive_length k a p (by rw [hp]; simp)
    have hn : 0 < width (xs ++ suffix a) := by rw [width_append, hw]; omega
    rw [hp, List.map_singleton, replace_peak _ _ hl hn, width_append, hw,
      show k + 1 + width (suffix a) - 1 = k + width (suffix a) by omega]
  · rfl

theorem patterns_length (base : String) (xs : Stem) (a : Affix) :
    ∀ p ∈ patterns base xs a, p.length = width (xs ++ suffix a) := by
  cases hw : width xs with
  | zero => simp [patterns, hw]
  | succ k =>
    rw [resolved base xs a k hw, width_append, hw]
    split
    · intro p hp
      rw [List.mem_singleton] at hp
      subst p
      rw [(B132.one_peak _ _).1]
      omega
    · exact derive_length k a

/-- Inverting a full annotated form checks phone identity and all tone
positions, including consonants that must lack annotations. -/
theorem readings_iff (base : String) (xs : Stem) (a : Affix) (w : Reading) :
    w ∈ readings base xs a ↔
      erase w = xs ++ suffix a ∧ aligned w ∧ contour w ∈ patterns base xs a :=
  many_iff _ _ _

-- connects: Panini.Batch.B132 | Panini.Grammar.Phonemes | alternatives | Every permitted contour fits the actual decoded suffix and stem, preserving multiplicities and order.
theorem alternatives (base : String) (xs : Stem) (a : Affix) :
    (readings base xs a).map contour = patterns base xs a :=
  preserve_options _ _ (patterns_length _ _ _)

-- coverage: 6.1.200 | peaks | Within the overt affix inventory only tavai carries two simultaneous independent marks on a single full sound list.
-- connects: Panini.Batch.B130 | Panini.Batch.B132 | peaks | The single-accent override never destroys the tavai exception or turns alternatives into simultaneous accents.
theorem peaks {base : String} {xs : Stem} {a : Affix} {w : Reading}
    (h : w ∈ readings base xs a) :
    B132.marks (contour w) = if a = .tavai then 2 else 1 := by
  have hm := ((readings_iff _ _ _ _).mp h).2.2
  cases hw : width xs with
  | zero => simp [patterns, hw] at hm
  | succ k =>
    rw [resolved base xs a k hw] at hm
    split at hm
    · rename_i hi
      rw [List.mem_singleton] at hm
      rw [hm, B132.acute_marks]
      rcases initial_only base xs a hi with rfl | rfl <;> rfl
    · exact B132.derived_marks k a _ hm

-- coverage: 6.1.185 | yat_contour | The overt yat vowel has independent svarita unless the two-vowel initial-accent exception applies.
-- coverage: 6.1.213 | yat_contour | Yat moves the peak to the first of exactly two vowels except after nau, counting diphthongs as one.
-- connects: Panini.Batch.B132 | Panini.Batch.B133 | yat_contour | The licensed initial peak displaces suffix svarita and the excluded forms retain it.
theorem yat_contour (base : String) (xs : Stem) (k : Nat) (hw : width xs = k + 1) :
    (readings base xs .yat).map contour =
      if base ≠ "nau" ∧ k = 0 then [B132.acute 0 1] else [B132.lows (k + 1) ++ [.svarita]] := by
  rw [alternatives, resolved base xs .yat k hw]
  simp only [yat_initial, hw, show k + 1 = 1 ↔ k = 0 by omega]
  split
  · rename_i h
    obtain ⟨_, rfl⟩ := h
    rfl
  · rfl

-- coverage: 6.1.214 | nyat_contour | The five specified ṇyat roots, distinguishing vṛṅ from vṛñ, replace svarita by initial udātta regardless of base width.
-- connects: Panini.Batch.B132 | Panini.Batch.B133 | nyat_contour | The lexical test for ṇyat is separate from the two-vowel condition on yat.
theorem nyat_contour (base : String) (xs : Stem) (k : Nat) (hw : width xs = k + 1) :
    (readings base xs .nyat).map contour =
      if base ∈ ["īḍ", "vand", "vṛṅ", "śaṃs", "duh"] then [B132.acute 0 (k + 1)]
      else [B132.lows (k + 1) ++ [.svarita]] := by
  rw [alternatives, resolved base xs .nyat k hw]
  simp only [nyat_initial]
  split <;> rfl

/-- k is the number of stem nuclei preceding the last. In the first two
cases, the initial and pre-suffix accents coincide when k is zero. -/
def count (k : Nat) : Affix → Nat
  | .namul => if k = 0 then 1 else 2
  | .thal true => if k = 0 then 3 else 4
  | _ => 1

private theorem derive_distinct (k : Nat) (a : Affix) :
    (B132.derive k a).length = count k a ∧ (B132.derive k a).Nodup := by
  cases a with
  | namul =>
    cases k with
    | zero => decide
    | succ m =>
      obtain ⟨_, he, hne⟩ := B132.namul_alternants m
      simp [he, count, hne]
  | thal it =>
    cases it
    · simp [B132.derive, count]
    · cases k with
      | zero => decide
      | succ m =>
        obtain ⟨he, hn, _⟩ := B132.thal_four m
        exact ⟨by rw [he]; rfl, hn⟩
  | _ => simp [B132.derive, count]

-- coverage: 6.1.194 | distinct_count | For ṇamul the initial and pre-affix readings collapse precisely with one stem vowel.
-- coverage: 6.1.196 | distinct_count | Augmented thal has three or four distinct annotated readings according to stem vowel count. Unaugmented thal has one.
theorem distinct_count (base : String) (xs : Stem) (a : Affix) (k : Nat)
    (hw : width xs = k + 1) :
    (readings base xs a).length = count k a ∧ (readings base xs a).Nodup := by
  have hc : (patterns base xs a).length = count k a ∧ (patterns base xs a).Nodup := by
    rw [resolved _ _ _ _ hw]
    split
    · rename_i hi
      rcases initial_only base xs a hi with rfl | rfl <;> simp [count]
    · exact derive_distinct k a
  rw [← alternatives] at hc
  rw [List.length_map] at hc
  exact ⟨hc.1, List.Pairwise.of_map contour (fun _ _ h e => h (congrArg contour e)) hc.2⟩

-- coverage: 6.1.193 | preceding | For the four specified l-it affixes the last stem vowel bears the peak on every realized full sound list.
theorem preceding (base : String) (xs : Stem) (k : Nat) (hw : width xs = k + 1) :
    (readings base xs .nvul).map contour = [B132.acute k 2] ∧
    (readings base xs .vidhal).map contour = [B132.acute k 2] ∧
    (readings base xs .bhaktal).map contour = [B132.acute k 2] ∧
    (readings base xs (.thal false)).map contour = [B132.acute k 1] := by
  simp only [alternatives, resolved base xs _ k hw]
  exact B132.lit_preceding k

-- coverage: 6.1.197 | nasal_markers | Overt yañ, vun and kan have a single initial acute, preserving the different lengths of their realized suffixes.
theorem nasal_markers (base : String) (xs : Stem) (k : Nat) (hw : width xs = k + 1) :
    (readings base xs .yan).map contour = [B132.acute 0 (k + 1)] ∧
    (readings base xs .vun).map contour = [B132.acute 0 (k + 2)] ∧
    (readings base xs .kan).map contour = [B132.acute 0 (k + 1)] := by
  simp only [alternatives, resolved base xs _ k hw]
  exact ⟨rfl, rfl, rfl⟩

theorem simultaneous (base : String) (xs : Stem) (k : Nat) (hw : width xs = k + 1) :
    (readings base xs .tavai).map contour =
      [.udatta :: (B132.lows (k + 1) ++ [.udatta])] := by
  rw [alternatives, resolved base xs .tavai k hw]
  rfl

/-! ## Independent ñit comparison and SLP1 interface -/

/-- The Boolean tier keeps udātta only. Use this projection for acute
comparisons, since independent svarita would disappear. -/
def acuteTier (w : Reading) : B131.Trace :=
  (B131.nuclei (Phonemes.slp (erase w))).zip ((contour w).map (· == .udatta))

private theorem low_zip (xs : List Char) :
    xs.zip ((B132.lows xs.length).map (· == .udatta)) = B131.flat xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x, false) :: xs.zip ((B132.lows xs.length).map (· == .udatta)) = _
    rw [ih]
    rfl

private theorem first_zip (xs : List Char) (k : Nat) (h : xs.length = k + 1) :
    xs.zip ((B132.acute 0 k).map (· == .udatta)) = B131.firstHigh xs := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    have hk : xs.length = k := Nat.succ.inj h
    subst k
    change (x, true) :: xs.zip ((B132.lows xs.length).map (· == .udatta)) = _
    rw [low_zip]
    rfl

-- connects: Panini.Batch.B131 | Panini.Batch.B132 | yan_agreement | On the shared overt yañ domain the marker-based taddhita algorithm gives exactly the Boolean vowel tier of every attached reading.
theorem yan_agreement {base : String} {xs : Stem} {w : Reading}
    (h : w ∈ readings base xs .yan) :
    B131.marked .taddhita [.nya] (B131.nuclei (Phonemes.slp xs))
        (B131.nuclei (Phonemes.slp (suffix .yan))) = some (acuteTier w) := by
  obtain ⟨he, _, hp⟩ := (readings_iff _ _ _ _).mp h
  cases hw : width xs with
  | zero => simp [patterns, hw] at hp
  | succ k =>
    rw [← alternatives, (nasal_markers base xs k hw).1, List.mem_singleton] at hp
    have hl : (B131.nuclei (Phonemes.slp (xs ++ suffix .yan))).length = k + 1 + 1 := by
      change B132.nuclei _ = _
      rw [nuclei_count, width_append, hw]
      rfl
    rw [acuteTier, he, hp, first_zip _ _ hl]
    simp only [nuclei_eq, List.filter_append, List.map_append]
    rfl

def readSLP (base stem : String) (a : Affix) : List Reading :=
  match Phonemes.readSLP? stem with
  | none => []
  | some xs => readings base xs a

theorem slp_iff (base stem : String) (a : Affix) (w : Reading) :
    w ∈ readSLP base stem a ↔
      ∃ xs, Phonemes.slp xs = stem ∧ erase w = xs ++ suffix a ∧
        aligned w ∧ contour w ∈ patterns base xs a := by
  simp only [← Phonemes.readSLP_iff]
  unfold readSLP
  cases Phonemes.readSLP? stem <;> simp [readings_iff]

/-- Drop the tones only for the spelling display. -/
def display (w : Reading) : String × Pattern := (Nasal.spell (erase w), contour w)

theorem lexical_examples :
    (readSLP "ci" "ce" .yat).map display = [("ceya", [.udatta, .low])] ∧
    (readSLP "nau" "nAv" .yat).map display = [("nāvya", [.low, .svarita])] ∧
    (readSLP "lalāṭa" "lalAw" .yat).map display = [("lalāṭya", [.low, .low, .svarita])] ∧
    (readSLP "vṛṅ" "vAr" .nyat).map display = [("vārya", [.udatta, .low])] ∧
    (readSLP "vṛñ" "vAr" .nyat).map display = [("vārya", [.low, .svarita])] := by decide

theorem optional_vs_simultaneous :
    (readSLP "lū" "lulav" (.thal true)).map display =
      [("lulavitha", [.udatta, .low, .low, .low]),
       ("lulavitha", [.low, .udatta, .low, .low]),
       ("lulavitha", [.low, .low, .udatta, .low]),
       ("lulavitha", [.low, .low, .low, .udatta])] ∧
    (readSLP "kṛ" "kar" .tavai).map display =
      [("kartavai", [.udatta, .low, .udatta])] := by decide

/-- Same printed vowel letters, different tokenization. This tests the
representation without asserting either string is a derivative. -/
theorem segmentation :
    Nasal.spell [.listed .ai] = Nasal.spell [.listed .a, .listed .i] ∧
    width [.listed .ai] = 1 ∧ width [.listed .a, .listed .i] = 2 ∧
    attach [.listed .ai] [.udatta] = some [(.listed .ai, some .udatta)] ∧
    attach [.listed .a, .listed .i] [.udatta] = none := by decide

theorem rejections :
    readSLP "ci" "ce!" .yat = [] ∧ readSLP "ci" "c" .yat = [] ∧
    attach [.listed .k] [.low] = none ∧
    attach [.listed .a] [.low, .svarita] = none ∧
    [(.listed .c, some .udatta), (.listed .e, none),
     (.listed .y, none), (.listed .a, some .low)] ∉ readSLP "ci" "ce" .yat := by decide

end Panini.Derivation.WordAccent
