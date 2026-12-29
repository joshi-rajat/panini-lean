import Panini.Batch.B017
import Panini.Batch.B019
import Panini.Batch.B024
import Panini.Batch.B135
import Panini.Batch.B140
import Panini.Batch.B141
import Panini.Batch.B143
import Panini.Derivation.WordAccent

/-!
# Excluding a referent with apa or pari

An analysed exclusion can be left as a phrase or expressed as an
avyayībhāva. Only the latter receives compound accent. We take the two
particles to have lexical initial udātta as in the Kāśikā on 6.2.33.
Positions below start at one in the concatenation of the two segmented
members, before sandhi or inflection. No dependent svarita is shown.

The scope of the final operation matters. At 6.2.121 the commentary
gives pari-kūla and pari-tīra with the first vowel of the second member
accented, overriding retention on pari. At 6.2.182 it gives both with
the last vowel accented in the reading involving things naturally on
both sides. The Nyāsa discusses the ablative exclusion in both places.
We show the provisional and final stages separately. As in B143, these
two lexical keys in its bank test stand for that particular reading.
This is a staged interpretation of these prescriptions, with no claim
that these two stages are optional variants in a single analysis.

References, following the sūtra numbers printed inside the Kāśikā:
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.182.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
  See 33 on pari-trigarta and pari-vana, 143 on final accent, and
  186–187 on apa-mukha and the further apa examples.
* https://avg-sanskrit.org/sutras/2-1-12.html

The grammatical application assumes an eligible simple second member in
the indicated sense, without competing unmodelled prescriptions, omitted
members of open gaṇas or a compound-final affix. The sound input omits
anusvāra and visarga as in Phonemes. The accent functions can also be
compared as functions on arbitrary stems. They do not license a compound
by the mere existence of a sequence of phones.
-/

namespace Panini.Derivation.SecondMemberAccent

open Batch Grammar Integration
open B163 (Stem)
open WordAccent (Reading width attach contour erase aligned)

inductive Particle where
  | pari | apa
  deriving DecidableEq, Repr

def Particle.p17 : Particle → B017.Particle
  | .pari => .pari | .apa => .apa

def Particle.p24 : Particle → B024.Particle
  | .pari => .pari | .apa => .apa

def Particle.p19 : Particle → B019.Particle
  | .pari => .pari | .apa => .apa

def Particle.first : Particle → B143.First
  | .pari => .pari | .apa => .apa

def Particle.phones : Particle → Stem
  | .pari => [.listed .p, .listed .a, .listed .r, .listed .i]
  | .apa => [.listed .a, .listed .p, .listed .a]

def Particle.text (p : Particle) : String := Nasal.spell p.phones

-- connects: Panini.Batch.B140 | Panini.Batch.B143 | left_width | The same two particles cover exactly two vowels in each local counter and the segmented spelling.
theorem left_width (p : Particle) :
    Phonemes.slp p.phones = p.first.form ∧ width p.phones = 2 ∧
      B140.syllables p.text = 2 ∧ B143.vowels p.first.form = 2 := by
  cases p <;> decide

/-- Indication is a control, with pari marking a landmark. -/
inductive Sense where
  | exclusion | indication
  deriving DecidableEq, Repr

def Sense.frame : Sense → B017.Frame
  | .exclusion => .exclusion
  | .indication => .reference .landmark

def Sense.relation : Sense → B024.Sense
  | .exclusion => .exclusion
  | .indication => .indication

/-- Before compounding, require the designated dependent to receive the
same ablative as predicted by the karmapravacanīya analysis. -/
def construction (p : Particle) (s : Sense) (dependent target : Nat) : List B019.Form :=
  if B017.Analysis.kp (some .ablative) ∈ B017.analyses p.p17 s.frame none then
    (B024.govern (.particle p.p24 s.relation) dependent target).flatMap fun
      | .abl => B019.ablation p.p19 .abl .neither
      | _ => []
  else []

-- coverage: 1.4.88 | construction_eq | Both particles with exclusion predict ablative, whereas landmark indication gives no exclusion construction.
-- coverage: 2.3.10 | construction_eq | The ablative prediction reaches the actual linked dependent only.
-- coverage: 2.1.12 | construction_eq | The linked ablative feeds the apa or pari exclusion compound, retaining the phrase.
-- connects: Panini.Batch.B017 | Panini.Batch.B024 | construction_eq | The designation and the linked case computation agree for each exclusion particle.
-- connects: Panini.Batch.B024 | Panini.Batch.B019 | construction_eq | A resolved ablative yields exactly the two ordinary construction alternatives.
theorem construction_eq (p : Particle) (s : Sense) (d t : Nat) :
    construction p s d t =
      if s = .exclusion ∧ d = t then [.joined .avyayibhava, .phrase] else [] := by
  by_cases h : d = t
  · subst t
    cases p <;> cases s <;> simp [construction, B024.govern, B024.guarded] <;> intros <;> rfl
  · simp [construction, B024.unrelated_token _ h, h]

/-! ## Three stages with a shared coordinate system -/

def initial (p : Particle) (xs : Stem) : List Nat :=
  let f : B135.Frame := ⟨B135.initial, width p.phones - 1, width xs - 1⟩
  (B135.particle f .avyayibhava p.text .excluded).map fun a => a.index + 1

def intermediate (p : Particle) (xs : Stem) : List Nat :=
  match B140.accent .avyayibhava p.text (Nasal.spell xs) with
  | none => initial p xs
  | some n => [n + 1]

def sites (p : Particle) (xs : Stem) : List Nat :=
  (intermediate p xs).flatMap fun old =>
    B143.accents p.first (Phonemes.slp xs) .avy .ordinary old

-- coverage: 6.2.33 | initial_eq | The lexical first acute is retained for the two particles on the exclusion branch before overrides.
theorem initial_eq (p : Particle) (xs : Stem) : initial p xs = [1] := by
  cases p <;> rfl

-- coverage: 6.2.121 | intermediate_eq | All seven listed members provisionally shift the peak from the particle to the first vowel of the second member.
-- connects: Panini.Batch.B135 | Panini.Batch.B140 | intermediate_eq | A zero-based boundary decision takes priority over the exclusion particle's earlier lexical peak.
theorem intermediate_eq (p : Particle) (xs : Stem) :
    intermediate p xs = if Nasal.spell xs ∈ B140.avyayiEnds then [3] else [1] := by
  unfold intermediate
  split <;> rename_i h
  · by_cases hm : Nasal.spell xs ∈ B140.avyayiEnds
    · rw [B140.avyayiBoundary _ _ hm] at h
      contradiction
    · rw [if_neg hm, initial_eq]
  · by_cases hm : Nasal.spell xs ∈ B140.avyayiEnds
    · rw [B140.avyayiBoundary _ _ hm, (left_width p).2.2.1] at h
      cases h
      rw [if_pos hm]
    · simp [B140.accent, B140.choose, hm] at h

-- connects: Panini.Batch.B143 | Panini.Derivation.WordAccent | right_width | The one-based final index counts the same vowels as the strict annotation routine, including diphthongs.
theorem right_width (xs : Stem) :
    B143.vowels (Phonemes.slp xs) = width xs :=
  WordAccent.nuclei_count xs

/-- The counter used for unsegmented IAST need not agree on arbitrary
input. For every one of the seven actual triggers all parses have width
two, so no hidden segmentation choice is needed. -/
-- connects: Panini.Batch.B140 | Panini.Grammar.Phonemes | head_width | Check every possible parse of each triggering spelling against the second-member boundary.
theorem head_width (xs : Stem) (h : Nasal.spell xs ∈ B140.avyayiEnds) : width xs = 2 := by
  have all : ∀ s ∈ B140.avyayiEnds, ∀ ys ∈ Phonemes.readIAST s, width ys = 2 := by
    decide
  exact all _ h xs ((Phonemes.mem_readIAST _ _).mpr rfl)

/-- The exact late triggers of B143 for the two particles, including the
general anta entry. The exclusion application below leaves anta outside
its domain because the 6.2.180 gloss gives other compound analyses. -/
def late : Particle → List String
  | .pari => ["vana", "anta", "hasta", "pAda", "keSa", "karza", "kUla", "tIra", "maRqala"]
  | .apa => ["vana", "anta", "muKa", "sPiga", "pUta", "vIRA", "aYjas", "aDvan",
      "kukzi", "nAman", "sIra", "hala", "lANgala"]

theorem late_eq (p : Particle) (s : String) :
    B143.select p.first s .avy .ordinary =
      if s ∈ late p then .finalOnly else .retain := by
  by_cases hv : s = "vana"
  · subst s; cases p <;> decide
  by_cases ha : s = "anta"
  · subst s; cases p <;> decide
  cases p <;> simp [Particle.first, B143.select, B143.special, B143.grant,
    B143.nirudakaGroup, B143.banks, B143.apaWords, B143.ploughs, List.contains_iff_mem,
    late, hv, ha, or_assoc]
  split
  · rename_i h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · rename_i h
    simp only [not_or] at h
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem last_width (p : Particle) (xs : Stem) (h : Phonemes.slp xs ∈ late p) :
    2 ≤ width xs := by
  have all : ∀ s ∈ late p, 2 ≤ B143.vowels s := by cases p <;> decide
  rw [← right_width]
  exact all _ h

def banks : List Stem :=
  [[.listed .k, .uu, .listed .l, .listed .a],
   [.listed .t, .ii, .listed .r, .listed .a]]

theorem overlap (p : Particle) (xs : Stem) :
    Nasal.spell xs ∈ B140.avyayiEnds ∧ Phonemes.slp xs ∈ late p ↔
      p = .pari ∧ xs ∈ banks := by
  constructor
  · rintro ⟨hm, ht⟩
    have all : ∀ s ∈ B140.avyayiEnds, ∀ ys ∈ Phonemes.readIAST s,
        Phonemes.slp ys ∈ late p → p = .pari ∧ ys ∈ banks := by
      cases p <;> decide
    exact all _ hm _ ((Phonemes.mem_readIAST _ _).mpr rfl) ht
  · rintro ⟨rfl, hx⟩
    have all : ∀ ys ∈ banks,
        Nasal.spell ys ∈ B140.avyayiEnds ∧ Phonemes.slp ys ∈ late .pari := by decide
    exact all _ hx

-- connects: Panini.Batch.B140 | Panini.Batch.B143 | selected_overlap | The complete overlap of the earlier right-initial head class with late final triggers is pari followed by kūla or tīra.
theorem selected_overlap (p : Particle) (xs : Stem) :
    Nasal.spell xs ∈ B140.avyayiEnds ∧
      B143.select p.first (Phonemes.slp xs) .avy .ordinary = .finalOnly ↔
        p = .pari ∧ xs ∈ banks := by
  rw [late_eq, ← overlap]
  split <;> simp_all

/-- Independent specification in one-based vowel coordinates. -/
def position (p : Particle) (xs : Stem) : Nat :=
  if Phonemes.slp xs ∈ late p then 2 + width xs
  else if Nasal.spell xs ∈ B140.avyayiEnds then 3 else 1

-- coverage: 6.2.178 | sites_eq | Vana replaces either particle's lexical accent with the final acute.
-- coverage: 6.2.182 | sites_eq | The two bank readings and maṇḍala force final accent with pari.
-- coverage: 6.2.186 | sites_eq | Apa-mukha takes the final vowel in the exclusion compound too.
-- coverage: 6.2.187 | sites_eq | The sampled additional terms and plough synonyms after apa select the final vowel.
-- connects: Panini.Batch.B140 | Panini.Batch.B143 | sites_eq | The prefixes, head tests and later exceptions resolve to a single validated one-based site.
theorem sites_eq (p : Particle) (xs : Stem) : sites p xs = [position p xs] := by
  rw [sites, intermediate_eq]
  unfold position
  by_cases h : Phonemes.slp xs ∈ late p <;>
    by_cases hm : Nasal.spell xs ∈ B140.avyayiEnds <;>
    simp [h, hm, B143.accents, late_eq, B143.Choice.indices, right_width, (left_width p).2.2.2]

theorem position_range (p : Particle) (xs : Stem) :
    0 < position p xs ∧ position p xs ≤ width (p.phones ++ xs) := by
  rw [WordAccent.width_append, (left_width p).2.1]
  unfold position
  split
  · omega
  · split
    · rename_i h
      rw [head_width xs h]
      decide
    · omega

theorem position_iff (p : Particle) (xs : Stem) :
    (position p xs = 1 ↔ Nasal.spell xs ∉ B140.avyayiEnds ∧ Phonemes.slp xs ∉ late p) ∧
    (position p xs = 3 ↔ Nasal.spell xs ∈ B140.avyayiEnds ∧ Phonemes.slp xs ∉ late p) ∧
    (position p xs = 2 + width xs ↔ Phonemes.slp xs ∈ late p) := by
  by_cases h : Phonemes.slp xs ∈ late p
  · have hw := last_width p xs h
    simp [position, h] <;> omega
  · by_cases hm : Nasal.spell xs ∈ B140.avyayiEnds
    · simp [position, h, hm, head_width _ hm]
    · simp [position, h, hm] <;> omega

/-! ## Placement on the full phone list -/

def shape (total i : Nat) : B132.Pattern := B132.acute (i - 1) (total - i)

def readings (p : Particle) (xs : Stem) : List Reading :=
  let word := p.phones ++ xs
  ((sites p xs).map (shape (width word))).filterMap (attach word)

def recover (w : Reading) : Nat := (contour w).idxOf .udatta + 1

private theorem shape_spec (n i : Nat) (h : 0 < i) (h' : i ≤ n) :
    (shape n i).length = n ∧ (shape n i).idxOf .udatta + 1 = i ∧
    B132.marks (shape n i) = 1 := by
  unfold shape
  have spec := B132.one_peak (i - 1) (n - i)
  exact ⟨by omega, by omega, B132.acute_marks _ _⟩

-- connects: Panini.Batch.B143 | Panini.Derivation.WordAccent | placed | The full list of readings projects to the exact contour even when an override moves the peak to a later member.
theorem placed (p : Particle) (xs : Stem) :
    (readings p xs).map contour = [shape (width (p.phones ++ xs)) (position p xs)] := by
  simp only [readings, sites_eq, List.map_singleton]
  apply WordAccent.preserve_options
  intro pattern h
  rw [List.mem_singleton] at h
  subst pattern
  exact (shape_spec _ _ (position_range p xs).1 (position_range p xs).2).1

theorem reading_iff (p : Particle) (xs : Stem) (w : Reading) :
    w ∈ readings p xs ↔ erase w = p.phones ++ xs ∧ aligned w ∧
      contour w = shape (width (p.phones ++ xs)) (position p xs) := by
  simp only [readings, sites_eq, List.map_singleton, WordAccent.many_iff, List.mem_singleton]

theorem round_trip (p : Particle) (xs : Stem) :
    (readings p xs).map recover = sites p xs ∧
    (readings p xs).length = 1 ∧
    ∀ w ∈ readings p xs, B132.marks (contour w) = 1 := by
  have hi := (shape_spec _ _ (position_range p xs).1 (position_range p xs).2).2
  have one := congrArg List.length (placed p xs)
  rw [List.length_map, List.length_singleton] at one
  refine ⟨?_, one, ?_⟩
  · have defeq : recover = (fun ts : B132.Pattern => ts.idxOf .udatta + 1) ∘ contour := rfl
    rw [defeq, ← List.map_map, placed, sites_eq, List.map_singleton]
    exact congrArg (fun i => [i]) hi.1
  · intro w hw
    rw [((reading_iff _ _ _).mp hw).2.2]
    exact hi.2

def asTone (b : Bool) : B132.Tone := if b then .udatta else .low

/-- Compare with an independent final-accent operation on *any*
pair of lexical profiles of the right lengths, even with earlier peaks. -/
-- coverage: 6.2.143 | final_iff | Exactly the late triggers yield the sole acute on the last vowel of the right member, for all old Boolean tiers of the specified sizes.
-- connects: Panini.Batch.B141 | Panini.Batch.B143 | final_iff | The full output agrees with anta if and only if the late lexical test fires.
theorem final_iff (p : Particle) (xs : Stem) (l r : B141.Accent)
    (hl : l.slots.length = width p.phones) (hr : r.slots.length = width xs) :
    (readings p xs).map contour = [(B141.anta l r).map asTone] ↔
      Phonemes.slp xs ∈ late p := by
  let n := width (p.phones ++ xs)
  have size : n = l.slots.length + r.rest.length + 1 := by
    simp [n, WordAccent.width_append, ← hl, ← hr, B141.Accent.slots, Nat.add_assoc]
  have ha : (B141.anta l r).map asTone = shape n n := by
    rw [size]
    simp [B141.anta, shape, B132.acute, B132.lows, asTone]
  simp only [ha, placed, List.cons.injEq, and_true]
  constructor
  · intro he
    have hpos := (shape_spec _ _ (position_range p xs).1 (position_range p xs).2).2.1
    have hn : 0 < n := by omega
    rw [he, (shape_spec n n hn (Nat.le_refl n)).2.1] at hpos
    apply (position_iff _ _).2.2.mp
    rw [← hpos, show n = 2 + width xs by simp [n, WordAccent.width_append, (left_width p).2.1]]
  · intro h
    rw [(position_iff p xs).2.2.mpr h]
    change shape n (2 + width xs) = shape n n
    simp [n, WordAccent.width_append, (left_width p).2.1]

/-! ## From the linked dependent to the two syntactic outcomes

Leave out the anta rule and the sampled pari subgroup of the open
nirudakādi class. We do not decide those readings as ablative exclusion
compounds here. The phrase record preserves the two lexical inputs and
the case of the dependent. No phrase-level accent or inflection is implied.
-/

def admitted (p : Particle) (xs : Stem) : Bool :=
  decide (0 < width xs) && Phonemes.slp xs != "anta" &&
    !B143.nirudakaGroup p.first (Phonemes.slp xs)

inductive Output where
  | phrase (particle dependent : Stem) (c : B024.Vibhakti)
  | compound (w : Reading)
  deriving DecidableEq, Repr

def branch (p : Particle) (xs : Stem) : B019.Form → List Output
  | .phrase => [.phrase p.phones xs .abl]
  | .joined .avyayibhava => (readings p xs).map Output.compound
  | _ => []

def derive (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) : List Output :=
  if admitted p xs then (construction p s d t).flatMap (branch p xs) else []

def slp (p : Particle) (text : String) (s : Sense) (d t : Nat) : List Output :=
  match Phonemes.readSLP? text with
  | some xs => derive p xs s d t
  | none => []

def Valid (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) : Prop :=
  admitted p xs = true ∧ s = .exclusion ∧ d = t

instance (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) : Decidable (Valid p xs s d t) :=
  inferInstanceAs (Decidable (admitted p xs = true ∧ s = .exclusion ∧ d = t))

-- coverage: 2.1.11 | outcomes | The productive exclusion compound retains the corresponding phrase without assigning that phrase a compound accent.
-- connects: Panini.Batch.B019 | Panini.Derivation.WordAccent | outcomes | Only the joined branch receives the accent attached to its full phone list.
theorem outcomes (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) :
    derive p xs s d t =
      if Valid p xs s d t then
        (readings p xs).map Output.compound ++ [.phrase p.phones xs .abl]
      else [] := by
  unfold derive
  rw [construction_eq]
  by_cases h : admitted p xs = true <;> by_cases hs : s = .exclusion ∧ d = t <;>
    simp [Valid, h, hs, branch]

/-- Exactly one compound and one uncompounded phrase, or no results.
There is no second compound reading from a defeated earlier accent. -/
theorem count (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) :
    (derive p xs s d t).length = if Valid p xs s d t then 2 else 0 := by
  rw [outcomes]
  split <;> simp [(round_trip p xs).2.1]

theorem compound_iff (p : Particle) (xs : Stem) (s : Sense) (d t : Nat) (w : Reading) :
    .compound w ∈ derive p xs s d t ↔
      Valid p xs s d t ∧ erase w = p.phones ++ xs ∧ aligned w ∧
        contour w = shape (width (p.phones ++ xs)) (position p xs) := by
  rw [outcomes]
  split <;> simp_all [reading_iff]

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B024 | slp_iff | A successful compound reading recovers the exact SLP1 right member and a valid dependent link.
theorem slp_iff (p : Particle) (text : String) (s : Sense) (d t : Nat) (w : Reading) :
    .compound w ∈ slp p text s d t ↔
      ∃ xs, Phonemes.slp xs = text ∧ Valid p xs s d t ∧
      erase w = p.phones ++ xs ∧ aligned w ∧
        contour w = shape (width (p.phones ++ xs)) (position p xs) := by
  simp only [← Phonemes.readSLP_iff]
  unfold slp
  cases Phonemes.readSLP? text <;> simp [compound_iff]

/-- Complement of the first-member and final placements within the
eligible words. Checking the local spelling determines whether a boundary
peak survived, even when the second member is given in SLP1. -/
theorem boundary_iff {p : Particle} {xs : Stem} {s : Sense} {d t : Nat} {w : Reading}
    (h : .compound w ∈ derive p xs s d t) :
    recover w = 3 ↔ Nasal.spell xs ∈ B140.avyayiEnds ∧ ¬(p = .pari ∧ xs ∈ banks) := by
  have hc := ((compound_iff _ _ _ _ _ _).mp h).2.2.2
  rw [recover, hc, (shape_spec _ _ (position_range p xs).1 (position_range p xs).2).2.1,
    (position_iff p xs).2.1, ← overlap]
  by_cases hm : Nasal.spell xs ∈ B140.avyayiEnds <;> simp [hm]

-- connects: Panini.Batch.B135 | Panini.Batch.B143 | bank_stages | For either bank the successive one-based peaks are 1, 3, 4, and the annotated result keeps only 4.
theorem bank_stages (xs : Stem) (h : xs ∈ banks) :
    initial .pari xs = [1] ∧ intermediate .pari xs = [3] ∧
      (readings .pari xs).map recover = [4] ∧
      (readings .apa xs).map recover = [3] := by
  obtain ⟨hm, ht⟩ := (overlap .pari xs).mpr ⟨rfl, h⟩
  have ha : Phonemes.slp xs ∉ late .apa :=
    fun he => by cases ((overlap .apa xs).mp ⟨hm, he⟩).1
  rw [initial_eq, intermediate_eq, (round_trip .pari xs).1, (round_trip .apa xs).1,
    sites_eq, sites_eq]
  simp [position, hm, ht, ha, head_width xs hm]

/-- Inspect only the compound outcomes when displaying a position. -/
def indices (outputs : List Output) : List Nat := outputs.filterMap fun
  | .compound w => some (recover w)
  | .phrase .. => none

theorem exclusion_examples :
    indices (slp .pari "trigarta" .exclusion 3 3) = [1] ∧
    indices (slp .apa "sOvIra" .exclusion 1 1) = [1] ∧
    indices (slp .pari "tUla" .exclusion 0 0) = [3] ∧
    indices (slp .pari "kUla" .exclusion 0 0) = [4] ∧
    indices (slp .pari "maRqala" .exclusion 2 2) = [5] ∧
    indices (slp .pari "vana" .exclusion 2 2) = [4] ∧
    indices (slp .apa "muKa" .exclusion 2 2) = [4] ∧
    indices (slp .apa "lANgala" .exclusion 2 2) = [5] := by decide

theorem phone_example :
    slp .pari "kUla" .exclusion 0 0 =
      [.compound [(.listed .p, none), (.listed .a, some .low),
        (.listed .r, none), (.listed .i, some .low),
        (.listed .k, none), (.uu, some .low),
        (.listed .l, none), (.listed .a, some .udatta)],
       .phrase Particle.pari.phones [.listed .k, .uu, .listed .l, .listed .a] .abl] := by
  decide

theorem negative_examples :
    slp .pari "kUla" .indication 0 0 = [] ∧
    slp .pari "kUla" .exclusion 0 1 = [] ∧
    slp .apa "k" .exclusion 0 0 = [] ∧
    slp .apa "muKa!" .exclusion 0 0 = [] ∧
    slp .pari "anta" .exclusion 0 0 = [] := by decide

end Panini.Derivation.SecondMemberAccent
