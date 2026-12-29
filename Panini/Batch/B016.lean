import Std

/-!
# When a word is called gati (1.4.60–79)

The inputs are analysed expressions and an optional **linked** verbal root.
An adjacent verb alone does not establish kriyāyoga. The caller distinguishes
homonyms, meanings, morphology and the extent of a sound imitation. Here
we decide how those facts combine. We cover just gati and the coexisting
upasarga of 1.4.59–60, before any competing karmapravacanīya designation.
An absence means no designation from this fragment. It says nothing about
grammaticality. No vārttika additions to the prādi list or Vedic extensions
are included. We do not count derivations or decide sandhi or accent.

Text and inherited terms, entries 301–320 in the pinned recension:
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The Kāśikā on 1.4.58–79 supplies the list of prādis, sense glosses,
inheritance and counterexamples used below:
https://sa.wikisource.org/wiki/काशिका/प्रथमोऽध्यायः/चतुर्थः_पादः
-/

namespace Panini.Batch.B016

/-- Restricted to the indicated uses of the roots. gam, i and dhāv
mean go, go and run respectively. vac is a speech root distinct from vad. -/
inductive Verb where
  | kr | bhu | as | gam | i | dhav | vad | vac | han | pac
  deriving DecidableEq, Repr

def becomingVerbs : List Verb := [.kr, .bhu, .as]
def motionVerbs : List Verb := [.gam, .i, .dhav]

/-- Lexical keys before external sandhi. The āṅ key retains the marker,
as in the list on 1.4.58. manas and manasi are distinct input forms. -/
inductive Word where
  | pra | para | apa | sam | anu | ava | nis | nir | dus | dur | vi
  | aang | ni | adhi | api | ati | su | ut | abhi | prati | pari | upa
  | uri | urari | sat | asat | alam | antar | kane | manas
  | puras | astam | accha | adas | tiras | upaje | anvaje
  | saksat | mithya | lavanam | udakam
  | urasi | manasi | madhye | pade | nivacane
  | haste | panau | pradhvam | jivika | upanisad | other
  deriving DecidableEq, Repr

def pradi : List Word :=
  [.pra, .para, .apa, .sam, .anu, .ava, .nis, .nir, .dus, .dur, .vi,
   .aang, .ni, .adhi, .api, .ati, .su, .ut, .abhi, .prati, .pari, .upa]

inductive Morph where
  | indeclinable | inflected
  deriving DecidableEq, Repr

/-- One interpretation at a time. `transition` describes whether the
property expressed by the word held before and holds after the action.
`favour` records whether binding brings about the favourable arrangement.
`placement` is physical application or contact (atyādhāna). -/
inductive Sense where
  | respect | disrespect | adornment | takingPossession | satiety
  | tellingAnother | concealment | strengthening
  | transition (before after : Bool)
  | placement | marriage | favour (byBinding : Bool) | comparison | ordinary
  deriving DecidableEq, Repr

inductive Affix where
  | cvi | dac | other
  deriving DecidableEq, Repr

/-- The three input analyses are disjoint. The affixes of an already
licensed derivative run from inner to outer. The list after an imitation
starts with the next token before sandhi. -/
inductive Expression where
  | lexical (word : Word) (morph : Morph) (meaning : Sense)
  | derived (affixes : List Affix)
  | imitation (following : List String)
  deriving DecidableEq, Repr

def particle (w : Word) (s : Sense := .ordinary) : Expression :=
  .lexical w .indeclinable s

/-- For prādi the indeclinable particle use is assumed non-substantival. -/
def isPreverb : Expression → Bool
  | .lexical w m _ => decide (w ∈ pradi) && decide (m = .indeclinable)
  | _ => false

/-- 1.4.61–71 and 1.4.77–79. Of ūryādi we take just ūrī and urarī
in the readings given by the Kāśikā. The restriction to kṛ, bhū,
as for these two follows its explanation by association with cvi and ḍāc.
1.4.71 is deliberately applied to kṛ here, before 1.4.72 is considered. -/
def obligatoryBase (v : Verb) : Expression → Bool
  | .lexical .uri .indeclinable _ | .lexical .urari .indeclinable _ =>
      decide (v ∈ becomingVerbs)
  | .derived xs =>
      decide (v ∈ becomingVerbs ∧ (xs.getLast? = some .cvi ∨ xs.getLast? = some .dac))
  | .imitation xs => decide (xs.head? ≠ some "iti")
  | .lexical .sat _ s => decide (s = .respect)
  | .lexical .asat _ s => decide (s = .disrespect)
  | .lexical .alam _ s => decide (s = .adornment)
  | .lexical .antar _ s => decide (s ≠ .takingPossession)
  | .lexical .kane _ s | .lexical .manas _ s => decide (s = .satiety)
  | .lexical .puras m _ | .lexical .astam m _ => decide (m = .indeclinable)
  | .lexical .accha m _ =>
      decide (m = .indeclinable ∧ (v ∈ motionVerbs ∨ v = .vad))
  | .lexical .adas _ s => decide (s ≠ .tellingAnother)
  | .lexical .tiras _ s => decide (s = .concealment)
  | .lexical .haste _ s | .lexical .panau _ s => decide (v = .kr ∧ s = .marriage)
  | .lexical .pradhvam .indeclinable s => decide (v = .kr ∧ s = .favour true)
  | .lexical .jivika _ s | .lexical .upanisad _ s =>
      decide (v = .kr ∧ s = .comparison)
  | _ => false

/-- 1.4.72–76. We read upāje and anvāje in the Kāśikā's sense of
giving strength to the weak. For 1.4.74 we take four examples and the
vārttika's cvi *sense* without the suffix. The actual suffix is treated
in 1.4.61. The gaṇa overlap of prādus and āvis is outside this sample.
https://sanskritvidya.com/panini/1/4/74 -/
def optionalWithKr : Expression → Bool
  | .lexical .tiras _ s => decide (s = .concealment)
  | .lexical .upaje .indeclinable s | .lexical .anvaje .indeclinable s =>
      decide (s = .strengthening)
  | .lexical .saksat _ s | .lexical .mithya _ s
  | .lexical .lavanam _ s | .lexical .udakam _ s =>
      decide (s = .transition false true)
  | .lexical .urasi _ s | .lexical .manasi _ s | .lexical .madhye _ s
  | .lexical .pade _ s | .lexical .nivacane _ s => decide (s ≠ .placement)
  | _ => false

inductive Gati where
  | absent | required | optional
  deriving DecidableEq, Repr

structure Result where
  gati : Gati
  upasarga : Bool
  deriving DecidableEq, Repr

/-- Resolve co-designation, the optional exception to 1.4.71 and the
optional additions in one operation. A choice is represented only once. -/
def classify (x : Expression) : Option Verb → Result
  | none => ⟨.absent, false⟩
  | some v =>
      if isPreverb x then ⟨.required, true⟩
      else if optionalWithKr x && decide (v = .kr) then ⟨.optional, false⟩
      else if obligatoryBase v x then ⟨.required, false⟩
      else ⟨.absent, false⟩

/-- Project to the distinct gati decisions available for a linked verb. -/
def paths (x : Expression) (v : Verb) : List Bool :=
  match (classify x (some v)).gati with
  | .absent => [false]
  | .required => [true]
  | .optional => [true, false]

theorem unlinked (x : Expression) : classify x none = ⟨.absent, false⟩ := rfl

theorem paths_nonempty_nodup (x : Expression) (v : Verb) :
    paths x v ≠ [] ∧ (paths x v).Nodup := by
  unfold paths
  cases (classify x (some v)).gati <;> decide

-- coverage: 1.4.60 | combinedDesignation | The 22 prādi particles retain upasarga together with obligatory gati exactly when linked to a verb.
theorem combinedDesignation (w : Word) (m : Morph) (s : Sense) (v : Option Verb) :
    classify (.lexical w m s) v = ⟨.required, true⟩ ↔
      v ≠ none ∧ m = .indeclinable ∧ w ∈ pradi := by
  cases v with
  | none => simp [classify]
  | some v =>
      simp only [classify]
      split
      · rename_i h
        cases m <;> simp [isPreverb] at h ⊢
        exact h
      · rename_i h
        have h' : ¬ (m = .indeclinable ∧ w ∈ pradi) := by
          cases m <;> simp [isPreverb] at h ⊢
          exact h
        split <;> simp [h']
        split <;> simp

theorem optional_iff (x : Expression) (v : Verb) :
    paths x v = [true, false] ↔
      isPreverb x = false ∧ optionalWithKr x = true ∧ v = .kr := by
  cases hp : isPreverb x <;> cases ho : optionalWithKr x <;>
    cases hb : obligatoryBase v x <;> by_cases hv : v = .kr <;> simp_all [paths, classify]

theorem mandatory_iff (x : Expression) (v : Verb) :
    paths x v = [true] ↔
      isPreverb x = true ∨
      (¬ (optionalWithKr x = true ∧ v = .kr) ∧ obligatoryBase v x = true) := by
  cases hp : isPreverb x <;> cases ho : optionalWithKr x <;>
    cases hb : obligatoryBase v x <;> by_cases hv : v = .kr <;> simp_all [paths, classify]

/-- No optional reading or negative result in this fragment keeps upasarga. -/
theorem upasargaRequiresGati (x : Expression) (v : Option Verb)
    (hu : (classify x v).upasarga = true) : (classify x v).gati = .required := by
  cases v with
  | none => contradiction
  | some v =>
      simp only [classify] at hu ⊢
      split at hu
      · rename_i h
        simp [h]
      · split at hu
        · contradiction
        · split at hu <;> contradiction

/-- The distinction between prāptavibhāṣā and an optional addition.
Across *all* analyses in the sample, 1.4.72 is the unique conversion
of an independently required designation into a choice. -/
theorem soleOverride (x : Expression) (v : Verb) :
    paths x v = [true, false] ∧ obligatoryBase v x = true ↔
      v = .kr ∧ ∃ m, x = .lexical .tiras m .concealment := by
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨_, ho, rfl⟩ := (optional_iff x v).mp h
    refine ⟨rfl, ?_⟩
    cases x with
    | lexical w m s =>
        refine ⟨m, ?_⟩
        cases w <;> simp [optionalWithKr, obligatoryBase] at ho hb ⊢
        exact ho
    | derived xs | imitation xs => contradiction
  · rintro ⟨rfl, m, rfl⟩
    exact ⟨(optional_iff _ _).mpr ⟨rfl, rfl, rfl⟩, rfl⟩

private theorem single (x : Expression) (v : Verb) (hp : isPreverb x = false)
    (ho : optionalWithKr x = false) :
    paths x v = [obligatoryBase v x] := by
  cases hb : obligatoryBase v x <;> simp [paths, classify, hp, ho, hb]

private theorem addition (x : Expression) (v : Verb) (hp : isPreverb x = false)
    (hb : obligatoryBase v x = false) :
    paths x v = if optionalWithKr x = true ∧ v = .kr then [true, false] else [false] := by
  simp [paths, classify, hp, hb]
  by_cases h : optionalWithKr x = true ∧ v = .kr <;> simp [h]

/-! ## The obligatory cases and their exclusions -/

-- coverage: 1.4.61 | becoming | Covers ūrī and urarī and checks the outer affix of arbitrary cvi or ḍāc derivations against kṛ, bhū, as.
theorem becoming (v : Verb) (xs : List Affix) (a : Affix) :
    paths (particle .uri) v = [decide (v ∈ becomingVerbs)] ∧
    paths (particle .urari) v = [decide (v ∈ becomingVerbs)] ∧
    paths (.derived (xs ++ [a])) v =
      [decide (v ∈ becomingVerbs ∧ (a = .cvi ∨ a = .dac))] := by
  refine ⟨single (particle .uri) v rfl rfl, single (particle .urari) v rfl rfl, ?_⟩
  rw [single _ _ rfl rfl]
  simp [obligatoryBase]

-- coverage: 1.4.62 | echoIti | An analysed imitation tests the immediately following token for iti regardless of the remaining sequence.
theorem echoIti (v : Verb) (xs : List String) :
    paths (.imitation xs) v = [true] ↔ ¬ ∃ rest, xs = "iti" :: rest := by
  rw [single _ _ rfl rfl]
  cases xs <;> simp [obligatoryBase]

-- coverage: 1.4.63 | respectPair | Sat and asat take respectively respect and disrespect with a linked verb.
theorem respectPair (v : Verb) (s : Sense) :
    paths (particle .sat s) v = [decide (s = .respect)] ∧
    paths (particle .asat s) v = [decide (s = .disrespect)] :=
  ⟨single (particle .sat s) v rfl rfl, single (particle .asat s) v rfl rfl⟩

-- coverage: 1.4.64 | ornament | Alam qualifies only for the supplied adornment sense.
theorem ornament (v : Verb) (s : Sense) :
    paths (particle .alam s) v = [decide (s = .adornment)] :=
  single (particle .alam s) v rfl rfl

-- coverage: 1.4.65 | excludePossession | Antar in the sense of taking possession is excluded from the local gati designation.
theorem excludePossession (v : Verb) (s : Sense) :
    paths (particle .antar s) v = [decide (s ≠ .takingPossession)] :=
  single (particle .antar s) v rfl rfl

-- coverage: 1.4.66 | satiation | Kaṇe and manas receive gati when desire is sated in the Kāśikā reading.
theorem satiation (v : Verb) (s : Sense) :
    paths (particle .kane s) v = [decide (s = .satiety)] ∧
    paths (particle .manas s) v = [decide (s = .satiety)] :=
  ⟨single (particle .kane s) v rfl rfl, single (particle .manas s) v rfl rfl⟩

-- coverage: 1.4.67 | purasMorphology | Indeclinable puras is distinguished from a declined homonym.
theorem purasMorphology (v : Verb) (m : Morph) :
    paths (.lexical .puras m .ordinary) v = [decide (m = .indeclinable)] :=
  single (.lexical .puras m .ordinary) v rfl rfl

-- coverage: 1.4.68 | astamInheritance | Astam inherits the same indeclinability condition as puras.
theorem astamInheritance (v : Verb) (m : Morph) :
    paths (.lexical .astam m .ordinary) v = paths (.lexical .puras m .ordinary) v := by
  rw [purasMorphology]
  exact single (.lexical .astam m .ordinary) v rfl rfl

-- coverage: 1.4.69 | acchaVerbs | Accha requires indeclinability with gam, i, dhāv in motion senses or the specific root vad.
theorem acchaVerbs (v : Verb) (m : Morph) :
    paths (.lexical .accha m .ordinary) v = [true] ↔
      m = .indeclinable ∧ (v = .gam ∨ v = .i ∨ v = .dhav ∨ v = .vad) := by
  rw [single _ _ rfl rfl]
  simp [obligatoryBase, motionVerbs, or_assoc]

-- coverage: 1.4.70 | adasAudience | Adas qualifies outside a direction to another person as in the Kāśikā.
theorem adasAudience (v : Verb) (s : Sense) :
    paths (.lexical .adas .inflected s) v = [decide (s ≠ .tellingAnother)] :=
  single (.lexical .adas .inflected s) v rfl rfl

/-! ## An exception to an existing rule, then optional additions -/

-- coverage: 1.4.71 | tirasRegular | For linked roots other than kṛ, tiras requires concealment and has no alternative path.
theorem tirasRegular (v : Verb) (hv : v ≠ .kr) (s : Sense) :
    paths (particle .tiras s) v = [decide (s = .concealment)] := by
  have hp : isPreverb (particle .tiras s) = false := rfl
  simp [paths, classify, hp, hv]
  unfold particle
  by_cases h : s = .concealment <;> simp [obligatoryBase, h]

-- coverage: 1.4.72 | tirasException | Only in concealment does kṛ make the previously obligatory tiras designation optional.
theorem tirasException (s : Sense) :
    obligatoryBase .kr (particle .tiras s) = decide (s = .concealment) ∧
    paths (particle .tiras s) .kr =
      if s = .concealment then [true, false] else [false] := by
  refine ⟨rfl, ?_⟩
  have hp : isPreverb (particle .tiras s) = false := rfl
  simp [paths, classify, hp]
  unfold particle
  by_cases h : s = .concealment <;> simp [optionalWithKr, obligatoryBase, h]

-- coverage: 1.4.73 | strengtheningPair | Upāje and anvāje as particles of strengthening give both choices only with kṛ.
theorem strengtheningPair (v : Verb) (s : Sense) :
    paths (particle .upaje s) v =
      (if s = .strengthening ∧ v = .kr then [true, false] else [false]) ∧
    paths (particle .anvaje s) v =
      (if s = .strengthening ∧ v = .kr then [true, false] else [false]) := by
  constructor <;> rw [addition _ _ rfl rfl] <;> simp [particle, optionalWithKr]

-- coverage: 1.4.74 | changeOfState | Four sākṣātprabhṛti words without cvi use a false-to-true change of state and kṛ.
theorem changeOfState (w : Word) (hw : w ∈ [.saksat, .mithya, .lavanam, .udakam])
    (m : Morph) (before after : Bool) (v : Verb) :
    paths (.lexical w m (.transition before after)) v =
      if before = false ∧ after = true ∧ v = .kr then [true, false] else [false] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    rw [addition _ _ rfl rfl] <;> simp [optionalWithKr, and_assoc]

-- coverage: 1.4.75 | urasiManasi | For urasi and manasi physical contact blocks the optional designation with kṛ.
theorem urasiManasi (v : Verb) (m : Morph) (s : Sense) :
    paths (.lexical .urasi m s) v =
      (if s ≠ .placement ∧ v = .kr then [true, false] else [false]) ∧
    paths (.lexical .manasi m s) v =
      (if s ≠ .placement ∧ v = .kr then [true, false] else [false]) := by
  constructor <;> rw [addition _ _ rfl rfl] <;> simp [optionalWithKr]

-- coverage: 1.4.76 | placementInheritance | Madhye, pade and nivacane inherit both the contact exclusion and the optional kṛ environment.
theorem placementInheritance (w : Word) (hw : w ∈ [.madhye, .pade, .nivacane])
    (v : Verb) (m : Morph) (s : Sense) :
    paths (.lexical w m s) v =
      if s ≠ .placement ∧ v = .kr then [true, false] else [false] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> rw [addition _ _ rfl rfl] <;> simp [optionalWithKr]

/-! ## Nityam ends the optional scope but retains kṛ -/

-- coverage: 1.4.77 | marriage | Haste and pāṇau with kṛ in the marriage sense require the designated path.
theorem marriage (v : Verb) (s : Sense) (m : Morph) :
    paths (.lexical .haste m s) v = [decide (v = .kr ∧ s = .marriage)] ∧
    paths (.lexical .panau m s) v = [decide (v = .kr ∧ s = .marriage)] :=
  ⟨single (.lexical .haste m s) v rfl rfl, single (.lexical .panau m s) v rfl rfl⟩

-- coverage: 1.4.78 | binding | Indeclinable prādhvam with kṛ requires a favourable arrangement brought about by binding.
theorem binding (v : Verb) (byBinding : Bool) :
    paths (particle .pradhvam (.favour byBinding)) v =
      [decide (v = .kr ∧ byBinding = true)] := by
  rw [single _ _ rfl rfl]
  simp [obligatoryBase, particle]

-- coverage: 1.4.79 | likeness | Jīvikā and upaniṣad with kṛ qualify obligatorily for a supplied comparison meaning.
theorem likeness (v : Verb) (s : Sense) (m : Morph) :
    paths (.lexical .jivika m s) v = [decide (v = .kr ∧ s = .comparison)] ∧
    paths (.lexical .upanisad m s) v = [decide (v = .kr ∧ s = .comparison)] :=
  ⟨single (.lexical .jivika m s) v rfl rfl, single (.lexical .upanisad m s) v rfl rfl⟩

/-! ## Applications to the Kāśikā's examples

For a positive, otherwise licensed kṛ gerund assume the gati compound
is the only possible source of lyap. We project just the two **right
members** seen in the Kāśikā. Thus no visarga, spacing of the left
member, or independent proof of 2.2.18 or 7.1.37 is implied here.
https://sanskritvidya.com/panini/2/2/18
https://sanskritvidya.com/panini/7/1/37
-/

def gerunds (x : Expression) : List String :=
  (paths x .kr).map (fun g => if g then "kṛtya" else "kṛtvā")

theorem gerundAlternation (x : Expression) :
    gerunds x = ["kṛtya", "kṛtvā"] ↔
      isPreverb x = false ∧ optionalWithKr x = true := by
  have alternatives : gerunds x = ["kṛtya", "kṛtvā"] ↔ paths x .kr = [true, false] := by
    unfold gerunds paths
    cases (classify x (some .kr)).gati <;> decide
  rw [alternatives, optional_iff]
  simp

theorem gerundTests :
    gerunds (particle .tiras .concealment) = ["kṛtya", "kṛtvā"] ∧
    gerunds (particle .tiras) = ["kṛtvā"] ∧
    gerunds (particle .lavanam (.transition false true)) = ["kṛtya", "kṛtvā"] ∧
    gerunds (.derived [.cvi]) = ["kṛtya"] ∧
    gerunds (.lexical .pade .inflected .placement) = ["kṛtvā"] ∧
    gerunds (.lexical .haste .inflected .marriage) = ["kṛtya"] ∧
    gerunds (.lexical .haste .inflected .ordinary) = ["kṛtvā"] := by decide

theorem boundaryTests :
    paths (.imitation ["iti", "kṛtvā"]) .kr = [false] ∧
    paths (.imitation ["karoti", "iti"]) .kr = [true] ∧
    paths (.derived [.cvi, .other]) .kr = [false] ∧
    paths (.derived [.dac]) .gam = [false] ∧
    paths (particle .accha) .vad = [true] ∧
    paths (particle .accha) .vac = [false] ∧
    paths (.lexical .accha .inflected .ordinary) .gam = [false] ∧
    paths (particle .manas .satiety) .han = [true] ∧
    paths (particle .manasi .satiety) .han = [false] := by decide

end Panini.Batch.B016
