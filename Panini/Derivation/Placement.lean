import Panini.Indeclinables
import Panini.Integration.Nasal
import Panini.Integration.Strong
import Panini.Batch.B004
import Panini.Batch.B007
import Panini.Batch.B008
import Panini.Batch.B035
import Panini.Batch.B123
import Panini.Batch.B126
import Panini.Batch.B162
import Panini.Batch.B199

/-!
# A short vowel and the host of an augment

Two local paths share the short iK inventory and the same marker analysis.
In the root prach, r gives ṛ and the short vowel before ch receives tuk.
In ordinary neuter stems final eC gives i or u. Compare stem num before
the dual with initial nuṭ of genitive plural ām. Keep the two hosts
separate even when erasing their boundary would give the same local n.

Inputs are licensed lexical analyses. The location rules do not by
themselves authorize an augment or vowel change. Use normalized taught
tũk, nũṭ and nũm with an indicatory u, with no accent decisions. Only
these three augments are decoded. Exclude exceptional mit placement
such as in masj. All inversions are at the indicated step, before any
other process has had an opportunity to erase the evidence.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.45.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.46.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.48.htm
* https://egyankosh.ac.in/bitstream/123456789/66342/1/Block-1.pdf#page=18
-/

namespace Panini.Derivation.Placement

open Batch
open B163 (Phone Stem)
open Substitution (AugmentMark augment)

inductive Instruction where
  | tuk | nut | num
  deriving DecidableEq, Repr

def Instruction.phones (i : Instruction) (tone : B008.Accent) : List B008.Phone :=
  let first : B008.Manner := if i = .tuk then .voiceless else .nasal
  let last : B008.Consonant := match i with
    | .tuk => .stop .velar .voiceless
    | .nut => .stop .retroflex .voiceless
    | .num => .stop .labial .nasal
  [.c (.stop .dental first), .v .u tone true, .c last]

/-- Require the right markers in the original analysis, including the
surviving dental. There is no interpretation for a bare spoken n. -/
def instruction? (d : B008.Domain) (xs : List B008.Phone) :
    Option (AugmentMark × Phone) :=
  match B008.analyse d xs with
  | [.kept (.c (.stop .dental first)), .marker (.v .u _ true),
     .marker (.c (.stop place manner))] =>
    match first, place, manner with
    | .voiceless, .velar, .voiceless => some (.kit, .listed .t)
    | .nasal, .retroflex, .voiceless => some (.«ṭit», .listed .n)
    | .nasal, .labial, .nasal => some (.mit, .listed .n)
    | _, _, _ => none
  | _ => none

def Instruction.mark : Instruction → AugmentMark
  | .tuk => .kit | .nut => .«ṭit» | .num => .mit

def Instruction.extra : Instruction → Phone
  | .tuk => .listed .t | .nut | .num => .listed .n

-- coverage: 1.3.2 | markers | The taught nasal u belongs to the lost material of these three augments at every modeled accent.
-- coverage: 1.3.3 | markers | Recognize final k, ṭ and m on the original non-inflectional instructions.
-- coverage: 1.3.9 | markers | Erasure leaves the dental alone, with no marker analysis in prose.
-- connects: Panini.Batch.B008 | Panini.Substitution | markers | Decode placement from the analyzed instruction before projecting the surviving dental.
theorem markers (i : Instruction) (tone : B008.Accent) :
    instruction? .otherInstruction (i.phones tone) = some (i.mark, i.extra) ∧
    B008.surface .otherInstruction (i.phones tone) =
      [.c (.stop .dental (if i = .tuk then .voiceless else .nasal))] ∧
    instruction? .prose (i.phones tone) = none := by
  cases i <;> exact ⟨rfl, rfl, rfl⟩

def place (i : Instruction) (xs : Stem) : Option Stem := do
  let (mark, extra) ← instruction? .otherInstruction (i.phones .unspecified)
  augment B163.vowel mark [extra] xs

theorem place_eq (i : Instruction) (xs : Stem) :
    place i xs = augment B163.vowel i.mark [i.extra] xs := by
  rw [place, (markers i _).1]
  rfl

-- coverage: 1.1.46 | edges | The analyzed nuṭ prefixes its host and tuk appends to its own host, without deleting any phone.
-- connects: Panini.Batch.B008 | Panini.Substitution | edges | Final markers in normalized instructions determine opposite edges for arbitrary hosts.
theorem edges (xs : Stem) :
    place .nut xs = some (.listed .n :: xs) ∧
    place .tuk xs = some (xs ++ [.listed .t]) := ⟨rfl, rfl⟩

-- coverage: 1.1.47 | num_domain | For ordinary num the last vowel is the unique anchor, and a vowelless host fails.
-- connects: Panini.Batch.B008 | Panini.Integration.Nasal | num_domain | On a host containing a vowel, the m recovered in num yields exactly B163 nasal insertion.
theorem num_domain (xs : Stem) :
    place .num xs = (if xs.any B163.vowel then some (B163.num xs) else none) := by
  rw [place_eq]
  exact Integration.Nasal.placement_eq xs (.listed .n)

/-- Reverse the edit at the last vowel. A later n in the consonant
tail must never be mistaken for the inserted one. -/
def removeNum : Stem → Option Stem
  | [] => none
  | x :: xs =>
    if xs.any B163.vowel then (removeNum xs).map (x :: ·)
    else if B163.vowel x then
      match xs with
      | .listed .n :: rest => some (x :: rest)
      | _ => none
    else none

theorem remove_num {xs ys : Stem} (h : place .num xs = some ys) : removeNum ys = some xs := by
  rw [place_eq] at h
  obtain ⟨pre, v, tail, rfl, hv, ht, rfl⟩ := Substitution.mit_iff.mp h
  clear h
  have hn : tail.any B163.vowel = false := by simpa [List.any_eq_false] using ht
  have hd : B163.vowel (.listed .n) = false := by decide
  change removeNum (pre ++ v :: .listed .n :: tail) = _
  induction pre with
  | nil => simp [removeNum, hn, hv, hd]
  | cons x pre ih => simp [removeNum, List.any_append, hv, ih]

/-- Every accepted reverse analysis also replays exactly. -/
theorem remove_num_iff (xs ys : Stem) : removeNum ys = some xs ↔ place .num xs = some ys := by
  refine ⟨?_, remove_num⟩
  induction ys generalizing xs with
  | nil => simp [removeNum]
  | cons x ys ih =>
    intro h
    rw [removeNum.eq_def] at h
    dsimp only at h
    split at h
    · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some.mp h
      have he := ih _ ht
      rw [place_eq] at he ⊢
      change Substitution.afterLast B163.vowel [Phone.listed .n] tail = some ys at he
      change Substitution.afterLast B163.vowel [Phone.listed .n] (x :: tail) = _
      rw [Substitution.afterLast, he]
    · rename_i hn
      split at h
      · rename_i hv
        split at h
        · rename_i rest
          obtain rfl := Option.some.inj h
          have hr : ∀ z ∈ rest, B163.vowel z = false := by
            simpa [List.any_eq_false, show B163.vowel (.listed .n) = false by decide] using hn
          exact Substitution.mit_at_last_vowel [] rest x hv hr
        · contradiction
      · contradiction

theorem place_injective (i : Instruction) {xs ys out : Stem}
    (h : place i xs = some out) (g : place i ys = some out) : xs = ys := by
  cases i with
  | num => exact Option.some.inj ((remove_num h).symm.trans (remove_num g))
  | nut => simpa [(edges _).1] using h.trans g.symm
  | tuk => simpa [(edges _).2] using h.trans g.symm

/-! ## Which change produced the short iK vowel? -/

-- coverage: 1.1.48 | short_iff | The four eC sources split into two pairs under prescribed shortening. All other literal sounds are rejected.
theorem short_iff (x dst : Sound) :
    dst ∈ Substitution.shortenEC x ↔
      ((x = .e ∨ x = .ai) ∧ dst = .i) ∨ ((x = .o ∨ x = .au) ∧ dst = .u) := by
  rw [Substitution.shortenEC_eq]
  cases x <;> simp

-- coverage: 1.1.45 | common_range | Only i and u occur both as the corresponding iK for a glide and as the prescribed short substitute of an eC sound.
-- connects: Panini.Indeclinables | Panini.Substitution | common_range | Classify the intersection of the independently computed ranges for every literal sound.
theorem common_range (dst : Sound) :
    ((∃ x, Indeclinables.samprasarana? x = some dst) ∧
      (∃ x, dst ∈ Substitution.shortenEC x)) ↔ dst = .i ∨ dst = .u := by
  constructor
  · rintro ⟨_, x, h⟩
    exact (short_iff x dst).mp h |>.imp And.right And.right
  · rintro (rfl | rfl)
    · exact ⟨⟨.y, rfl⟩, ⟨.e, by decide⟩⟩
    · exact ⟨⟨.v, rfl⟩, ⟨.o, by decide⟩⟩

/-- A glide can be recovered given the type of operation. In contrast,
even known shortening leaves two possible eC sources for each output. -/
theorem source_ambiguity {x dst : Sound} (h : dst ∈ Substitution.shortenEC x) :
    (∃ glide, Indeclinables.samprasarana? glide = some dst ∧
      ∀ z, Indeclinables.samprasarana? z = some dst → z = glide) ∧
    ∃ z, z ≠ x ∧ dst ∈ Substitution.shortenEC z := by
  rw [short_iff] at h
  rcases h with (⟨h, rfl⟩ | ⟨h, rfl⟩)
  · refine ⟨⟨.y, rfl, fun _ hg => Indeclinables.samprasarana_injective hg rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨.ai, by decide⟩
    · exact ⟨.e, by decide⟩
  · refine ⟨⟨.v, rfl, fun _ hg => Indeclinables.samprasarana_injective hg rfl⟩, ?_⟩
    rcases h with rfl | rfl
    · exact ⟨.au, by decide⟩
    · exact ⟨.o, by decide⟩

/-! ## The neuter path

Supply a vowel-final ordinary neuter stem, with no independently
subordinate go, feminine affix, pronominal or optional common-gender rule.
Use only the dual in śī and genitive plural in ām. For the latter,
first attach nuṭ to ām and then lengthen before the resulting nām.
Outputs precede ṇatva. SLP1 is used for comparison with B151 and B162.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.54.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.3.htm
-/

inductive EC where
  | e | ai | o | au
  deriving DecidableEq, Repr

def EC.sound : EC → Sound
  | .e => .e | .ai => .ai | .o => .o | .au => .au

def EC.vowel : EC → B007.Vowel
  | .e => .e | .ai => .ai | .o => .o | .au => .au

def EC.short : EC → Sound
  | .e | .ai => .i | .o | .au => .u

/-- A partial change. No stem designation or no neuter reading means
that this particular shortening has no output. -/
def shortened (d : B007.Formation) (g : B007.Gender) (x : EC) : List Sound :=
  if B007.isStem d ∧ g = .neuter then Substitution.shortenEC x.sound else []

-- coverage: 1.2.47 | shortening | For any formation in B007, the ordinary final eC change requires a neuter stem and agrees with its independently rendered final.
-- connects: Panini.Batch.B007 | Panini.Substitution | shortening | The neuter prescription and nearest short iK agree for arbitrary preceding material and all four vowels.
theorem shortening (d : B007.Formation) (g : B007.Gender) (x : EC) (pre : String) :
    shortened d g x = (if B007.isStem d ∧ g = .neuter then [x.short] else []) ∧
    B007.realize d g false .none pre (.bare "" x.vowel) =
      pre ++ Integration.Nasal.iast (.listed
        (if B007.isStem d ∧ g = .neuter then x.short else x.sound)) := by
  cases hs : B007.isStem d <;> cases g <;> cases x <;>
    simp [shortened, B007.realize, B007.resolveFinal, hs, B007.FinalMember.body,
      B007.FinalMember.vowel] <;> first | rfl | exact ⟨rfl, rfl⟩

def stemWithNum (pre : Stem) (dst : Sound) : Option Stem := place .num (pre ++ [.listed dst])

-- coverage: 7.1.73 | dual_stem | After eC shortening, the stem with num agrees with the ordinary neuter dual in both direct cases.
-- connects: Panini.Batch.B163 | Panini.Substitution | dual_stem | The shortened vowel licenses exactly one stem nasal, placed by the decoded m marker.
theorem dual_stem (pre : Stem) {x dst : Sound} (h : dst ∈ Substitution.shortenEC x) :
    stemWithNum pre dst = some (pre ++ [.listed dst, .listed .n]) ∧
    B163.neuterBase (pre ++ [.listed dst]) .au = B163.one (pre ++ [.listed dst, .listed .n]) ∧
    B163.neuterBase (pre ++ [.listed dst]) .auT = B163.one (pre ++ [.listed dst, .listed .n]) := by
  have hi : dst ∈ decode .i 2 := (Indeclinables.samprasarana_range dst).mp
    (by obtain ⟨glide, hg, _⟩ := (source_ambiguity h).1; exact ⟨glide, hg⟩)
  have hv : B163.vowel (.listed dst) = true := by
    rcases (short_iff x dst).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  refine ⟨Substitution.mit_at_last_vowel pre [] _ hv (by simp), ?_⟩
  simp [B163.ik_paradigm pre (.listed dst) hi]

def am : Stem := [.aa, .listed .m]

def slp (s : Stem) := s.map Integration.Strong.slp

/-- Keep the boundary until the nām test, taking the suffix from
placement, not by looking for an n anywhere in the flattened output. -/
def lengthen (stem affix : Stem) : List (List Char) :=
  let e : B151.Ending := if slp affix = 'n' :: B162.am then .nAm else .bareAm
  (B151.nominal .ordinary e .lexical (slp stem).reverse).map (·.reverse ++ slp affix)

-- coverage: 7.1.54 | genitive | The dental of nuṭ prefixes the genitive plural ending after i or u from neuter shortening.
-- coverage: 6.4.3 | genitive | The resulting nām induces final lengthening, contrasting the unaugmented suffix.
-- connects: Panini.Batch.B162 | Panini.Batch.B151 | genitive | Decode the initial augment, verify both hosts against the ām rule and feed the augmented suffix to lengthening.
theorem genitive (pre : Stem) {x dst : Sound} (h : dst ∈ Substitution.shortenEC x) :
    let base := pre ++ [Phone.listed dst]
    (place .nut am).toList.map (fun a => (slp base, slp a)) =
      B162.amStep .speech .genPlural .ordinary .basic (slp base) ∧
    (place .nut am).toList.flatMap (lengthen base) =
      [slp pre ++ [if dst = .i then 'I' else 'U', 'n', 'A', 'm']] ∧
    lengthen base am = [slp base ++ ['A', 'm']] := by
  have info : "aiufx".toList.contains (Integration.Strong.slp (.listed dst)) = true := by
    rcases (short_iff x dst).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  dsimp only
  constructor
  · simp only [slp, List.map_append, List.map_cons, List.map_nil,
      (B162.shortAndFeminine .speech _ _ info).1]
    rfl
  · have bare : ∀ tail, B151.nominal .ordinary .bareAm .lexical ('u' :: tail) = ['u' :: tail] := fun _ => rfl
    rcases (short_iff x dst).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [lengthen, bare, (edges _).1, slp, am, B162.am, Integration.Strong.slp,
        B165.letter, B151.namFinals]

inductive Slot where
  | directDual | genitivePlural
  deriving DecidableEq, Repr

def nominal (d : B007.Formation) (g : B007.Gender) (pre : Stem) (x : EC)
    (slot : Slot) : List (List Char) :=
  (shortened d g x).flatMap fun dst =>
    match slot with
    | .directDual => (stemWithNum pre dst).toList.map (fun stem => slp (stem ++ [.ii]))
    | .genitivePlural => (place .nut am).toList.flatMap (lengthen (pre ++ [.listed dst]))

-- connects: Panini.Batch.B007 | Panini.Batch.B151 | nominal_paths | Both stem paths depend on ordinary eC shortening, but only the genitive has the input to nām lengthening.
theorem nominal_paths (d : B007.Formation) (hd : B007.isStem d = true)
    (pre : Stem) (x : EC) :
    nominal d .neuter pre x .directDual = [slp pre ++ [B165.letter x.short, 'n', 'I']] ∧
    nominal d .neuter pre x .genitivePlural =
      [slp pre ++ [if x.short = .i then 'I' else 'U', 'n', 'A', 'm']] := by
  have hs : shortened d .neuter x = [x.short] := by
    simp [(shortening d .neuter x "").1, hd]
  have hp : x.short ∈ Substitution.shortenEC x.sound := by cases x <;> decide
  exact ⟨by simp [nominal, hs, (dual_stem pre hp).1, slp, Integration.Strong.slp, B165.letter],
    by simpa [nominal, hs] using (genitive pre hp).2.1⟩

/-- Given a fixed stem prefix and ending, the two later nasal paths
preserve exactly the distinction between i and u, never the original
difference within e/ai or within o/au. -/
theorem surviving_distinction (d : B007.Formation) (hd : B007.isStem d = true)
    (pre : Stem) (x z : EC) (slot : Slot) :
    nominal d .neuter pre x slot = nominal d .neuter pre z slot ↔ x.short = z.short := by
  cases slot <;> cases x <;> cases z <;>
    simp [(nominal_paths d hd pre _).1, (nominal_paths d hd pre _).2,
      EC.short, B165.letter]

/-- A structural counterfactual, not two licensed analyses of one case.
Erasing the boundary before subsequent rules cannot tell us which host
gained n, even with the unaugmented inputs fixed. -/
theorem boundary_lost (pre suffix : Stem) {dst : Phone} (hv : B163.vowel dst = true) :
    (place .num (pre ++ [dst])).map (· ++ suffix) =
      (place .nut suffix).map ((pre ++ [dst]) ++ ·) ∧
    (place .num (pre ++ [dst])).map (·, suffix) ≠
      (place .nut suffix).map (pre ++ [dst], ·) := by
  have h : place .num (pre ++ [dst]) = some (pre ++ [dst, .listed .n]) :=
    Substitution.mit_at_last_vowel pre [] _ hv (by simp)
  simp [h, (edges suffix).1]

example : nominal .root .neuter [] .ai .directDual = [] ∧
    nominal .simple .masculine [] .o .genitivePlural = [] ∧
    place .num [.listed .k] = none ∧
    removeNum [.listed .i, .listed .n, .listed .n] = some [.listed .i, .listed .n] := by
  decide

/-! ## The verbal path

Use prach, the tudādi root of asking, in the regular active present
with ti already selected. The comparison with śap is counterfactual.
The sound calculation after vocalization is local. It does not require
an assertion that tuk was unavailable before the root's a was contracted.
At a short vowel before ch it is the vowel itself that receives tuk.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.77.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.16.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.108.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
-/

def glideSound : B123.C → Option Sound
  | .y => some .y | .v => some .v | .r => some .r | .l => some .l
  | _ => none

def shortSound : B123.V → Option Sound
  | .a => some .a | .i => some .i | .u => some .u
  | .rv => some .«ṛ» | .lv => some .«ḷ»
  | _ => none

-- coverage: 6.1.108 | vocalized | Once licensed, the final onset glide supplies the surviving nucleus, independent of the old vowel and surrounding consonants.
-- connects: Panini.Indeclinables | Panini.Batch.B123 | vocalized | Check the correspondence of the decoded glide and the post-contraction nucleus, preserving both consonant lists.
theorem vocalized (onset coda : List B123.C) (old : B123.V) {glide : B123.C} {dst : Sound}
    (h : (glideSound glide).bind Indeclinables.samprasarana? = some dst) :
    ∃ newV, shortSound newV = some dst ∧
      B123.vocalise ⟨onset ++ [glide], old, coda⟩ = ⟨onset, newV, coda⟩ := by
  have he : (B123.glideVowel glide).bind shortSound =
      (glideSound glide).bind Indeclinables.samprasarana? := by cases glide <;> rfl
  rw [← he] at h
  cases hc : B123.glideVowel glide with
  | none => simp [hc] at h
  | some newV =>
    exact ⟨newV, by simpa [hc] using h, B123.vocalise_last onset coda glide old newV hc⟩

def beforeCh (dst : Sound) : Option Stem :=
  if (B126.Phone.p dst).short then place .tuk [.listed dst] else none

-- coverage: 6.1.73 | short_contact | In saṃhitā, the short vowel itself receives final t just before ch.
-- connects: Panini.Batch.B126 | Panini.Substitution | short_contact | At all short iK outcomes, the marked insertion on the vowel agrees with the junction on arbitrary flanks.
theorem short_contact (ctx : B126.Contact) (pre post : B126.Form)
    {dst : Sound} (h : dst ∈ decode .i 2) :
    B126.junction true ctx pre (.p dst) (.p .ch) post =
      (beforeCh dst).toList.map fun ys =>
        pre ++ (ys.map (fun x => B126.Phone.p x.base) ++ .p .ch :: post) := by
  have hs : (B126.Phone.p dst).short = true := by
    rw [decode_iK] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  rw [B126.short_ch ctx pre post _ hs, beforeCh, if_pos hs, (edges _).2]
  rfl

def signPhones : B035.Affix → List B008.Phone
  | .sha => [.c .sh, B008.oral .a]
  | .shap => [.c .sh, B008.oral .a, .c (.stop .labial .voiceless)]
  | _ => []

/-- Only the p distinction is needed by 1.2.4. The śit status of these
two signs supplies the sārvadhātuka classification. -/
def trigger (a : B035.Affix) : List B123.Marker :=
  let pieces := B008.analyse (.affix false false) (signPhones a)
  let marks : List B004.It :=
    if pieces.contains (.marker (.c (.stop .labial .voiceless))) then [.p] else []
  if pieces.contains (.marker (.c .sh)) then
    (B004.readings [.root ⟨"praC".toList, false⟩] ⟨.sarvadhatuka, .ordinary 'a', marks⟩).map
      fun reading => if reading.ngit then .ngit else .plain
  else []

def askRoot (a : B035.Affix) := (trigger a).map (B123.atMarker · B123.prach)

-- coverage: 1.2.4 | marker_matters | Only the p-less member of śa and śap triggers ṅit treatment in this comparison.
-- coverage: 6.1.16 | marker_matters | In prach the ṅit reading gives pṛch, contrasting the unmarked branch.
-- connects: Panini.Batch.B008 | Panini.Batch.B004 | marker_matters | Equal audible a with different original markers gives a different ṅit decision.
-- connects: Panini.Batch.B004 | Panini.Batch.B123 | marker_matters | Carry the transferred designation into the root change on prach.
theorem marker_matters :
    B008.surface (.affix false false) (signPhones .sha) =
      B008.surface (.affix false false) (signPhones .shap) ∧
    trigger .sha = [.ngit] ∧ trigger .shap = [.plain] ∧
    askRoot .sha = [⟨[.p], .rv, [.ch]⟩] ∧ askRoot .shap = [B123.prach] := by decide

theorem marker_not_recoverable :
    ¬ ∃ f : List B008.Phone → List B123.Block,
      ∀ a ∈ [B035.Affix.sha, .shap],
        f (B008.surface (.affix false false) (signPhones a)) = askRoot a := by
  rintro ⟨f, h⟩
  have he := (h .sha (by simp)).symm.trans
    ((congrArg f marker_matters.1).trans (h .shap (by simp)))
  exact (by decide : askRoot .sha ≠ askRoot .shap) he

/-- The returned pair is only the local contact. In particular the
consonant from tuk is not added a second time after palatalization. -/
def palatalize : Stem → Option Stem
  | [.listed .t, .listed .ch] =>
    let pair := B199.contact .internal .dental (.stop .first) .palatal (.stop .second)
    some [.listed pair.1, .listed pair.2]
  | _ => none

def finishCh (dst : Sound) : Option Stem := do
  let mid ← beforeCh dst
  let nucleus ← mid.head?
  let contact ← palatalize (mid.tail ++ [.listed .ch])
  return nucleus :: contact

-- coverage: 8.4.40 | dental_to_palatal | After a short vowel and before ch, the inserted dental t becomes c and ch is preserved.
-- connects: Panini.Batch.B126 | Panini.Batch.B199 | dental_to_palatal | The short-vowel contact produces dental t, and the following internal contact makes it palatal.
theorem dental_to_palatal {dst : Sound} (hs : (B126.Phone.p dst).short = true) :
    beforeCh dst = some [.listed dst, .listed .t] ∧
    finishCh dst = some [.listed dst, .listed .c, .listed .ch] := by
  have h : beforeCh dst = some [.listed dst, .listed .t] := by
    rw [beforeCh, if_pos hs, (edges _).2]
    rfl
  exact ⟨h, by rw [finishCh, h]; rfl⟩

/-- Realize the single post-contraction root pattern p + vowel + ch.
The nucleus, not the lexical root spelling, determines the vocalism. -/
def realizeAsk (q : B123.Block) : Option Stem := do
  guard (q.onset = [.p] ∧ q.coda = [.ch])
  let dst ← shortSound q.vowel
  return .listed .p :: (← finishCh dst)

def ask (following : B035.Following) (ending : String) : List String :=
  (B035.vikarana .tudadi "prach" none .ordinary following).flatMap fun stage =>
    ((askRoot stage.sign).filterMap realizeAsk).map fun root =>
      Integration.Nasal.spell root ++ B035.body stage.sign ++ ending

-- coverage: 3.1.77 | present | The regular agent-present sign of tudādi prach licenses the transferred designation, vowel change and local contact.
-- connects: Panini.Batch.B035 | Panini.Batch.B123 | present | Feed the chosen sign into vocalization of the asking root and preserve the supplied ending.
-- connects: Panini.Batch.B123 | Panini.Batch.B199 | present | The new short ṛ before ch feeds tuk and palatalization, yielding the stem pṛccha.
theorem present (ending : String) :
    ask (.sarva .kartari) ending = ["pṛccha" ++ ending] ∧ ask .outside ending = [] := by
  have sign := (B035.tudadi_sha "prach" none .ordinary (by decide)).1
  rw [ask, sign]
  exact ⟨rfl, rfl⟩

example : ask (.sarva .kartari) "ti" = ["pṛcchati"] ∧
    finishCh .r = none ∧ palatalize [.listed .ch] = none := by decide

end Panini.Derivation.Placement
