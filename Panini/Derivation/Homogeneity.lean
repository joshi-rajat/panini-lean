import Panini.Grammar.Phonemes
import Panini.Grammar.VowelJunction
import Panini.Batch.B200

/-!
# From articulation to the extensions of citations

We use the oral place and internal effort conventions of Panini.Initial.
A nasal stop shares its oral articulation with the rest of its row.
Nasalized y, v and l are separate pronunciations. No nasal r is posited.
Nose-only anusvāra is a control outside the enumerated aC and haL.
The inventory follows the Kāśikā on 1.1.9, with no short diphthongs and
no long ḷ. The additional ṛ–ḷ convention is distinguished from strict
oral sameness. In a class citation aṇ ends at the **second** Ṇ. The
optional nasal pronunciation at pause instead uses the first Ṇ.

Accent, quantity and nasality here are local input features. The code
does not infer them from an unaccented spelling. A citation prescribing
an individual sound specifies all of its features as in B004. We treat
the five udit stop rows explicitly, and do not infer an indicatory u
from a following ordinary vowel. Rule numbers follow the project text.
The linked commentary pages use some different internal numbering.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.69.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.57.htm
-/

namespace Panini.Derivation.Homogeneity
open Batch Grammar
open B200 (Nucleus Segment Quantity Accent)
open B163 (Phone)

def durations : Sound → List Quantity
  | .a | .i | .u | .«ṛ» => [.short, .long, .protracted]
  | .«ḷ» => [.short, .protracted]
  | .e | .o | .ai | .au => [.long, .protracted]
  | _ => []

def tones : List Accent := [.udatta, .anudatta, .svarita]

def family (src : Sound) : List Nucleus :=
  (durations src).flatMap fun q =>
    tones.flatMap fun t => [⟨src, q, t, false⟩, ⟨src, q, t, true⟩]

theorem member_family (src : Sound) (x : Nucleus) :
    x ∈ family src ↔ x.base = src ∧ x.quantity ∈ durations src := by
  constructor
  · intro hx
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨t, _, hx⟩ := List.mem_flatMap.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨rfl, hq⟩
  · obtain ⟨src, q, t, n⟩ := x
    rintro ⟨rfl, hq⟩
    exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨t, by cases t <;> decide,
      by cases n <;> simp⟩⟩

def vocalic := (decode .a 4).flatMap family

theorem member_vocalic (x : Nucleus) :
    x ∈ vocalic ↔ x.base ∈ decode .a 4 ∧ x.quantity ∈ durations x.base := by
  rw [vocalic, List.mem_flatMap]
  constructor
  · rintro ⟨src, hs, hx⟩
    obtain ⟨rfl, hq⟩ := (member_family src x).mp hx
    exact ⟨hs, hq⟩
  · rintro ⟨hs, hq⟩
    exact ⟨x.base, hs, (member_family ..).mpr ⟨rfl, hq⟩⟩

def consonantal : List Segment :=
  ((sounds.dropLast.filter Initial.consonant).map Segment.bare) ++
    [.nasalGlide .y, .nasalGlide .v, .nasalGlide .l]

theorem member_bare (x : Sound) :
    .bare x ∈ consonantal ↔ x ∈ decode .h 14 := by
  simp [consonantal, mem_sounds_dropLast, Initial.consonant]

inductive Unit where
  | voice (n : Nucleus)
  | segment (s : Segment)
  deriving DecidableEq, Repr

def inventory := vocalic.map Unit.voice ++ consonantal.map Unit.segment

def Unit.base : Unit → Option Sound
  | .voice n => some n.base
  | .segment (.bare x) | .segment (.nasalGlide x) => some x
  | .segment .anusvara => none

def Unit.channel : Unit → Initial.Channel
  | .voice x => Initial.channel x.base x.nasalized
  | .segment (.bare x) => Initial.channel x false
  | .segment (.nasalGlide x) => Initial.channel x true
  | .segment .anusvara => .noseOnly

def Unit.nasal (x : Unit) := Initial.anunasika x.channel

def Unit.duration : Unit → Option Quantity
  | .voice x => some x.quantity
  | .segment _ => none

-- coverage: 1.1.8 | nasal_partition | Every valid nucleus follows its nasal feature, the consonantal inventory adds five fixed nasals and three nasalized glides, and anusvāra fails the oral requirement.
-- connects: Panini.Initial | Panini.Batch.B200 | nasal_partition | The mouth and nose test classifies all admissible nuclei, five row nasals and the supported glide variants.
theorem nasal_partition :
    (∀ v ∈ vocalic, (Unit.voice v).nasal = v.nasalized) ∧
    consonantal.filter (fun s => (Unit.segment s).nasal) =
      [.bare .«ñ», .bare .m, .bare .«ṅ», .bare .«ṇ», .bare .n,
       .nasalGlide .y, .nasalGlide .v, .nasalGlide .l] ∧
    (Unit.segment .anusvara).nasal = false := by
  refine ⟨?_, by decide, rfl⟩
  intro v hv
  have h := ((member_vocalic v).mp hv).1
  have he (src : Sound) (n : Bool) (hs : src ∈ decode .a 4) :
      Initial.anunasika (Initial.channel src n) = n := by
    revert hs
    cases src <;> cases n <;> decide
  exact he _ _ h

set_option maxRecDepth 4096 in
theorem inventory_counts :
    vocalic.length = 132 ∧ consonantal.length = 36 ∧ inventory.length = 168 ∧
    (inventory.filter Unit.nasal).length = 74 := by decide

theorem inventory_nodup : inventory.Nodup := by
  have hv : vocalic.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro src _
      change (family src).Nodup
      cases src <;> decide
    · apply (show (decode .a 4).Nodup by decide).imp
      intro src dst hn x hx y hy eq
      exact hn (((member_family ..).mp hx).1.symm.trans
        ((congrArg Nucleus.base eq).trans ((member_family ..).mp hy).1))
  have hc : consonantal.Nodup := by decide
  simp only [inventory, List.Nodup, List.pairwise_append, List.pairwise_map,
    List.forall_mem_map, ne_eq, Unit.voice.injEq, Unit.segment.injEq, reduceCtorEq,
    not_false_eq_true, implies_true, and_true]
  exact ⟨hv, hc⟩

/-- The quantity of a nonprotracted, normally spelled vowel. -/
def normalQuantity : B127.V → Quantity
  | .a | .i | .u | .r | .l => .short
  | _ => .long

def marked (v : B127.V) (pitch : Accent) (nasal : Bool) : Nucleus :=
  ⟨(Phonemes.ofVowel v).base, normalQuantity v, pitch, nasal⟩

def forget : Unit → Option Phone
  | .segment .anusvara => none
  | .segment (.bare src) | .segment (.nasalGlide src) => some (.listed src)
  | .voice x =>
    match x.quantity with
    | .protracted => none
    | .short => some (.listed x.base)
    | .long => some (match x.base with
      | .a => .aa | .i => .ii | .u => .uu | .«ṛ» => .rr | src => .listed src)

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B200 | retain_quantity | All thirteen vowel spellings can receive either nasal setting and any accent with no ambiguity in the written duration.
theorem retain_quantity (v : B127.V) (pitch : Accent) (n : Bool) :
    marked v pitch n ∈ vocalic ∧
    forget (.voice (marked v pitch n)) = some (Phonemes.ofVowel v) := by
  rw [member_vocalic]
  cases v <;> exact ⟨by simp only [marked]; decide, rfl⟩

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B200 | image_exact | Exactly the unaccented 46-phone inventory is reached after forgetting tone and nasality on the nonprotracted units.
theorem image_exact (p : Phone) :
    p ∈ Phonemes.phones ↔ ∃ x ∈ inventory, forget x = some p := by
  refine ⟨fun _ => ?_, fun _ => Phonemes.inventory_exact.2.2 p⟩
  by_cases hv : B163.vowel p = true
  · have he := Phonemes.asVowel_exact p
    rw [if_pos hv] at he
    cases hs : Phonemes.asVowel? p with
    | none => simp [hs] at he
    | some v =>
      simp [hs] at he
      subst p
      obtain ⟨hm, hf⟩ := retain_quantity v .udatta false
      exact ⟨.voice _, List.mem_append_left _ (List.mem_map_of_mem hm), hf⟩
  · have hc : p = .listed p.base ∧ p.base ∈ decode .h 14 := by
      revert hv
      cases p with
      | listed src => cases src <;> decide
      | _ => decide
    exact ⟨.segment (.bare p.base), List.mem_append_right _
      (List.mem_map_of_mem ((member_bare _).mpr hc.2)), congrArg some hc.1.symm⟩

/-- Two choices for liquids are kept separate throughout. -/
def related (liquids : Bool) (x y : Unit) : Bool :=
  match x.base, y.base with
  | some src, some dst =>
      if liquids then Initial.savarnaWithVarttika src dst else Initial.savarna src dst
  | _, _ => false

theorem valid_base (x : Unit) (hx : x ∈ inventory) : ∃ src, x.base = some src := by
  cases x with
  | voice v => exact ⟨v.base, rfl⟩
  | segment s =>
    cases s with
    | anusvara => simp [inventory, consonantal] at hx
    | bare src | nasalGlide src => exact ⟨src, rfl⟩

theorem equivalence (liquids : Bool) :
    Equivalence (fun x y : {u // u ∈ inventory} => related liquids x.val y.val = true) := by
  let f (x : {u // u ∈ inventory}) := x.val.base.getD .a
  let r := if liquids then Initial.savarnaWithVarttika else Initial.savarna
  have eq (x y : {u // u ∈ inventory}) :
      related liquids x.val y.val = r (f x) (f y) := by
    obtain ⟨src, hx⟩ := valid_base x.val x.property
    obtain ⟨dst, hy⟩ := valid_base y.val y.property
    unfold f r related
    rw [hx, hy]
    cases liquids <;> rfl
  have he : Equivalence (fun src dst => r src dst = true) := by
    cases liquids
    · exact Initial.savarna_equivalence
    · exact Initial.savarnaWithVarttika_equivalence
  simp only [eq]
  exact ⟨fun x => he.refl (f x), fun h => he.symm h, fun h g => he.trans h g⟩

-- coverage: 1.1.10 | mixed_exclusion | Even a shared oral profile cannot identify a valid vowel with a consonant, regardless of its pitch or nasality.
-- connects: Panini.Initial | Panini.Batch.B200 | mixed_exclusion | Characterize the four apparent matches on the expanded inventory before the mixed-pair exclusion.
theorem mixed_exclusion (x : Nucleus) (hx : x ∈ vocalic) (src : Sound)
    (hs : src ∈ decode .h 14) :
    (Initial.sameArticulation x.base src = true ↔
      (x.base = .a ∧ src = .h) ∨ (x.base = .i ∧ src = .«ś») ∨
      (x.base = .«ṛ» ∧ src = .«ṣ») ∨ (x.base = .«ḷ» ∧ src = .s)) ∧
    related false (.voice x) (.segment (.bare src)) = false ∧
    related false (.segment (.bare src)) (.voice x) = false := by
  have hv := ((member_vocalic x).mp hx).1
  exact ⟨Initial.mixed_candidates x.base hv src hs, Initial.no_savarna_mixed hv hs⟩

/-! ## aṇ and the two restrictions on extension -/

def covers (liquids : Bool) (u : B004.Usage) (x y : Unit) : Bool :=
  if u = .prescribed ∨ ¬ x.base.any (fun src => (decode .a 6).contains src) then x == y
  else related liquids x y && (u != .tapara || x.duration == y.duration)

def extension (liquids : Bool) (u : B004.Usage) (x : Unit) :=
  inventory.filter (covers liquids u x)

theorem extension_iff (liquids : Bool) (u : B004.Usage) (x y : Unit) :
    y ∈ extension liquids u x ↔ y ∈ inventory ∧ covers liquids u x y = true :=
  List.mem_filter

theorem prescribed (liquids : Bool) (x y : Unit) :
    y ∈ extension liquids .prescribed x ↔ y ∈ inventory ∧ x = y := by
  simp [extension, covers]

theorem extension_nodup (liquids : Bool) (u : B004.Usage) (x : Unit) :
    (extension liquids u x).Nodup := List.Pairwise.filter _ inventory_nodup

def baseOf : B004.Family → Sound
  | .a => .a | .i => .i | .u => .u

def durationOf : B004.Duration → Quantity
  | .short => .short | .long => .long | .pluta => .protracted

def toneOf : B004.Accent → Accent
  | .high => .udatta | .low => .anudatta | .svarita => .svarita

def encode (x : B004.Vocal) : Unit :=
  .voice ⟨baseOf x.family, durationOf x.duration, toneOf x.accent, x.nasal⟩

def placeOf : B004.Family → B001.Place
  | .a => .throat | .i => .palate | .u => .lips

def earlier (x : B004.Vocal) : B001.Phone :=
  .simple (placeOf x.family)
    (match x.duration with | .short => .short | .long => .long | .pluta => .pluta)
    (match x.accent with | .high => .udatta | .low => .anudatta | .svarita => .svarita)
    x.nasal

-- coverage: 1.1.9 | variant_bridge | The 18 members of each of the first three families have matching order, nasal behavior and oral equivalence across three representations.
-- connects: Panini.Batch.B001 | Panini.Batch.B004 | variant_bridge | Preserve every duration, accent and nasal bit when transporting each 18-entry table.
-- connects: Panini.Batch.B001 | Panini.Batch.B200 | variant_bridge | The earlier oral test agrees with strict articulation and the later nucleus features.
theorem variant_bridge (f : B004.Family) (x y : B004.Vocal) :
    (B004.variants f).map earlier = B001.variants (placeOf f) ∧
    (B004.variants f).map encode = (family (baseOf f)).map Unit.voice ∧
    B001.anunasika (earlier x) = (encode x).nasal ∧
    B001.cognate (earlier x) (earlier y) = related false (encode x) (encode y) := by
  obtain ⟨fx, qx, tx, nx⟩ := x
  obtain ⟨fy, qy, ty, ny⟩ := y
  refine ⟨by cases f <;> rfl, by cases f <;> rfl, ?_, ?_⟩
  · cases fx <;> cases nx <;> rfl
  · cases fx <;> cases fy <;> rfl

private theorem encode_iff (x y : B004.Vocal) : encode x = encode y ↔ x = y := by
  have hb (f g : B004.Family) : baseOf f = baseOf g ↔ f = g := by cases f <;> cases g <;> decide
  have hq (f g : B004.Duration) : durationOf f = durationOf g ↔ f = g := by
    cases f <;> cases g <;> decide
  have ht (f g : B004.Accent) : toneOf f = toneOf g ↔ f = g := by cases f <;> cases g <;> decide
  cases x; cases y
  simp [encode, hb, hq, ht]

-- coverage: 1.1.69 | citation_bridge | On all a i u variants, the expanded aṇ classifier agrees with both class and individual prescription readings.
-- coverage: 1.1.70 | citation_bridge | The t-bounded reading retains nasality and accent choices only at the original duration.
-- connects: Panini.Batch.B004 | Panini.Initial | citation_bridge | Reconstruct family equality from the extended aṇ and articulatory test, with either treatment of ṛ and ḷ.
theorem citation_bridge (liquids : Bool) (u : B004.Usage) (x y : B004.Vocal) :
    covers liquids u (encode x) (encode y) = B004.covers u x y := by
  have hmem : (encode x).base.any (fun src => (decode .a 6).contains src) = true := by
    obtain ⟨f, _, _, _⟩ := x
    cases f <;> rfl
  have he : related liquids (encode x) (encode y) = (x.family == y.family) := by
    obtain ⟨fx, _, _, _⟩ := x
    obtain ⟨fy, _, _, _⟩ := y
    cases fx <;> cases fy <;> cases liquids <;> rfl
  have hq : ((encode x).duration == (encode y).duration) = (x.duration == y.duration) := by
    obtain ⟨_, qx, _, _⟩ := x
    obtain ⟨_, qy, _, _⟩ := y
    cases qx <;> cases qy <;> rfl
  unfold covers
  rw [hmem, he, hq]
  cases u <;> simp [B004.covers]
  exact Bool.eq_iff_iff.mpr (by simp [encode_iff])

/-! ## The five udit citations and nasal agreement

The udit input is an analysed place-series citation. A bare k occurrence
does not by itself invoke the ku operation. For 8.4.58–59 select nasal
candidates by features, independently of the lookup in B200.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

def row (src : Sound) : List Segment :=
  consonantal.filter fun s => related false (.segment (.bare src)) (.segment s)

def udit (p : B200.Place) := row (B200.stop p false false)

-- coverage: 1.1.69 | udit_exact | Each of ku cu ṭu tu pu yields the five sounds of its stop row, while an unmarked individual stop outside aṇ does not expand.
-- connects: Panini.Initial | Panini.Batch.B200 | udit_exact | The independently computed oral class equals the four voice and aspiration combinations plus their row nasal.
theorem udit_exact (p : B200.Place) :
    udit p = [.bare (B200.nasal p), .bare (B200.stop p true true),
      .bare (B200.stop p true false), .bare (B200.stop p false true),
      .bare (B200.stop p false false)] ∧
    (udit p).filter (fun s => (Unit.segment s).nasal) = [.bare (B200.nasal p)] ∧
    ∀ y, covers false .className (.segment (.bare (B200.stop p false false))) y =
      (Unit.segment (.bare (B200.stop p false false)) == y) := by
  cases p <;> exact ⟨by decide, by decide, fun _ => rfl⟩

def nasalOptions (next : Sound) : List Segment :=
  (consonantal.filter (fun s => (Unit.segment s).nasal)).filter
    (fun s => related false (.segment (.bare next)) (.segment s))

theorem nasal_options_iff (next : Sound) (s : Segment) :
    s ∈ nasalOptions next ↔ s ∈ consonantal ∧ (Unit.segment s).nasal = true ∧
      related false (.segment (.bare next)) (.segment s) = true := by
  simp only [nasalOptions, List.mem_filter, and_assoc]

-- coverage: 1.1.8 | nasal_lookup | Joint mouth and nose, together with strict savarṇa, chooses at most one consonantal substitute for each following sound.
-- coverage: 1.1.9 | nasal_lookup | In particular the stop-row nasal and the nasal glide are recovered without using a row lookup in the selector.
-- connects: Panini.Initial | Panini.Batch.B200 | nasal_lookup | Intersecting the two phonetic properties reconstructs the suffix-independent assimilation table on all following sounds.
theorem nasal_lookup (next : Sound) :
    nasalOptions next = (B200.followingNasal next).toList := by
  unfold nasalOptions
  rw [nasal_partition.2.1]
  cases next <;> decide

-- coverage: 8.4.58 | assimilation | Recover the internal replacement of anusvāra by the homogeneous nasal, with no nasal candidate before r or a vowel.
-- coverage: 8.4.59 | assimilation | At a pada end retention is added precisely when another option exists, without duplicating an unchanged output.
-- connects: Panini.Initial | Panini.Batch.B200 | assimilation | The complete alternatives at an anusvāra site result from nasal and savarṇa tests plus the boundary flag.
theorem assimilation (next : Sound) (atEnd : Bool) :
    B200.parasavarna .anusvara next atEnd =
      (if atEnd ∨ nasalOptions next = [] then [.anusvara] else []) ++ nasalOptions next ∧
    (nasalOptions next ≠ [] ↔ next ∈ decode .y 12 ∧ next ≠ .r) := by
  rw [nasal_lookup, ← B200.nasalDomain]
  unfold B200.parasavarna
  cases B200.followingNasal next <;> cases atEnd <;> simp

/-! The jhar contact is a different use of the same articulation.
Here both stops are oral, or the two sibilants are identical.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.65.htm -/

private theorem jhar_matrix :
    ∀ x ∈ decode .jh 13, ∀ dst ∈ decode .jh 13, Initial.savarna x dst = true ↔
      x = dst ∨ (B200.varga x ≠ none ∧ B200.varga x = B200.varga dst) := by decide

-- coverage: 8.4.65 | jhar_loss | At any licensed three-sound jhar site, loss of the middle sound is available exactly under strict savarṇa.
-- connects: Panini.Initial | Panini.Batch.B200 | jhar_loss | The general articulation predicate predicts all optional losses in the jhar domain, including identical sibilants.
theorem jhar_loss (left x dst : Sound) (hl : left ∈ decode .h 14)
    (hx : x ∈ decode .jh 13) (hy : dst ∈ decode .jh 13) :
    B200.clusterChoices left x dst =
      if Initial.savarna x dst then [[left, x, dst], [left, dst]] else [[left, x, dst]] := by
  have hn : x ∉ decode .y 7 :=
    (show ∀ src ∈ decode .jh 13, src ∉ decode .y 7 by decide) x hx
  simp [B200.clusterChoices, hl, hx, hy, hn, jhar_matrix x hx dst hy]

/-! ## A different aṇ at pause, and the liquid exception at vowel contacts -/

-- coverage: 8.4.57 | pause_choice | Only unprotected pause permits a new nasal variant on the first-aṇ vowel families in the short and long domain.
-- connects: Panini.Table | Panini.Batch.B200 | pause_choice | The first Ṇ used for pause excludes other members of the aṇ interval used for citation.
theorem pause_choice (x : Nucleus) (protectedEnd : Bool) (next : Option Sound)
    (hq : x.quantity ≠ .protracted) (ho : x.nasalized = false) :
    {x with nasalized := true} ∈ B200.pauseVowel x protectedEnd next ↔
      next = none ∧ protectedEnd = false ∧ x.base ∈ decode .a 1 := by
  rw [B200.nasalAtPause x protectedEnd next hq ho, show decode .a 1 = [.a, .i, .u] by decide]
  simp

-- connects: Panini.Batch.B004 | Panini.Batch.B200 | pause_distinction | The optional new nasal at pause differs as an output but remains within a duration-bounded citation of the original.
theorem pause_distinction (x z : Nucleus) (protectedEnd : Bool) (next : Option Sound)
    (hm : z ∈ B200.pauseVowel x protectedEnd next) (hd : z ≠ x) :
    (Unit.voice z).nasal = true ∧
    covers false .tapara (.voice x) (.voice z) = true ∧
    covers false .prescribed (.voice x) (.voice z) = false := by
  unfold B200.pauseVowel at hm
  split at hm
  · next h =>
    obtain ⟨_, _, hb, _, _⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | rfl
    · contradiction
    have hp : covers false .prescribed (.voice x) (.voice {x with nasalized := true}) = false := by
      simp [covers, Ne.symm hd]
    refine ⟨?_, ?_, hp⟩
    all_goals
      obtain ⟨src, q, t, n⟩ := x
      change src ∈ decode .a 1 at hb
      rw [show decode .a 1 = [.a, .i, .u] by decide] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> cases q <;> rfl
  · exact False.elim (hd (List.mem_singleton.mp hm))

def fixed (v : B127.V) := Unit.voice (marked v .udatta false)

set_option maxRecDepth 4096 in
-- coverage: 1.1.69 | liquid_counts | Short vocalic ḷ has twelve variants alone and thirty with ṛ, while long ṝ under tapara keeps six and prescribed ṝ one.
theorem liquid_counts :
    (extension false .className (fixed .l)).length = 12 ∧
    (extension true .className (fixed .l)).length = 30 ∧
    (extension true .tapara (fixed .rr)).length = 6 ∧
    (extension true .prescribed (fixed .rr)) = [fixed .rr] := by decide

private theorem class_test (x z : B127.V) :
    covers true .className (fixed x) (fixed z) =
      Initial.savarnaWithVarttika (GradeAgreement.toInitial x).base
        (GradeAgreement.toInitial z).base := by cases x <;> cases z <;> rfl

-- coverage: 6.1.101 | lengthening_iff | In ordinary vowel contacts merger needs unprotected ak and extended homogeneity, with internal a plus a reserved for pararūpa.
-- connects: Panini.Grammar.Phonemes | Panini.Grammar.VowelJunction | lengthening_iff | Precisely classify the lengthening operation on the 13 by 13 grid using the written phones and expanded citation.
-- connects: Panini.Initial | Panini.Grammar.VowelJunction | lengthening_iff | The ṛ–ḷ convention feeds merger, while even identical ec vowels lie outside its domain.
theorem lengthening_iff (scope : VowelJunction.Scope) (protectedEnd : Bool) (x z : B127.V) :
    .lengthen ∈ (VowelJunction.enumerate scope protectedEnd x z).map
      VowelJunction.Result.operation ↔
      protectedEnd = false ∧ (Phonemes.ofVowel x).base ∈ decode .a 2 ∧
      covers true .className (fixed x) (fixed z) = true ∧
      ¬ (scope = .internal ∧ x = .a ∧ z = .a) := by
  have he : (VowelJunction.target scope x z).operation = .lengthen ↔
      (Phonemes.ofVowel x).base ∈ decode .a 2 ∧
      covers true .className (fixed x) (fixed z) = true ∧
      ¬ (scope = .internal ∧ x = .a ∧ z = .a) := by
    rw [class_test]
    cases x <;> cases z <;> cases scope <;> decide
  rw [← he, List.mem_map]
  constructor
  · rintro ⟨out, hm, hop⟩
    rcases VowelJunction.mem_enumerate_iff.mp hm with
      ⟨_, _, rfl⟩ | ⟨hp, rfl | ⟨_, _, rfl⟩⟩
    · contradiction
    · exact ⟨hp, hop⟩
    · contradiction
  · rintro ⟨hp, hop⟩
    exact ⟨_, VowelJunction.mem_enumerate_iff.mpr (.inr ⟨hp, .inl rfl⟩), hop⟩

theorem boundary_controls :
    covers false .className (fixed .r) (fixed .l) = false ∧
    covers true .className (fixed .r) (fixed .l) = true ∧
    VowelJunction.enumerate .word false .rr .l =
      [⟨.lengthen, "ṝ"⟩, ⟨.hiatus, "ṛḷ"⟩] ∧
    VowelJunction.enumerate .word true .rr .l = [⟨.preserve, "ṝḷ"⟩] ∧
    VowelJunction.enumerate .internal false .a .a = [⟨.keepSecond, "a"⟩] ∧
    nasalOptions .l = [.nasalGlide .l] ∧ nasalOptions .r = [] ∧
    B200.clusterChoices .r .p .t = [[.r, .p, .t]] ∧
    B200.clusterChoices .r .«ś» .c = [[.r, .«ś», .c]] := by decide

end Panini.Derivation.Homogeneity
