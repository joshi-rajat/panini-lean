import Panini.Derivation.VoiceRestrictions
import Panini.Grammar.VowelJunction
import Panini.Batch.B158
import Panini.Batch.B175
import Panini.Batch.B178
import Panini.Batch.B192
import Panini.Batch.B200

/-!
# Denominative verb readings and their present singular forms

Sūtras 3.1.10–20, in a restricted non-Vedic kartari laṭ third singular
(prathama ekavacana) setting. B032 supplies the meanings, the affix
licenses, and the changes to final consonants. The input is a single
analyzed nominal after internal suP loss. The suffixes are already
identified and marker-free for purposes of sound change. The regular
present thematic a of śap is assumed. No choice of lakāra or argument
parser, accents, expansions of the lists, or Vedic alternatives.

The results keep a separate none for declining derivation as in B032.
It does not assert a particular paraphrase. Absence of a synthetic form
means this route supplies none. The surface computations below apply to
the cited examples and supported classes only.

Principal sources are the Kāśikā on 3.1.10–20 and the Nyāsa on the
tapas exception, the special marker of citraṅ and the ṇiṅ forms.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.15.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
-/

namespace Panini.Derivation.Denominative

open Batch Grammar
open B032 (Affix Role Action)
open VoiceRestrictions (padas)

/-! ## Building the present stem

For kyaṅ and kyaṣ the regular y context lengthens a. The k of
kyaṣ suffices for the lengthening test. Kyac instead gives ī. The
s-final inputs at this step have no eligible final vowel. For all
three affixes join the marker-free ya to a following thematic a.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.4.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.4.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
-/

def regularY : B178.Context := .other ⟨true,false,false,true⟩

def beforeY (s : String) (f : Affix) : Option String :=
  if s.toList.getLast? = some 'a' then
    some (B178.ordinary ⟨B032.loseLast s, .a⟩ (if f = .kyac then .kyac else regularY))
  else if s.toList.getLast? = some 's' then some s else none

def yStem (s : String) (f : Affix) : List String :=
  (beforeY s f).toList.flatMap fun b =>
    (VowelJunction.primary .internal .a .a).map (·.surface (b ++ "y") "")

/-!
For ṇiṅ take the Nyāsa's iṣṭhavat treatment and cut the ṭi of the
nominal before the i. All three nominal stems end in short a, so only
that final vowel is removed. B158.cut takes a predicate, used here on
IAST for this final a. The guṇa routine sees just the SLP1 vowel i.
The resulting e expands to ay before śap.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

def vowel (c : Char) := "aāiīuūṛṝḷeo".toList.contains c

def niStem (s : String) : List String :=
  if s.toList.getLast? = some 'a' then
    let rest := String.mk (B158.cut vowel s.toList)
    match B175.regular ['i'] .simple B175.sap with
    | ['e'] => (VowelJunction.primary .internal .e .a).map (·.surface rest "")
    | _ => []
  else []

def stem (s : String) : Affix → List String
  | .kyac => yStem s .kyac
  | .kyan => yStem s .kyan
  | .kyas => yStem s .kyas
  | .nin => niStem s
  | _ => []

theorem before_y (b : String) (f : Affix) :
    beforeY (b ++ "a") f = some (b ++ if f = .kyac then "ī" else "ā") := by
  have h : B032.loseLast (b ++ "a") = b := by
    simp [B032.loseLast]
  rw [beforeY, h]
  have hv : (b ++ "a").toList.getLast? = some 'a' := by
    simp
  rw [if_pos hv]
  cases f <;> rfl

-- coverage: 7.4.25 | y_stems | Kyaṅ and kyaṣ lengthen ordinary final short a before the marker-free y.
-- coverage: 7.4.33 | y_stems | Kyac replaces a by ī on the same input, outside the special lexical and Vedic readings.
-- coverage: 6.1.97 | y_stems | At the internal contact of ya with the thematic vowel only one short a remains.
-- connects: Panini.Batch.B178 | Panini.Grammar.VowelJunction | y_stems | Distinguish the changed nominal vowel from the later affix junction in all three y formations.
theorem y_stems (b : String) :
    stem (b ++ "a") .kyac = [b ++ "īya"] ∧
    stem (b ++ "a") .kyan = [b ++ "āya"] ∧
    stem (b ++ "a") .kyas = [b ++ "āya"] := by
  simp only [stem, yStem, before_y, VowelJunction.primary_eq]
  simp [VowelJunction.Result.surface, String.append_assoc] <;> exact ⟨rfl,rfl⟩

-- coverage: 7.3.84 | ni_stem | Marker-free i in the selected ṇiṅ formations has regular guṇa before the thematic śap.
-- coverage: 6.1.78 | ni_stem | The e produced by guṇa at this position gives ay before the thematic vowel.
-- connects: Panini.Batch.B158 | Panini.Batch.B175 | ni_stem | The ṭi cut removes the final nominal a and leaves the suffix i available for guṇa.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | ni_stem | Joining the guṇa output to śap gives the short aya ending.
theorem ni_stem (b : String) :
    stem (b ++ "a") .nin = [b ++ "aya"] := by
  have shape : (b ++ "a").toList = b.toList ++ ['a'] := by simp
  have cut := B158.rightmost_cut vowel b.toList 'a' [] (by decide) (by simp)
  simp only [stem, niStem, shape, cut]
  simp [VowelJunction.primary_eq, VowelJunction.Result.surface] <;> rfl

/-! ## Endings and preverbs

B012 models the ordinary endings of kyac, kyaṅ and kyaṣ without
the lexical qualifications of 3.1.15 and 3.1.19. Recover those
qualifications from the licenses, before discarding the action. For
the practice of tapas the Nyāsa explicitly excludes the regular
middle in this register. The marvel construction has the special ṅ
of citraṅ. Ṇiṅ itself has ṅ. Only the named actions bear these marks.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.3.90.htm
-/

def series (a : Action) : Affix → List B012.Pada
  | .kyac => match a with
    | .marvel => B012.realize .fixedMiddle .other
    | _ => padas (.state .kyac)
  | .kyan => match a with
    | .practice => B012.realize .residual .other
    | _ => padas (.state .kyang)
  | .kyas => padas (.state .kyash)
  | .nin => B012.realize .fixedMiddle .other
  | _ => []

def endings (a : Action) (f : Affix) (slot : Personal.Agreement) :=
  (series a f).map fun p => Personal.suffix .lat slot (Personal.from12 p)

def third : Personal.Agreement := ⟨.prathama,.eka⟩

-- connects: Panini.Batch.B012 | Panini.Grammar.Personal | lexical_difference | The lexical qualifications change the actual ending relative to the suffix-only prediction at every personal coordinate.
theorem lexical_difference (slot : Personal.Agreement) :
    endings .practice .kyan slot ≠ VoiceRestrictions.endings (.state .kyang) .lat slot ∧
    endings .marvel .kyac slot ≠ VoiceRestrictions.endings (.state .kyac) .lat slot ∧
    endings .marvel .kyac slot = endings .other .kyan slot ∧
    endings .practice .kyan slot = endings .other .kyac slot := by
  have diff := Personal.series_separated .lat slot
  simp [endings, series, VoiceRestrictions.endings, VoiceRestrictions.eligible, padas,
    B012.choices, B012.basis, B012.realize, Personal.from12, diff, Ne.symm diff]

/-! The 3.1.20 sample takes the preverbs of the Kāśikā. For the two
sam examples the nasal remains at a pada boundary. Preserve both
spellings in addition to the distinction of meanings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

inductive Onset where
  | bh | c
  deriving Repr, DecidableEq

def sam (onset : Onset) : List String :=
  let (phone,sound) : B192.Phone × Sound := match onset with
    | .bh => (.stop .labial .voicedAsp, .bh)
    | .c => (.stop .palatal .tenuis, .c)
  (B192.nasals B192.ordinary [.sib .dental,.vowel .a] .labial phone []).flatMap fun
    | .anusvara => (B200.parasavarna .anusvara sound true).filterMap fun
      | .anusvara => some "saṃ"
      | .bare .m => some "sam"
      | .bare .«ñ» => some "sañ"
      | _ => none
    | _ => []

def prefixes : Action → List String
  | .raiseTail => (B200.finalStop .dental (some .p)).filterMap fun
    | .t => some "ut" | _ => none
  | .swingTail => ["pari"]
  | .collect => sam .bh
  | .acquire | .wear => sam .c
  | _ => [""]

-- coverage: 8.3.23 | preverbs | Final m in sam before the two sampled consonants feeds optional homorganic replacement.
-- coverage: 8.4.55 | preverbs | The d of ud is devoiced before the initial p of puccha.
-- coverage: 8.4.59 | preverbs | For bh and c the choice at the end of sam is between anusvāra and the corresponding class nasal.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | preverbs | The two stop contexts first give the same anusvāra and then different possible assimilations.
theorem preverbs :
    prefixes .raiseTail = ["ut"] ∧ prefixes .swingTail = ["pari"] ∧
    prefixes .collect = ["saṃ","sam"] ∧ prefixes .acquire = ["saṃ","sañ"] ∧
    prefixes .wear = prefixes .acquire := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

abbrev Source := String × Affix

/-- This is the common continuation for all three B032 selectors.
Only pass pairs licensed by the respective selector. -/
def present (a : Action) (x : Source) : List String :=
  (prefixes a).flatMap fun p => (stem x.1 x.2).flatMap fun b =>
    (endings a x.2 third).map fun e => p ++ b ++ e

def render (a : Action) (xs : List (Option Source)) : List (Option String) :=
  xs.flatMap fun
    | none => [none]
    | some x => (present a x).map some

theorem analytic (a : Action) (xs : List (Option Source)) :
    none ∈ render a xs ↔ none ∈ xs := by
  simp only [render, List.mem_flatMap]
  constructor
  · rintro ⟨(_|x), h, e⟩
    · exact h
    · simp at e
  · exact fun h => ⟨none,h,by simp⟩

-- connects: Panini.Batch.B032 | Panini.Grammar.Personal | recover | Membership at the output is equivalent to a source pair, compatible preverb, present stem and licensed personal ending.
theorem recover (a : Action) (xs : List (Option Source)) (w : String) :
    some w ∈ render a xs ↔ ∃ s f, some (s,f) ∈ xs ∧
      ∃ p ∈ prefixes a, ∃ b ∈ stem s f, ∃ d ∈ series a f,
        p ++ b ++ Personal.suffix .lat third (Personal.from12 d) = w := by
  simp only [render, List.mem_flatMap]
  constructor
  · rintro ⟨(_|⟨s,f⟩), h, e⟩
    · simp at e
    · simp [present,endings] at e
      exact ⟨s,f,h,e⟩
  · rintro ⟨s,f,h,e⟩
    refine ⟨some (s,f),h,?_⟩
    simpa [present,endings] using e

/-! ## Conduct and change of state

With a single ordinary a-final nominal, compare the object and agent
standards before specializing to the s-final examples. The grammatical
roles here are those of the standard. The independent analytic path
is kept separately since conductVariants enumerates synthetic paths only.
The locative extension by vārttika is outside the sample.
-/

theorem ordinary_a (b : String) :
    present .other (b ++ "a", .kyac) = [b ++ "īyati"] ∧
    present .other (b ++ "a", .kyan) = [b ++ "āyate"] ∧
    present .other (b ++ "a", .kyas) = [b ++ "āyati",b ++ "āyate"] := by
  obtain ⟨hc,hn,hs⟩ := y_stems b
  have ec : endings .other .kyac third = ["ti"] := rfl
  have en : endings .other .kyan third = ["te"] := rfl
  have es : endings .other .kyas third = ["ti","te"] := rfl
  simp [present, prefixes, hc, hn, hs, ec, en, es, String.append_assoc]

def conduct (s : String) (r : Role) (standard : Bool) :=
  render .other (B032.optional (B032.conductVariants s r standard))

theorem retained_a (b : String) : B032.agentStems (b ++ "a") = [b ++ "a"] := by
  have last : (b ++ "a").toList.getLast? = some 'a' := by simp
  unfold B032.agentStems
  split
  · rename_i h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h] at last <;> contradiction
  split
  · rename_i h
    rw [h] at last
    contradiction
  rfl

-- coverage: 3.1.10 | conduct_exact | The object standard gives kyac with ī and ti, only for an actual comparison in the ordinary short-a class.
-- coverage: 3.1.11 | conduct_exact | An agent standard at the same input instead gives kyaṅ with ā and te. Other roles receive neither.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | conduct_exact | The role of the same nominal controls its vowel change via the selected affix.
-- connects: Panini.Batch.B032 | Panini.Grammar.Personal | conduct_exact | Role also determines the third singular ending independently of any preexisting spelling.
theorem conduct_exact (b : String) (r : Role) (standard : Bool) :
    conduct (b ++ "a") r standard =
      none :: (if standard then match r with
        | .object => [some (b ++ "īyati")]
        | .agent => [some (b ++ "āyate")]
        | _ => []
      else []) := by
  have h := ordinary_a b
  cases r <;> cases standard <;>
    simp [conduct, B032.conductVariants, B032.choose, B032.optional, retained_a, render,
      h.1, h.2.1]

-- coverage: 3.1.11 | loss_options | Ojas and apsaras lose final s, payas allows both branches, and haṃsa retains its internal s.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | loss_options | Where s is lost, the newly exposed short a supplies the input to lengthening.
theorem loss_options :
    conduct "ojas" .agent true = [none,some "ojāyate"] ∧
    conduct "apsaras" .agent true = [none,some "apsarāyate"] ∧
    conduct "payas" .agent true = [none,some "payāyate",some "payasyate"] ∧
    conduct "payas" .object true = [none,some "payasyati"] ∧
    conduct "haṃsa" .agent true = [none,some "haṃsāyate"] ∧
    conduct "putra" .object true = [none,some "putrīyati"] ∧
    conduct "śyena" .agent true = [none,some "śyenāyate"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def state (b : B032.StateBase) (prior now cvi : Bool) :=
  render .other (B032.become b prior now cvi)

-- coverage: 3.1.12 | change_exact | Four bhṛśādi samples reach the middle present only on acquiring a new property without cvi, losing any final consonant before āya.
-- connects: Panini.Batch.B032 | Panini.Grammar.VowelJunction | change_exact | State change, consonant deletion and the internal ya and śap junction jointly produce each final form.
theorem change_exact {s : String} (h : s ∈ B032.bhrsaSample) (prior now cvi : Bool) :
    state (.plain s) prior now cvi =
      if prior = false ∧ now = true ∧ cvi = false then
        [none, some (B032.loseLast (B032.dropHal s) ++ "āyate")]
      else [none] := by
  simp [B032.bhrsaSample] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases prior <;> cases now <;> cases cvi <;> rfl

-- coverage: 3.1.13 | two_series | Lohita and a supplied short-a ḍāc base take kyaṣ for the new state without cvi and preserve the analytic branch.
-- coverage: 1.3.90 | two_series | Both finite forms generated from the same changed stem survive as distinct third singular readings.
-- connects: Panini.Derivation.VoiceRestrictions | Panini.Batch.B178 | two_series | The alternatives previously available only as endings are realized after the full vowel change.
theorem two_series (b : String) (prior now cvi : Bool) :
    state (.dac (b ++ "a")) prior now cvi =
      (if prior = false ∧ now = true ∧ cvi = false then
        [none,some (b ++ "āyati"),some (b ++ "āyate")] else [none]) ∧
    state (.plain "lohita") prior now cvi =
      (if prior = false ∧ now = true ∧ cvi = false then
        [none,some "lohitāyati",some "lohitāyate"] else [none]) := by
  constructor
  · simp [state, B032.become]
    split <;> simp [B032.optional, render, (ordinary_a b).2.2]
  · cases prior <;> cases now <;> cases cvi <;> rfl

theorem state_examples :
    state (.plain "bṛhat") false true false = [none,some "bṛhāyate"] ∧
    state (.plain "unmanas") false true false = [none,some "unmanāyate"] ∧
    state (.dac "paṭapaṭa") false true false =
      [none,some "paṭapaṭāyati",some "paṭapaṭāyate"] ∧
    state (.plain "lohita") true true false = [none] ∧
    state (.plain "bhṛśa") false true true = [none] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## Meanings tied to a lexical input

The surface fragment projects out the ṇic material of 3.1.21 that
B032 also tracks. Thus make on a ṇic-only stem has no result under
3.1.17. A declined branch is always present.
-/

def lexical (s : String) (r : Role) (a : Action) :=
  render a ((B032.denom s r a).map fun o => o.map fun f => (s,f))

theorem decline (s : String) (r : Role) (a : Action) :
    none ∈ lexical s r a := by
  rw [lexical, analytic]
  exact List.mem_cons_self

theorem lexical_iff (s : String) (r : Role) (a : Action) (w : String) :
    some w ∈ lexical s r a ↔
      ∃ f, some f ∈ B032.denom s r a ∧ w ∈ present a (s,f) := by
  simp only [lexical, render, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, ⟨(_|f), h, rfl⟩, e⟩
    · simp at e
    · exact ⟨f,h,by simpa using e⟩
  · rintro ⟨f,h,e⟩
    exact ⟨some (s,f), ⟨some f,h,rfl⟩, by simpa using e⟩

-- coverage: 3.1.14 | step_exact | Only the dative kaṣṭa in the crooked-intent stepping reading yields kaṣṭāyate.
-- connects: Panini.Batch.B032 | Panini.Grammar.Personal | step_exact | A special dative license gives a middle verbal ending after the same nominal vowel change as the object constructions.
theorem step_exact (s : String) (r : Role) (crooked : Bool) :
    lexical s r (.step crooked) =
      if r = .dative ∧ s = "kaṣṭa" ∧ crooked = true then
        [none,some "kaṣṭāyate"] else [none] := by
  simp only [lexical, B032.denom, B032.offer]
  split
  · rename_i h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  · rfl

-- coverage: 3.1.15 | two_objects | Jaw motion is tested for romantha. Tapas in the practice sense retains s and takes parasmai by the special reading.
-- connects: Panini.Batch.B032 | Panini.Batch.B012 | two_objects | The same kyaṅ choice leads to distinct series for the two licensed actions.
theorem two_objects (s : String) (r : Role) (jaw : Bool) :
    lexical s r (.turn jaw) =
      (if r = .object ∧ s = "romantha" ∧ jaw = true then
        [none,some "romanthāyate"] else [none]) ∧
    lexical s r .practice =
      (if r = .object ∧ s = "tapas" then [none,some "tapasyati"] else [none]) := by
  constructor
  · simp only [lexical,B032.denom,B032.offer]
    split
    · rename_i h
      rcases h with ⟨rfl,rfl,rfl⟩
      rfl
    · rfl
  · simp only [lexical,B032.denom,B032.offer]
    split
    · rename_i h
      rcases h with ⟨rfl,rfl⟩
      rfl
    · rfl

def middleA (s : String) := [none,some (B032.loseLast s ++ "āyate")]

-- coverage: 3.1.16 | emission_exact | Emission gives the lengthened middle in bāṣpa and ūṣma only with the nominal object.
theorem emission_exact (s : String) (r : Role) :
    lexical s r .emit =
      if r = .object ∧ s ∈ ["bāṣpa","ūṣma"] then middleA s else [none] := by
  simp only [lexical,B032.denom,B032.offer]
  split
  · rename_i h
    obtain ⟨rfl,h⟩ := h
    simp at h
    rcases h with rfl | rfl <;> rfl
  · rfl

-- coverage: 3.1.17 | make_exact | Exactly the six making nouns receive middle āyate via kyaṅ. The separate ṇic list contributes no forms to this route.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | make_exact | Each of the six eligible objects reaches the same lengthening rule regardless of its earlier vowels.
theorem make_exact (s : String) (r : Role) :
    lexical s r .make =
      if r = .object ∧ s ∈ B032.makeKyan then middleA s else [none] := by
  by_cases h : r = .object ∧ s ∈ B032.makeKyan
  · rw [if_pos h]
    obtain ⟨rfl,h⟩ := h
    simp [B032.makeKyan] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [lexical,B032.denom,B032.offer,if_neg h]
    split <;> rfl

-- coverage: 3.1.18 | experience_exact | The object can yield sukhāyate or duḥkhāyate only on identity of experiencer and possessor.
theorem experience_exact (s : String) (r : Role) (actor owner : Nat) :
    lexical s r (.experience actor owner) =
      if r = .object ∧ s ∈ ["sukha","duḥkha"] ∧ actor = owner
        then middleA s else [none] := by
  simp only [lexical,B032.denom,B032.offer]
  split
  · rename_i h
    obtain ⟨rfl,h,rfl⟩ := h
    simp at h
    rcases h with rfl | rfl <;> rfl
  · rfl

-- coverage: 3.1.19 | kyac_actions | The three object constructions yield namasyati, varivasyati and citrīyate. The last retains the effect of its lexical ṅ.
-- connects: Panini.Batch.B032 | Panini.Batch.B012 | kyac_actions | The marvel and worship uses carry different ending series despite their identical kyac suffix.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | kyac_actions | Only the a-final member of this triple has an input vowel for the ī replacement.
theorem kyac_actions (s : String) (r : Role) :
    lexical s r .worship =
      (if r = .object ∧ s = "namas" then [none,some "namasyati"] else [none]) ∧
    lexical s r .serve =
      (if r = .object ∧ s = "varivas" then [none,some "varivasyati"] else [none]) ∧
    lexical s r .marvel =
      (if r = .object ∧ s = "citra" then [none,some "citrīyate"] else [none]) := by
  refine ⟨?_,?_,?_⟩ <;> simp only [lexical,B032.denom,B032.offer] <;> split
  all_goals first | rfl | (rename_i h; rcases h with ⟨rfl,rfl⟩; rfl)

/-! ## Recovering the action under ṇiṅ

The action is part of the input, not an inferred property of the stem.
For inversion we search the five actual derivations. Compare the result
with an independent list of complete unaccented spellings.
-/

inductive Use where
  | lift | swing | gather | acquire | wear
  deriving Repr, DecidableEq

def Use.action : Use → Action
  | .lift => .raiseTail | .swing => .swingTail | .gather => .collect
  | .acquire => .acquire | .wear => .wear

def Use.noun : Use → String
  | .lift | .swing => "puccha"
  | .gather => "bhāṇḍa"
  | .acquire | .wear => "cīvara"

def Use.words : Use → List String
  | .lift => ["utpucchayate"]
  | .swing => ["paripucchayate"]
  | .gather => ["saṃbhāṇḍayate","sambhāṇḍayate"]
  | .acquire | .wear => ["saṃcīvarayate","sañcīvarayate"]

-- coverage: 3.1.20 | nin_exact | The five paired actions require the corresponding object and produce the prefixed middle only, preserving both available nasal spellings.
-- connects: Panini.Batch.B032 | Panini.Batch.B175 | nin_exact | Each licensed noun loses its final vowel before ṇiṅ, and i has regular guṇa before śap.
-- connects: Panini.Batch.B032 | Panini.Batch.B200 | nin_exact | The action decides which preverb and boundary operation supply the front of each word.
theorem nin_exact (u : Use) (s : String) (r : Role) :
    lexical s r u.action =
      if r = .object ∧ s = u.noun then none :: u.words.map some else [none] := by
  cases u <;> simp only [Use.action, Use.noun, lexical, B032.denom, B032.offer] <;> split
  all_goals first | rfl | (rename_i h; rcases h with ⟨rfl,rfl⟩; rfl)

def uses := [Use.lift,.swing,.gather,.acquire,.wear]

def identify (word : String) : List Use :=
  uses.filter fun u => decide (some word ∈ lexical u.noun .object u.action)

theorem identify_exact (word : String) (u : Use) :
    u ∈ identify word ↔ word ∈ u.words := by
  have hu : u ∈ uses := by cases u <;> decide
  simp [identify, nin_exact, hu]

theorem ambiguity (u v : Use) (h : u ≠ v) (w : String) :
    (u ∈ identify w ∧ v ∈ identify w) ↔
      ((u = .acquire ∧ v = .wear) ∨ (u = .wear ∧ v = .acquire)) ∧
        w ∈ ["saṃcīvarayate","sañcīvarayate"] := by
  rw [identify_exact, identify_exact]
  cases u <;> cases v <;> first | contradiction | simp [Use.words]
  all_goals
    intro e
    first
    | subst w; decide
    | rcases e with rfl | rfl <;> decide

theorem ni_controls :
    identify "paripucchayate" = [.swing] ∧
    identify "saṃbhāṇḍayate" = [.gather] ∧
    identify "sañcīvarayate" = [.acquire,.wear] ∧
    identify "saṃcīvarayate" = [.acquire,.wear] ∧
    identify "cīvarayate" = [] ∧ identify "utpucchayati" = [] ∧
    lexical "puccha" .object .wear = [none] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Agreement with the independent ending model

The earlier stateEndings classifier retains the inward stem and
the personal ending, dropping the nominal suffix tag. That loss
does not affect this surface computation. Both admitted suffixes
have the same y stem, and the earlier model has already decided the
pada. The equality includes rejection on unsupported stem shapes.
-/

def joinState (x : String × String) :=
  (stem x.1 .kyan).map (· ++ x.2)

private theorem state_pair (s : String) :
    render .other [none,some (s,.kyas)] =
      none :: (([(s,"ti"),(s,"te")].flatMap joinState).map some) ∧
    render .other [none,some (s,.kyan)] =
      none :: (([(s,"te")].flatMap joinState).map some) := by
  have same : stem s .kyas = stem s .kyan := rfl
  have either : stem s .kyan = [] ∨ ∃ t, stem s .kyan = [t] := by
    simp only [stem,yStem,VowelJunction.primary_eq]
    cases beforeY s .kyan <;> simp
  have ec : endings .other .kyas third = ["ti","te"] := rfl
  have en : endings .other .kyan third = ["te"] := rfl
  rcases either with h | ⟨t,h⟩ <;>
    simp [render, present, prefixes, joinState, same, h, ec, en]

-- connects: Panini.Derivation.VoiceRestrictions | Panini.Batch.B032 | state_refinement | Restoring the common present stem to the earlier state endings gives precisely all synthetic forms in their original order.
theorem state_refinement (b : B032.StateBase) (prior now cvi : Bool) :
    state b prior now cvi =
      none :: (((VoiceRestrictions.stateEndings b prior now cvi .lat third).flatMap
        joinState).map some) := by
  unfold state VoiceRestrictions.stateEndings
  simp only [B032.become]
  split
  · cases b with
    | plain s =>
      dsimp only
      split
      · exact (state_pair _).2
      · split
        · exact (state_pair _).1
        · rfl
    | dac s => exact (state_pair s).1
  · rfl

end Panini.Derivation.Denominative
