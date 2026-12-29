import Panini.Batch.B008
import Panini.Batch.B022
import Panini.Batch.B027
import Panini.Batch.B036
import Panini.Batch.B038
import Panini.Batch.B159
import Panini.Batch.B164
import Panini.Batch.B170
import Panini.Batch.B185
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Agent stems, their competing affixes and their nominative forms

The root input uses unaccented SLP1, with any preverb separate. We
compare the short agent affixes of B038, its sampled bare gaṇa entries,
and the general pair on kṛ, hṛ and kṣip. This last restriction selects
two vocalic finals and a light penult. No intervening iṭ is needed in
these examples. We take the non-striyām, agentive reading of 3.1.94
and the preverb requirement at 3.1.137. Causative nand as a name is
queried before any independent agent rules for causatives. A stem's
membership in a root class and the semantic fitness of its combination
with a preverb are lexical assumptions, not consequences of spelling.
The examples use the intended senses, including drinking pā.

We distinguish stems from masculine nominative singulars at pause.
Only the junctions covered by the cited batches are compared. Internal
SLP1 strings remain available even if the restricted transliterator
cannot spell a result. A separate pass compares names of the fire and
the action of piling it with ordinary ya stems. No general competition
with prescriptions outside this fragment, accent, or external sandhi.

Sources are the Kāśikāvṛtti on 3.1.94–97, 124 and 131–141, in
particular the three vi-kṣip agents under 3.1.94. Also 1.3.3, 7–9,
2.2.16–17, 2.3.65, 6.1.68, 6.4.8, 12–13, 7.1.1 and 94, 7.2.115–116,
7.3.84–86 and 8.2.7.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
-/

namespace Panini.Derivation.AgentNouns
open Batch Grammar
open B038 (Short)

/-! ## Distinct technical affixes, indistinguishable residue -/

def taught : Short → List B008.Phone
  | .ka => [.c (.stop .velar .voiceless), B008.oral .a]
  | .sha => [.c .sh, B008.oral .a]
  | .na => [.c (.stop .retroflex .nasal), B008.oral .a]
  | .ac => [B008.oral .a, .c (.stop .palatal .voiceless)]

def lost (s : Short) :=
  (B008.analyse (.affix false false) (taught s)).flatMap B008.Piece.lost

def audible (s : Short) := B008.surface (.affix false false) (taught s)

-- coverage: 1.3.3 | short_markers | Final c of ac disappears while its initial vowel survives.
-- coverage: 1.3.7 | short_markers | Initial ṇ of ṇa is indicatory.
-- coverage: 1.3.8 | short_markers | Initial k and ś disappear on these non-taddhita affixes.
-- coverage: 1.3.9 | short_markers | The lost marker determines which of four distinct affixes supplied the single audible a.
theorem short_markers (s t : Short) :
    audible s = [B008.oral .a] ∧ (lost s).length = 1 ∧
    (lost s = lost t ↔ s = t) := by
  cases s <;> cases t <;> decide

/-- Feed the actual recovered marker to the four stem operations. -/
def modified (r : String) (s : Short) :=
  match lost s with
  | [.c (.stop .velar .voiceless)] => B038.kaBase r
  | [.c .sh] => B038.shaBase r
  | [.c (.stop .retroflex .nasal)] => B038.naBase r
  | _ => r

inductive Affix where
  | short (s : Short) | lyu | nini | nvul | trc
  deriving DecidableEq, Repr

structure Stem where
  affix : Affix
  slp : String
  deriving DecidableEq, Repr

def shortStem (p r : String) (s : Short) : Stem :=
  ⟨.short s, B038.joinAgent p (modified r s)⟩

def shorts (p r : String) :=
  (B038.shortChoices p r).map (shortStem p r)

-- connects: Panini.Batch.B008 | Panini.Batch.B038 | shorts_exact | Reading actual markers recovers every ordered stem alternative, including both optional rules.
theorem shorts_exact (p r : String) :
    (shorts p r).map Stem.slp = B038.shortStems p r ∧
    (shorts p r).map Stem.affix = (B038.shortChoices p r).map Affix.short := by
  constructor <;> rw [shorts, List.map_map] <;> apply List.map_inj_left.mpr <;>
    intro s _ <;> cases s <;> rfl

/-- Marker identification is needed for either type of optionality.
Both pairs differ even though their final vowel is the same. -/
-- coverage: 3.1.139 | optional_exact | Bare dā and dhā allow both the reduplicated śa and the unreduplicated ṇa stem.
-- coverage: 3.1.140 | optional_exact | In the two bare jval–kas examples only ṇa gives the lengthened penult while ac remains available.
-- connects: Panini.Batch.B038 | Panini.Batch.B170 | optional_exact | The marked alternative of jval and cal independently reproduces ordinary penultimate strengthening.
theorem optional_exact (p r : String) :
    ((shorts p r).length = 2 ↔ p = "" ∧ r ∈ ["dA", "DA", "jval", "cal"]) ∧
    (r = "dA" ∨ r = "DA" →
      shorts "" r = [⟨.short .sha, "da" ++ B038.noFinal r ++ "a"⟩,
                     ⟨.short .na, r ++ "ya"⟩]) ∧
    (r = "jval" ∨ r = "cal" →
      shorts "" r = [⟨.short .na, String.mk (B170.strengthen (.ordinary .nit) r.data) ++ "a"⟩,
                     ⟨.short .ac, r ++ "a"⟩]) := by
  constructor
  · have h := B038.two_short_stems_iff p r
    rw [← (shorts_exact p r).1, List.length_map] at h
    simpa [or_assoc] using h
  · constructor <;> rintro (rfl | rfl) <;> decide


/-! ## The independent general pair

The ṇvul analysis has two distinct relevant properties, the ṇ marker
for strengthening and the nasal glide of vu for replacement by aka.
The ṇit operation is applied before looking for any remaining light
penult. Tṛc presents a dental initial with neither of those properties.
-/

def aka := B159.glideAffix true B036.Affix.nvul.residue.data

def nvul : B175.Affix := { kind := .ardha, first := aka.headD 'a', rest := aka.tail }

def general (p : String) (r : List Char) : List Stem :=
  let first := B175.regular (B170.strengthen (.ordinary .nit) r) .simple nvul
  let second := B175.regular r .simple B175.trc
  [⟨.nvul, p ++ String.mk first ++ String.mk aka⟩,
   ⟨.trc, p ++ String.mk second ++ B036.Affix.trc.residue⟩]

-- coverage: 3.1.133 | liquid_pair | The two stems for an unblocked final ṛ differ in grade and exponent, independently of the copied initial material.
-- coverage: 7.1.1 | liquid_pair | Nasal vu of ṇvul expands to aka.
-- coverage: 7.2.115 | liquid_pair | The marker of ṇvul gives ār at final ṛ.
-- coverage: 7.3.84 | liquid_pair | Unmarked tṛc gives ar at the corresponding site.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | liquid_pair | Derive the contrast of final-vowel strengthening and ordinary guṇa on the same ṛ-final input.
-- connects: Panini.Batch.B038 | Panini.Batch.B159 | liquid_pair | The reconstructed pair including glide substitution projects exactly onto the paired stem calculation.
theorem liquid_pair (xs : List Char) (p : String) :
    let r := xs ++ ['f']
    let u := String.mk xs ++ "Ar" ++ "aka"
    let v := String.mk xs ++ "ar" ++ "tf"
    aka = "aka".data ∧ B038.pairedAgent (String.mk r) = some (u, v) ∧
    general p r = [⟨.nvul, p ++ u⟩, ⟨.trc, p ++ v⟩] := by
  intro r u v
  refine ⟨rfl, B038.agent_grades xs, ?_⟩
  have hs : B170.strengthen (.ordinary .nit) r = xs ++ ['A','r'] :=
    B170.marked_final xs 'f' .nit (.inr rfl) (by decide)
  have hu : B175.regular (xs ++ ['A','r']) .simple nvul = xs ++ ['A','r'] := by
    have hx : nvul.openGrade = true := rfl
    simp only [B175.regular, hx, Bool.true_or, if_true, List.reverse_append]
    rfl
  have ht : B175.regular r .simple B175.trc = xs ++ ['a','r'] :=
    B175.regularFinal xs 'f' .simple B175.trc rfl (by decide)
  rw [general, hs, hu, ht]
  simp [u, v, String.append_assoc, ← String.data_append, aka,
    B159.glideAffix, B036.Affix.residue]
  constructor <;> apply congrArg (fun s => p ++ s) <;>
    apply String.ext <;> simp [B159.w] <;> rfl

structure Query where
  pre : String
  base : B036.Base
  causative : Bool := false
  asName : Bool := false
  deriving DecidableEq, Repr

def root (p r : String) : Query := {pre := p, base := .dhatu r.data}

def generalRoots := ["kf", "hf", "kzip"]

def generals (q : Query) : List Stem :=
  match q.base with
  | .nominal _ => []
  | .dhatu xs =>
    if !q.causative && generalRoots.contains (String.mk xs) &&
       B036.krt q.base .nvul && B036.krt q.base .trc
    then general q.pre xs else []

-- coverage: 3.1.93 | general_scope | Both agent suffixes are kṛt on roots and fail on nominal bases.
-- coverage: 3.1.95 | general_scope | Neither belongs to the preceding kṛtya inventory.
theorem general_scope (p r : String) :
    generals (root p r) = (if r ∈ generalRoots then general p r.data else []) ∧
    generals {pre := p, base := .nominal r.data} = [] ∧
    (∀ a ∈ [B036.Affix.nvul, .trc],
      B036.krt (.dhatu r.data) a = true ∧ B036.krtya (.dhatu r.data) a = false ∧
      B036.krt (.nominal r.data) a = false) := by
  refine ⟨?_, rfl, ?_⟩
  · simp [generals, root, B036.krt_in_inventory]
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨rfl, rfl, rfl⟩


/-! ## Pooling with the three gaṇas

For bare cal, ac already appears as the fallback option of 3.1.140.
Keep that result once, with its own affix identity. The listed ṇini
of sthā instead has a different shape from its short agent alternative.
-/

def groupAffix : B038.GroupAffix → Affix
  | .lyu => .lyu | .nini => .nini | .ac => .short .ac

def groupStem (r : String) : B038.GroupAffix → Stem
  | .lyu => ⟨.lyu, r ++ String.mk (B159.glideAffix true ['y', 'u'])⟩
  | .nini =>
    let b := B170.strengthen (.ordinary .nit) r.data
    ⟨.nini, String.mk b ++ (if b.getLast? = some 'A' then "yin" else "in")⟩
  | .ac => ⟨.short .ac, r ++ "a"⟩

def group (r : String) (causative asName : Bool) :=
  (B038.groupAffix r causative asName).map (groupStem r)

-- coverage: 3.1.134 | group_exact | Three sampled lists, including the causative and name restriction on nand, yield exactly the independently reconstructed stems.
-- coverage: 7.1.1 | group_exact | Nasal yu yields ana on the lyu branch.
-- coverage: 7.2.116 | group_exact | Grah under ṇini receives penultimate strengthening, while sthā retains its lexical long vowel.
-- connects: Panini.Batch.B038 | Panini.Batch.B159 | group_exact | Reconstruct the listed outputs using affix-conditioned yu replacement.
-- connects: Panini.Batch.B038 | Panini.Batch.B170 | group_exact | The ṇit path takes its grade from the same root used in the gaṇa test.
theorem group_exact (r : String) (c n : Bool) :
    (group r c n).map Stem.slp = B038.groupStem r c n ∧
    (group r c n).map Stem.affix = (B038.groupAffix r c n).map groupAffix := by
  have hit : ∀ a, B038.groupAffix r c n = some a →
      r ∈ ["nand", "grah", "sTA", "pac", "vad", "vap", "cal"] := by
    intro a ha
    unfold B038.groupAffix at ha
    split at ha
    · split at ha
      · next he => simp [he.1]
      · contradiction
    · split at ha
      · next he => rcases he with rfl | rfl <;> decide
      · split at ha
        · next he =>
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.contains_iff_mem.mp he)))
        · contradiction
  cases ha : B038.groupAffix r c n with
  | none => simp [group, B038.groupStem, ha]
  | some a =>
    have h := hit a ha
    rw [← ha]
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases c <;> cases n <;> decide

def specific (q : Query) : List Stem :=
  match q.base with
  | .nominal _ => []
  | .dhatu xs =>
    let r := String.mk xs
    let localStems := if q.causative then [] else shorts q.pre r
    let classes := if q.pre = "" then (group r q.causative q.asName).toList else []
    localStems ++ classes.filter (fun a => !localStems.contains a)

/-- Keep the two 3.1.133 alternatives independently of the short agents
in this unequal-residue competition. -/
def agents (q : Query) := specific q ++ generals q

theorem nominal_excluded (p : String) (xs : List Char) (c n : Bool) :
    agents ⟨p, .nominal xs, c, n⟩ = [] := rfl

theorem causative_name (p r : String) (n : Bool) :
    agents ⟨p, .dhatu r.data, true, n⟩ =
      if p = "" ∧ r = "nand" ∧ n = true then [⟨.lyu, "nandana"⟩] else [] := by
  by_cases hp : p = "" <;> by_cases hr : r = "nand" <;> cases n <;>
    simp [agents, specific, generals, group, B038.groupAffix, hp, hr] <;> rfl

-- coverage: 3.1.134 | class_overlap | The two routes to cal with ac share one result, while independently listed ṇini with sthā gives a second output.
-- coverage: 3.1.140 | class_overlap | Optional ṇa on cal remains distinct from the overlapping ac records.
theorem class_overlap :
    group "cal" false false = some ⟨.short .ac, "cala"⟩ ∧
    agents (root "" "cal") = [⟨.short .na, "cAla"⟩, ⟨.short .ac, "cala"⟩] ∧
    agents (root "" "sTA") = [⟨.short .na, "sTAya"⟩, ⟨.nini, "sTAyin"⟩] ∧
    agents (root "" "pac") = [⟨.short .ac, "paca"⟩] ∧
    agents (root "" "grah") = [⟨.nini, "grAhin"⟩] := by decide

-- coverage: 3.1.94 | three_agents | The asarūpa alternatives of vi-kṣip coexist, both general stems retaining guṇa against kit ka.
-- coverage: 3.1.135 | three_agents | The ik penult of kṣip selects ka, preserving its i.
-- coverage: 7.3.86 | three_agents | The two general affixes agree in penultimate strengthening at kṣip.
-- connects: Panini.Batch.B038 | Panini.Batch.B175 | three_agents | All three affixes coexist in the same derivation with the short branch and both light-penult grades visible.
theorem three_agents (p : String) :
    agents (root p "kzip") =
      [⟨.short .ka, p ++ "kzipa"⟩, ⟨.nvul, p ++ "kzepaka"⟩, ⟨.trc, p ++ "kzeptf"⟩] ∧
    B175.regular "kzip".data .simple {kind := .ardha, first := 'a', mark := .kit} =
      "kzip".data ∧
    B036.Affix.nvul.residue ≠ "a" ∧ B036.Affix.trc.residue ≠ "a" := by
  refine ⟨?_, rfl, by decide⟩
  have he : B038.shortChoices p "kzip" = [.ka] := by
    by_cases hp : p = "" <;>
      simp [B038.shortChoices, B038.explicitNa, B038.regularShort, hp,
        B038.prefixedSha, B038.bareSha, B038.iBases, B038.longA] <;> rfl
  have hg : group "kzip" false false = none := rfl
  have hi : specific (root p "kzip") = [shortStem p "kzip" .ka] := by
    change shorts p "kzip" ++
      (if p = "" then (group "kzip" false false).toList else []).filter _ = _
    simp [shorts, he, hg]
  rw [agents, hi, (general_scope p "kzip").1, if_pos (by decide)]
  change [Stem.mk (.short .ka) (B038.joinAgent p "kzip"), ⟨.nvul, p ++ "kzep" ++ "aka"⟩,
    ⟨.trc, p ++ "kzep" ++ "tf"⟩] = _
  simp [B038.joinAgent, String.append_assoc]


/-! ## Recovering which prefix environments can yield each short affix -/

def tags (p r : String) := (agents (root p r)).map Stem.affix

/-- The only common affix of the group and short passes is ac. -/
private theorem short_mem (p r : String) (s : Short) (hs : s ≠ .ac) :
    .short s ∈ tags p r ↔ s ∈ B038.shortChoices p r := by
  have hg : ∀ a, (groupStem r a).affix ≠ Affix.short s := by
    intro a
    cases a <;> simp [groupStem, Ne.symm hs]
  have hn : Affix.short s ∉ (generals (root p r)).map Stem.affix := by
    rw [(general_scope p r).1]
    split <;> simp [general]
  rw [tags, agents, List.map_append, List.mem_append]
  rw [or_iff_left hn]
  simp only [specific, root, Bool.false_eq_true, if_false, List.map_append,
    List.mem_append]
  change .short s ∈ (shorts p r).map Stem.affix ∨
    .short s ∈ ((if p = "" then (group r false false).toList else []).filter _).map
      Stem.affix ↔ _
  rw [(shorts_exact p r).2]
  by_cases hp : p = "" <;>
    cases ha : B038.groupAffix r false false <;> simp [hp, group, ha, hg] <;>
    split <;> simp [hg]

-- coverage: 3.1.135 | prefixed_ka | Prefixed ik-penult and three lexical ka conditions are tested only outside overriding ṇa and śa.
-- coverage: 3.1.136 | prefixed_ka | Long ā is sufficient in the prefixed context except for those two overrides.
-- coverage: 3.1.141 | prefixed_ka | Explicit ṇa, including śyā, excludes the prefixed ka even for a long ā final.
theorem prefixed_ka (p r : String) (hp : p ≠ "") :
    Affix.short .ka ∈ tags p r ↔
      B038.explicitNa p r = false ∧ B038.prefixedSha r = false ∧
      (B038.longA r = true ∨ B038.ikPenult r = true ∨ r ∈ ["jYA", "prI", "kF"]) := by
  rw [short_mem _ _ _ (by decide)]
  by_cases hj : r = "jval" ∨ r = "cal"
  · rcases hj with rfl | rfl <;>
      simp [B038.shortChoices, B038.explicitNa, B038.prefixedSha, B038.longA, B038.ikPenult, hp]
  cases ha : B038.explicitNa p r <;> cases hb : B038.prefixedSha r <;>
    simp only [B038.shortChoices, ha, hb, hp, hj, B038.regularShort, false_and, true_and,
      not_false_eq_true, Bool.false_eq_true, if_true, if_false] <;>
    cases hc : B038.longA r <;> simp [Bool.or_eq_true] <;> split <;> simp_all

-- coverage: 3.1.137 | present_iff | Exactly five prefixed roots can take śa in the principal reading with the preverb condition.
-- coverage: 3.1.138 | present_iff | The bare lip and vid bases and the seven i derivatives give śa.
-- coverage: 3.1.139 | present_iff | Bare dā and dhā enlarge that domain without displacing every ṇa analysis.
theorem present_iff (p r : String) :
    Affix.short .sha ∈ tags p r ↔
      (p ≠ "" ∧ B038.prefixedSha r = true) ∨
      (p = "" ∧ (B038.bareSha r = true ∨ r = "dA" ∨ r = "DA")) := by
  rw [short_mem _ _ _ (by decide)]
  constructor
  · intro hm
    unfold B038.shortChoices at hm
    split at hm
    · simp at hm
    split at hm
    · exact Or.inl (by assumption)
    split at hm
    · next h => exact Or.inr ⟨h.1, Or.inl h.2⟩
    split at hm
    · next h => exact Or.inr ⟨h.1, Or.inr h.2⟩
    split at hm
    · split at hm <;> simp at hm
    · unfold B038.regularShort at hm
      repeat' first | split at hm | simp at hm
  · rintro (⟨hp, hr⟩ | ⟨rfl, hr⟩)
    · simp [B038.prefixedSha] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [B038.shortChoices, hp, B038.prefixedSha, B038.explicitNa]
    · simp [B038.bareSha, B038.iBases] at hr
      rcases hr with (((rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
        rfl | rfl) <;> decide


/-! ## Singular subjects at pause

Use the quantity-sensitive spelling up to the last sound. In the n
pass B185 reads the final segment alone, so the rest need not be reduced
to the quantity-neutral inventory. The suffix su is still the technical
ending when its single consonant is elided. -/

def nEdge (reversed : List Char) : Option String := do
  let 'n' :: rest := reversed | none
  let residue := B126.endingResidue (.p .n) .neither .su [.p .s]
  let ending := B185.nLopa ⟨[], .n⟩ true residue.isEmpty .other
  if !residue.isEmpty then none
  else some (String.mk (rest.reverse ++ ending.map B175.code))

def nNominal (word : List Char) (trc : Bool) :=
  let prepared := if trc then B164.anang word ⟨.nom, .sg⟩ else word
  (B151.nominal .ordinary .su (if trc then .trc else .lexical) prepared.reverse).filterMap nEdge

-- coverage: 7.1.94 | n_endings | Final ṛ of a masculine tṛc agent passes through an before the nominative ending is lost.
-- coverage: 6.4.8 | n_endings | Lengthen the penultimate vowel in the an introduced for agent ṛ.
-- coverage: 6.4.13 | n_endings | The restricted in class still lengthens before nonvocative su.
-- coverage: 8.2.7 | n_endings | Both agent classes lose final n after the single s of su has disappeared.
-- connects: Panini.Batch.B164 | Panini.Batch.B151 | n_endings | Anaṅ introduces the precise an that the strong nominative operation lengthens.
-- connects: Panini.Batch.B126 | Panini.Batch.B185 | n_endings | Stem-final n becomes the last segment at the word boundary upon loss of su.
theorem n_endings (xs : List Char) :
    nNominal (xs ++ ['t','f']) true = [String.mk (xs ++ ['t','A'])] ∧
    nNominal (xs ++ ['i','n']) false = [String.mk (xs ++ ['I'])] := by
  have ha : B164.anang (xs ++ ['t','f']) ⟨.nom, .sg⟩ = xs ++ ['t','a','n'] := by
    have hi := B164.anang_final_r (xs ++ ['t']) ⟨.nom, .sg⟩
    simpa [B164.Slot.su, B164.Slot.address] using hi
  have ht (ys : List Char) : B151.nominal .ordinary .su .trc ('n'::'a'::'t'::ys) =
      ['n'::'A'::'t'::ys] := rfl
  have hn (ys : List Char) : B151.nominal .ordinary .su .lexical ('n'::'i'::ys) =
      ['n'::'I'::ys] := rfl
  have he (ys : List Char) : nEdge ('n' :: ys) = some (String.mk ys.reverse) := by
    change some (String.mk (ys.reverse ++ [])) = _
    rw [List.append_nil]
  simp [nNominal, ha, ht, hn, he, List.filterMap_cons]

/-- Extend the shared SLP1 inventory only with the explicit M of saṃsrāva.
Other unknown codes still give no output. -/
def spell (s : String) : Option String :=
  if s.data.contains 'M' then
    (s.data.mapM fun c =>
      if c = 'M' then some "ṃ" else (Phonemes.readChar? c).map Integration.Nasal.iast).map
      String.join
  else Phonemes.slpToIAST? s

def nominative (x : Stem) : List String :=
  match x.affix with
  | .trc => (nNominal x.slp.data true).filterMap spell
  | .nini => (nNominal x.slp.data false).filterMap spell
  | _ => ((spell x.slp).bind fun w => Paradigm.derive? w .masc .nom 1).getD []

def words (q : Query) := (agents q).flatMap nominative

-- connects: Panini.Batch.B038 | Panini.Grammar.Phonemes | spoken_agents | The marked and unmarked branches share a root but reach distinct nominatives, including the ṛ and in stems.
-- connects: Panini.Batch.B164 | Panini.Grammar.Paradigm | spoken_agents | Combine the n-stem operation on agent ṛ with the short-a paradigm for the very same roots.
theorem spoken_agents :
    words (root "" "kf") = ["kārakaḥ", "kartā"] ∧
    words (root "" "hf") = ["hārakaḥ", "hartā"] ∧
    words (root "vi" "kzip") = ["vikṣipaḥ", "vikṣepakaḥ", "vikṣeptā"] ∧
    words (root "" "grah") = ["grāhī"] ∧
    words (root "" "sTA") = ["sthāyaḥ", "sthāyī"] ∧
    words {root "" "nand" with causative := true, asName := true} = ["nandanaḥ"] ∧
    words {root "" "nand" with causative := true} = [] := by decide


/-! ## Recovering an analysis rather than just a root

Search an arbitrary input lexicon. The spelling may have come from any
of the agent branches. Both the selected affix and the underlying stem
are retained for subsequent grammatical decisions. -/

def recover (qs : List Query) (w : String) :=
  qs.flatMap fun q => ((agents q).filter (fun s => (nominative s).contains w)).map (q, ·)

theorem recover_iff (qs : List Query) (w : String) (q : Query) (a : Stem) :
    (q, a) ∈ recover qs w ↔ q ∈ qs ∧ a ∈ agents q ∧ w ∈ nominative a := by
  simp [recover, List.mem_filter, and_assoc]
  constructor
  · rintro ⟨b, hb, s, hs, hw, rfl, rfl⟩
    exact ⟨hb, hs, hw⟩
  · rintro ⟨hq, ha, hw⟩
    exact ⟨q, hq, a, ha, hw, rfl, rfl⟩

-- connects: Panini.Batch.B038 | Panini.Grammar.Paradigm | recovery | Membership of a source query is equivalent to recovering a stem for any heard nominative, including all short suffix alternatives.
theorem recovery (qs : List Query) (q : Query) (w : String) :
    q ∈ (recover qs w).map Prod.fst ↔ q ∈ qs ∧ w ∈ words q := by
  constructor
  · intro h
    obtain ⟨⟨q', a⟩, ha, he⟩ := List.mem_map.mp h
    change q' = q at he
    subst q'
    obtain ⟨hm, hs, hw⟩ := (recover_iff ..).mp ha
    exact ⟨hm, List.mem_flatMap.mpr ⟨a, hs, hw⟩⟩
  · rintro ⟨hm, hw⟩
    obtain ⟨a, hs, ha⟩ := List.mem_flatMap.mp hw
    exact List.mem_map.mpr ⟨(q,a), (recover_iff ..).mpr ⟨hm, hs, ha⟩, rfl⟩

/-- Feed only recovered general agents into the object-genitive
comparison. The domain is an unexpressed object of an ordinary agent.
The livelihood use is an additional input to the compound decision. -/
def objectReadings (a : Stem) (x : String) (i : Nat) (u : B022.Use) :
    List (Option B022.Members) :=
  let generated := match a.affix with
    | .trc => some (B027.Head.trc, B022.Form.trc)
    | .nvul => some (.aka false, .aka)
    | _ => none
  match generated, spell a.slp with
  | some (h, f), some y =>
    if .gen ∈ B027.markKrt h ⟨i, .object⟩ [] then
      B022.pairReadings x y f .agent (.patient false) u
    else []
  | _, _ => []

-- coverage: 2.2.16 | recovered_object | In ordinary use neither recovered tṛc nor a nonlisted ṇvul agent allows an object-genitive compound.
-- coverage: 2.2.17 | recovered_object | In the livelihood reading only the recovered ṇvul branch instead forces the compound.
-- connects: Panini.Batch.B027 | Panini.Batch.B022 | recovered_object | Test the dependent's genitive before the two surface-recovered agents enter the compound comparison.
theorem recovered_object {qs : List Query} {q : Query} {w : String} {a : Stem}
    (ha : (q,a) ∈ recover qs w) (h : a.affix = .nvul ∨ a.affix = .trc)
    {y : String} (hy : spell a.slp = some y) (hu : y ∉ B022.yajakaList)
    (x : String) (i : Nat) :
    w ∈ words q ∧ objectReadings a x i .usual = [none] ∧
    objectReadings a x i .livelihood =
      (if a.affix = .nvul then [some (x, y)] else [none]) := by
  have he := (recover_iff ..).mp ha
  refine ⟨List.mem_flatMap.mpr ⟨a, he.2⟩, ?_⟩
  rcases h with h | h <;> simp only [objectReadings, h, hy]
  · exact ⟨(B022.head_agent x y hu).1, rfl⟩
  · exact ⟨(B022.head_agent x y hu).2, (B022.head_agent x y hu).2⟩

-- coverage: 3.1.141 | explicit_arms | The obligatory ṇa examples preserve a prefix-sensitive choice with the independently coexisting hṛ pair.
theorem explicit_arms :
    words (root "ava" "SyA") = ["avaśyāyaḥ"] ∧
    words (root "prati" "SyA") = ["pratiśyāyaḥ"] ∧
    words (root "sam" "sru") = ["saṃsrāvaḥ"] ∧
    words (root "A" "sru") = ["āsrāvaḥ"] ∧
    words (root "pra" "sru") = [] ∧
    words (root "ati" "i") = ["atyāyaḥ"] ∧
    words (root "ava" "hf") = ["avahāraḥ", "avahārakaḥ", "avahartā"] := by decide

theorem prefix_controls :
    words (root "" "lip") = ["limpaḥ"] ∧
    words (root "pra" "lip") = ["pralipaḥ"] ∧
    words (root "" "vid") = ["vindaḥ"] ∧
    words (root "ud" "dfS") = ["utpaśyaḥ"] ∧
    words (root "ud" "GrA") = ["ujjighraḥ"] ∧
    words (root "pra" "sTA") = ["prasthaḥ"] ∧
    words (root "" "dA") = ["dadaḥ", "dāyaḥ"] ∧
    words (root "pra" "dA") = ["pradaḥ"] ∧
    words (root "" "jval") = ["jvālaḥ", "jvalaḥ"] ∧
    words (root "pra" "jval") = ["prajvalaḥ"] := by decide

theorem recover_controls :
    let q := root "" "dA"
    let qs := [q, root "" "DA", root "pra" "dA"]
    recover qs "dadaḥ" = [(q, ⟨.short .sha, "dada"⟩)] ∧
    recover qs "dāyaḥ" = [(q, ⟨.short .na, "dAya"⟩)] ∧
    recover qs "pradāyaḥ" = [] ∧
    recover [root "vi" "kzip"] "vikṣeptā" =
      [(root "vi" "kzip", ⟨.trc, "vikzeptf"⟩)] := by decide


/-! ## The preceding ya domain

Contrast the names of 3.1.131–132 with the ordinary gerundive at
the same root and preverb. Ordinary ci has yat, with guṇa before ya.
For sam-vah the plain branch uses ṇyat, with saṃ- already prepared
before v. The fire name has the distinct vocalic onset of ūhya.
The root vah is never used to derive the action noun in this sample.
Only the named fire and piling readings enter the following inverse.
-/

def technical (p r : String) (u : B038.Companion) (m : B038.Referent) :=
  if m = .fire ∨ m = .piling then B038.nameStem p r u m else none

-- coverage: 3.1.131 | technical_iff | Precisely two prefixed ci inputs and one prefixed vah input supply the special prefixed fire names.
-- coverage: 3.1.132 | technical_iff | Bare ci requires no companion for the fire but precisely the object agni for the action.
theorem technical_iff (p r : String) (u : B038.Companion) (m : B038.Referent) :
    (technical p r u m).isSome = true ↔
      (m = .fire ∧ u = .absent ∧
        ((r = "ci" ∧ (p = "" ∨ p = "pari" ∨ p = "upa")) ∨
         (r = "vah" ∧ p = "sam"))) ∨
      (m = .piling ∧ u = .object "agni" ∧ r = "ci" ∧ p = "") := by
  by_cases hr : r = "ci"
  · subst r
    cases m <;> cases u <;> simp [technical, B038.nameStem, B038.pileName, and_comm]
    all_goals split <;> simp_all [or_comm, or_left_comm, or_assoc]
  · cases m <;> cases u <;>
      simp [technical, B038.nameStem, hr, and_comm] <;> split <;> simp_all [and_comm]

inductive Source where
  | ci | pariCi | upaCi | samVah
  deriving DecidableEq, Repr

def Source.pre : Source → String
  | .ci => "" | .pariCi => "pari" | .upaCi => "upa" | .samVah => "sam"

def Source.verb : Source → String
  | .samVah => "vah" | _ => "ci"

def ordinary (x : Source) : Option String :=
  let b := B036.Base.dhatu x.verb.data
  let ps := if x.pre = "" then [] else [x.pre.data]
  if .yat ∈ B036.proposals b ps then
    let graded := B175.regular x.verb.data .simple {kind := .ardha, first := 'y', rest := ['a']}
    some (x.pre ++ String.mk graded ++ B036.Affix.yat.residue)
  else B038.yaStem (if x.pre = "sam" then "saM" else x.pre) x.verb false

def ritual (x : Source) (u : B038.Companion) (m : B038.Referent) : Option String :=
  (if u = .absent ∧ m = .ordinary then ordinary x
   else technical x.pre x.verb u m).bind spell

-- coverage: 3.1.131 | fire_contrast | The exceptional prefixed fire stems displace the corresponding ordinary gerundives in the named reading only.
-- coverage: 3.1.132 | fire_contrast | The action with bare ci and object agni is distinguished from citya and ordinary ceya.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | fire_contrast | The ordinary yat and ṇyat decisions use precisely the same roots and preverbs as the conventional name branch.
-- connects: Panini.Batch.B175 | Panini.Grammar.Phonemes | fire_contrast | The ordinary guṇa stems and exceptional names are rendered by the same phone inventory extended for anusvāra.
theorem fire_contrast (x : Source) :
    let f := ritual x .absent .fire
    let g := ritual x .absent .ordinary
    (f, g) = (match x with
      | .ci => (some "citya", some "ceya")
      | .pariCi => (some "paricāyya", some "pariceya")
      | .upaCi => (some "upacāyya", some "upaceya")
      | .samVah => (some "samūhya", some "saṃvāhya")) ∧
    f ≠ g ∧ ritual x (.object "agni") .piling =
      (if x = .ci then some "agnicityā" else none) ∧
    ritual x (.instrumental "agni") .piling = none ∧
    ritual x (.object "agni") .fire = none := by
  cases x <;> decide


/-! ## Completeness and multiplicity of the pooled stem inventory

A duplicate here means the same affix and the same stem for one source
query. Neither words from different queries nor homophones of different
affixes are merged. -/

private theorem merge_mem (l w : List Stem) (a : Stem) :
    a ∈ l ++ w.filter (fun x => !l.contains x) ↔ a ∈ l ∨ a ∈ w := by
  by_cases ha : a ∈ l <;> simp [ha]

theorem agents_iff (p r : String) (n : Bool) (a : Stem) :
    a ∈ agents ⟨p, .dhatu r.data, false, n⟩ ↔
      a ∈ shorts p r ∨ (p = "" ∧ group r false n = some a) ∨
        (r ∈ generalRoots ∧ a ∈ general p r.data) := by
  rw [agents, List.mem_append]
  change (a ∈ shorts p r ++
    (if p = "" then (group r false n).toList else []).filter
      (fun x => !(shorts p r).contains x)) ∨ a ∈ generals (root p r) ↔ _
  rw [merge_mem, (general_scope p r).1, or_assoc]
  by_cases hp : p = "" <;> by_cases hr : r ∈ generalRoots <;>
    simp [hp, hr]

private theorem shorts_nodup (p r : String) : (shorts p r).Nodup := by
  have h : ((B038.regularShort p r).map (shortStem p r)).Nodup := by
    unfold B038.regularShort
    repeat' first | split | simp
  unfold shorts B038.shortChoices
  repeat' first | exact h | split | simp [shortStem]

private theorem merged_nodup (l ys : List Stem) (hl : l.Nodup) (hy : ys.Nodup) :
    (l ++ ys.filter (fun x => !l.contains x)).Nodup := by
  refine List.pairwise_append.mpr ⟨hl, hy.filter _, ?_⟩
  intro a ha b hb e
  subst b
  simp [ha] at hb

private theorem specific_clean (q : Query) :
    (specific q).Nodup ∧ ∀ s ∈ specific q, s.affix ≠ .nvul ∧ s.affix ≠ .trc := by
  cases q with
  | mk p b c n =>
    cases b with
    | nominal xs => simp [specific]
    | dhatu xs =>
      have hs : (if c then [] else shorts p (String.mk xs)).Nodup := by
        split
        · simp
        · exact shorts_nodup ..
      have hg : (if p = "" then (group (String.mk xs) c n).toList else []).Nodup := by
        split
        · cases group (String.mk xs) c n <;> simp
        · simp
      refine ⟨merged_nodup _ _ hs hg, ?_⟩
      intro s hm
      simp only [specific, merge_mem] at hm
      rcases hm with hm | hm
      · split at hm
        · contradiction
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
          simp [shortStem]
      · split at hm
        · simp [group] at hm
          obtain ⟨a, _, rfl⟩ := hm
          cases a <;> simp [groupStem]
        · contradiction

theorem agents_nodup (q : Query) : (agents q).Nodup := by
  have hs := specific_clean q
  rw [agents]
  unfold generals
  split
  · simp [hs.1]
  · split
    · refine List.pairwise_append.mpr ⟨hs.1, ?_, ?_⟩
      · simp [general]
      · intro a ha b hb eq
        subst b
        have h := hs.2 a ha
        simp [general] at hb
        rcases hb with rfl | rfl <;> simp at h
    · simp [hs.1]

end Panini.Derivation.AgentNouns
