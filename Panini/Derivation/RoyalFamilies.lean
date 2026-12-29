import Panini.Batch.B064
import Panini.Batch.B066
import Panini.Batch.B068
import Panini.Batch.B069
import Panini.Batch.B071
import Panini.Batch.B072
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Derivation.AffixDisappearances
import Panini.Derivation.Feminine
import Panini.Derivation.FeminineStems
import Panini.Derivation.PlaceName

/-!
# Descendants, rulers and the visible result of tadrāja loss

Kāśikā, including the king extension at 4.1.168, its continuations,
the long ī contrast at 171 and the exception sets at 178.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.168.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.173.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.121.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
https://www.learnsanskrit.org/guide/nominals/aa-ii-and-uu-stems/

The land is a lexical key. For the tadrāja derivation take a genitive
country name used of the kṣatriyas. Keep descent and kingship separate
as semantic readings of one suffix pattern. The Brahmin homonym of
Pañcāla explicitly lies outside that pattern. Exclude other lineage
rules, multi-member bases, further taddhitas and the open gaṇas beyond
B072's sample. The count concerns the derived noun itself. External
plurality appears only in the comparison of loss conditions.

Words are unaccented nominatives at pause. Use Māgadhī as in the
Puṣpā transcription at 4.1.178, with the ordinary vṛddhi of the retained
aṇ. The segmentation and reconstructions are predictions of this local
model. No claims about historical identities or royal genealogies.
-/

namespace Panini.Derivation.RoyalFamilies
open Panini.Batch Panini.Grammar
open B072 (Land Affix Gender Result)
open B160 (Count)

def lands : List Land :=
  [.ambastha, .sauvira, .avanti, .kunti, .kosala, .ajada, .kumari, .kuru,
   .nisadha, .udumbara, .tilakhala, .pratyagratha, .kalakuta, .asmaka,
   .kamboja, .surasena, .madra, .pancala, .anga, .magadha, .bharga,
   .gandhari, .salveya]

theorem complete (n : Land) : n ∈ lands := by cases n <;> decide

def shared : List Land := [.pancala, .salveya, .gandhari, .sauvira, .anga, .magadha]

def translate : B071.Affix → Option Affix
  | .«aṇ» => some .«aṇ»
  | .«añ» => some .«añ»
  | .«ñyaṅ» => some .«ñyaṅ»
  | _ => none

-- coverage: 4.1.168 | overlap | Identify the exact intersection of the two lexicons and reject non-kṣatriya inputs to the special selector.
-- coverage: 4.1.169 | overlap | Both Sālveya and Gāndhāri take añ on the intersection, in contrast to Sauvīra.
-- connects: Panini.Batch.B071 | Panini.Batch.B072 | overlap | Compare the independent string and typed selectors at their shared lexical keys, preserving the markers.
theorem overlap (n : Land) (u : B071.Use) :
    (n.spelling ∈ B071.countries ↔ n ∈ shared) ∧
    ((B071.countryChoice n.spelling u).bind translate =
      if n ∈ shared ∧ u = .«kṣatriya» then some n.affix else none) := by
  cases n <;> cases u <;> decide

-- coverage: 4.1.170 | classes | Aṇ survives the later choices on four keys including Magadha and the disyllabic Aṅga.
-- coverage: 4.1.171 | classes | The six ñyaṅ outcomes include the short-i examples, excluding the long-ī Kumārī and the two restorations.
-- coverage: 4.1.172 | classes | Ṇya displaces the earlier options on Kuru and Niṣadha.
-- coverage: 4.1.173 | classes | The last iñ choice covers the two sampled Sālva divisions and all three separately listed names.
theorem classes (n : Land) :
    (n.affix = .«añ» ↔ n ∈ [.pancala, .salveya, .gandhari, .kumari, .surasena, .kamboja]) ∧
    (n.affix = .«aṇ» ↔ n ∈ [.anga, .magadha, .madra, .bharga]) ∧
    (n.affix = .«ñyaṅ» ↔ n ∈ [.ambastha, .sauvira, .avanti, .kunti, .kosala, .ajada]) ∧
    (n.affix = .«ṇya» ↔ n ∈ [.kuru, .nisadha]) ∧
    (n.affix = .«iñ» ↔ n ∈ [.udumbara, .tilakhala, .pratyagratha, .kalakuta, .asmaka]) := by
  cases n <;> decide

/-! ## Keep the underlying suffix on a deleted branch

B030 has no ñyaṅ constructor. Compute its tadrāja condition independently
of suffix spelling and prove that for *every* B030 marker this is exactly
the deletion test. This lets the same rule operate on all five suffixes
without translating ñyaṅ to a different marker.
-/

def intrinsic (k : Nat) (b : B030.Bearer) (g : Gender) : Bool :=
  decide (3 ≤ k ∧ b = .stem ∧ g = .masculine)

theorem intrinsic_iff (k : Nat) (b : B030.Bearer) (g : Gender)
    (a : B030.Taddhita) (w : String) (o : B030.Origin) :
    intrinsic k b g = true ↔
      B030.plural w o .tadraja a (AffixDisappearances.useOf k b g) [] = [] := by
  rw [B030.tadrajaPlural]
  cases g <;> simp [intrinsic, AffixDisappearances.useOf]

def finish (s : B072.Source) (k : Nat) (b : B030.Bearer) (g : Gender) (a : Affix) :=
  if s.tadRaja?.isSome && intrinsic k b g then Result.luk a else s.finish g a

def descend (n : Land) (k : Nat) (b : B030.Bearer) (g : Gender) :=
  (B072.select .genitive (.land n .ksatriya) .offspring).toList.flatMap fun s =>
    s.affixes.map (finish s k b g)

theorem descent_eq (n : Land) (k : Nat) (b : B030.Bearer) (g : Gender) :
    descend n k b g = [if intrinsic k b g || n.delete g n.affix then
      .luk n.affix else .keep n.affix] := by
  simp only [descend, B072.select, B072.Source.affixes, finish, B072.Source.tadRaja?,
    B072.Source.finish, Option.toList, List.flatMap_cons, List.map_cons]
  cases intrinsic k b g <;> rfl

-- coverage: 4.1.174 | bare_agreement | On bare-a derivatives the tadrāja designation from B072 gives the same survival decisions as the earlier plural implementation.
-- connects: Panini.Derivation.AffixDisappearances | Panini.Batch.B072 | bare_agreement | Equal results on the entire bare-a domain for arbitrary count, bearer and gender.
theorem bare_agreement (n : Land) (k : Nat) (b : B030.Bearer) (g : Gender)
    (ha : n.affix.bareA = true) :
    descend n k b g = AffixDisappearances.countryForms n k b g := by
  have h := (intrinsic_iff k b g (if n.affix = .«aṇ» then .aN else .aJ)
    n.spelling .other).symm
  simp [descend, AffixDisappearances.countryForms, B072.select, B072.Source.affixes,
    finish, AffixDisappearances.country, B072.Source.tadRaja?, ha, h]

-- coverage: 2.4.62 | extend_luk | For every non-bare marker including ñyaṅ, own masculine plurality adds luk to independent singular decisions.
-- connects: Panini.Batch.B030 | Panini.Batch.B072 | extend_luk | The source designation, plural test and lexical deletion jointly determine the fate of the underlying marker.
theorem extend_luk (n : Land) (k : Nat) (b : B030.Bearer) (g : Gender)
    (a : B030.Taddhita) :
    descend n k b g = [.luk n.affix] ↔
      B030.plural n.spelling .other .tadraja a (AffixDisappearances.useOf k b g) [] = [] ∨
      n.delete g n.affix = true := by
  rw [← intrinsic_iff, descent_eq]
  cases intrinsic k b g <;> cases n.delete g n.affix <;> simp

theorem instrument (r : B072.InstrumentReading) (k : Nat) (b : B030.Bearer) (g : Gender)
    (a : Affix) : finish (.byInstrument r) k b g a ≠ .luk a := by
  exact B072.no_instrumental_luk r g a a

/-! ## From marker to graded stem

Use SLP1 for initial strengthening and final editing. All surviving
suffixes tested here bear ñ or ṇ. The only final-u example, kuru,
has o before the affixal y, hence av. Luk takes the lexical form with
neither the suffix residue nor its conditioning effects.
-/

/-- SLP1 letters occurring in the sample and its five residual patterns. -/
def iast (s : String) := String.join (s.toList.map fun
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
  | 'S' => "ś" | 'z' => "ṣ" | 'N' => "ṅ" | 'Y' => "ñ" | 'w' => "ṭ" | 'W' => "ṭh"
  | 'B' => "bh" | 'K' => "kh" | 'T' => "th" | 'D' => "dh"
  | c => String.singleton c)

def affixData : Affix → Option (B170.Marker × List Char)
  | .«añ» => some (.nyit, ['a'])
  | .«aṇ» => some (.nit, ['a'])
  | .«ñyaṅ» => some (.nyit, ['y', 'a'])
  | .«ṇya» => some (.nit, ['y', 'a'])
  | .«iñ» => some (.nyit, ['i'])
  | _ => none

def prepared (n : Land) (m : B170.Marker) :=
  let graded := B170.strengthen (.taddhita m false) n.spelling.toList
  B158.uEdit (.tad .other) (B158.aiEdit (.tad .other) graded)

def attach (s suffix : List Char) : String :=
  let front :=
    if s.getLast? = some 'o' ∧ suffix.head? = some 'y' then
      let av := B126.beforeY ⟨.internal, .nominal, some 1⟩ (.p .o)
      s.dropLast ++ av.map (fun p => B175.code p.radical)
    else s
  iast (String.mk (front ++ suffix))

def overt (n : Land) (a : Affix) : Option String := do
  let (mark, tail) ← affixData a
  return attach (prepared n mark) tail

def stem (n : Land) : Result → Option String
  | .keep a => overt n a
  | .luk _ => some (iast n.spelling)
  | .lup _ => none

-- coverage: 7.2.117 | silentLoss | Across all selected pairs, deleting the marker and its initial-grade effect preserves the overt spelling only on Sālveya.
-- connects: Panini.Batch.B072 | Panini.Batch.B170 | silentLoss | Compare retention and loss on each actual selected tadrāja, including the vṛddha lexical entries.
theorem silentLoss (n : Land) :
    stem n (.keep n.affix) = stem n (.luk n.affix) ↔ n = .salveya := by
  cases n <;> decide

-- coverage: 6.4.146 | kuruSteps | The taddhita boundary turns the final u of kuru into o after initial vṛddhi.
-- coverage: 6.1.79 | kuruSteps | Affixal y then triggers av at the exposed o of kauro.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | kuruSteps | The edited short u supplies the input to the affix-triggered vānta substitution.
theorem kuruSteps :
    prepared .kuru .nit = "kOro".toList ∧
    stem .kuru (.keep Land.kuru.affix) = some "kauravya" ∧
    stem .kuru (.luk Land.kuru.affix) = some "kuru" := by decide

theorem boundaryTests :
    overt .gandhari Land.gandhari.affix = some "gāndhāra" ∧
    overt .kumari Land.kumari.affix = some "kaumāra" ∧
    overt .kunti Land.kunti.affix = some "kauntya" ∧
    overt .nisadha Land.nisadha.affix = some "naiṣadhya" ∧
    overt .udumbara Land.udumbara.affix = some "audumbari" ∧
    overt .sauvira Land.sauvira.affix = some "sauvīrya" := by decide

/-! ## Feminine suffix after the deletion decision

On retained bare-a derivatives display the technical route via 4.1.15.
Otherwise supply a human class available in both genders to 4.1.63–66.
A y-penultimate a-stem failing that test uses ordinary ṭāp. Do not
reapply a feminine suffix to the original long-ī Kumārī.
-/

def namedA (label : String) : B066.Affix :=
  if B064.fromSuffix label false = .ngip then .ngip else .tap

def feminine (w : String) (r : Result) : Option B066.Affix :=
  match r with
  | .keep .«aṇ» => some (namedA "aṇ")
  | .keep .«añ» => some (namedA "añ")
  | _ =>
    match B066.classAffix (.simple w) .humanClass false with
    | some a => some a
    | none => if w.toList.getLast? = some 'a' then some .tap else none

def feminineRoutes (n : Land) :=
  (B072.offspring n .feminine).filterMap fun r =>
    (stem n r).bind (fun w => feminine w r)

-- coverage: 4.1.176 | threeFeminines | The three exceptional ya deletions feed two human short-i stems and one short-u stem into different feminine rules.
-- coverage: 4.1.65 | threeFeminines | Restored avanti and kunti receive ṅīṣ rather than the ṭāp of the retained y-penultimate stems.
-- coverage: 4.1.66 | threeFeminines | Restored kuru alone receives ūṅ among these kṣatriya names.
-- connects: Panini.Batch.B072 | Panini.Batch.B066 | threeFeminines | Apply class suffix selection to the actual stem after deciding whether to delete the earlier suffix.
theorem threeFeminines :
    feminineRoutes .avanti = [.ngis] ∧ feminineRoutes .kunti = [.ngis] ∧
    feminineRoutes .kuru = [.ung] ∧ feminineRoutes .ambastha = [.tap] ∧
    feminineRoutes .sauvira = [.tap] := by decide

-- coverage: 4.1.177 | bareFeminines | When deleting the whole bare-a suffix the route is recomputed on the restored stem.
-- coverage: 4.1.178 | bareFeminines | Exactly the three Eastern names and Bharga retain their bare-a suffix and reach ṅīp from that suffix.
-- connects: Panini.Batch.B072 | Panini.Batch.B064 | bareFeminines | A retained marker under the exception feeds the independently supplied suffix list of 4.1.15.
theorem bareFeminines (n : Land) (h : n.affix.bareA = true) :
    (feminineRoutes n = [.ngip] ↔ n.exempt = true) ∧
    (n.exempt = false → B072.offspring n .feminine = [.luk n.affix]) := by
  refine ⟨?_, B072.bare_a_luk n h⟩
  cases n <;> first | exact absurd h (by decide) | decide


/-! ## Nominative agreement

Use representatives 1, 2 and 3 for the three count classes, including
the threshold condition already proved at arbitrary cardinalities.
The non-a final i and u of a masculine base require new treatment
after luk. A masculine short u only occurs in the plural here. We
leave the original long-ī base Kumārī after luk outside the table,
and do not extend the Brahmin or king controls beyond masculine singular.
-/

def number : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

def slot : Count → B176.Slot
  | .sg => .nom | .du => .nomDual | .pl => .jas

def iNom (c : Count) :=
  (B176.decline (.short "" .i .masc) (slot c)).flatMap fun f =>
    match f.last, f.ending with
    | "i", "s" => Paradigm.pause (f.last ++ f.ending)
    | "i", "au" => (B128.nominal .i .short .au .masc .ordinary).map (fun a => iast (String.mk a))
    | "e", "as" => Paradigm.pause (FeminineStems.contact .e .a ++ "s")
    | _, _ => []

def uNom (c : Count) :=
  match c with
  | .sg => FeminineStems.inflect "" .ung .nom
  | .du | .pl =>
    (B128.nominal .u .long (Paradigm.directSup .nom c) .fem .ordinary).flatMap fun
    | ['U','O'] => [FeminineStems.contact .uu .au]
    | ['U','a','s'] => Paradigm.pause (FeminineStems.contact .uu .a ++ "s")
    | _ => []

theorem endings :
    [Count.sg, .du, .pl].map iNom = [["iḥ"], ["ī"], ["ayaḥ"]] ∧
    [Count.sg, .du, .pl].map uNom = [["ūḥ"], ["vau"], ["vaḥ"]] := by decide

def front (s : String) := String.mk s.toList.dropLast

def masculine (w : String) (c : Count) : List String :=
  match w.toList.getLast? with
  | some 'a' => Paradigm.forms (front w) .masc .nom (Feminine.column c)
  | some 'i' => (iNom c).map (front w ++ ·)
  | some 'u' => if c = .pl then PlaceName.uPlural (front w) else []
  | _ => []

def feminineNom (w : String) (r : Result) (c : Count) : List String :=
  match feminine w r with
  | some .ngip | some .ngis => Feminine.inflect (front w) .ngip .nom c
  | some .tap => Feminine.inflect (front w) .tap .nom c
  | some .ung => (uNom c).map (front w ++ ·)
  | none => []

def inflect (n : Land) (g : Gender) (c : Count) (r : Result) : List String :=
  (stem n r).toList.flatMap fun w =>
    if g = .masculine then masculine w c else feminineNom w r c

def forms (n : Land) (g : Gender) (c : Count) :=
  (descend n (number c) .stem g).flatMap (inflect n g c)

-- coverage: 4.1.175 | loss_cases | Kamboja alone is unconditionally restored, including masculine singular, across the sampled lexical keys.
-- connects: Panini.Batch.B072 | Panini.Derivation.Feminine | loss_cases | Separate the restoration decision from independent masculine and feminine realization, even at plural.
theorem loss_cases (n : Land) (g : Gender) (c : Count) :
    forms n g c =
      if n = .kamboja ∨ (g = .masculine ∧ c = .pl) ∨
        (g = .feminine ∧ (n ∈ [Land.avanti, .kunti, .kuru] ∨
          (n.affix.bareA = true ∧ n.exempt = false))) then
        inflect n g c (.luk n.affix)
      else inflect n g c (.keep n.affix) := by
  rw [forms, descent_eq]
  cases g <;> cases c <;>
    simp [B072.Land.delete, intrinsic, number, List.flatMap_cons, or_comm] <;>
    split <;> rfl

-- connects: Panini.Batch.B072 | Panini.Derivation.PlaceName | masculine_plural | Plural deletion restores lexical u in kuru and the common u plus jas routine supplies the final form.
theorem masculine_plural (n : Land) :
    forms n .masculine .pl = masculine (iast n.spelling) .pl := by
  rw [loss_cases]
  simp [inflect, stem]

theorem feminine_preserved (n : Land) (c : Count) :
    forms n .feminine c =
      (B072.offspring n .feminine).flatMap (inflect n .feminine c) := by
  simp [forms, descend, finish, intrinsic, B072.offspring, B072.derive,
    B072.select, B072.Source.affixes]

theorem visibleContrast :
    forms .anga .masculine .sg = ["āṅgaḥ"] ∧
    forms .anga .masculine .pl = ["aṅgāḥ"] ∧
    forms .anga .feminine .pl = ["āṅgyaḥ"] ∧
    forms .kamboja .masculine .sg = ["kambojaḥ"] ∧
    forms .madra .feminine .sg = ["madrī"] ∧
    forms .surasena .feminine .sg = ["śūrasenī"] ∧
    forms .magadha .feminine .sg = ["māgadhī"] ∧
    forms .sauvira .feminine .sg = ["sauvīryā"] := by
  decide

theorem restoredVowels :
    forms .kuru .masculine .sg = ["kauravyaḥ"] ∧
    forms .kuru .masculine .pl = ["kuravaḥ"] ∧
    forms .kuru .feminine .sg = ["kurūḥ"] ∧
    forms .avanti .masculine .sg = ["āvantyaḥ"] ∧
    forms .avanti .masculine .pl = ["avantayaḥ"] ∧
    forms .avanti .feminine .sg = ["avantī"] ∧
    forms .kunti .masculine .sg = ["kauntyaḥ"] ∧
    forms .kunti .feminine .sg = ["kuntī"] := by
  decide


/-! ## The same written name need not have the same origin

The Kāśikā's discussion of the subdivisions at 4.1.173 also gives the
two descent forms from the feminine name Salvā. Add its specifically
mentioned aṇ to the regular two-vowel ḍhak. This source has no tadrāja
designation. In particular its Sālveya is a distinct analysis from the
country-name construction with añ at 4.1.169.
-/

def fromSalva : List (Result × String) :=
  let plans := B069.femininePlans "salvā" .woman true ++ [B069.plain .aN]
  plans.flatMap fun p =>
    let markers : List Affix := match p.affix with
      | .dhak => [.«ḍhak»] | .aN => [.«aṇ»] | _ => []
    markers.flatMap fun a =>
      (masculine (B069.render "salvā" p) .sg).map (fun w => (.keep a, w))

/-- Ordinary immediate descent from the short-a name. The narrower land
selector does not license any tadrāja for the Brahmin reading. -/
def fromPancala : List (Result × String) :=
  let n := Land.pancala
  if (B072.select .genitive (.land n .brahmin) .offspring).isNone ∧
      B068.regular (iast n.spelling) = .«iñ» then
    (inflect n .masculine .sg (.keep .«iñ»)).map (fun w => (.keep .«iñ», w))
  else []

inductive Reading where
  | child (land : Land) (g : Gender) (count : Count)
  | king (land : Land)
  | brahminPancala
  | namedSalva
  deriving Repr, DecidableEq

/-- Apply the king extension as an explicit assumption. -/
def candidates (n : Land) (g : Gender) (c : Count) :=
  (descend n (number c) .stem g).flatMap fun r =>
    (inflect n g c r).map (fun w => (r, w))

def derive (k : B072.CaseForm) (q : Reading) : List (Result × String) :=
  if k ≠ .genitive then [] else
    match q with
    | .child n g c => candidates n g c
    | .king n => candidates n .masculine .sg
    | .brahminPancala => fromPancala
    | .namedSalva => fromSalva

theorem project (n : Land) (g : Gender) (c : Count) :
    (derive .genitive (.child n g c)).map Prod.snd = forms n g c := by
  simp [derive, candidates, forms, List.map_flatMap, List.map_map, Function.comp_def]

-- coverage: 4.1.121 | namedAlternatives | The ordinary ḍhak branch on Salvā and the extra aṇ mentioned at 4.1.173 produce distinct masculine singulars.
-- connects: Panini.Batch.B069 | Panini.Batch.B072 | namedAlternatives | Sālveyaḥ is independently obtainable from the feminine name and from the country term, with distinct markers.
theorem namedAlternatives :
    fromSalva = [(.keep .«ḍhak», "sālveyaḥ"), (.keep .«aṇ», "sālvaḥ")] ∧
    derive .genitive (.child .salveya .masculine .sg) = [(.keep .«añ», "sālveyaḥ")] := by
  decide

-- coverage: 4.1.95 | sameBase | The homonymous Brahmin source gives the regular iñ nominative instead of the country-name añ.
-- connects: Panini.Batch.B068 | Panini.Batch.B072 | sameBase | Use the regular short-a rule for the explicitly excluded Brahmin source and compare it with the two regional readings.
theorem sameBase :
    derive .genitive .brahminPancala = [(.keep .«iñ», "pāñcāliḥ")] ∧
    derive .genitive (.king .pancala) = [(.keep .«añ», "pāñcālaḥ")] ∧
    derive .genitive (.child .pancala .masculine .sg) = [(.keep .«añ», "pāñcālaḥ")] ∧
    derive .genitive (.child .pancala .feminine .sg) = [(.keep .«añ», "pāñcālī")] := by
  decide

def recover (k : B072.CaseForm) (qs : List Reading) (word : String) :=
  qs.flatMap fun q =>
    ((derive k q).filter (fun x => x.2 == word)).map (fun x => (q, x.1))

theorem recover_iff (k : B072.CaseForm) (qs : List Reading) (word : String)
    (q : Reading) (r : Result) :
    (q, r) ∈ recover k qs word ↔ q ∈ qs ∧ (r, word) ∈ derive k q := by
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    beq_iff_eq]
  constructor
  · rintro ⟨q', hq, ⟨a, w⟩, ⟨h, hw⟩, rfl, rfl⟩
    exact ⟨hq, hw ▸ h⟩
  · rintro ⟨hq, h⟩
    exact ⟨q, hq, (r, word), ⟨h, rfl⟩, rfl, rfl⟩

theorem rejected (k : B072.CaseForm) (hk : k ≠ .genitive) (qs : List Reading)
    (word : String) : recover k qs word = [] := by
  simp [recover, derive, hk]

theorem rulerAmbiguity (n : Land) (qs : List Reading) (word : String) (r : Result)
    (hk : Reading.king n ∈ qs) (hc : Reading.child n .masculine .sg ∈ qs) :
    (Reading.king n, r) ∈ recover .genitive qs word ↔
    (Reading.child n .masculine .sg, r) ∈ recover .genitive qs word := by
  simp [recover_iff, hk, hc, derive]

theorem origins :
    recover .genitive [.king .salveya, .namedSalva, .child .salveya .masculine .sg]
      "sālveyaḥ" =
      [(.king .salveya, .keep .«añ»), (.namedSalva, .keep .«ḍhak»),
       (.child .salveya .masculine .sg, .keep .«añ»)] ∧
    recover .genitive [.king .pancala, .brahminPancala] "pāñcāliḥ" =
      [(.brahminPancala, .keep .«iñ»)] ∧
    recover .genitive [.king .kuru, .child .kuru .feminine .sg] "kurūḥ" =
      [(.child .kuru .feminine .sg, .luk .«ṇya»)] := by
  decide


/-- For the country-name construction the complete path, including its
silent suffix, is recovered from the interpretation and its number. -/
theorem recover_child (n : Land) (g : Gender) (c : Count) (qs : List Reading)
    (word : String) (r : Result) :
    (Reading.child n g c, r) ∈ recover .genitive qs word ↔
      Reading.child n g c ∈ qs ∧
      r = (if (g = .masculine ∧ c = .pl) ∨ n.delete g n.affix = true then
        .luk n.affix else .keep n.affix) ∧ word ∈ forms n g c := by
  rw [recover_iff]
  have test : intrinsic (number c) .stem g = true ↔ g = .masculine ∧ c = .pl := by
    cases c <;> cases g <;> decide
  simp [derive, candidates, forms, descent_eq, test]
  intro _
  exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩

/-- On iñ, masculine dual and feminine singular are indistinguishable
even after retaining the suffix and the history of deletion. -/
theorem dualAmbiguity (n : Land) (h : n.affix = .«iñ») :
    derive .genitive (.child n .masculine .du) = derive .genitive (.child n .feminine .sg) ∧
    (derive .genitive (.child n .masculine .du)).length = 1 := by
  have hi := (classes n).2.2.2.2.mp h
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide

theorem subdivision :
    recover .genitive [.child .udumbara .masculine .sg, .child .udumbara .masculine .du,
        .child .udumbara .feminine .sg, .child .udumbara .masculine .pl] "audumbarī" =
      [(.child .udumbara .masculine .du, .keep .«iñ»),
       (.child .udumbara .feminine .sg, .keep .«iñ»)] ∧
    forms .udumbara .masculine .pl = ["udumbarāḥ"] ∧
    forms .udumbara .masculine .sg = ["audumbariḥ"] := by decide


end Panini.Derivation.RoyalFamilies
