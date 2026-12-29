import Panini.Batch.B041
import Panini.Batch.B042
import Panini.Batch.B043
import Panini.Batch.B064
import Panini.Batch.B126
import Panini.Batch.B151
import Panini.Batch.B155
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B173
import Panini.Batch.B185

/-!
# Six outcomes of han with a nominal object

The query is an analysed compound of han. The nominal, its role and
the root's prefix are separate inputs. A wish, an ordinary agent
description and a retrospective account are separate readings. The caller
supplies semantic compatibility, including whether a past act is censured.
In the mark reading the human bears the mark. Ability is exceptional
ability, distinct from merely bringing about the result.

The vocabulary is deliberately restricted. The aṇ baseline is restored
only for the ordinary examples explicitly contrasted by the commentators.
The retrospective window includes the three restricted objects, the two
Vedic parent examples, and a sample for general censure. The broad kvip
proposal of 3.2.76 is subject to the restriction at 87. We include ghāta
beside the cited Vedic kvip of 88, which B043 marks as a variant.
There is no prediction about other uses of the parent terms. We exclude
the cauraghāta exception for a nonhuman agent, the rāja supplement, other
prefixes, compounds on top of compounds and accent. Empty output means
that this window offers no analysis.

Sources
* Kāśikā on 3.2.49–55 and 84–88, especially the four restrictions at 87
  https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
* Kāśikā, Nyāsa and Bālamanoramā on śatru, śiras, the two kinds of
  mark, hastin and the artisan nipātanas
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.49.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.51.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.52.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.53.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.54.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.55.htm
* The Vedic variation and the contrasting nominative forms
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.88.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
* The second member, including ṭi deletion, penultimate deletion, n → t,
  and the direct ṇ marker versus actual adjacency to n
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.32.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm
-/

namespace Panini.Derivation.VerbalCompound

open Panini.Batch
open Panini.Batch.B042 (Patient Actor)

inductive Noun where
  | patient (p : Patient)
  | kumara | siras | satru | timi | klesa | tamas
  | matr | pitr | brahma | bhruna | vrtra | pitrvya | matula | caura
  deriving DecidableEq, Repr

/-- Compound-ready shapes except for the special adjustments under
śiras and apa below. Thus hastin gives hasti, and brahman gives brahma. -/
def Noun.text : Noun → String
  | .patient p => p.initial
  | .kumara => "kumāra" | .siras => "śiras"
  | .satru => "śatru" | .timi => "timi"
  | .klesa => "kleśa" | .tamas => "tamas"
  | .matr => "mātṛ" | .pitr => "pitṛ"
  | .brahma => "brahma" | .bhruna => "bhrūṇa" | .vrtra => "vṛtra"
  | .pitrvya => "pitṛvya" | .matula => "mātula" | .caura => "caura"

inductive Reading where
  | wish
  | agent (actor : Actor)
  | retrospective (t : B043.Time) (g : B043.Register) (a : B043.Assessment)
  deriving DecidableEq, Repr

structure Query where
  noun : Noun
  reading : Reading
  role : B043.Role := .object
  preverb : B041.Preverb := .bare
  deriving DecidableEq, Repr

/-- The artisan and regular paths share ṭak. Their distinct realization
instructions must survive the step at which the suffix is chosen. -/
inductive Path where
  | da | tak | artisanTak | an | nini | kvip
  deriving DecidableEq, Repr

def early (x : Noun) (s : B041.Reading) (p : B041.Preverb) : List Path :=
  (B041.select x.text .han s p).filterMap fun
    | .da => some .da | .nini => some .nini | _ => none

def regularExamples : List Noun :=
  [.satru, .patient .akhu, .patient .hastin, .patient .pani, .patient .tada]

def agent (x : Noun) (a : Actor) : List Path :=
  let specific := match x with
    | .patient o =>
      match B042.han o a with
      | some (.tak, _) => [if a = .artisan then Path.artisanTak else .tak]
      | _ => []
    | _ => if a = .ordinaryHuman then early x .object .bare else []
  if specific = [] ∧ a = .ordinaryHuman ∧ x ∈ regularExamples then [.an]
  else specific

def pastSample : List Noun :=
  [.patient .hastin, .patient .akhu, .matr, .pitr, .brahma, .bhruna, .vrtra,
   .pitrvya, .matula, .caura]

/-- The permissive stage supplies a kvip candidate. A positive
retrospective license is still needed to retain it. -/
def past (x : Noun) (t : B043.Time) (g : B043.Register) (a : B043.Assessment) :
    List Path :=
  let u := B043.Companion.nominal x.text .object .particular
  let kvip := if B043.Affix.kvip ∈ B043.initial g .han u then [Path.kvip] else []
  if x ∉ pastSample ∨ (x ∈ [Noun.matr, .pitr] ∧ g = .bhasa) then []
  else match B043.pastOffer t g a .han u with
    | .selected .nini _ => [.nini]
    | .selected .kvip _ => kvip
    | .variant .kvip _ => kvip ++ [.an]
    | _ => []

def select (q : Query) : List Path :=
  if q.role ≠ .object then []
  else match q.preverb, q.reading with
    | .bare, .wish =>
      if q.noun ∈ [Noun.timi, .satru] then early q.noun .wish .bare else []
    | .bare, .agent a => agent q.noun a
    | .bare, .retrospective t g a => past q.noun t g a
    | .apa, .agent .ordinaryHuman => early q.noun .object .apa
    | .apa, _ => []

theorem object_required (q : Query) (h : select q ≠ []) : q.role = .object := by
  by_cases hr : q.role = .object
  · exact hr
  exact False.elim (h (if_pos hr))

-- connects: Panini.Batch.B041 | Panini.Batch.B042 | human_baseline | The ordinary readings of the two ṇini objects contrast with the sampled aṇ cases outside the ṭak triggers.
-- coverage: 3.2.1 | human_baseline | Ordinary aṇ with śatru, ākhu, hastin, pāṇi and tāḍa in the cited contrasts.
-- coverage: 3.2.51 | human_baseline | Ordinary unprefixed kumāra and śiras take ṇini instead.
theorem human_baseline (x : Noun) :
    agent x .ordinaryHuman =
      if x = .kumara ∨ x = .siras then [.nini]
      else if x ∈ regularExamples then [.an] else [] := by
  cases x with
  | patient p => cases p <;> decide
  | _ => decide

-- coverage: 3.2.52 | marked_agent | With a mark-bearing human agent only jāyā or pati licenses regular ṭak.
-- coverage: 3.2.53 | marked_agent | The eight nonhuman readings license regular ṭak without requiring a mark.
-- coverage: 3.2.54 | marked_agent | Human ability with hastin or kapāṭa joins the regular ṭak cases.
-- coverage: 3.2.55 | marked_agent | The artisan path instead requires pāṇi or tāḍa.
theorem marked_agent (p : Patient) (a : Actor) :
    (Path.tak ∈ agent (.patient p) a ↔
      a = .nonhuman ∨ (a = .markBearer ∧ (p = .jaya ∨ p = .pati)) ∨
      (a = .capableHuman ∧ (p = .hastin ∨ p = .kapata))) ∧
    (Path.artisanTak ∈ agent (.patient p) a ↔
      a = .artisan ∧ (p = .pani ∨ p = .tada)) := by
  cases p <;> cases a <;> decide

/-! ## Root and suffix operations

The verbal member is processed in SLP1 with the ordinary marker
analysis. The artisan stipulation includes both loss of ṭi and gh.
The k marker of regular ṭak instead removes only the medial vowel.
For aṇ and ṇini the direct verbal ṇ marker calls for vṛddhi, the
final substitution and the initial substitution. We use B172's primitive
for the final edit, since its affix inventory lacks these two kṛts.
-/

def Path.body : Path → List Char
  | .nini => ['i','n']
  | .kvip => (B126.viResidue [.p .v]).map fun x => if x = .p .v then 'v' else 'i'
  | _ => ['a']

def Path.nit : Path → Bool
  | .an | .nini => true
  | _ => false

def medial (p : Path) : List Char :=
  if p = .da then B158.ditEdit true "han".toList
  else if p = .artisanTak then B158.cut B158.vowel "han".toList
  else if p.nit then
    B172.perform (B170.strengthen (.ordinary .nit) "han".toList) (.substitute 't')
  else B155.lopa .ordinary [] "han".toList p.body .kit

def member (p : Path) : List Char :=
  let rest := (medial p).tail ++ p.body
  let initial := if p = .artisanTak then ['G'] else
    B173.initials "han" (String.mk rest) (if p.nit then ['R'] else []) none
  initial ++ rest

def iast (xs : List Char) : String :=
  String.mk (xs.flatMap fun
    | 'G' => ['g','h'] | 'A' => ['ā'] | 'I' => ['ī'] | x => [x])

def left (x : Noun) (pr : B041.Preverb) : String :=
  match x, pr with
  | .siras, .bare => "śīrṣa"
  | .klesa, .apa => "kleśāpa"
  | .tamas, .apa => "tamopa"
  | _, _ => x.text

def spell (q : Query) (p : Path) : String :=
  left q.noun q.preverb ++ iast (member p)

def derive (q : Query) : List (Path × String) :=
  (select q).map fun p => (p, spell q p)

def stems (q : Query) := (derive q).map Prod.snd

theorem derive_iff (q : Query) (p : Path) (w : String) :
    (p, w) ∈ derive q ↔ p ∈ select q ∧ w = spell q p := by
  rw [derive, List.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    cases he
    exact ⟨ha, rfl⟩
  · exact fun ⟨ha, hw⟩ => ⟨p, ha, by rw [hw]⟩

-- connects: Panini.Batch.B155 | Panini.Batch.B173 | regular_and_artisan | Medial deletion brings n next to h only for regular ṭak. Artisan gh requires the stipulated change.
-- connects: Panini.Batch.B158 | Panini.Batch.B173 | regular_and_artisan | After ṭi deletion the ḍa branch keeps h, unlike the special artisan noun.
-- coverage: 6.4.98 | regular_and_artisan | Vowel-initial kit ṭak gives hn, in contrast to a zero kvip ending.
-- coverage: 6.4.143 | regular_and_artisan | The ḍit ṭi deletion applied to han before ḍa leaves h.
-- coverage: 7.3.54 | regular_and_artisan | The exposed n following h yields gh in ghna independently of a ṇ marker.
theorem regular_and_artisan :
    medial .tak = ['h','n'] ∧ member .tak = "Gna".toList ∧
    medial .kvip = "han".toList ∧ member .kvip = "han".toList ∧
    medial .da = ['h'] ∧ medial .artisanTak = ['h'] ∧
    member .da = "ha".toList ∧ member .artisanTak = "Ga".toList := by decide

-- connects: Panini.Batch.B170 | Panini.Batch.B172 | marked_pair | Strengthening feeds the final t operation on both directly ṇ-marked branches.
-- connects: Panini.Batch.B172 | Panini.Batch.B173 | marked_pair | The direct marker still gives gh when the final substitution has removed n.
-- coverage: 7.2.116 | marked_pair | The short penultimate a of han becomes ā with aṇ as well as ṇini.
-- coverage: 7.3.32 | marked_pair | The verbal ṇ marker triggers n to t with aṇ and ṇini outside ciṇ and ṇal.
theorem marked_pair (p : Path) :
    (medial p = "hAt".toList ↔ p = .an ∨ p = .nini) ∧
    (member p = "GAt".toList ++ p.body ↔ p = .an ∨ p = .nini) ∧
    B170.strengthen (.ordinary .nit) "han".toList = "hAn".toList := by
  cases p <;> decide

-- connects: Panini.Batch.B041 | Panini.Batch.B158 | wish_and_apa | The same deletion supplies ha in a wish and in the restricted non-wish apa cases.
-- coverage: 3.2.49 | wish_and_apa | Bare han with timi or śatru yields the ḍa stem in a wish.
-- coverage: 3.2.50 | wish_and_apa | Only kleśa and tamas yield the non-wish apa stems in this vocabulary.
theorem wish_and_apa (x : Noun) :
    stems ⟨x, .wish, .object, .bare⟩ =
      (if x = .satru ∨ x = .timi then [x.text ++ "ha"] else []) ∧
    stems ⟨x, .agent .ordinaryHuman, .object, .apa⟩ =
      (if x = .klesa then ["kleśāpaha"] else if x = .tamas then ["tamopaha"] else []) := by
  cases x with
  | patient p => cases p <;> decide
  | _ => decide

-- connects: Panini.Batch.B042 | Panini.Batch.B173 | tak_agreement | The computed regular and stipulated spellings recover the same ṭak stems as the independent lexical renderer.
theorem tak_agreement (p : Patient) (a : Actor) :
    ((derive ⟨.patient p, .agent a, .object, .bare⟩).filterMap fun
      | (.tak, s) | (.artisanTak, s) => some (B042.Krt.tak, s)
      | _ => none) = (B042.han p a).toList := by
  cases p <;> cases a <;> decide

-- connects: Panini.Batch.B041 | Panini.Batch.B173 | nini_agreement | The lexical change śiras to śīrṣa joins the same computed ghātin member as kumāra.
theorem nini_agreement (x : Noun) :
    ((derive ⟨x, .agent .ordinaryHuman, .object, .bare⟩).filterMap fun
      | (.nini, s) => some (B041.Affix.nini, s)
      | _ => none) = B041.derive x.text .han := by
  cases x with
  | patient p => cases p <;> decide
  | _ => decide

/-! ## The retrospective restriction and stem analysis -/

def restricted : List Noun := [.brahma, .bhruna, .vrtra]
def parents : List Noun := [.matr, .pitr]
def censureSample : List Noun :=
  [.patient .hastin, .patient .akhu, .pitrvya, .matula, .caura]

-- coverage: 3.2.76 | past_eq | An initial kvip candidate for han remains subject to the later restriction.
-- coverage: 3.2.84 | past_eq | None of these retrospective licenses survives a present or future input.
-- coverage: 3.2.86 | past_eq | The five general object examples require censure to receive ṇini.
-- coverage: 3.2.87 | past_eq | The three special past objects retain kvip alone even with censure.
-- coverage: 3.2.88 | past_eq | The parent examples in chandas permit the kvip and aṇ outcomes.
theorem past_eq (x : Noun) (t : B043.Time) (g : B043.Register) (a : B043.Assessment) :
    past x t g a =
      if t ≠ .past then []
      else if x ∈ restricted then [.kvip]
      else if x ∈ parents ∧ g ≠ .bhasa then [.kvip, .an]
      else if x ∈ censureSample ∧ a = .censured then [.nini]
      else [] := by
  have facts : (x.text ∈ B043.hanObjects ↔ x ∈ restricted) ∧
      (x.text ∈ B043.parents ↔ x ∈ parents) ∧
      (x ∈ pastSample ↔ x ∈ restricted ∨ x ∈ parents ∨ x ∈ censureSample) ∧
      ¬(x ∈ parents ∧ x ∈ restricted) ∧ ¬(x ∈ parents ∧ x ∈ censureSample) := by
    cases x with
    | patient p => cases p <;> decide
    | _ => decide
  obtain ⟨hs, hp, ht, h₁, h₂⟩ := facts
  have hi : B043.Affix.kvip ∈ B043.initial g .han (.nominal x.text .object .particular) := by
    simp [B043.initial]
  simp only [past, B043.pastOffer, B043.pastCore, B043.hanOffer, hi, hs, hp, ht,
    if_true, show [Noun.matr, .pitr] = parents from rfl]
  by_cases hm : x ∈ parents
  · have hn : x ∉ restricted := fun h => h₁ ⟨hm, h⟩
    have hc : x ∉ censureSample := fun h => h₂ ⟨hm, h⟩
    cases t <;> cases g <;> simp [hm, hn, hc]
  · by_cases hn : x ∈ restricted
    · cases t <;> simp [hm, hn]
    · by_cases hc : x ∈ censureSample <;> cases t <;> cases a <;> simp [hm, hn, hc]

def pastQuery (x : Noun) (t : B043.Time) (g : B043.Register) (a : B043.Assessment) :
    Query := ⟨x, .retrospective t g a, .object, .bare⟩

-- connects: Panini.Batch.B043 | Panini.Batch.B126 | past_han | The kvip path with zero residue is available only in the two specified past environments.
-- coverage: 6.1.67 | past_han | The remaining singleton v of kvip drops, leaving han unchanged.
theorem past_han (x : Noun) (t : B043.Time) (g : B043.Register) (a : B043.Assessment) :
    (Path.kvip, left x .bare ++ "han") ∈ derive (pastQuery x t g a) ↔
      t = .past ∧ (x ∈ restricted ∨ (x ∈ parents ∧ g ≠ .bhasa)) := by
  rw [derive_iff]
  change Path.kvip ∈ past x t g a ∧ left x .bare ++ "han" = left x .bare ++ "han" ↔ _
  rw [past_eq]
  by_cases ht : t = .past <;> by_cases hs : x ∈ restricted <;>
    by_cases hp : x ∈ parents ∧ g ≠ .bhasa <;> simp [ht, hs, hp]

/-- A letter test proposes an analysis. Actual acceptance also requires
the replay test below. In particular a final ha alone would misread gha. -/
def read (w : String) : Option Path :=
  match w.toList.reverse with
  | 'n' :: 'i' :: _ => some .nini
  | 'n' :: 'a' :: _ => some .kvip
  | 'a' :: 't' :: _ => some .an
  | 'a' :: 'n' :: _ => some .tak
  | 'a' :: 'h' :: rest => if rest.head? = some 'g' then some .artisanTak else some .da
  | _ => none

theorem recover (q : Query) (p : Path) : read (spell q p) = some p := by
  have h : (left q.noun q.preverb).toList.reverse.head? ≠ some 'g' := by
    generalize q.noun = x
    generalize q.preverb = pr
    cases x with
    | patient pt => cases pt <;> cases pr <;> decide
    | _ => cases pr <;> decide
  have append (s t : String) : (s ++ t).toList = s.toList ++ t.toList := rfl
  rw [read, spell, append, List.reverse_append]
  cases p with
  | da => exact if_neg h
  | _ => rfl

theorem stems_iff (q : Query) (w : String) :
    w ∈ stems q ↔ ∃ p, read w = some p ∧ p ∈ select q ∧ w = spell q p := by
  simp only [stems, derive, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, recover q p, hp, rfl⟩
  · rintro ⟨p, _, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, rfl⟩

/-! ## Two checks in the nominative singular

We project the n-final paths for a masculine referent, retaining
the morphosyntactic setting of su for lengthening even though the s
does not survive. In particular this projection of the Vedic pair
does not attempt to inflect the aṇ alternative. Separately we take
the feminine pati example under ṭak.

Kāśikā on the final operations, in addition to 3.2.52 and 6.4.13 above
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

def finishN (s : String) : Option String :=
  if s.toList.getLast? ≠ some 'n' then none
  else
    let su := B126.endingResidue (.p .n) .neither .su [.p .s]
    let final := B185.nLopa ⟨[], .n⟩ true su.isEmpty .other
    let body := if final.isEmpty then s.toList.dropLast else s.toList
    some (iast (body ++ if su.isEmpty then [] else ['s']))

def nEnding (reg : B151.Register) (p : Path) : List String :=
  if (member p).getLast? = some 'n' then
    (B151.noun reg .su (String.mk (member p))).filterMap finishN
  else []

def nominativeN (q : Query) : List String :=
  let reg := match q.reading with
    | .retrospective _ .mantra _ | .retrospective _ .brahmana _ => B151.Register.vedic
    | _ => .ordinary
  (select q).flatMap fun p => (nEnding reg p).map fun w => left q.noun q.preverb ++ w

-- connects: Panini.Batch.B151 | Panini.Batch.B185 | n_endings | Before final n disappears, lengthening distinguishes ghātin and han in the nominative singular.
-- connects: Panini.Batch.B126 | Panini.Batch.B185 | n_endings | Loss of s exposes the stem edge for n deletion.
-- coverage: 6.4.13 | n_endings | Masculine nominative singular of the two n-final members gives ghātī and hā in either register.
-- coverage: 8.2.7 | n_endings | Both lengthened forms lose final n at the nominal pada edge.
theorem n_endings (reg : B151.Register) (p : Path) :
    nEnding reg p =
      if p = .kvip then ["hā"] else if p = .nini then ["ghātī"] else [] := by
  cases reg <;> cases p <;> decide

def feminineSpouse (a : Actor) : List String :=
  (select ⟨.patient .pati, .agent a, .object, .bare⟩).filterMap fun p =>
    if p = .tak ∧ B064.fromSuffix "ṭak" (p == .tak) = .ngip then
      let body := B158.aiEdit .feminineI (member p) ++ ['I']
      let su := B126.endingResidue .ii .ngi .su [.p .s]
      some (Patient.pati.initial ++ iast (body ++ if su.isEmpty then [] else ['s']))
    else none

-- connects: Panini.Batch.B042 | Panini.Batch.B064 | feminine_spouse | ṭak on the pati readings licenses the feminine formation.
-- connects: Panini.Batch.B064 | Panini.Batch.B158 | feminine_spouse | Feminine ī removes the final a of ghna.
-- coverage: 4.1.15 | feminine_spouse | The ṭ marker of the selected kṛt yields ṅīp.
-- coverage: 6.4.148 | feminine_spouse | The bha stem before feminine ī loses its final a.
-- coverage: 6.1.68 | feminine_spouse | Nominative s after this long feminine ī disappears.
theorem feminine_spouse (a : Actor) :
    feminineSpouse a =
      if a = .markBearer ∨ a = .nonhuman then ["patighnī"] else [] := by
  cases a <;> decide

theorem contrasts :
    stems ⟨.patient .hastin, .agent .capableHuman, .object, .bare⟩ = ["hastighna"] ∧
    stems ⟨.patient .hastin, .agent .ordinaryHuman, .object, .bare⟩ = ["hastighāta"] ∧
    nominativeN (pastQuery (.patient .hastin) .past .bhasa .censured) = ["hastighātī"] ∧
    stems ⟨.patient .pani, .agent .artisan, .object, .bare⟩ = ["pāṇigha"] ∧
    stems ⟨.patient .pani, .agent .nonhuman, .object, .bare⟩ = ["pāṇighna"] ∧
    stems (pastQuery .matr .past .mantra .neutral) = ["mātṛhan", "mātṛghāta"] ∧
    nominativeN (pastQuery .vrtra .past .bhasa .censured) = ["vṛtrahā"] ∧
    stems (pastQuery .vrtra .future .bhasa .censured) = [] ∧
    stems ⟨.patient .pani, .agent .artisan, .instrument, .bare⟩ = [] := by decide

end Panini.Derivation.VerbalCompound
