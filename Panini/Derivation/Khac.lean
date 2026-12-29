import Panini.Batch.B008
import Panini.Batch.B041
import Panini.Batch.B126
import Panini.Batch.B147
import Panini.Batch.B155
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B185
import Panini.Batch.B186
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# What survives in khac compounds

In the Kāśikā on 3.2.38, the kh of khac conditions mum and the c
distinguishes the environment for shortening. The two sounds vanish.
Here their actual B008 marker records feed those different operations.
The same visible a also represents aṇ and ḍa. This file tests how much
of the derivation can be recovered from the compound stem.

The sample contains the unprefixed upapada readings of 3.2.38–48
listed below, with the khaś of lalāṭa + tap as a control. Supply the
nominal stem after internal sup elision, the verbal lexeme and the
intended reading. As in B041, no vārttika extensions, tadantavidhi,
unexpressed default aṇ, feminine formation or accent. The ordinary
object reading here is separate from the name and vow readings.
Spelling and recovery are restricted to the sample. SLP1 internally,
unaccented IAST at the interface with B041. The canonical spelling
chooses the row nasal before stops and anusvāra before glides.

Kāśikā on the conditions and examples, including the two readings of
āśitambhava, the eight roots in 46, and the end of the name condition
in 48.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.41.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.44.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.46.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.48.htm
-/

namespace Panini.Derivation.Khac

open Batch Grammar
open B041 (Root Reading Affix)

def kh : B008.Phone := .c (.stop .velar .voicelessAsp)
def ca : B008.Phone := .c (.stop .palatal .voiceless)
def nna : B008.Phone := .c (.stop .retroflex .nasal)
def dda : B008.Phone := .c (.stop .retroflex .voiced)
def a : B008.Phone := B008.oral .a

/-- The suffix inventory stops at 48. An unsupported affix has no
citation here and fails the visible-vowel test. -/
def citation : Affix → List B008.Phone
  | .khac => [kh, a, ca]
  | .khash => [kh, a, .c .sh]
  | .an => [a, nna]
  | .da => [dda, a]
  | .nini => []

def pieces (z : Affix) := B008.analyse (.affix false false) (citation z)
def lost (z : Affix) := (pieces z).flatMap B008.Piece.lost
def visible (z : Affix) := (pieces z).flatMap B008.Piece.overt

def initialClass (z : Affix) : B147.RightClass :=
  if (lost z).contains kh then .khit else .otherKrt

def continuation (z : Affix) : B155.AfterNi :=
  if (lost z).contains kh && (lost z).contains ca then .khac else .usual

-- coverage: 1.3.3 | marker_tests | Final c, ś and ṇ disappear as affix markers in the sample.
-- coverage: 1.3.7 | marker_tests | The initial ḍ of ḍa disappears.
-- coverage: 1.3.8 | marker_tests | The initial kh of khac and khaś disappears in these kṛt affixes.
-- coverage: 1.3.9 | marker_tests | Four marker histories yield the identical overt vowel, with two distinct sets of downstream triggers.
-- connects: Panini.Batch.B008 | Panini.Batch.B147 | marker_tests | Determine the khit class from the sounds actually removed.
-- connects: Panini.Batch.B008 | Panini.Batch.B155 | marker_tests | The marker pair distinguishes the khac continuation from khaś even though both are khit.
theorem marker_tests (z : Affix) :
    (visible z = [a] ↔ z ≠ .nini) ∧
    (initialClass z = .khit ↔ z = .khac ∨ z = .khash) ∧
    (continuation z = .khac ↔ z = .khac) ∧
    (nna ∈ lost z ↔ z = .an) ∧ (dda ∈ lost z ↔ z = .da) := by
  cases z <;> decide

/-- Even the combination of visible form and khit status cannot
determine the environment of 6.4.94. -/
theorem no_visible_shortener :
    ¬ ∃ f : List B008.Phone → B147.RightClass → B155.AfterNi,
      ∀ z : Affix, z ≠ .nini → f (visible z) (initialClass z) = continuation z := by
  rintro ⟨f, h⟩
  have h₁ : f [a] .khit = .khac := h .khac (by decide)
  have h₂ : f [a] .khit = .usual := h .khash (by decide)
  cases h₁.symm.trans h₂

/-! ### Right member

Supply the already strengthened pre-ṇi shapes tāp, dār, dhār. B155
returns the host alone. In this aniṭ ārdhadhātuka environment ṇi
itself has no exponent. For ḍa after gam we use B158's ṭi operation
with the non-bha extension explicitly given in the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
-/

def causative (z : Affix) (pre : List Char) (c : Char) :=
  B155.niLengths pre 'A' c false (continuation z)

-- coverage: 6.4.94 | shorten_iff | For a non-mit ṇi base with penultimate ā the lost marker pair of khac forces shortening, unlike the other continuations.
-- connects: Panini.Batch.B008 | Panini.Batch.B155 | shorten_iff | Destruction of the marker sounds preserves the distinction relevant to penultimate length for arbitrary onsets and codas.
theorem shorten_iff (z : Affix) (pre : List Char) (c : Char) :
    causative z pre c = [pre ++ ['a',c]] ↔ z = .khac := by
  have hk : continuation .khac = .khac := rfl
  by_cases h : z = .khac
  · subst z
    rw [causative, hk, (B155.khac_shortening _ _).1]
    simp
  · have h' : continuation z = .usual := by cases z <;> first | rfl | contradiction
    rw [causative, h', (B155.khac_shortening _ _).2]
    simp [h]

def expand (w : List Char) : List Char :=
  let contact := fun (x : Sound) =>
    (B126.beforeVowel (.p x)).map fun p => B175.code p.radical
  match w.reverse with
  | 'e' :: xs => xs.reverse ++ contact .e
  | 'o' :: xs => xs.reverse ++ contact .o
  | _ => w

def grade (z : Affix) (stem : String) : List Char :=
  if (lost z).contains nna then B170.strengthen (.ordinary .nit) stem.data
  else expand (B175.regular stem.data .simple {kind := .ardha, first := 'a'})

def base (z : Affix) : Root → List (List Char)
  | .tapi => causative z ['t'] 'p'
  | .dari => causative z ['d'] 'r'
  | .dhari => causative z ['D'] 'r'
  | .gam => [B158.ditEdit ((lost z).contains dda) "gam".data]
  | .kr => [grade z "kf"]
  | .bhu => [grade z "BU"]
  | .bhr => [grade z "Bf"]
  | .tr => [grade z "tF"]
  | .vr => [grade z "vf"]
  | .ji => [grade z "ji"]
  | .vad => ["vad".data]
  | .tap => ["tap".data]
  | .yam => ["yam".data]
  | .sah => ["sah".data]
  | .kas => ["kaz".data]
  | .dam => ["dam".data]
  | _ => []

def right (r : Root) (z : Affix) : List String :=
  if visible z = [a] then (base z r).map fun xs => String.mk (xs ++ ['a']) else []

-- coverage: 6.4.143 | marker_effects | Ṭi of gam disappears before ḍa in the commentary's extension to non-bha.
-- coverage: 7.2.115 | marker_effects | Before aṇ, the final vowel of kṛ takes vṛddhi, while khac has the short grade.
-- connects: Panini.Batch.B008 | Panini.Batch.B158 | marker_effects | The ḍ recorded as a marker distinguishes ga from gama.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | marker_effects | Compute both grades of kṛ from the same root and the affix history.
theorem marker_effects :
    right .gam .da = ["ga"] ∧ right .gam .khac = ["gama"] ∧
    right .kr .an = ["kAra"] ∧ right .kr .khac = ["kara"] ∧
    right .tapi .khac = ["tapa"] ∧ right .dari .khac = ["dara"] ∧
    right .dhari .khac = ["Dara"] ∧ right .bhu .khac = ["Bava"] ∧
    right .ji .khac = ["jaya"] := by decide +kernel

/-! ### First member, cluster and nasal contact

Use the ordinary pada analysis of the first member. In this sample
only adhvan supplies final n, and the only exposed final cluster is
the mt created by inserting mum inside dviṣat. The exceptional am
of vāc and pur requires the correct following member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.69.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

def early (x y : String) (z : Affix) : List String :=
  B147.nasalForms x y (initialClass z)

def trim (x : String) : Option String :=
  match x.data.reverse with
  | 'n' :: xs => do
    let pre ← xs.reverse.mapM Phonemes.readSound?
    return String.mk ((B185.nLopa ⟨pre, .n⟩ true true .other).map B175.code)
  | 't' :: 'm' :: _ => do
    let phones ← x.data.mapM Phonemes.readSound?
    let out := B186.padaLopa (phones.map .basic)
    return String.mk (out.map fun p => B175.code p.base)
  | _ => some x

-- coverage: 6.3.67 | left_paths | The inserted m follows the last vowel of dviṣat and precedes the t that disappears at the next stage.
-- coverage: 6.3.69 | left_paths | Am occurs with vāc before yama and pur before dara but cannot be exchanged between the two second members.
-- coverage: 8.2.23 | left_paths | The mt of dviṣamt simplifies to m before nasal assimilation.
-- coverage: 8.2.7 | left_paths | The n of adhvan drops at the ordinary nominal compound edge, after the ḍa branch bypasses mum.
-- connects: Panini.Batch.B147 | Panini.Batch.B186 | left_paths | Pass the actual result of mum placement into final cluster loss.
-- connects: Panini.Batch.B147 | Panini.Batch.B185 | left_paths | The non-khit branch leaves adhvan intact for final n loss.
theorem left_paths :
    early "dvizat" "tapa" .khac = ["dvizamt"] ∧
    (early "dvizat" "tapa" .khac).filterMap trim = ["dvizam"] ∧
    early "vAc" "yama" .khac = ["vAcam"] ∧ early "pur" "dara" .khac = ["puram"] ∧
    early "vAc" "dara" .khac = ["vAc"] ∧ early "pur" "yama" .khac = ["pur"] ∧
    early "aDvan" "ga" .da = ["aDvan"] ∧
    (early "aDvan" "ga" .da).filterMap trim = ["aDva"] := by decide +kernel

def onset : Sound → Option B192.Phone
  | .v => some (.glide .v)
  | .y => some (.glide .y)
  | .s => some (.sib .dental)
  | .k => some (.stop .velar .tenuis)
  | .g => some (.stop .velar .voiced)
  | .t => some (.stop .dental .tenuis)
  | .d => some (.stop .dental .voiced)
  | .dh => some (.stop .dental .voicedAsp)
  | .bh => some (.stop .labial .voicedAsp)
  | .j => some (.stop .palatal .voiced)
  | _ => none

def rowLetter : B200.Segment → Option String
  | .bare sound => some (Integration.Nasal.iast (.listed sound))
  | _ => none

/-- Applying the spelling convention to the actual optional outputs.
The B192 special h contexts are absent, so neighbours beyond the
immediate consonant can be suppressed. -/
def link (sound : Sound) : Option String := do
  let p ← onset sound
  guard (.anusvara ∈ B192.nasals B192.ordinary [] .labial p [])
  let opts := B200.parasavarna .anusvara sound true
  guard (.anusvara ∈ opts)
  return ((opts.filterMap rowLetter).head?).getD "ṃ"

-- connects: Panini.Batch.B192 | Panini.Batch.B200 | nasal_convention | After final m becomes anusvāra, select the homorganic stop-row nasal wherever available.
theorem nasal_convention (sound : Sound) (h : onset sound ≠ none) :
    link sound = some (match B200.varga sound with
      | some p => Integration.Nasal.iast (.listed (B200.nasal p))
      | none => "ṃ") := by
  cases sound <;> first | exact False.elim (h rfl) | decide

def join (x y : String) : Option String := do
  let stem ← trim x
  let second ← Phonemes.slpToIAST? y
  match stem.data.reverse with
  | 'm' :: pre =>
    let sound ← Phonemes.readSound? (← y.data.head?)
    let left ← Phonemes.slpToIAST? (String.mk pre.reverse)
    return left ++ (← link sound) ++ second
  | _ => return (← Phonemes.slpToIAST? stem) ++ second

def spell (x : String) (r : Root) (z : Affix) : List String :=
  (right r z).flatMap fun y => (early x y z).filterMap fun u => join u y

/-- Requests supply the lexical upapada in SLP1, taking away any
ambiguity from IAST digraphs. The glosses of 45 concern the result.
A designation request presupposes a suitable nominal and name. -/
structure Request where
  x : String
  root : Root
  meaning : Reading := .object
  deriving DecidableEq, Repr

def object (x : String) (r : Root) : Request := ⟨x,r,.object⟩
def named (x : String) (r : Root) : Request := ⟨x,r,.designation⟩
def gloss (q : Reading) : Request := ⟨"ASita",.bhu,q⟩

def select (q : Request) : List Affix :=
  (Phonemes.slpToIAST? q.x).toList.flatMap fun w =>
    B041.select w q.root q.meaning .bare

def derive (q : Request) : List (Affix × String) :=
  (select q).flatMap fun z => (spell q.x q.root z).map (z, ·)

def reference (q : Request) : List (Affix × String) :=
  (Phonemes.slpToIAST? q.x).toList.flatMap fun w =>
    B041.derive w q.root q.meaning .bare

theorem derive_iff (q : Request) (z : Affix) (w : String) :
    (z,w) ∈ derive q ↔ z ∈ select q ∧ w ∈ spell q.x q.root z := by
  simp only [derive, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hs, _, hw, rfl, rfl⟩
    exact ⟨hs, hw⟩
  · rintro ⟨hs, hw⟩
    exact ⟨z, hs, w, hw, rfl, rfl⟩

-- coverage: 3.2.38 | speech | Priya and vaśa license khac with vad, while the ordinary sense of vāc fails.
-- coverage: 3.2.40 | speech | Vāc with yam requires the vow and the resulting exceptional first member receives am.
-- connects: Panini.Batch.B041 | Panini.Batch.B147 | speech | The licensed vow uses am whereas priya and vaśa before vada use mum.
theorem speech (q : Reading) :
    derive (object "priya" .vad) = [(.khac, "priyaṃvada")] ∧
    derive (object "vaSa" .vad) = [(.khac, "vaśaṃvada")] ∧
    derive (object "vAc" .vad) = [] ∧
    derive ⟨"vAc", .yam, q⟩ = if q = .vow then [(.khac, "vācaṃyama")] else [] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  cases q <;> decide

-- coverage: 3.2.39 | heating | The ordinary dviṣat and para compounds require tāpi. Simple tap takes khaś in the lalāṭa control.
-- coverage: 3.2.41 | heating | Pur pairs with dāri, sarva with sah. Both crossed pairings are excluded.
-- connects: Panini.Batch.B041 | Panini.Batch.B155 | heating | The selected causative reading forces short a in the tap and dar outputs while khac and khaś remain distinct.
theorem heating :
    derive (object "dvizat" .tapi) = [(.khac, "dviṣantapa")] ∧
    derive (object "para" .tapi) = [(.khac, "parantapa")] ∧
    derive (object "para" .tap) = [] ∧ derive (object "dvizatI" .tapi) = [] ∧
    derive (object "lalAwa" .tap) = [(.khash, "lalāṭantapa")] ∧
    derive (object "lalAwa" .tapi) = [] ∧
    derive (object "pur" .dari) = [(.khac, "purandara")] ∧
    derive (object "sarva" .sah) = [(.khac, "sarvaṃsaha")] ∧
    derive (object "sarva" .dari) = [] ∧ derive (object "pur" .sah) = [] := by
  decide +kernel

def scrapers := ["sarva","kUla","aBra","karIza"].map (object · .kas)
def makers := ["meGa","fti","Baya","kzema","priya","madra"].map (object · .kr)
def names := [named "viSva" .bhr, named "raTa" .tr, named "pati" .vr,
    named "Satru" .ji, named "yuga" .dhari, named "Satru" .sah, named "Satru" .tap,
    named "ari" .dam, named "suta" .gam]
def journeys := ["anta","atyanta","aDvan","dUra","pAra","sarva","ananta"].map (object · .gam)

-- coverage: 3.2.42 | scraping | All four specified kaṣ objects yield velar nasal plus kaṣa. The nearby megha reading belongs to kṛ.
theorem scraping :
    scrapers.flatMap derive =
      [(.khac,"sarvaṅkaṣa"), (.khac,"kūlaṅkaṣa"), (.khac,"abhraṅkaṣa"),
        (.khac,"karīṣaṅkaṣa")] ∧ derive (object "meGa" .kas) = [] := by decide +kernel

-- coverage: 3.2.43 | grades | The first three exact kṛ objects take only khac.
-- coverage: 3.2.44 | grades | Kṣema, priya and madra take both khac and aṇ, with different left edges and different grades.
-- connects: Panini.Batch.B041 | Panini.Batch.B170 | grades | The explicitly paired aṇ readings cause vṛddhi and lack the preceding nasal.
-- connects: Panini.Batch.B147 | Panini.Batch.B200 | grades | The khit branch alone feeds a nasal to the velar row.
theorem grades :
    makers.map derive =
      [[(.khac,"meghaṅkara")], [(.khac,"ṛtiṅkara")], [(.khac,"bhayaṅkara")],
       [(.khac,"kṣemaṅkara"), (.an,"kṣemakāra")], [(.khac,"priyaṅkara"), (.an,"priyakāra")],
       [(.khac,"madraṅkara"), (.an,"madrakāra")]] := by decide +kernel

-- coverage: 3.2.46 | title_readings | Eight separate designation roots with their illustrative nominal first members, including dhāri and simple tap.
-- coverage: 3.2.47 | title_readings | Suta with gam takes khac as a name, and fails the ordinary object list.
-- coverage: 3.2.48 | title_readings | Seven ordinary gam objects take ḍa and lose ṭi, with additional n loss for adhvan.
-- connects: Panini.Batch.B041 | Panini.Batch.B158 | title_readings | Contrast retained gam in the name with ga under ḍa in the seven object constructions.
theorem title_readings :
    names.flatMap derive =
      [(.khac,"viśvambhara"), (.khac,"rathantara"), (.khac,"patiṃvara"),
       (.khac,"śatruñjaya"), (.khac,"yugandhara"), (.khac,"śatruṃsaha"),
       (.khac,"śatruntapa"), (.khac,"arindama"), (.khac,"sutaṅgama")] ∧
    (names.map (fun q => {q with meaning := .object})).flatMap derive = [] ∧
    journeys.flatMap derive =
      [(.da,"antaga"), (.da,"atyantaga"), (.da,"adhvaga"), (.da,"dūraga"),
       (.da,"pāraga"), (.da,"sarvaga"), (.da,"anantaga")] := by decide +kernel

/-- For a fixed upapada a name query and an ordinary gam query have
different affixes whenever both succeed. Only selection is meant
for hypothetical names beyond the attested sample. -/
theorem gam_split (x y : String) (h : Phonemes.slpToIAST? x = some y) :
    .khac ∈ select (named x .gam) ∧ .khac ∉ select (object x .gam) ∧
    (.da ∈ select (object x .gam) ↔ y ∈ B041.destinations) := by
  simp only [select, named, object, h, Option.toList_some, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  refine ⟨(B041.designation_iff y _).mpr (Or.inr rfl), ?_, B041.ordinary_gam_iff y⟩
  change Affix.khac ∉ (if B041.destinations.contains y then [.da] else [])
  split <;> simp

-- coverage: 3.2.45 | satiation | The same āśita + bhū stem arises for instrument and action and no other unprefixed reading of this lexeme.
-- connects: Panini.Batch.B041 | Panini.Batch.B126 | satiation | The licensed nonagentive readings take bhū through guṇa and prevocalic o expansion.
theorem satiation (q : Reading) :
    derive (gloss q) = if q = .denotesInstrument ∨ q = .denotesAction
      then [(.khac, "āśitambhava")] else [] := by cases q <;> decide +kernel

/-- The two cited uses of 45 supply different genders. Take the
instrument adjective with masculine odana and the neuter action
noun. This is agreement in those contexts, not a gender rule for
all instruments. Apply only the final ordinary short-a window from
Paradigm. No compound-internal processing is delegated to it. -/
def agreement (q : Reading) (c : B063.Case) : List String :=
  let g := if q = .denotesInstrument then Paradigm.Gender.masc else .neuter
  (derive (gloss q)).flatMap fun pair =>
    (Paradigm.endings g c .sg).map fun tail => String.mk pair.2.data.dropLast ++ tail

-- connects: Panini.Batch.B041 | Panini.Grammar.Paradigm | case_split | The two glosses of āśitambhava have distinct nominatives at pause in the cited genders. Their accusatives coincide.
theorem case_split (c : B063.Case) :
    (agreement .denotesInstrument c = agreement .denotesAction c ↔ c ≠ .nom) ∧
    agreement .denotesInstrument .nom = ["āśitambhavaḥ"] ∧
    agreement .denotesAction .nom = ["āśitambhavam"] ∧
    agreement .denotesInstrument .acc = ["āśitambhavam"] := by
  simp only [agreement, satiation]
  cases c <;> decide +kernel

def uniqueRows : List Request :=
  gloss .denotesInstrument ::
    ([object "priya" .vad, object "vaSa" .vad, object "dvizat" .tapi, object "para" .tapi,
      ⟨"vAc", .yam, .vow⟩, object "pur" .dari, object "sarva" .sah, object "lalAwa" .tap] ++
     scrapers ++ makers ++ names ++ journeys)

def rows := gloss .denotesAction :: uniqueRows

set_option maxHeartbeats 1500000 in
/-- Compare the independent spelling path with every result of the
direct B041 model, in order and with the technical affixes present. -/
-- connects: Panini.Batch.B041 | Panini.Batch.B008 | replay | On the whole sample, preserving the actual it history gives exactly the direct model's affix and stem pairs.
-- connects: Panini.Batch.B041 | Panini.Batch.B147 | replay | The post-sup nasal edits followed by assimilation agree with the direct first-member calculation in all sampled readings.
theorem replay (q : Request) (h : q ∈ rows) : derive q = reference q := by
  have h₀ : rows.map derive = rows.map reference := by decide +kernel
  exact List.map_eq_map_iff.mp h₀ q h

/-- Exactly the explicit 3.2.44 environment realizes two forms.
In particular, availability of khac alone does not imply aṇ. -/
theorem alternatives_iff (q : Request) (h : q ∈ rows) :
    (derive q).length = 2 ↔
      q.meaning = .object ∧ q.root = .kr ∧
      ∃ x ∈ B041.twoGrades, Phonemes.slpToIAST? q.x = some x := by
  rw [replay q h, reference]
  cases hx : Phonemes.slpToIAST? q.x with
  | none => simp
  | some x =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      B041.two_choices_iff]
    simp

abbrev Analysis := Request × Affix

def table (qs : List Request) (gen : Request → List (Affix × String) := derive) :
    List (Analysis × String) :=
  qs.flatMap fun q => (gen q).map fun pair => ((q, pair.1), pair.2)

theorem table_iff (qs : List Request) (q : Request) (z : Affix) (w : String) :
    ((q,z),w) ∈ table qs ↔ q ∈ qs ∧ (z,w) ∈ derive q := by
  simp only [table, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, ⟨_,_⟩, hd, ⟨rfl,rfl⟩, rfl⟩
    exact ⟨h,hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨q,h,(z,w),hd,⟨rfl,rfl⟩,rfl⟩

private theorem reference_table (qs : List Request) (h : ∀ q ∈ qs, q ∈ rows) :
    table qs = table qs reference := by
  have hm :
      qs.map (fun q => (derive q).map fun pair => ((q,pair.1),pair.2)) =
      qs.map (fun q => (reference q).map fun pair => ((q,pair.1),pair.2)) := by
    apply List.map_eq_map_iff.mpr
    intro q hq
    rw [replay q (h q hq)]
  exact congrArg List.flatten hm

set_option maxHeartbeats 1000000 in
theorem inventory :
    rows.length = 36 ∧ (table rows).length = 39 ∧
    (table uniqueRows).length = 38 ∧ ((table uniqueRows).map Prod.snd).Nodup := by
  rw [reference_table rows (by simp), reference_table uniqueRows (fun _ h => List.mem_cons_of_mem _ h)]
  decide +kernel

def hits (xs : List (Analysis × String)) (w : String) :=
  xs.filterMap fun pair => if pair.2 = w then some pair.1 else none

def search (w : String) := hits (table rows) w

private theorem matches_iff (xs : List (Analysis × String)) (p : Analysis) (w : String) :
    p ∈ hits xs w ↔ (p,w) ∈ xs := by
  rw [hits, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q,u⟩, hm, h⟩
    change (if u = w then some q else none) = some p at h
    split at h
    · cases h
      subst u
      exact hm
    · contradiction
  · exact fun h => ⟨(p,w), h, by simp⟩

/-- Recovery compares complete spellings. The two clauses on the
right test selection and independent realization respectively. -/
theorem search_iff (w : String) (q : Request) (z : Affix) :
    (q,z) ∈ search w ↔ q ∈ rows ∧ z ∈ select q ∧ w ∈ spell q.x q.root z := by
  rw [search, matches_iff, table_iff, derive_iff]

private theorem exactly_one (xs : List (Analysis × String)) (p : Analysis) (w : String)
    (hd : (xs.map Prod.snd).Nodup) (hw : p ∈ hits xs w) :
    hits xs w = [p] := by
  induction xs with
  | nil => simp [hits] at hw
  | cons x xs ih =>
    rcases x with ⟨q,u⟩
    rw [List.map_cons, List.nodup_cons] at hd
    by_cases h : u = w
    · subst u
      have empty : hits xs w = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq
        exact hd.1 (List.mem_map.mpr ⟨(q,w),(matches_iff xs q w).mp hq,rfl⟩)
      have h₁ : hits ((q,w) :: xs) w = [q] := by
        simp [hits] at empty ⊢
        exact empty
      rw [h₁] at hw ⊢
      exact (List.mem_singleton.mp hw) ▸ rfl
    · have eq : hits ((q,u) :: xs) w = hits xs w := by simp [hits,h]
      rw [eq] at hw ⊢
      exact ih hd.2 hw

private theorem split_search (w : String) :
    search w = if w = "āśitambhava" then
      (gloss .denotesAction, Affix.khac) :: hits (table uniqueRows) w
    else hits (table uniqueRows) w := by
  have ht : table rows =
      ((gloss .denotesAction, .khac), "āśitambhava") :: table uniqueRows := by
    simp [table, rows, satiation]
  rw [search, ht]
  by_cases h : w = "āśitambhava" <;> simp [hits,h,eq_comm]

theorem both_glosses :
    search "āśitambhava" =
      [(gloss .denotesAction, .khac), (gloss .denotesInstrument, .khac)] := by
  rw [split_search, if_pos rfl]
  apply congrArg (List.cons (gloss .denotesAction, Affix.khac))
  apply exactly_one _ _ _ inventory.2.2.2
  rw [matches_iff, table_iff]
  exact ⟨by simp [uniqueRows], by simp [satiation]⟩

/-- Exhaustive classification of successful parses, not merely a test
on the two ambiguous examples. Even the ambiguous stem recovers the
technical affix. -/
theorem recovery (w : String) (p : Analysis) (h : p ∈ search w) :
    search w = if w = "āśitambhava" then
      [(gloss .denotesAction, .khac), (gloss .denotesInstrument, .khac)] else [p] := by
  by_cases he : w = "āśitambhava"
  · subst w
    exact both_glosses
  · rw [split_search, if_neg he] at h ⊢
    rw [if_neg he]
    exact exactly_one _ _ _ inventory.2.2.2 h

theorem affix_recovered (w : String) (p q : Analysis)
    (hp : p ∈ search w) (hq : q ∈ search w) : p.2 = q.2 := by
  have hr := recovery w p hp
  rw [hr] at hp hq
  by_cases he : w = "āśitambhava"
  · simp only [if_pos he, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rfl
  · rw [if_neg he] at hq
    rw [List.mem_singleton.mp hq]

/-- Mixing the first member of one priya branch with the grade of
the other fails. A single form for satiation need not disambiguate
the meaning, even though the affix is always recoverable. -/
theorem recovery_limits :
    search "priyaṅkāra" = [] ∧ search "priyakara" = [] ∧
    search "priyaṅkara" = [(object "priya" .kr, .khac)] ∧
    search "priyakāra" = [(object "priya" .kr, .an)] ∧
    ¬ ∃ f : String → Reading, ∀ w q z, (q,z) ∈ search w → f w = q.meaning := by
  suffices h : ¬ ∃ f : String → Reading, ∀ w q z, (q,z) ∈ search w → f w = q.meaning by
    refine ⟨?_, ?_, ?_, ?_, h⟩ <;>
      simp only [search, reference_table rows (by simp)] <;> decide +kernel
  rintro ⟨f,h⟩
  have h₁ : f "āśitambhava" = .denotesAction :=
    h _ (gloss .denotesAction) .khac (by rw [both_glosses]; simp)
  have h₂ : f "āśitambhava" = .denotesInstrument :=
    h _ (gloss .denotesInstrument) .khac (by rw [both_glosses]; simp)
  cases h₁.symm.trans h₂

end Panini.Derivation.Khac
