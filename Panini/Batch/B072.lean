import Std

/-!
# A 4.1.171–178 and 4.2.1–12 — taddhita selection and deletion

This fragment starts from an analysed phrase. The case, lexical reading and
intended relation are inputs. The output lists the permitted affixes, keeping
the underlying affix even under luk or lup. An empty list means that this
fragment offers no derivation. Formation is assumed to have been requested.
No claim is made about subsequent accent, stem changes or inflection.

Readings and examples follow the Kāśikāvṛtti at the corresponding numbers.
* A 4.1.168–178, especially the qualification of *ataḥ* at 177 and the
  Eastern and bhargādi examples at 178, [Kāśikā, 4.1](https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/प्रथमः_पादः).
* A 4.2.1–12, Kāśikā at Sanskrit Documents, e.g.
  [the extra aṇ alternatives](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.2.htm),
  [the two naming cases](https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/4.2.5.htm),
  [the priority of cha](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.6.htm),
  [Kali](https://avg-sanskrit.org/sutras/4-2-8.html),
  [Vāmadeva](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.9.htm)
  and [the two constraints on wrapping](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.10.htm).

The land lexicon is a sample. Only the offspring reading in the singular is
modelled. The king extension, plural deletion, gaṇa extensions including
yaudheyādi from 5.3.117, and additional vārttika rules are outside this model.
Madra follows the Kāśikā example Madrī at 4.1.177.
For 4.2 the ordinary affix on the selected examples is aṇ (4.1.83).
-/

namespace Panini.Batch.B072

inductive Affix where
  | «aṇ» | «añ» | «ñyaṅ» | «ṇya» | «iñ» | «ṭhak» | cha | «ḍhak» | «ḍyat» | «ḍya» | ini
  deriving Repr, DecidableEq

inductive Result where
  | keep (a : Affix)
  | luk (a : Affix)
  | lup (a : Affix)
  deriving Repr, DecidableEq

/-- Gender of a descendant. This parameter is ignored for the other readings. -/
inductive Gender where
  | masculine | feminine
  deriving Repr, DecidableEq

inductive Land where
  | ambastha | sauvira | avanti | kunti | kosala | ajada | kumari
  | kuru | nisadha | udumbara | tilakhala | pratyagratha | kalakuta | asmaka
  | kamboja | surasena | madra | pancala | anga | magadha | bharga
  | gandhari | salveya
  deriving Repr, DecidableEq

/-- One character per sound in SLP1. A, E and O denote ā, ai and au. -/
def Land.spelling : Land → String
  | .ambastha => "AmbazWa"   | .sauvira => "sOvIra"
  | .avanti => "avanti"       | .kunti => "kunti"
  | .kosala => "kosala"       | .ajada => "ajAda"
  | .kumari => "kumArI"       | .kuru => "kuru"
  | .nisadha => "nizaDa"      | .udumbara => "udumbara"
  | .tilakhala => "tilaKala"  | .pratyagratha => "pratyagraTa"
  | .kalakuta => "kalakUwa"   | .asmaka => "aSmaka"
  | .kamboja => "kamboja"     | .surasena => "SUrasena"
  | .madra => "madra"         | .pancala => "paYcAla"
  | .anga => "aNga"           | .magadha => "magaDa"
  | .bharga => "Barga"        | .gandhari => "gAnDAri"
  | .salveya => "sAlveya"

def Land.vowels (n : Land) : List Char :=
  n.spelling.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c

def Land.vrddha (n : Land) : Bool :=
  match n.vowels.head? with
  | some 'A' | some 'E' | some 'O' => true
  | _ => false

def Land.shortI (n : Land) : Bool := n.spelling.toList.reverse.head? == some 'i'
def Land.initialN (n : Land) : Bool := n.spelling.toList.head? == some 'n'

/-- Two sample divisions of Sālva and the three separately named lands. -/
def Land.takesIn (n : Land) : Bool :=
  [Land.udumbara, .tilakhala, .pratyagratha, .kalakuta, .asmaka].contains n

/-- The 4.1.168 default and 4.1.169–170 provide the local comparison
classes. In particular, Sālveya and Gāndhāri retain añ despite being vṛddha. -/
def Land.affix (n : Land) : Affix :=
  if n == .salveya || n == .gandhari then .«añ»
  else if n.takesIn then .«iñ»
  else if n == .kuru || n.initialN then .«ṇya»
  else if n.vrddha || n.shortI || n == .kosala || n == .ajada then .«ñyaṅ»
  else if n.vowels.length == 2 || n == .magadha then .«aṇ»
  else .«añ»

/-- The entire marker-free affix must be a. In particular, ya fails. -/
def Affix.bareA : Affix → Bool
  | .«aṇ» | .«añ» => true
  | _ => false

/-- This lexicon has three Eastern examples and Bharga from bhargādi. -/
def Land.exempt (n : Land) : Bool :=
  [Land.pancala, .anga, .magadha, .bharga].contains n

def Land.delete (n : Land) (g : Gender) (a : Affix) : Bool :=
  n == .kamboja ||
    (g == .feminine &&
      ([Land.avanti, .kunti, .kuru].contains n || (a.bareA && !n.exempt)))

inductive Dye where
  | kasaya | manjistha | kusumbha | laksa | rocana | sakala | kardama
  deriving Repr, DecidableEq

inductive Star where
  | pusya | magha | krttika | sravana | asvattha
  deriving Repr, DecidableEq

/-- The two nakṣatra-dvandvas exemplified in the Kāśikā. -/
inductive StarPair where
  | radhaAnuradha | tisyaPunarvasu
  deriving Repr, DecidableEq

inductive Interval where
  | whole | night | day | muhurta
  deriving Repr, DecidableEq

inductive Use where
  | descriptive | name
  deriving Repr, DecidableEq

inductive Seer where
  | vasistha | visvamitra | kali | vamadeva
  deriving Repr, DecidableEq

/-- The two final items denote prepared skins, not the living animals. -/
inductive Cover where
  | vastra | kambala | pandukambala | dvaipa | vaiyaghra
  deriving Repr, DecidableEq

inductive LandUse where
  | ksatriya | brahmin
  deriving Repr, DecidableEq

inductive Base where
  | land (n : Land) (reading : LandUse)
  | pigment (d : Dye)
  | star (s : Star)
  | pair (p : StarPair)
  | moon
  | seer (s : Seer)
  | cover (m : Cover)
  | devadatta | students
  deriving Repr, DecidableEq

inductive Conjunct where
  | time (i : Interval)
  | moon
  deriving Repr, DecidableEq

inductive Work where
  | saman | other
  deriving Repr, DecidableEq

inductive Enclosed where
  | chariot | body
  deriving Repr, DecidableEq

inductive Extent where
  | entire | incomplete
  deriving Repr, DecidableEq

inductive Sense where
  | offspring
  | dyedCloth
  | linked (what : Conjunct) (usage : Use)
  | seen (what : Work)
  | surrounded (what : Enclosed) (how : Extent)
  deriving Repr, DecidableEq

inductive CaseForm where
  | genitive | instrumental | ablative
  deriving Repr, DecidableEq

/-- Context retained after the shared instrumental and semantic tests. -/
inductive InstrumentReading where
  | dye (d : Dye)
  | single (s : Star) (i : Interval) (u : Use)
  | dual (p : StarPair)
  | hymn (s : Seer)
  | wrapping (m : Cover)
  deriving Repr, DecidableEq

def instrument? : Base → Sense → Option InstrumentReading
  | .pigment d, .dyedCloth => some (.dye d)
  | .star s, .linked (.time i) u => some (.single s i u)
  | .pair p, .linked (.time _) _ => some (.dual p)
  | .seer s, .seen .saman => some (.hymn s)
  | .cover m, .surrounded .chariot .entire => some (.wrapping m)
  | _, _ => none

/-- The dual branch never enters the lup test for a single constellation.
Ṭhak and aṇ are both recorded for śakala and kardama as in the Kāśikā.
The two affixes for Vāmadeva differ even where the unaccented forms agree. -/
def InstrumentReading.affixes : InstrumentReading → List Affix
  | .dye .laksa | .dye .rocana => [.«ṭhak»]
  | .dye .sakala | .dye .kardama => [.«ṭhak», .«aṇ»]
  | .dual _ => [.cha]
  | .hymn .kali => [.«ḍhak»]
  | .hymn .vamadeva => [.«ḍyat», .«ḍya»]
  | .wrapping .pandukambala => [.ini]
  | .wrapping .dvaipa | .wrapping .vaiyaghra => [.«añ»]
  | _ => [.«aṇ»]

def InstrumentReading.lup : InstrumentReading → Bool
  | .single s i u =>
    i == .whole || (u == .name && (s == .sravana || s == .asvattha))
  | _ => false

inductive Source where
  | descent (n : Land)
  | byInstrument (r : InstrumentReading)
  deriving Repr, DecidableEq

def select : CaseForm → Base → Sense → Option Source
  | .genitive, .land n .ksatriya, .offspring => some (.descent n)
  | .instrumental, b, s => (instrument? b s).map .byInstrument
  | _, _, _ => none

/-- The tadrāja designation depends on introduction under 4.1.168–173.
It makes the licensing land available to the deletion rules. -/
def Source.tadRaja? : Source → Option Land
  | .descent n => some n
  | .byInstrument _ => none

def Source.affixes : Source → List Affix
  | .descent n => [n.affix]
  | .byInstrument r => r.affixes

def Source.finish (src : Source) (g : Gender) (a : Affix) : Result :=
  match src.tadRaja? with
  | some n => if n.delete g a then .luk a else .keep a
  | none =>
    match src with
    | .byInstrument r => if r.lup then .lup a else .keep a
    | .descent _ => .keep a

def derive (c : CaseForm) (b : Base) (s : Sense) (g : Gender) : List Result :=
  match select c b s with
  | none => []
  | some src => src.affixes.map (src.finish g)

def offspring (n : Land) (g : Gender) : List Result :=
  derive .genitive (.land n .ksatriya) .offspring g

/-- Gender cannot change the instrumental decisions in this fragment. -/
def via (b : Base) (s : Sense) : List Result :=
  derive .instrumental b s .masculine

theorem instrumental_gender (b : Base) (s : Sense) (g h : Gender) :
    derive .instrumental b s g = derive .instrumental b s h := by
  simp only [derive, select]
  cases instrument? b s <;> rfl

theorem wrong_case (b : Base) (s : Sense) (g : Gender) :
    derive .ablative b s g = [] := by rfl

theorem descendant_context (n : Land) (g : Gender) :
    derive .genitive (.land n .brahmin) .offspring g = [] ∧
    derive .instrumental (.land n .ksatriya) .offspring g = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.1.171 | nyang_selection | First-vowel vṛddhi, final short i and two named bases select ñyaṅ with the 4.1.169 exception in the sample lexicon.
theorem nyang_selection (n : Land) :
    n.affix = .«ñyaṅ» ↔
      (n.vrddha = true ∨ n.shortI = true ∨ n = .kosala ∨ n = .ajada) ∧
        n ≠ .salveya ∧ n ≠ .gandhari := by
  cases n <;> decide

theorem short_i_boundary :
    offspring .avanti .masculine = [.keep .«ñyaṅ»] ∧
    offspring .kumari .masculine = [.keep .«añ»] ∧
    offspring .gandhari .masculine = [.keep .«añ»] := by decide

-- coverage: 4.1.172 | nya_selection | Kuru or initial n selects ṇya over the disyllabic or general affix in the sampled kṣatriya names.
theorem nya_selection (n : Land) :
    offspring n .masculine = [.keep .«ṇya»] ↔ n = .kuru ∨ n.initialN = true := by
  cases n <;> decide

-- coverage: 4.1.173 | in_selection | Two Sālva subdivisions and three individually named lands get iñ with no feminine a-deletion.
theorem in_selection (n : Land) (g : Gender) :
    offspring n g = [.keep .«iñ»] ↔
      n = .udumbara ∨ n = .tilakhala ∨ n = .pratyagratha ∨ n = .kalakuta ∨ n = .asmaka := by
  cases n <;> cases g <;> decide

-- coverage: 4.1.174 | tadRaja_scope | All sampled land offspring origins carry the designation and no instrumental origin inherits it from an identical affix.
theorem tadRaja_scope (n : Land) (b : Base) (s : Sense) :
    (select .genitive (.land n .ksatriya) .offspring).bind Source.tadRaja? = some n ∧
    (select .instrumental b s).bind Source.tadRaja? = none := by
  constructor
  · rfl
  · simp only [select]
    cases instrument? b s <;> rfl

theorem no_instrumental_luk (r : InstrumentReading) (g : Gender) (a b : Affix) :
    (Source.byInstrument r).finish g a ≠ .luk b := by
  simp only [Source.finish, Source.tadRaja?]
  split <;> simp

-- coverage: 4.1.175 | kamboja_luk | In the singular sample only Kamboja loses its affix even in the masculine.
theorem kamboja_luk (n : Land) :
    (offspring n .masculine = [.luk n.affix] ↔ n = .kamboja) ∧
    offspring .kamboja .feminine = [.luk .«añ»] := by
  cases n <;> decide

-- coverage: 4.1.176 | feminine_ya_luk | Exactly Avanti, Kunti and Kuru delete a non-bare-a affix in the feminine sample.
theorem feminine_ya_luk (n : Land) :
    (offspring n .feminine = [.luk n.affix] ∧ n.affix.bareA = false) ↔
      n = .avanti ∨ n = .kunti ∨ n = .kuru := by
  cases n <;> decide

-- coverage: 4.1.177 | bare_a_luk | Every non-exempt sampled feminine descendant loses its affix if the whole unmarked affix is a.
theorem bare_a_luk (n : Land) (ha : n.affix.bareA = true) (hx : n.exempt = false) :
    offspring n .feminine = [.luk n.affix] := by
  change [if n.delete .feminine n.affix then Result.luk n.affix else Result.keep n.affix] = _
  simp [Land.delete, ha, hx]

theorem bare_a_boundary :
    offspring .surasena .feminine = [.luk .«añ»] ∧
    offspring .madra .feminine = [.luk .«aṇ»] ∧
    offspring .ambastha .feminine = [.keep .«ñyaṅ»] ∧
    offspring .sauvira .feminine = [.keep .«ñyaṅ»] := by decide

-- coverage: 4.1.178 | blocked_bare_a | Three Eastern names and Bharga exhaust the sampled exceptions to feminine bare-a deletion.
theorem blocked_bare_a (n : Land) :
    (n.affix.bareA = true ∧ offspring n .feminine = [.keep n.affix]) ↔
      n = .pancala ∨ n = .anga ∨ n = .magadha ∨ n = .bharga := by
  cases n <;> decide

-- coverage: 4.2.1 | dyed_with_pigment | Instrumental kaṣāya, mañjiṣṭhā and kusumbha select aṇ for dyed cloth while a personal agent fails.
theorem dyed_with_pigment (d : Dye) :
    (via (.pigment d) .dyedCloth = [.keep .«aṇ»] ↔
      d = .kasaya ∨ d = .manjistha ∨ d = .kusumbha) ∧
    via .devadatta .dyedCloth = [] ∧
    derive .genitive (.pigment d) .dyedCloth .masculine = [] := by
  cases d <;> decide

-- coverage: 4.2.2 | thak_options | Ṭhak alone for lākṣā and rocanā, also aṇ for śakala and kardama following the Kāśikā.
theorem thak_options (d : Dye) :
    (via (.pigment d) .dyedCloth = [.keep .«ṭhak»] ↔ d = .laksa ∨ d = .rocana) ∧
    (via (.pigment d) .dyedCloth = [.keep .«ṭhak», .keep .«aṇ»] ↔
      d = .sakala ∨ d = .kardama) := by
  cases d <;> decide

def timeOf (b : Base) (i : Interval) (u : Use) : List Result :=
  via b (.linked (.time i) u)

-- coverage: 4.2.3 | stellar_time | Descriptive nights with a single nakṣatra have aṇ and the moon fails as either star or time.
theorem stellar_time (s : Star) (i : Interval) (u : Use) :
    timeOf (.star s) .night .descriptive = [.keep .«aṇ»] ∧
    timeOf .moon i u = [] ∧ via (.star s) (.linked .moon u) = [] := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.2.4 | unspecified_time | In descriptive use for a single star lup holds exactly for an undivided interval.
theorem unspecified_time (s : Star) (i : Interval) :
    timeOf (.star s) i .descriptive = [.lup .«aṇ»] ↔ i = .whole := by
  cases s <;> cases i <;> decide

-- coverage: 4.2.5 | named_interval | For specific periods naming permits lup precisely with Śravaṇa or Aśvattha among the single stars.
theorem named_interval (s : Star) (i : Interval) (u : Use) (h : i ≠ .whole) :
    timeOf (.star s) i u = [.lup .«aṇ»] ↔
      u = .name ∧ (s = .sravana ∨ s = .asvattha) := by
  cases i <;> first | contradiction | (cases s <;> cases u <;> decide)

-- coverage: 4.2.6 | dvandva_priority | Both attested star pairs select cha even for the whole interval where a single star would undergo lup.
theorem dvandva_priority (p : StarPair) (i : Interval) (u : Use) :
    timeOf (.pair p) i u = [.keep .cha] ∧
    via (.pair p) (.linked .moon u) = [] := by
  exact ⟨rfl, rfl⟩

-- coverage: 4.2.7 | saman_gate | Only a sāman qualifies in the sampled seen relation and Vasiṣṭha and Viśvāmitra take the ordinary aṇ.
theorem saman_gate (s : Seer) :
    via (.seer s) (.seen .other) = [] ∧
    (via (.seer s) (.seen .saman) = [.keep .«aṇ»] ↔ s = .vasistha ∨ s = .visvamitra) := by
  cases s <;> decide

-- coverage: 4.2.8 | kali_replaces_default | Kali alone among the sampled seers replaces aṇ by ḍhak for the perceived sāman.
theorem kali_replaces_default (s : Seer) (w : Work) :
    via (.seer s) (.seen w) = [.keep .«ḍhak»] ↔ s = .kali ∧ w = .saman := by
  cases s <;> cases w <;> decide

-- coverage: 4.2.9 | vamadeva_options | Both ḍyat and ḍya are preserved as separate options only for the Vāmadeva sāman.
theorem vamadeva_options (s : Seer) (w : Work) :
    via (.seer s) (.seen w) = [.keep .«ḍyat», .keep .«ḍya»] ↔ s = .vamadeva ∧ w = .saman := by
  cases s <;> cases w <;> decide

def wrap (m : Cover) (what : Enclosed) (how : Extent) : List Result :=
  via (.cover m) (.surrounded what how)

-- coverage: 4.2.10 | wrapping_gate | The sampled coverings must enclose an entire chariot and ordinary cloth and blanket take aṇ.
theorem wrapping_gate (m : Cover) (w : Enclosed) (e : Extent) :
    (wrap m w e ≠ [] ↔ w = .chariot ∧ e = .entire) ∧
    (wrap m .chariot .entire = [.keep .«aṇ»] ↔ m = .vastra ∨ m = .kambala) ∧
    via .students (.surrounded w e) = [] := by
  cases m <;> cases w <;> cases e <;> decide

-- coverage: 4.2.11 | special_blanket | Pāṇḍukambala alone has ini with both wrapping constraints still required.
theorem special_blanket (m : Cover) (w : Enclosed) (e : Extent) :
    wrap m w e = [.keep .ini] ↔ m = .pandukambala ∧ w = .chariot ∧ e = .entire := by
  cases m <;> cases w <;> cases e <;> decide

-- coverage: 4.2.12 | skin_coverings | Only dvaipa and vaiyāghra take añ when fully enclosing the chariot.
theorem skin_coverings (m : Cover) (w : Enclosed) (e : Extent) :
    wrap m w e = [.keep .«añ»] ↔
      (m = .dvaipa ∨ m = .vaiyaghra) ∧ w = .chariot ∧ e = .entire := by
  cases m <;> cases w <;> cases e <;> decide

end Panini.Batch.B072
