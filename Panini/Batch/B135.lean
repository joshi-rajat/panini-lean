import Std

/-!
# Local compound accent, Aṣṭādhyāyī 6.2.18–37

The text follows the pinned sūtrapāṭha in .tools/panini-3983.json. The reading of
prakṛtisvara and the examples follow the Kāśikā on 6.2 and S. C. Vasu's
commentary under the individual sūtras.
* https://ashtadhyayi.com/kashika/23
* https://brijs.github.io/ashtadhyayi-explorer/adhyaya/6/
* https://sanskritvidya.com/panini/6/2/24
* https://sanskritvidya.com/panini/6/2/31
* https://sanskritvidya.com/panini/6/2/32
* https://sanskritvidya.com/panini/6/2/34
* https://sanskritvidya.com/panini/6/2/35

An input is an analysed binary compound. Stems are in IAST, before vowel
sandhi and inflection. The projections below are local and independent.
Form labels distinguish ordinary tatpuruṣas from the two separately handled
subtypes. The caller supplies meaning, case, lexical accent, and the number
of syllables on either side of the accent. No accent lexicon, derivation of
the analyses, later phonetic rules, or global ordering is attempted.

Each result lists possible positions and tones of a single prominent vowel.
The empty list means this local rule set gives no instruction. Where the text
blocks or optionally suspends retention we compute the ordinary compound
final udātta, assuming no other accent exception.
-/

namespace Panini.Batch.B135

inductive Tone where
  | udatta | svarita
  deriving DecidableEq, Repr

structure Accent where
  index : Nat
  tone : Tone
  deriving DecidableEq, Repr

/-- Indices count vowels from zero. Each constituent has at least one vowel. -/
structure Frame where
  lexical : Accent
  leftAfter : Nat
  rightAfterFirst : Nat
  deriving Repr

def Frame.last (f : Frame) : Accent :=
  ⟨f.lexical.index + f.leftAfter + 1 + f.rightAfterFirst, .udatta⟩

def initial : Accent := ⟨0, .udatta⟩

theorem lexical_before_last (f : Frame) : f.lexical.index < f.last.index := by
  simp only [Frame.last]
  omega

theorem lexical_ne_last (f : Frame) : f.lexical ≠ f.last := by
  intro h
  exact (Nat.ne_of_lt (lexical_before_last f)) (congrArg Accent.index h)

/-- The optional default is always a genuinely different accent site. -/
theorem optional_distinct (f : Frame) : [f.lexical, f.last].Nodup := by
  simp [lexical_ne_last]

inductive Form where
  | tatpurusa | karmadharaya | dvigu | avyayibhava | dvandva | other
  deriving DecidableEq, Repr

def preserve (f : Frame) (cond : Prop) [Decidable cond] : List Accent :=
  if cond then [f.lexical] else []

theorem preserve_iff (f : Frame) (p : Prop) [Decidable p] (a : Accent) :
    a ∈ preserve f p ↔ p ∧ a = f.lexical := by
  by_cases h : p <;> simp [preserve, h]

/-!
## Ordinary tatpuruṣa
The prohibition uses the Kāśikā's citation forms vāk, cit and didhiṣū.
See https://avg-sanskrit.org/sutras/6-2-19.html .
The vispaṣṭa list uses the variants given under 6.2.24, including vicitta.
-/

inductive Sense where
  | mastery | conjecture | former | proximity | quality | other
  deriving DecidableEq, Repr

def barred : List String := ["bhū", "vāk", "cit", "didhiṣū"]
def vispasta : List String :=
  ["vispaṣṭa", "vicitra", "vicitta", "vyakta", "sampanna",
   "paṭu", "paṇḍita", "kuśala", "capala", "nipuṇa"]

def tat (f : Frame) (k : Form) (x y : String) (s : Sense) : List Accent :=
  match s with
  | .mastery =>
    if k = .tatpurusa ∧ y = "pati" then
      if x ∈ barred then [f.last]
      else if x = "bhuvana" then [f.lexical, f.last]
      else [f.lexical]
    else []
  | .conjecture => preserve f (k = .tatpurusa ∧ y ∈ ["āśaṅka", "ābādha", "nedīyas"])
  | .former => preserve f (k = .tatpurusa ∧ y = "pūrva")
  | .proximity => preserve f (k = .tatpurusa ∧
      y ∈ ["savidha", "sanīḍa", "samaryāda", "saveśa", "sadeśa"])
  | .quality => preserve f (k = .tatpurusa ∧ x ∈ vispasta)
  | .other => []

-- coverage: 6.2.18 | mastery_iff | Ordinary master sense, excluding the five special first members, on simple tatpurusas.
theorem mastery_iff (f : Frame) (k : Form) (x y : String)
    (h : x ∉ barred) (hb : x ≠ "bhuvana") (a : Accent) :
    a ∈ tat f k x y .mastery ↔ (k = .tatpurusa ∧ y = "pati") ∧ a = f.lexical := by
  by_cases hg : k = .tatpurusa ∧ y = "pati"
  · rw [tat, if_pos hg, if_neg h, if_neg hb]
    simp [hg]
  · rw [tat, if_neg hg]
    simp [hg]

-- coverage: 6.2.19 | pati_block | Four citation forms suppress retention and receive isolated compound-final accent.
theorem pati_block (f : Frame) (x : String) (h : x ∈ barred) :
    tat f .tatpurusa x "pati" .mastery = [f.last] ∧
    f.lexical ∉ tat f .tatpurusa x "pati" .mastery := by
  simp [tat, h, lexical_ne_last]

-- coverage: 6.2.20 | bhuvana_choice | The two distinct alternatives of bhuvana before pati in the mastery sense.
theorem bhuvana_choice (f : Frame) :
    tat f .tatpurusa "bhuvana" "pati" .mastery = [f.lexical, f.last] ∧
    (tat f .tatpurusa "bhuvana" "pati" .mastery).Nodup := by
  have h : "bhuvana" ∉ barred := by decide
  rw [tat, if_pos (by simp), if_neg h, if_pos rfl]
  exact ⟨rfl, optional_distinct f⟩

-- coverage: 6.2.21 | conjecture_iff | Three second stems under a supplied supposition reading.
theorem conjecture_iff (f : Frame) (k : Form) (x y : String) (a : Accent) :
    a ∈ tat f k x y .conjecture ↔
    (k = .tatpurusa ∧ (y = "āśaṅka" ∨ y = "ābādha" ∨ y = "nedīyas")) ∧ a = f.lexical := by
  simp [tat, preserve_iff]

-- coverage: 6.2.22 | former_iff | Purva as a second stem with a supplied former-state sense.
theorem former_iff (f : Frame) (k : Form) (x y : String) (a : Accent) :
    a ∈ tat f k x y .former ↔ (k = .tatpurusa ∧ y = "pūrva") ∧ a = f.lexical := by
  exact preserve_iff _ _ _

-- coverage: 6.2.23 | near_iff | Five second stems in the proximity sense in ordinary tatpurusas.
theorem near_iff (f : Frame) (k : Form) (x y : String) (a : Accent) :
    a ∈ tat f k x y .proximity ↔ (k = .tatpurusa ∧
      (y = "savidha" ∨ y = "sanīḍa" ∨ y = "samaryāda" ∨ y = "saveśa" ∨ y = "sadeśa")) ∧
      a = f.lexical := by
  simp [tat, preserve_iff]

-- coverage: 6.2.24 | quality_iff | Ten vispasta-class stems when the second expresses a quality.
theorem quality_iff (f : Frame) (k : Form) (x y : String) (a : Accent) :
    a ∈ tat f k x y .quality ↔ (k = .tatpurusa ∧ x ∈ vispasta) ∧ a = f.lexical := by
  exact preserve_iff _ _ _

example (f : Frame) :
    tat f .tatpurusa "vṛṣalī" "pati" .other = [] ∧
    tat f .tatpurusa "madra" "samaryāda" .other = [] ∧
    tat f .tatpurusa "vispaṣṭa" "brāhmaṇa" .other = [] ∧
    tat f .tatpurusa "parama" "lavaṇa" .quality = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Even a svarita can be the retained tone, e.g. vyakta in 6.2.24. -/
example : tat ⟨⟨0, .svarita⟩, 1, 2⟩ .tatpurusa "vyakta" "kaṭuka" .quality =
    [⟨0, .svarita⟩] := by decide

/-!
## Karmadhāraya
The first table is limited to the degrees and avama illustrated by Vasu.
For kumāra the Kāśikā gives two interpretations of 6.2.26. The broad reading
applies to all karmadhārayas. The narrow one requires the śramaṇādi class
of 2.1.70. Pūga names here are outside that class. In both interpretations
an initial accent is available for pūgas and mandatory before pratyenas.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.25/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.26/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.27/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.28/
-/

def degrees : List String :=
  ["śreṣṭha", "śreyas", "jyeṣṭha", "jyāyas", "avama",
   "kaniṣṭha", "kanīyas", "pāpiṣṭha", "pāpīyas"]

def bhava (f : Frame) (k : Form) (event : Bool) (y : String) : List Accent :=
  preserve f (k = .karmadharaya ∧ event = true ∧ y ∈ degrees)

-- coverage: 6.2.25 | bhava_iff | Event readings with nine attested adjective stems in karmadharaya.
theorem bhava_iff (f : Frame) (k : Form) (event : Bool) (y : String) (a : Accent) :
    a ∈ bhava f k event y ↔
    (k = .karmadharaya ∧ event = true ∧ y ∈ degrees) ∧ a = f.lexical := by
  exact preserve_iff _ _ _

/-- Gamana can also denote a means of travelling. -/
example (f : Frame) :
    bhava f .karmadharaya true "śreyas" = [f.lexical] ∧
    bhava f .karmadharaya false "śreyas" = [] ∧
    bhava f .karmadharaya true "śobhana" = [] := by
  exact ⟨rfl, rfl, rfl⟩

inductive Reading where
  | broad | narrow
  deriving DecidableEq, Repr

inductive HeadClass where
  | sramanadi | puga | ordinary
  deriving DecidableEq, Repr

/-- Kumārá has three vowels and its lexical accent on the last one. -/
def kumaraFrame (r : Nat) : Frame := ⟨⟨2, .udatta⟩, 0, r⟩

def kumara (r : Nat) (k : Form) (x y : String) (c : HeadClass) (d : Reading) :
    List Accent :=
  let f := kumaraFrame r
  if k = .karmadharaya ∧ x = "kumāra" then
    if y = "pratyenas" then [initial]
    else if c = .puga then
      [initial, if d = .broad then f.lexical else f.last]
    else preserve f (d = .broad ∨ c = .sramanadi)
  else []

-- coverage: 6.2.26 | kumara_iff | Outside pratyenas and puga, distinguish broad and sramanadi-only retention.
theorem kumara_iff (r : Nat) (k : Form) (x y : String) (c : HeadClass) (d : Reading)
    (hy : y ≠ "pratyenas") (hc : c ≠ .puga) (a : Accent) :
    a ∈ kumara r k x y c d ↔ (k = .karmadharaya ∧ x = "kumāra") ∧
      (d = .broad ∨ c = .sramanadi) ∧ a = ⟨2, .udatta⟩ := by
  by_cases h : k = .karmadharaya ∧ x = "kumāra"
  · simp [kumara, h.1, h.2, hy, hc, preserve_iff, kumaraFrame]
  · simp [kumara, h]

-- coverage: 6.2.27 | pratyenas_initial | Kumara before pratyenas has only the first vowel acute on either reading.
theorem pratyenas_initial (r : Nat) (d : Reading) :
    kumara r .karmadharaya "kumāra" "pratyenas" .ordinary d = [⟨0, .udatta⟩] ∧
    (kumaraFrame r).lexical ∉ kumara r .karmadharaya "kumāra" "pratyenas" .ordinary d := by
  simp [kumara, kumaraFrame, initial]

-- coverage: 6.2.28 | puga_options | For a puga name the second choice is kumara-final or compound-final according to the reading.
theorem puga_options (r : Nat) (y : String) (hy : y ≠ "pratyenas") :
    kumara r .karmadharaya "kumāra" y .puga .broad =
      [initial, ⟨2, .udatta⟩] ∧
    kumara r .karmadharaya "kumāra" y .puga .narrow =
      [initial, ⟨3 + r, .udatta⟩] ∧
    (kumaraFrame r).lexical ∉ kumara r .karmadharaya "kumāra" y .puga .narrow := by
  have ne : 2 ≠ 3 + r := by omega
  simp [kumara, hy, kumaraFrame, Frame.last, initial, ne]

/-!
## Dvigu
The ik test reads the original stem before any yaṇ or guṇa replacement.
We restrict its alphabet to the ordinary short and long forms below.
Diṣṭi and vitasti already end in i, so their optionality takes precedence.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.29/
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.30/
-/

def ikEnding (y : String) : Bool :=
  y.toList.getLast?.any fun c => decide (c ∈ ['i', 'ī', 'u', 'ū', 'ṛ', 'ṝ', 'ḷ'])

def dvigu (f : Frame) (k : Form) (x y : String) (time : Bool) : List Accent :=
  if k = .dvigu ∧
    (ikEnding y = true ∨ time = true ∨ y ∈ ["kapāla", "bhagāla", "śarāva"]) then
    if x = "bahu" ∨ y ∈ ["diṣṭi", "vitasti"] then [f.lexical, f.last]
    else [f.lexical]
  else []

-- coverage: 6.2.29 | dvigu_retains_iff | Pre-sandhi ik finals, time words and three special heads determine availability of retention.
theorem dvigu_retains_iff (f : Frame) (k : Form) (x y : String) (t : Bool) :
    f.lexical ∈ dvigu f k x y t ↔ k = .dvigu ∧
    (ikEnding y = true ∨ t = true ∨ y = "kapāla" ∨ y = "bhagāla" ∨ y = "śarāva") := by
  unfold dvigu
  split
  · next h => split <;> simp_all
  · next h => simp_all

-- coverage: 6.2.30 | dvigu_variation_iff | Bahu licenses the final alternative precisely within 6.2.29, accounting for the two 6.2.31 exceptions.
theorem dvigu_variation_iff (f : Frame) (k : Form) (x y : String) (t : Bool) :
    f.last ∈ dvigu f k x y t ↔
    (f.lexical ∈ dvigu f k x y t ∧ (x = "bahu" ∨ y = "diṣṭi" ∨ y = "vitasti")) := by
  have h := (lexical_ne_last f).symm
  unfold dvigu
  split
  · split <;> simp_all
  · simp

-- coverage: 6.2.31 | measure_choice | Both named i-final measures permit two distinct accents with any dvigu first member.
theorem measure_choice (f : Frame) (x y : String) (t : Bool)
    (h : y = "diṣṭi" ∨ y = "vitasti") :
    ikEnding y = true ∧ dvigu f .dvigu x y t = [f.lexical, f.last] ∧
    (dvigu f .dvigu x y t).Nodup := by
  have hi : ikEnding y = true := by rcases h with rfl | rfl <;> decide
  have hm : y ∈ ["diṣṭi", "vitasti"] := by simp [h]
  rw [dvigu, if_pos ⟨rfl, .inl hi⟩, if_pos (.inr hm)]
  exact ⟨hi, rfl, optional_distinct f⟩

example (f : Frame) :
    dvigu f .dvigu "pañca" "aratni" false = [f.lexical] ∧
    dvigu f .dvigu "bahu" "kapāla" false = [f.lexical, f.last] ∧
    dvigu f .dvigu "bahu" "aśva" false = [] ∧
    dvigu f .tatpurusa "parama" "aratni" false = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-!
## Locative and particle first members
For 6.2.32 the time test concerns the first member, unlike 6.2.29.
In 6.2.33 we take the avyayībhāva application only. Exclusion is licensed
with pari or apa. For day and night portions we assume valid combinations,
including exclusion with pari and apa. Cases overridden by later rules,
such as parivana, are outside this model.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.33/
-/

def seventh (f : Frame) (vibhakti : Nat) (time : Bool) (y : String) : List Accent :=
  preserve f (vibhakti = 7 ∧ time = false ∧ y ∈ ["siddha", "śuṣka", "pakva", "bandha"])

-- coverage: 6.2.32 | locative_iff | Non-temporal locative first term with one of four second stems.
theorem locative_iff (f : Frame) (v : Nat) (t : Bool) (y : String) (a : Accent) :
    a ∈ seventh f v t y ↔ (v = 7 ∧ t = false ∧
      (y = "siddha" ∨ y = "śuṣka" ∨ y = "pakva" ∨ y = "bandha")) ∧ a = f.lexical := by
  simp [seventh, preserve_iff]

example (f : Frame) :
    seventh f 7 false "siddha" = [f.lexical] ∧ seventh f 7 true "siddha" = [] ∧
    seventh f 6 false "siddha" = [] := by
  exact ⟨rfl, rfl, rfl⟩

inductive Referent where
  | excluded | dayPart | nightPart | other
  deriving DecidableEq, Repr

def particle (f : Frame) (k : Form) (x : String) (r : Referent) : List Accent :=
  preserve f (k = .avyayibhava ∧
    ((r = .excluded ∧ x ∈ ["pari", "apa"]) ∨
     (r ∈ [Referent.dayPart, .nightPart] ∧ x ∈ ["pari", "prati", "upa", "apa"])))

-- coverage: 6.2.33 | particle_iff | Avyayibhava exclusion with pari or apa and four particles with parts of day or night.
theorem particle_iff (f : Frame) (k : Form) (x : String) (r : Referent) (a : Accent) :
    a ∈ particle f k x r ↔ (k = .avyayibhava ∧
      ((r = .excluded ∧ (x = "pari" ∨ x = "apa")) ∨
       ((r = .dayPart ∨ r = .nightPart) ∧
        (x = "pari" ∨ x = "prati" ∨ x = "upa" ∨ x = "apa")))) ∧ a = f.lexical := by
  simp [particle, preserve_iff]

example (f : Frame) :
    particle f .avyayibhava "prati" .excluded = [] ∧
    particle f .avyayibhava "prati" .dayPart = [f.lexical] ∧
    particle f .avyayibhava "pari" .excluded = [f.lexical] ∧
    particle f .avyayibhava "upa" .other = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-!
## Dvandva
The four analyses share the form gate. Only 6.2.34 requires plural, royal
clan names. In 6.2.35 the list is restricted to the numeral stems in the
Kāśikā's examples eleven to thirteen, before changes to dvi and tri.
Both school terms must name students through their teachers in 6.2.36.
The last table samples ordered pairs cited in the Kāśikā at their given
number, including both numbers explicitly allowed for paila-śyāparṇeya.
* https://brijs.github.io/ashtadhyayi-explorer/sutra/6.2.36/
* https://avg-sanskrit.org/sutras/6-2-37.html
-/

inductive Clan where
  | andhaka | vrsni | other
  deriving DecidableEq, Repr

inductive Number where
  | singular | dual | plural
  deriving DecidableEq, Repr

structure People where
  clan : Clan
  royalLine : Bool
  number : Number
  deriving Repr

def dynastic (p : People) : Bool :=
  p.royalLine && decide (p.number = .plural) && decide (p.clan ∈ [Clan.andhaka, .vrsni])

structure SchoolTerm where
  denotesStudent : Bool
  teacherDerived : Bool
  deriving Repr

def school (s : SchoolTerm) : Bool := s.denotesStudent && s.teacherDerived

def specialPairs : List (String × String × Number) :=
  [("kārta", "kaujapa", .dual), ("sāvarṇi", "māṇḍūkeya", .dual),
   ("avanti", "aśmaka", .plural), ("paila", "śyāparṇeya", .plural),
   ("paila", "śyāparṇeya", .dual), ("kapi", "śyāparṇeya", .plural)]

inductive Analysis where
  | groups (left right : People)
  | addition (left right : String)
  | study (left right : SchoolTerm)
  | names (left right : String) (number : Number)
  deriving Repr

def dvandva (f : Frame) (k : Form) (d : Analysis) : List Accent :=
  if k = .dvandva then
    match d with
    | .groups p q => preserve f (dynastic p = true ∧ dynastic q = true)
    | .addition x y => preserve f (x ∈ ["eka", "dvi", "tri"] ∧ y = "daśa")
    | .study s t => preserve f (school s = true ∧ school t = true)
    | .names x y n => preserve f ((x, y, n) ∈ specialPairs)
  else []

theorem dvandva_gate (f : Frame) (k : Form) (d : Analysis) (h : k ≠ .dvandva) :
    dvandva f k d = [] := by simp [dvandva, h]

-- coverage: 6.2.34 | royal_iff | Both members are plural royal groups belonging to the Andhaka or Vrsni clans.
theorem royal_iff (f : Frame) (p q : People) (a : Accent) :
    a ∈ dvandva f .dvandva (.groups p q) ↔
    (((p.royalLine = true ∧ p.number = .plural) ∧ (p.clan = .andhaka ∨ p.clan = .vrsni)) ∧
     ((q.royalLine = true ∧ q.number = .plural) ∧ (q.clan = .andhaka ∨ q.clan = .vrsni))) ∧
     a = f.lexical := by
  simp [dvandva, preserve_iff, dynastic]

-- coverage: 6.2.35 | additive_iff | Additive dvandvas for eleven through thirteen before changes to the numeral stems.
theorem additive_iff (f : Frame) (x y : String) (a : Accent) :
    a ∈ dvandva f .dvandva (.addition x y) ↔
    ((x = "eka" ∨ x = "dvi" ∨ x = "tri") ∧ y = "daśa") ∧ a = f.lexical := by
  simp [dvandva, preserve_iff]

-- coverage: 6.2.36 | school_iff | Both terms of a binary dvandva must denote pupils by a teacher-derived name.
theorem school_iff (f : Frame) (s t : SchoolTerm) (a : Accent) :
    a ∈ dvandva f .dvandva (.study s t) ↔
    ((s.denotesStudent = true ∧ s.teacherDerived = true) ∧
     (t.denotesStudent = true ∧ t.teacherDerived = true)) ∧ a = f.lexical := by
  simp [dvandva, preserve_iff, school]

-- coverage: 6.2.37 | named_pairs | Ordered Karta-Kaujapa and four further pairs, with dual and plural conditions in the sample.
theorem named_pairs (f : Frame) (x y : String) (n : Number) (a : Accent) :
    a ∈ dvandva f .dvandva (.names x y n) ↔
    ((x = "kārta" ∧ y = "kaujapa" ∧ n = .dual) ∨
     (x = "sāvarṇi" ∧ y = "māṇḍūkeya" ∧ n = .dual) ∨
     (x = "avanti" ∧ y = "aśmaka" ∧ n = .plural) ∨
     (x = "paila" ∧ y = "śyāparṇeya" ∧ n = .plural) ∨
     (x = "paila" ∧ y = "śyāparṇeya" ∧ n = .dual) ∨
     (x = "kapi" ∧ y = "śyāparṇeya" ∧ n = .plural)) ∧ a = f.lexical := by
  simp [dvandva, preserve_iff, specialPairs]

/-- Altering one member can defeat a two-member condition. -/
example (f : Frame) :
    dvandva f .dvandva (.groups ⟨.vrsni, true, .plural⟩ ⟨.vrsni, true, .dual⟩) = [] ∧
    dvandva f .dvandva (.study ⟨true, true⟩ ⟨true, false⟩) = [] ∧
    dvandva f .dvandva (.study ⟨false, true⟩ ⟨false, true⟩) = [] ∧
    dvandva f .dvandva (.names "kaujapa" "kārta" .dual) = [] ∧
    dvandva f .dvandva (.names "kapi" "śyāparṇeya" .dual) = [] ∧
    dvandva f .dvandva (.names "paila" "śyāparṇeya" .dual) = [f.lexical] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Panini.Batch.B135
