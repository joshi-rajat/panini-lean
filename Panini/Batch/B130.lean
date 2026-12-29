import Std

/-!
# 6.1.141–160. Suṭ at a supplied boundary and single-accent assignment

Numbering follows the pinned sūtrapāṭha in .tools/panini-3983.json.
Source for examples, counterexamples and scope is Jayāditya and Vāmana,
Kāśikāvṛtti ad 6.1.141–160, including the qualifications at 142 and 157.
https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः
For 144 see also
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.144.htm
For the two readings at 150 see the Mahābhāṣya discussion at
https://ashtadhyayi.com/bhashya/61

The input supplies the analysis, semantic context and presegmented IAST
in saṃhitā. This module computes local changes at one boundary and a
separate accent operation on vowel positions. No derivation of case or
verbal endings, unsupervised segmentation or global conflict resolution.
-/

namespace Panini.Batch.B130

/-! ## Suṭ before the k of kirati

The remainder after k can already reflect independent operations such as
those in kīrṇam. The context of 141 is harm attending the scattering.
For 142 we take the narrower reading with the Kāśikā's three purposes.
The voice is supplied in the remainder. The separate cutting sense in
6.1.140 is outside this fragment.
-/

inductive Preverb where
  | upa | prati | apa | vi
  deriving DecidableEq

def Preverb.text : Preverb → String
  | .upa => "upa" | .prati => "prati" | .apa => "apa" | .vi => "vi"

inductive Actor where
  | bird | quadruped | human
  deriving DecidableEq

inductive Aim where
  | delight | livelihood | shelter | other
  deriving DecidableEq

inductive Action where
  | harmful
  | scratching (actor : Actor) (aim : Aim)
  | plain

def insertKir : Preverb → Action → Bool
  | .upa, .harmful | .prati, .harmful => true
  | .apa, .scratching actor aim =>
      (actor == .bird || actor == .quadruped) && aim != .other
  | _, _ => false

def kir (p : Preverb) (a : Action) (rest : String) : String :=
  p.text ++ (if insertKir p a then "sk" else "k") ++ rest

-- coverage: 6.1.141 | harmfulScattering | In a four-preverb inventory harm inserts s before k after upa and prati, absent with plain scattering.
theorem harmfulScattering (p : Preverb) (rest : String) :
    (insertKir p .harmful = true ↔ p = .upa ∨ p = .prati) ∧
    kir .upa .harmful rest = "upask" ++ rest ∧
    kir .prati .harmful rest = "pratisk" ++ rest ∧
    kir p .plain rest = p.text ++ "k" ++ rest := by
  cases p <;> exact ⟨by decide, rfl, rfl, rfl⟩

-- coverage: 6.1.142 | scratchingConditions | Apa plus kir in scratching by bird or quadruped for the three purposes in the commentary.
theorem scratchingConditions (p : Preverb) (a : Actor) (m : Aim) :
    insertKir p (.scratching a m) = true ↔
      p = .apa ∧ (a = .bird ∨ a = .quadruped) ∧
      (m = .delight ∨ m = .livelihood ∨ m = .shelter) := by
  cases p <;> cases a <;> cases m <;> decide

theorem kirExamples :
    kir .prati .harmful "īrṇam" = "pratiskīrṇam" ∧
    kir .prati .plain "īrṇam" = "pratikīrṇam" ∧
    kir .apa (.scratching .bird .livelihood) "irate" = "apaskirate" ∧
    kir .apa (.scratching .quadruped .shelter) "irate" = "apaskirate" ∧
    kir .apa (.scratching .quadruped .other) "irati" = "apakirati" ∧
    kir .apa (.scratching .human .delight) "irati" = "apakirati" := by
  decide

/-! ## Lexical prescriptions and the mantra compound rule

The split in a lexical prescription indicates where the augment goes.
It need not mark two independently productive morphemes. In particular
ma + kara / karin implements the Kāśikā's first account of 154,
with the in-stem prepared before insertion. For 145 a- is supplied in
the left part of the negative compound. For 152 the input distinguishes
prati attached to the verbal root from a separate nominal construction.
-/

inductive Reading where
  | plantSpecies | continuousAction
  | grazedLand | unvisitedLand | measure
  | support | marvel | excrement | chariotPart | bird
  | pratiOnKash | sage | bamboo | mendicant | city | tree
  | country | thief | deity | ordinary
  deriving DecidableEq

inductive Context where
  | ordinary | mantraWords | mantraCompound
  deriving DecidableEq

/-- Single-character short vowels at the right edge, excluding ai and au. -/
def endsShort (s : String) : Bool :=
  match s.toList.reverse with
  | 'i' :: 'a' :: _ | 'u' :: 'a' :: _ => false
  | c :: _ => "aiuṛḷ".toList.contains c
  | [] => false

def mantraRule (l r : String) (ctx : Context) : Bool :=
  ctx == .mantraCompound && r == "candra" && endsShort l

/-- The mandatory lexical portion. The optional bird case is handled
separately. Only the three illustrated items of the open 157 group enter. -/
def prescribed (l r : String) : Reading → Bool
  | .plantSpecies => l == "ku" && r == "tumburu"
  | .continuousAction => l == "apara" && r == "para"
  | .grazedLand | .measure => l == "go" && r == "pada"
  | .unvisitedLand => l == "ago" && r == "pada"
  | .support => l == "ā" && r == "pada"
  | .marvel => l == "ā" && r == "carya"
  | .excrement => l == "ava" && r == "kara"
  | .chariotPart => l == "apa" && r == "kara"
  | .pratiOnKash => l == "prati" && r == "kaśa"
  | .sage => (l == "pra" && r == "kaṇva") || (l == "hari" && r == "candra")
  | .bamboo => l == "ma" && r == "kara"
  | .mendicant => l == "ma" && r == "karin"
  | .city => (l == "kā" && r == "tīra") || (l == "aja" && r == "tunda")
  | .tree => l == "kāra" && r == "kara"
  | .country => l == "pāra" && r == "kara"
  | .thief => l == "tat" && r == "kara"
  | .deity => l == "bṛhat" && r == "pati"
  | .ordinary | .bird => false

/-- Realizations within these lexical items only. The boundary before c
gives ś. The three retroflex environments here are go (also ago), vi
and prati. The two t-final items of the pāraskara group lose that t.
This is not a general statement of the later sandhi rules. -/
def augmented (l r : String) : String :=
  let base := if l == "tat" || l == "bṛhat" then l.dropRight 1 else l
  let s := if r.toList.head? == some 'c' then "ś"
           else if ["go", "ago", "vi", "prati"].contains l then "ṣ"
           else "s"
  base ++ s ++ r

/-- A single operation even if both an individual prescription and the
mantra rule apply. Outside these choices a plain output records an
unchanged junction only. For vi + kira we follow the commentary's explicit
restriction of both variants to the bird use, leaving other senses open. -/
def forms (l r : String) (sense : Reading) (ctx : Context := .ordinary) : List String :=
  if l == "vi" && r == "kira" then
    if sense == .bird then [augmented l r, l ++ r] else []
  else if prescribed l r sense || mantraRule l r ctx then [augmented l r]
  else [l ++ r]

-- coverage: 6.1.143 | plantSpecies | Ku plus tumburu gains s in the botanical species designation, absent in the ordinary depreciative compound.
theorem plantSpecies :
    forms "ku" "tumburu" .plantSpecies = ["kustumburu"] ∧
    forms "ku" "tumburu" .ordinary = ["kutumburu"] := by decide

-- coverage: 6.1.144 | continuity | Contrast continual succession and a single collective action with apara plus para.
theorem continuity :
    forms "apara" "para" .continuousAction = ["aparaspara"] ∧
    forms "apara" "para" .ordinary = ["aparapara"] := by decide

-- coverage: 6.1.145 | cattlePaths | Compute goṣpada for visited land and measure, agoṣpada for unvisited land, and plain gopada in the literal reading.
theorem cattlePaths :
    forms "go" "pada" .grazedLand = ["goṣpada"] ∧
    forms "go" "pada" .measure = ["goṣpada"] ∧
    forms "ago" "pada" .unvisitedLand = ["agoṣpada"] ∧
    forms "go" "pada" .ordinary = ["gopada"] ∧
    prescribed "go" "pada" .unvisitedLand = false := by decide

-- coverage: 6.1.146 | support | Ā and pada give āspada for a place of support, with an ordinary boundary control.
theorem support :
    forms "ā" "pada" .support = ["āspada"] ∧
    forms "ā" "pada" .ordinary = ["āpada"] ∧
    prescribed "go" "pada" .support = false := by decide

-- coverage: 6.1.147 | marvel | Ā plus carya has the palatalized augment in the sense of wonder, absent in ordinary ācarya.
theorem marvel :
    forms "ā" "carya" .marvel = ["āścarya"] ∧
    forms "ā" "carya" .ordinary = ["ācarya"] ∧
    prescribed "ā" "pada" .marvel = false := by decide

-- coverage: 6.1.148 | waste | Ava plus kara gains s for excrement, excluding the chariot-part condition of 149.
theorem waste :
    forms "ava" "kara" .excrement = ["avaskara"] ∧
    forms "ava" "kara" .ordinary = ["avakara"] ∧
    prescribed "ava" "kara" .chariotPart = false := by decide

-- coverage: 6.1.149 | chariotPart | Apa plus kara gains s for a chariot part, excluding the waste condition of 148.
theorem chariotPart :
    forms "apa" "kara" .chariotPart = ["apaskara"] ∧
    forms "apa" "kara" .ordinary = ["apakara"] ∧
    prescribed "apa" "kara" .excrement = false := by decide

-- coverage: 6.1.150 | birdChoices | Vi plus kira has both plain and retroflex-augmented alternatives for a bird in every register of this model.
theorem birdChoices (ctx : Context) :
    forms "vi" "kira" .bird ctx = ["viṣkira", "vikira"] ∧
    forms "vi" "kira" .ordinary ctx = [] := by
  exact ⟨rfl, rfl⟩

/-- No other junction in the model has a second output. -/
theorem twoChoicesIff (l r : String) (s : Reading) (ctx : Context) :
    (forms l r s ctx).length = 2 ↔ l = "vi" ∧ r = "kira" ∧ s = .bird := by
  unfold forms
  split
  · split <;> simp_all
  · split <;> simp_all [and_assoc]

-- coverage: 6.1.151 | mantraCompound | In ordinary lexical uses of candra, a short final vowel and mantra compound status are jointly necessary and sufficient for insertion.
theorem mantraCompound (l : String) (ctx : Context) :
    forms l "candra" .ordinary ctx =
      if ctx = .mantraCompound ∧ endsShort l = true then [l ++ "ś" ++ "candra"]
      else [l ++ "candra"] := by
  by_cases h : endsShort l = true
  · have ht : l ≠ "tat" := by intro e; subst l; revert h; decide
    have hb : l ≠ "bṛhat" := by intro e; subst l; revert h; decide
    cases ctx <;> simp [forms, prescribed, mantraRule, augmented, h, ht, hb,
      show ("candra" == "kira") = false by decide,
      show ("candra".toList.head? == some 'c') = true by decide]
  · cases ctx <;> simp [forms, prescribed, mantraRule, h,
      show ("candra" == "kira") = false by decide]

theorem mantraControls :
    forms "su" "candra" .ordinary .mantraCompound = ["suścandra"] ∧
    forms "su" "candra" .ordinary .ordinary = ["sucandra"] ∧
    forms "sūryā" "candra" .ordinary .mantraCompound = ["sūryācandra"] ∧
    mantraRule "asi" "candra" .mantraWords = false ∧
    mantraRule "su" "carya" .mantraCompound = false ∧
    endsShort "rai" = false ∧ endsShort "nau" = false := by decide

-- coverage: 6.1.152 | directPreverb | Augment prati plus kaśa for a preverb directly modifying kaś, with the nominal junction as control.
theorem directPreverb :
    forms "prati" "kaśa" .pratiOnKash = ["pratiṣkaśa"] ∧
    forms "prati" "kaśa" .ordinary = ["pratikaśa"] ∧
    prescribed "prati" "kara" .pratiOnKash = false := by decide

-- coverage: 6.1.153 | sageNames | Both sage names receive one augment even outside mantras, including the overlap of hari plus candra with 151.
theorem sageNames (ctx : Context) :
    forms "pra" "kaṇva" .sage ctx = ["praskaṇva"] ∧
    forms "hari" "candra" .sage ctx = ["hariścandra"] ∧
    forms "pra" "kaṇva" .ordinary = ["prakaṇva"] ∧
    forms "hari" "candra" .ordinary = ["haricandra"] := by
  cases ctx <;> decide

-- coverage: 6.1.154 | matchedStems | The kara and karin fragments pair respectively with bamboo and wandering ascetic and exclude the reversed pairing.
theorem matchedStems :
    forms "ma" "kara" .bamboo = ["maskara"] ∧
    forms "ma" "karin" .mendicant = ["maskarin"] ∧
    forms "ma" "kara" .ordinary = ["makara"] ∧
    forms "ma" "karin" .ordinary = ["makarin"] ∧
    prescribed "ma" "karin" .bamboo = false ∧
    prescribed "ma" "kara" .mendicant = false := by decide

-- coverage: 6.1.155 | cities | Two city-name compounds insert s, excluding unmarked and cross-paired compounds.
theorem cities :
    forms "kā" "tīra" .city = ["kāstīra"] ∧
    forms "aja" "tunda" .city = ["ajastunda"] ∧
    forms "kā" "tīra" .ordinary = ["kātīra"] ∧
    forms "aja" "tunda" .ordinary = ["ajatunda"] ∧
    prescribed "aja" "tīra" .city = false ∧
    prescribed "kā" "tunda" .city = false := by decide

-- coverage: 6.1.156 | tree | Kāra plus kara gains s as the tree designation only in the modeled lexical readings.
theorem tree (s : Reading) :
    forms "kāra" "kara" s = ["kāraskara"] ↔ s = .tree := by
  cases s <;> decide

-- coverage: 6.1.157 | namesWithDeletion | Three pāraskara-group designations, including loss of t in taskara and bṛhaspati and retention in ordinary compounds.
theorem namesWithDeletion :
    forms "pāra" "kara" .country = ["pāraskara"] ∧
    forms "tat" "kara" .thief = ["taskara"] ∧
    forms "bṛhat" "pati" .deity = ["bṛhaspati"] ∧
    forms "tat" "kara" .ordinary = ["tatkara"] ∧
    forms "bṛhat" "pati" .ordinary = ["bṛhatpati"] ∧
    prescribed "pāra" "kara" .tree = false := by decide

/-! ## Accent operations within one word

The input to place consists of vowel positions with their previous tones.
A rule has selected one position and one of udātta or svarita. The result
is the single-accent assignment of 158, before later phonetic effects.
There is no claim about special multiple-accent provisions such as 6.1.200.
-/

inductive Tone where
  | anudatta | udatta | svarita
  deriving DecidableEq

inductive Mark where
  | acute | falling

def Mark.tone : Mark → Tone
  | .acute => .udatta
  | .falling => .svarita

abbrev Seat := Char × Tone

def lower (v : Seat) : Seat := (v.1, .anudatta)

def place (m : Mark) : Nat → List Seat → List Seat
  | _, [] => []
  | 0, v :: rest => (v.1, m.tone) :: rest.map lower
  | i + 1, v :: rest => lower v :: place m i rest

/-- With any valid target, old tones on both sides are erased and the
vowels themselves are preserved in order. -/
theorem placeAt (m : Mark) (before after : List Seat) (v : Seat) :
    place m before.length (before ++ v :: after) =
      before.map lower ++ (v.1, m.tone) :: after.map lower := by
  induction before with
  | nil => rfl
  | cons x xs ih => simp [place, ih]

def bearsAccent (v : Seat) : Bool := v.2 != .anudatta

theorem cleared (vs : List Seat) :
    (vs.map lower).filter bearsAccent = [] := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, ih]
    rfl

-- coverage: 6.1.158 | singleAccent | For either prescribed accent and arbitrary old tones, exactly the selected vowel remains non-low and the vowel sequence is preserved.
theorem singleAccent (m : Mark) (before after : List Seat) (v : Seat) :
    let word := before ++ v :: after
    let out := place m before.length word
    out.filter bearsAccent = [(v.1, m.tone)] ∧ out.map Prod.fst = word.map Prod.fst := by
  dsimp only
  rw [placeAt]
  constructor
  · rw [List.filter_append, cleared, List.filter_cons, cleared]
    cases m <;> rfl
  · simp [List.map_map, Function.comp_def, lower]

def finalAcute (word : List Seat) := place .acute (word.length - 1) word

theorem finalAcuteAt (vs : List Seat) (endVowel : Seat) :
    finalAcute (vs ++ [endVowel]) = vs.map lower ++ [(endVowel.1, .udatta)] := by
  simpa [finalAcute, Mark.tone] using placeAt .acute vs [] endVowel

/-! ## Two sources of final acute

For 159 the caller supplies the root identity and the affix. The long ā
test is performed on the derived stem. On the restricted ghañ inventory
the contrasting default is the initial accent of 6.1.197.
For 160 we include selected uñchādi stems and examples of semantic
restrictions in the gaṇasūtras cited by the Kāśikā. Stems are supplied
without inflection or diphthongs. Only their vowel sequence is displayed.
An empty analysis means no accent assigned here. Other accent sources,
including the options at 6.1.216, are outside this comparison.
-/

inductive Origin where
  | krsBhvadi | krsTudadi | other
  deriving DecidableEq

inductive Affix where
  | ghan (root : Origin) | ap | other
  deriving DecidableEq

inductive Use where
  | poison | instrument | action | other
  deriving DecidableEq

inductive Edge where
  | first | last
  deriving DecidableEq

def ghanFinal (stem : String) : Affix → Bool
  | .ghan root => root == .krsBhvadi || stem.toList.contains 'ā'
  | _ => false

def unchadi (stem : String) (a : Affix) (u : Use) : Option Edge :=
  match a with
  | .ghan _ =>
    if ["uñcha", "mleccha", "jalpa"].contains stem then some .last
    else if ["veda", "vega", "veṣṭa", "bandha"].contains stem then
      match u with
      | .instrument => some .last
      | .action => some .first
      | _ => none
    else none
  | .ap =>
    if stem == "japa" then some .last
    else if stem == "gara" then some (if u == .poison then .last else .first)
    else none
  | .other => none

def edge (stem : String) (a : Affix) (u : Use) : Option Edge :=
  match unchadi stem a u with
  | some pos => some pos
  | none =>
    match a with
    | .ghan _ => some (if ghanFinal stem a then .last else .first)
    | _ => none

def vowels (stem : String) : List Seat :=
  (stem.toList.filter (fun c => "aāiīuūṛṝḷeo".toList.contains c)).map
    (fun c => (c, .anudatta))

def accent (stem : String) (a : Affix) (u : Use := .other) : Option (List Seat) :=
  let vs := vowels stem
  match edge stem a u with
  | none => none
  | some .first => some (place .acute 0 vs)
  | some .last => some (finalAcute vs)

/-- The complete output of a successful final-accent decision for
any stem with at least one vowel, independently of the earlier vowels. -/
theorem finalAssignment (stem : String) (a : Affix) (u : Use)
    (pre : List Seat) (v : Seat) (hw : vowels stem = pre ++ [v])
    (he : edge stem a u = some .last) :
    accent stem a u = some (pre.map lower ++ [(v.1, .udatta)]) := by
  simp [accent, he, hw, finalAcuteAt]

-- coverage: 6.1.159 | karshaAndPaka | The two kṛṣ roots contrast for ghañ karṣa and a long ā yields final accent for pāka only within the ghañ test.
theorem karshaAndPaka :
    accent "karṣa" (.ghan .krsBhvadi) = some [('a', .anudatta), ('a', .udatta)] ∧
    accent "karṣa" (.ghan .krsTudadi) = some [('a', .udatta), ('a', .anudatta)] ∧
    accent "pāka" (.ghan .other) = some [('ā', .anudatta), ('a', .udatta)] ∧
    ghanFinal "pāka" .other = false ∧
    ghanFinal "paka" (.ghan .other) = false := by decide

theorem ghanLongA (s : String) (root : Origin) (h : 'ā' ∈ s.toList) :
    ghanFinal s (.ghan root) = true := by
  change 'ā' ∈ s.data at h
  simp [ghanFinal, h]

-- coverage: 6.1.160 | unchadiAccents | Final acute on selected ghañ and ap stems with semantic controls for gara and instrumental veda.
theorem unchadiAccents :
    accent "uñcha" (.ghan .other) = some [('u', .anudatta), ('a', .udatta)] ∧
    accent "jalpa" (.ghan .other) = some [('a', .anudatta), ('a', .udatta)] ∧
    accent "japa" .ap = some [('a', .anudatta), ('a', .udatta)] ∧
    accent "gara" .ap .poison = some [('a', .anudatta), ('a', .udatta)] ∧
    accent "gara" .ap .other = some [('a', .udatta), ('a', .anudatta)] ∧
    accent "veda" (.ghan .other) .instrument = some [('e', .anudatta), ('a', .udatta)] ∧
    accent "veda" (.ghan .other) .action = some [('e', .udatta), ('a', .anudatta)] := by
  decide

end Panini.Batch.B130
