import Std

/-!
# Taddhita choices in Aṣṭādhyāyī 5.4.1–20

Text, segmentation and inheritance are from entries 2281–2300 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
The semantic analyses, examples and contrasts below follow the Kāśikāvṛtti
on each of 5.4.1–20, in particular the notes on 5.4.5, 7–10, 17 and 19.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/

The inputs are analysed stems in IAST, with independently supplied word
boundaries, derivational histories and intended senses. They do not assert
that a parser has established these analyses. Each function gives just the
local proposals of one group. An empty list means no proposal here. We
record an unchanged alternative only for the explicit options of 8 and 10.
We stop before subsequent phonology, feminine formation, inflection and
accent. In particular the outputs of 1–2 and 19 retain their affix markers.
-/

namespace Panini.Batch.B115

/-- `bare` means the explicitly retained alternative without a new suffix. -/
inductive Ending where
  | bare | vun | kan | kha | cha | longAmu | shortAmu | thak | anj | an | krtvasuc | suc | dha
  deriving DecidableEq, Repr

/-- Used where a local base change must be visible as well as the suffix. -/
abbrev Step := String × Ending

/-!
### Numeral compounds (1–2)

Restrict the compound to two members and its numeral to dvi or tri. The
lopa is simultaneous with vun. In particular the intermediate pād is
retained for later rules, without trying to derive the final dvipadikā.
The extra modaka examples discussed under 1 are outside this reading.
-/

inductive Transaction where
  | ordinary | fine | donation
  deriving DecidableEq, Repr

def amount (members : List String) (distributed : Bool) (t : Transaction) : List Step :=
  match members with
  | [n, u] =>
    if n ∈ ["dvi", "tri"] ∧ u ∈ ["pāda", "śata"] ∧
        (distributed = true ∨ t = .fine ∨ t = .donation) then
      [(n ++ String.mk u.toList.dropLast, .vun)]
    else []
  | _ => []

-- coverage: 5.4.1 | distributiveLopa | In distributive dvi/tri compounds with pāda or śata apply vun and remove the final vowel.
theorem distributiveLopa (n : String) (hn : n ∈ ["dvi", "tri"]) (t : Transaction) :
    amount [n, "pāda"] true t = [(n ++ "pād", .vun)] ∧
    amount [n, "śata"] true t = [(n ++ "śat", .vun)] := by
  have h₁ : "pāda" ∈ (["pāda", "śata"] : List String) := by decide
  have h₂ : "śata" ∈ (["pāda", "śata"] : List String) := by decide
  simp only [amount, hn, h₁, h₂, true_or, and_self, if_true]
  exact ⟨rfl, rfl⟩

-- coverage: 5.4.2 | nonDistributiveVun | In the same compounds a fine or donation also licenses vun with lopa without distribution.
theorem nonDistributiveVun (n u : String) (hn : n ∈ ["dvi", "tri"])
    (hu : u ∈ ["pāda", "śata"]) (t : Transaction) :
    amount [n, u] false t = [(n ++ String.mk u.toList.dropLast, .vun)] ↔
      t = .fine ∨ t = .donation := by
  cases t <;> simp only [amount, hn, hu] <;> simp

theorem amountBoundaries :
    amount ["dvi", "pāda"] false .ordinary = [] ∧
    amount ["pāda"] true .ordinary = [] ∧
    amount ["dvi", "māṣa"] true .ordinary = [] ∧
    amount ["śata", "dvi"] true .fine = [] ∧
    amount ["tri", "śata"] false .donation = [("triśat", .vun)] := by decide

/-!
### kan (3–6)

The six selected sthūlādi lexemes include two gaṇa restrictions.
A derivational history runs innermost to outermost. For 5 we check the
observable exclusion with an explicit half expression. We leave open
the Kāśikā's discussion of whether this blocks a separate svārthika kan.
-/

inductive Layer where
  | kta | ktavatu | nac | inun | nini | other
  deriving DecidableEq, Repr

inductive Domain where
  | sesame | rice | covering | metre | other
  deriving DecidableEq, Repr

inductive KanReading where
  | variety (d : Domain)
  | result (complete : Bool) (modifier : Option String)
  | denotation (d : Domain)
  deriving DecidableEq, Repr

def kanChoices (s : String) (history : List Layer) (reading : KanReading) : List Ending :=
  match reading with
  | .variety d =>
    if s ∈ ["sthūla", "aṇu", "māṣa", "iṣu"] ∨
       (s = "kṛṣṇa" ∧ d = .sesame) ∨ (s = "yava" ∧ d = .rice) then [.kan] else []
  | .result complete modifier =>
    if history.getLast? = some .kta ∧ complete = false ∧
        modifier ∉ [some "sāmi", some "ardha", some "nema"] then [.kan] else []
  | .denotation d => if s = "bṛhatī" ∧ d = .covering then [.kan] else []

-- coverage: 5.4.3 | varietyConditions | Six sthūlādi bases in the variety reading, including the sesame and rice restrictions.
theorem varietyConditions (d : Domain) :
    kanChoices "sthūla" [] (.variety d) = [.kan] ∧
    kanChoices "aṇu" [] (.variety d) = [.kan] ∧
    kanChoices "māṣa" [] (.variety d) = [.kan] ∧
    kanChoices "iṣu" [] (.variety d) = [.kan] ∧
    (kanChoices "kṛṣṇa" [] (.variety d) = [.kan] ↔ d = .sesame) ∧
    (kanChoices "yava" [] (.variety d) = [.kan] ↔ d = .rice) := by
  cases d <;> decide

-- coverage: 5.4.4 | incompleteResult | For unmodified result readings kan requires an outermost kta and incomplete attainment.
theorem incompleteResult (s : String) (h : List Layer) (c : Bool) :
    kanChoices s h (.result c none) = [.kan] ↔ h.getLast? = some .kta ∧ c = false := by
  simp [kanChoices]

-- coverage: 5.4.5 | explicitHalf | With an incomplete result and final kta, sāmi, ardha and nema suppress the kan proposal.
theorem explicitHalf (s m : String) (h : List Layer) :
    kanChoices s (h ++ [.kta]) (.result false (some m)) = [] ↔
      m = "sāmi" ∨ m = "ardha" ∨ m = "nema" := by
  simp [kanChoices]
  by_cases h₁ : m = "sāmi" <;> by_cases h₂ : m = "ardha" <;> simp [h₁, h₂]

theorem ktaBoundaries :
    kanChoices "bhinna" [.kta] (.result false none) = [.kan] ∧
    kanChoices "chinna" [.kta] (.result true none) = [] ∧
    kanChoices "kṛta" [.kta] (.result false (some "ardha")) = [] ∧
    kanChoices "bhukta" [.kta] (.result false (some "sāmi")) = [] ∧
    kanChoices "kṛtavat" [.ktavatu] (.result false none) = [] := by decide

-- coverage: 5.4.6 | coveringOnly | Svārthika kan in the bṛhatī covering reading excludes the metre reading.
theorem coveringOnly (s : String) (d : Domain) :
    kanChoices s [] (.denotation d) = [.kan] ↔ s = "bṛhatī" ∧ d = .covering := by
  simp [kanChoices]

/-!
### kha and cha (7–10)

The Kāśikā explicitly makes 7 and 9 obligatory here. In 8 the excluded
combination is feminine *and* directional. A jāti-bearer in 9 is an
individual manifesting the class. For 10 the bahuvrīhi similarity sense
is distinguished from a tatpuruṣa denoting a literal place.
-/

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq, Repr

inductive Compound where
  | tatpurusa | bahuvrihi
  deriving DecidableEq, Repr

inductive Source where
  | lexical (s : String)
  | rooted (preverb root : String)
  | compound (kind : Compound) (first last : String)
  deriving DecidableEq, Repr

inductive Reading where
  | direction | bearer | abstractClass | counterpart | place | other
  deriving DecidableEq, Repr

def khaCha (source : Source) (sense : Reading) (gender : Gender) : List Ending :=
  match source with
  | .lexical s =>
    if s ∈ ["aṣaḍakṣa", "āśitaṅgu", "alaṃkarman", "alaṃpuruṣa"] then [.kha] else []
  | .rooted _ root =>
    if root = "añc" ∧ ¬ (sense = .direction ∧ gender = .feminine)
    then [.bare, .kha] else []
  | .compound kind _ last =>
    if last = "adhi" ∧ kind = .tatpurusa then [.kha]
    else if last = "jāti" ∧ sense = .bearer then [.cha]
    else if last = "sthāna" ∧ kind = .bahuvrihi ∧ sense = .counterpart
      then [.bare, .cha] else []

-- coverage: 5.4.7 | adhiAndLexemes | Four named lexical bases and tatpuruṣas with final adhi receive only kha.
theorem adhiAndLexemes (s : Reading) (g : Gender) (x : String) :
    khaCha (.compound .tatpurusa x "adhi") s g = [.kha] ∧
    khaCha (.lexical "aṣaḍakṣa") s g = [.kha] ∧
    khaCha (.lexical "āśitaṅgu") s g = [.kha] ∧
    khaCha (.lexical "alaṃkarman") s g = [.kha] ∧
    khaCha (.lexical "alaṃpuruṣa") s g = [.kha] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 5.4.8 | ancOptional | Among analysed root-final bases optional kha after añc excludes exactly feminine direction uses.
theorem ancOptional (p r : String) (s : Reading) (g : Gender) :
    khaCha (.rooted p r) s g = [.bare, .kha] ↔
      r = "añc" ∧ ¬ (s = .direction ∧ g = .feminine) := by
  simp [khaCha]

-- coverage: 5.4.9 | jatiBearer | A jāti-final compound takes cha alone for a bearer of the class, excluding abstract class reference.
theorem jatiBearer (x : String) (s : Reading) (g : Gender) (k : Compound) :
    khaCha (.compound k x "jāti") s g = [.cha] ↔ s = .bearer := by
  have h₁ : ("jāti" : String) ≠ "adhi" := by decide
  have h₂ : ("jāti" : String) ≠ "sthāna" := by decide
  simp [khaCha, h₁, h₂]

-- coverage: 5.4.10 | sthanaSimilarity | Optional cha requires the sthāna-final bahuvrīhi counterpart reading.
theorem sthanaSimilarity (k : Compound) (x : String) (s : Reading) (g : Gender) :
    khaCha (.compound k x "sthāna") s g = [.bare, .cha] ↔
      k = .bahuvrihi ∧ s = .counterpart := by
  have h₁ : ("sthāna" : String) ≠ "adhi" := by decide
  have h₂ : ("sthāna" : String) ≠ "jāti" := by decide
  simp [khaCha, h₁, h₂]

theorem nominalBoundaries :
    khaCha (.compound .tatpurusa "adhi" "rājan") .other .masculine = [] ∧
    khaCha (.rooted "pra" "añc") .direction .feminine = [] ∧
    khaCha (.rooted "pra" "añc") .other .feminine = [.bare, .kha] ∧
    khaCha (.rooted "ud" "añc") .direction .neuter = [.bare, .kha] ∧
    khaCha (.compound .tatpurusa "brāhmaṇa" "jāti") .abstractClass .feminine = [] ∧
    khaCha (.compound .tatpurusa "go" "sthāna") .place .neuter = [] ∧
    khaCha (.compound .bahuvrihi "pitṛ" "sthāna") .counterpart .masculine = [.bare, .cha] := by
  decide

/-!
### Degree (11–12)

The source word is supplied *before* the comparative or superlative.
P. 1.1.22 identifies tarap and tamap as gha. See also the Kāśikā on 11–12
for the restriction on what is intensified and the two Vedic alternatives.
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.22/
-/

inductive WordClass where
  | nominal | finiteVerb | indeclinable
  deriving DecidableEq, Repr

inductive Comparison where
  | tarap | tamap | iyasun | isthan | none
  deriving DecidableEq, Repr

inductive Target where
  | action | quality | substance
  deriving DecidableEq, Repr

inductive Register where
  | classical | vedic
  deriving DecidableEq, Repr

def degree (word : String) (cls : WordClass) (c : Comparison) (t : Target)
    (reg : Register) : List Ending :=
  if (word = "kim" ∨ word.toList.getLast? = some 'e' ∨
       cls = .finiteVerb ∨ cls = .indeclinable) ∧
      (c = .tarap ∨ c = .tamap) ∧ t ≠ .substance then
    match reg with
    | .classical => [.longAmu]
    | .vedic => [.longAmu, .shortAmu]
  else []

-- coverage: 5.4.11 | longDegree | Āmu after either gha suffix on kim, e-final, finite or indeclinable sources with action or quality as target.
theorem longDegree (w : String) (cls : WordClass) (c : Comparison) (t : Target)
    (reg : Register) :
    Ending.longAmu ∈ degree w cls c t reg ↔
      (w = "kim" ∨ w.toList.getLast? = some 'e' ∨ cls = .finiteVerb ∨ cls = .indeclinable) ∧
      (c = .tarap ∨ c = .tamap) ∧ t ≠ .substance := by
  unfold degree
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => by cases reg <;> decide⟩
  · rename_i h
    exact ⟨fun hmem => (nomatch hmem), fun p => False.elim (h p)⟩

-- coverage: 5.4.12 | vedicDegree | Vedic amu is additional and available exactly where classical āmu is available.
theorem vedicDegree (w : String) (cls : WordClass) (c : Comparison) (t : Target)
    (reg : Register) :
    Ending.shortAmu ∈ degree w cls c t reg ↔
      reg = .vedic ∧ Ending.longAmu ∈ degree w cls c t .classical := by
  unfold degree
  split <;> cases reg <;> simp

theorem degreeBoundaries :
    degree "kim" .nominal .tarap .quality .classical = [.longAmu] ∧
    degree "pūrvāhṇe" .nominal .tamap .quality .classical = [.longAmu] ∧
    degree "pacati" .finiteVerb .tarap .action .classical = [.longAmu] ∧
    degree "uccais" .indeclinable .tamap .substance .vedic = [] ∧
    degree "pra" .indeclinable .tarap .action .vedic = [.longAmu, .shortAmu] ∧
    degree "pra" .indeclinable .iyasun .action .vedic = [] ∧
    degree "nara" .nominal .tarap .action .vedic = [] := by decide

/-!
### Two named stems and two derivational histories (13–16)

Follow the Kāśikā's distinction between the two lexical bases ending in
-in and the formations of 3.3.43–44. A previous ṇac or inuṇ buried below
another suffix does not count as the ending. No productivity claim is made
for the attestation or segmentation of these prior derivatives.
-/

inductive Denotation where
  | fish | person | event | other
  deriving DecidableEq, Repr

def selfSuffix (stem : String) (history : List Layer) (g : Gender)
    (den : Denotation) : List Ending :=
  match history.getLast? with
  | some .nac => if g = .feminine then [.anj] else []
  | some .inun => [.an]
  | _ =>
    if stem = "anugādin" then [.thak]
    else if stem = "visārin" ∧ den = .fish then [.an]
    else []

-- coverage: 5.4.13 | lexicalThak | Among named -in stems with ṇini history, the ṭhak proposal isolates anugādin regardless of gender or referent.
theorem lexicalThak (w : String) (g : Gender) (d : Denotation) (h : List Layer) :
    selfSuffix w (h ++ [.nini]) g d = [.thak] ↔ w = "anugādin" := by
  simp only [selfSuffix, List.getLast?_concat]
  by_cases h₁ : w = "anugādin"
  · simp [h₁]
  · rw [if_neg h₁]
    split <;> simp [h₁]

-- coverage: 5.4.14 | finalNac | An outermost ṇac permits añ exactly in feminine use, independently of earlier layers.
theorem finalNac (w : String) (g : Gender) (d : Denotation) (h : List Layer) :
    selfSuffix w (h ++ [.nac]) g d = [.anj] ↔ g = .feminine := by
  simp [selfSuffix]

-- coverage: 5.4.15 | finalInun | An outermost inuṇ takes aṇ, with no feminine restriction inherited from the previous rule.
theorem finalInun (w : String) (g : Gender) (d : Denotation) (h : List Layer) :
    selfSuffix w (h ++ [.inun]) g d = [.an] := by
  simp [selfSuffix]

-- coverage: 5.4.16 | fishOnly | On visārin with ṇini history aṇ requires the fish referent.
theorem fishOnly (g : Gender) (d : Denotation) (h : List Layer) :
    selfSuffix "visārin" (h ++ [.nini]) g d = [.an] ↔ d = .fish := by
  have hn : ("visārin" : String) ≠ "anugādin" := by decide
  simp [selfSuffix, hn]

theorem lexicalBoundaries :
    selfSuffix "anugādin" [.nini] .masculine .person = [.thak] ∧
    selfSuffix "visārin" [.nini] .masculine .person = [] ∧
    selfSuffix "visārin" [.nini] .masculine .fish = [.an] := by decide

theorem buriedSuffix (w : String) (h : List Layer) (g : Gender) (d : Denotation)
    (h₁ : w ≠ "anugādin") (h₂ : w ≠ "visārin") :
    selfSuffix w (h ++ [.other]) g d = [] := by
  simp [selfSuffix, h₁, h₂]

/-!
### Adverbial counts (17–20)

The Kāśikā on 17 counts the occurrences (including the first) of actions
of one kind by one actor. A separate target prevents a count of agents
or a nominal count of actions from being interpreted as frequency.
On 19 the single occurrence needs no repetition. See also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.19.htm

Each record represents one occurrence. The exact numeral lexicon is
deliberately small. The caller's choice of bahu supplies the judgement
'many'. We require repetition without defining a lexical threshold for
many. For 20, 'near' is operationalised by a contextual time window
containing every occurrence. Its size and units are external parameters.
-/

structure Event where
  actor : Nat
  action : String
  time : Nat
  deriving DecidableEq, Repr

inductive CountScope where
  | frequency | agents | nominalActions
  deriving DecidableEq, Repr

def homogeneous : List Event → Bool
  | [] => false
  | e :: es => es.all fun x => decide (x.actor = e.actor ∧ x.action = e.action)

def closeWithin (es : List Event) (window : Nat) : Bool :=
  es.all fun x => es.all fun y => decide (x.time ≤ y.time + window)

theorem closeWithinIff (es : List Event) (window : Nat) :
    closeWithin es window = true ↔ ∀ x ∈ es, ∀ y ∈ es, x.time ≤ y.time + window := by
  simp [closeWithin]

def cardinal : String → Option Nat
  | "eka" => some 1
  | "dvi" => some 2
  | "tri" => some 3
  | "catur" => some 4
  | "pañca" => some 5
  | "sapta" => some 7
  | "daśa" => some 10
  | "śata" => some 100
  | _ => none

/-- Called only for positive exact numerals whose cardinality has been checked. -/
private def exactStep (w : String) (n : Nat) : Step :=
  if n = 1 then ("sakṛt", .suc)
  else if n ≤ 4 then (w, .suc)
  else (w, .krtvasuc)

def frequencies (w : String) (scope : CountScope) (es : List Event) (window : Nat) :
    List Step :=
  if scope = .frequency ∧ homogeneous es = true then
    if w = "bahu" then
      if 2 ≤ es.length then
        if closeWithin es window then [(w, .krtvasuc), (w, .dha)] else [(w, .krtvasuc)]
      else []
    else if some es.length = cardinal w then [exactStep w es.length] else []
  else []

private theorem countShape (w : String) (n : Nat) (es : List Event) (window : Nat)
    (hw : cardinal w = some n) :
    frequencies w .frequency es window = [exactStep w n] ↔
      homogeneous es = true ∧ es.length = n := by
  have hb : w ≠ "bahu" := by
    intro h
    subst w
    have hh : cardinal "bahu" = none := by decide
    rw [hh] at hw
    contradiction
  by_cases hn : es.length = n <;> by_cases hm : homogeneous es = true <;>
    simp [frequencies, hb, hw, hn, hm]

-- coverage: 5.4.17 | repeatedAction | For supported exact numerals of at least five, kṛtvasuc requires the right number of same-kind occurrences by one actor.
theorem repeatedAction (w : String) (n : Nat) (e : Event) (es : List Event) (window : Nat)
    (hw : cardinal w = some n) (hn : 5 ≤ n) :
    frequencies w .frequency (e :: es) window = [(w, .krtvasuc)] ↔
      (∀ x ∈ es, x.actor = e.actor ∧ x.action = e.action) ∧ (e :: es).length = n := by
  have h₁ : n ≠ 1 := by omega
  have h₂ : ¬ n ≤ 4 := by omega
  simpa [exactStep, h₁, h₂, homogeneous] using countShape w n (e :: es) window hw

-- coverage: 5.4.18 | smallNumbers | Dvi, tri and catur give suc alone under the respective counts and homogeneity conditions.
theorem smallNumbers (es : List Event) (window : Nat) :
    (frequencies "dvi" .frequency es window = [("dvi", .suc)] ↔
      homogeneous es = true ∧ es.length = 2) ∧
    (frequencies "tri" .frequency es window = [("tri", .suc)] ↔
      homogeneous es = true ∧ es.length = 3) ∧
    (frequencies "catur" .frequency es window = [("catur", .suc)] ↔
      homogeneous es = true ∧ es.length = 4) := by
  exact ⟨countShape "dvi" 2 es window (by decide), countShape "tri" 3 es window (by decide),
    countShape "catur" 4 es window (by decide)⟩

-- coverage: 5.4.19 | singleOccurrence | Eka as a frequency gives the substituted sakṛt plus suc exactly on singleton event lists.
theorem singleOccurrence (es : List Event) (window : Nat) :
    frequencies "eka" .frequency es window = [("sakṛt", .suc)] ↔ ∃ e, es = [e] := by
  change frequencies "eka" .frequency es window = [exactStep "eka" 1] ↔ _
  rw [countShape "eka" 1 es window (by decide)]
  cases es with
  | nil => simp
  | cons e rest => cases rest <;> simp [homogeneous]

-- coverage: 5.4.20 | bahuOptions | Repeated bahu retains kṛtvasuc and admits dhā exactly when every pair of times lies within a contextual window.
theorem bahuOptions (es : List Event) (window : Nat) (hm : homogeneous es = true)
    (hn : 2 ≤ es.length) :
    ("bahu", Ending.krtvasuc) ∈ frequencies "bahu" .frequency es window ∧
    (("bahu", Ending.dha) ∈ frequencies "bahu" .frequency es window ↔
      ∀ x ∈ es, ∀ y ∈ es, x.time ≤ y.time + window) := by
  rw [← closeWithinIff]
  cases hc : closeWithin es window <;> simp [frequencies, hm, hn, hc]

theorem otherTargets (w : String) (es : List Event) (window : Nat) :
    frequencies w .agents es window = [] ∧ frequencies w .nominalActions es window = [] := by
  simp [frequencies]

theorem incompatibleOccurrences (w : String) (a b : Event) (rest : List Event) (window : Nat)
    (h : b.actor ≠ a.actor ∨ b.action ≠ a.action) :
    frequencies w .frequency (a :: b :: rest) window = [] := by
  rcases h with ha | hk
  · simp [frequencies, homogeneous, ha]
  · simp [frequencies, homogeneous, hk]

def meals : List Event := [0, 1, 2, 3, 4].map fun t => ⟨1, "eat", t⟩

theorem frequencyBoundaries :
    frequencies "pañca" .frequency meals 2 = [("pañca", .krtvasuc)] ∧
    frequencies "catur" .frequency meals 4 = [] ∧
    frequencies "bhūri" .frequency meals 4 = [] ∧
    frequencies "bahu" .frequency meals 4 = [("bahu", .krtvasuc), ("bahu", .dha)] ∧
    frequencies "bahu" .frequency meals 3 = [("bahu", .krtvasuc)] ∧
    frequencies "bahu" .frequency [⟨1, "eat", 0⟩] 4 = [] ∧
    frequencies "eka" .agents [⟨1, "eat", 0⟩] 4 = [] := by decide

end Panini.Batch.B115
