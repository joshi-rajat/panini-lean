import Std

/-!
# A 1.4.100–110 and 2.1.1–9, restricted models

Text and anuvṛtti from the project's pinned recension
<https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt>.
The results are about typed affix occurrences, identified participants,
segmented utterances and small dependency structures. No recovery of
these inputs from unanalysed text is assumed.

The two ordered inventories follow A 3.4.78 and 4.1.2. See the discussions
of the triplets in *Vyākaraṇa-praveśaḥ*
<https://learnsanskrit.org/vyakarana/tinanta/tin/> and
<https://www.learnsanskrit.org/vyakarana/subanta/sup/>.
For the āna substitutes see Katre and the Kāśikā on 1.4.100
<https://sanskritdictionary.com/panini/1-4-100>.
-/

namespace Panini.Batch.B018

/-! ## Ordered affixes and triplets -/

abbrev Ting := Fin 18
abbrev Sup := Fin 21

/-- Underlying forms before marker deletion. Position distinguishes homonyms. -/
def tingNames : Vector String 18 :=
  #v["tip", "tas", "jhi", "sip", "thas", "tha", "mip", "vas", "mas",
     "ta", "ātām", "jha", "thās", "āthām", "dhvam", "iṭ", "vahi", "mahiṅ"]

def supNames : Vector String 21 :=
  #v["su̐", "au", "jas", "am", "auṭ", "śas", "ṭā", "bhyām", "bhis",
     "ṅe", "bhyām", "bhyas", "ṅasi̐", "bhyām", "bhyas",
     "ṅas", "os", "ām", "ṅi", "os", "sup"]

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive Person where
  | prathama | madhyama | uttama
  deriving DecidableEq, Repr

inductive Vacana where
  | eka | dvi | bahu
  deriving DecidableEq, Repr

/-- The participles here are specifically substitutes for l. -/
inductive Affix where
  | ting (i : Ting)
  | sup (i : Sup)
  | shanac | kanac | shatr
  deriving DecidableEq, Repr

def Pada.start : Pada → Nat
  | .parasmai => 0
  | .atmane => 9

def Person.row : Person → Nat
  | .prathama => 0
  | .madhyama => 1
  | .uttama => 2

def Vacana.col : Vacana → Nat
  | .eka => 0
  | .dvi => 1
  | .bahu => 2

def selectTing (p : Pada) (h : Person) (v : Vacana) : Ting :=
  ⟨p.start + 3 * h.row + v.col, by cases p <;> cases h <;> cases v <;> decide⟩

def selectSup (r : Fin 7) (v : Vacana) : Sup :=
  ⟨3 * r.val + v.col, by cases v <;> simp [Vacana.col] <;> omega⟩

def padaAt (i : Ting) : Pada :=
  if i.val < 9 then .parasmai else .atmane

def padaOf : Affix → Option Pada
  | .ting i => some (padaAt i)
  | .shanac | .kanac => some .atmane
  | .shatr => some .parasmai
  | .sup _ => none

def personAt (i : Ting) : Person :=
  match (i.val / 3) % 3 with
  | 0 => .prathama
  | 1 => .madhyama
  | _ => .uttama

def numberAt (i : Nat) : Vacana :=
  match i % 3 with
  | 0 => .eka
  | 1 => .dvi
  | _ => .bahu

def caseAt (i : Sup) : Fin 7 :=
  ⟨i.val / 3, by omega⟩

-- coverage: 1.4.100 | atmaneSelection | All nine finite positions in the second series and the two āna substitutes for l, contrasted with the first series and śatṛ.
theorem atmaneSelection :
    (∀ (p : Pada) (h : Person) (v : Vacana),
      padaOf (.ting (selectTing p h v)) = some .atmane ↔ p = .atmane) ∧
    padaOf .shanac = some .atmane ∧ padaOf .kanac = some .atmane ∧
    padaOf .shatr ≠ some .atmane := by
  refine ⟨?_, rfl, rfl, by decide⟩
  intro p h v
  cases p <;> cases h <;> cases v <;> decide

-- coverage: 1.4.101 | personTriplets | Person recovered from the zero-based triple index, resetting after the first nine tiṅ positions.
theorem personTriplets (p : Pada) (h : Person) (v : Vacana) :
    personAt (selectTing p h v) = h := by
  cases p <;> cases h <;> cases v <;> decide

-- coverage: 1.4.102 | verbalColumns | Singular, dual and plural recovered in each of the six verbal triplets.
theorem verbalColumns (p : Pada) (h : Person) (v : Vacana) :
    numberAt (selectTing p h v).val = v := by
  cases p <;> cases h <;> cases v <;> decide

-- coverage: 1.4.103 | nominalColumns | The same number classifier recovers the column of each of seven sup triplets and preserves the triplet.
theorem nominalColumns (r : Fin 7) (v : Vacana) :
    caseAt (selectSup r v) = r ∧ numberAt (selectSup r v).val = v := by
  cases v <;> revert r <;> decide

/-- A vibhakti is a triplet. Its members retain their individual number. -/
inductive Triplet where
  | verbal (p : Pada) (h : Person)
  | nominal (r : Fin 7)
  deriving DecidableEq, Repr

def Triplet.member : Triplet → Vacana → Affix
  | .verbal p h, v => .ting (selectTing p h v)
  | .nominal r, v => .sup (selectSup r v)

def classify : Affix → Option (Triplet × Vacana)
  | .ting i => some (.verbal (padaAt i) (personAt i), numberAt i.val)
  | .sup i => some (.nominal (caseAt i), numberAt i.val)
  | _ => none

theorem classifyVerbal (p : Pada) (h : Person) (v : Vacana) :
    classify (.ting (selectTing p h v)) = some (.verbal p h, v) := by
  have hp : padaAt (selectTing p h v) = p := by
    cases p <;> cases h <;> cases v <;> decide
  simp [classify, hp, personTriplets, verbalColumns]

theorem classifyMember (t : Triplet) (v : Vacana) :
    classify (t.member v) = some (t, v) := by
  cases t with
  | verbal p h => exact classifyVerbal p h v
  | nominal r =>
    simp [Triplet.member, classify, (nominalColumns r v).1, (nominalColumns r v).2]

-- coverage: 1.4.104 | vibhaktiRoundTrip | Grouping by vibhakti and number reconstructs every tiṅ and sup occurrence, excluding participles.
theorem vibhaktiRoundTrip (a : Affix) :
    (classify a).map (fun x => x.1.member x.2) =
      match a with
      | .ting _ | .sup _ => some a
      | _ => none := by
  cases a with
  | ting i => revert i; decide
  | sup i => revert i; decide
  | _ => rfl

/-- A spelling alone cannot determine the vibhakti. -/
theorem distinctDualSlots :
    supNames.get (selectSup 2 .dvi) = "bhyām" ∧
    supNames.get (selectSup 3 .dvi) = "bhyām" ∧
    classify (.sup (selectSup 2 .dvi)) ≠ classify (.sup (selectSup 3 .dvi)) := by
  decide

/-!
## Person agreement

Following Cardona, *Derivation and interpretation*, discussion of
1.4.105, 107 and 108, <https://sanskritlibrary.org/syntaxParis/papers/cardonaDer.pdf>,
the verb's reference index is the participant expressed by the ending.
This need not be the agent. There is at most one pronoun under consideration,
so coordinated controllers are outside the model. The possibility of an
understood pronoun is different from there being no available controller.

The paired construction follows the Kāśikā and Katre on 1.4.106
<https://sanskritdictionary.com/panini/1-4-106>. We model selection of the
underlying endings, leaving root-specific replacements and tense rules aside.
-/

inductive Stem where
  | yusmad | asmad | other
  deriving DecidableEq, Repr

inductive Realization where
  | spoken | understood
  deriving DecidableEq, Repr

structure Associate where
  stem : Stem
  participant : Nat
  presence : Realization
  deriving DecidableEq, Repr

/-- A resolved candidate can be overt or supplied by the context. -/
def agree (target : Nat) : Option Associate → Person
  | none => .prathama
  | some a =>
    if a.participant = target then
      match a.stem with
      | .yusmad => .madhyama
      | .asmad => .uttama
      | .other => .prathama
    else .prathama

def ordinary (p : Pada) (v : Vacana) (target : Nat) (a : Option Associate) : Affix :=
  .ting (selectTing p (agree target a) v)

-- coverage: 1.4.105 | yusmadAgreement | A single coreferential yuṣmad selects a madhyama ending in either series, overt or understood.
theorem yusmadAgreement (p : Pada) (v : Vacana) (i : Nat) (k : Realization) :
    classify (ordinary p v i (some ⟨.yusmad, i, k⟩)) =
      some (.verbal p .madhyama, v) := by
  simp [ordinary, agree, classifyVerbal]

-- coverage: 1.4.107 | asmadAgreement | Coreferential asmad selects an uttama ending independently of pronunciation and series.
theorem asmadAgreement (p : Pada) (v : Vacana) (i : Nat) (k : Realization) :
    classify (ordinary p v i (some ⟨.asmad, i, k⟩)) =
      some (.verbal p .uttama, v) := by
  simp [ordinary, agree, classifyVerbal]

-- coverage: 1.4.108 | residualAgreement | Ordinary prathama precisely when every coreferential candidate in the one-associate model has neither personal stem.
theorem residualAgreement (p : Pada) (v : Vacana) (i : Nat) (a : Option Associate) :
    classify (ordinary p v i a) = some (.verbal p .prathama, v) ↔
    ∀ x, a = some x → x.participant = i → x.stem ≠ .yusmad ∧ x.stem ≠ .asmad := by
  cases a with
  | none => simp [ordinary, classifyVerbal, agree]
  | some x =>
    obtain ⟨s, j, k⟩ := x
    by_cases h : j = i <;> cases s <;> simp [ordinary, classifyVerbal, agree, h]

theorem unrelatedPronoun (p : Pada) (v : Vacana) (i j : Nat)
    (hne : j ≠ i) (k : Realization) (s : Stem) :
    ordinary p v i (some ⟨s, j, k⟩) = ordinary p v i none := by
  simp [ordinary, agree, hne]

inductive Accompaniment where
  | manya | other
  deriving DecidableEq, Repr

/-- Ordinary speech in this frame has the quoted speaker as subject of
the action and the addressee as subject of the accompanying verb.
The pair is returned in action, attendant order. Both candidates for the
attendant are assumed to take ātmanepada. -/
def quotedPair (joke : Bool) (verb : Accompaniment) (p : Pada)
    (actionN attendantN : Vacana) : Affix × Affix :=
  if joke && verb == .manya then
    (.ting (selectTing p .madhyama actionN), .ting (selectTing .atmane .uttama .eka))
  else
    (ordinary p actionN 0 (some ⟨.asmad, 0, .understood⟩),
     ordinary .atmane attendantN 1 (some ⟨.yusmad, 1, .understood⟩))

-- coverage: 1.4.106 | jokingPair | In a quoted pair only teasing with manya switches the action to madhyama and fixes the attendant at uttama singular.
theorem jokingPair (joke : Bool) (verb : Accompaniment) (p : Pada) (m n : Vacana) :
    let pair := quotedPair joke verb p m n
    (classify pair.1 = some (.verbal p .madhyama, m) ∧
     classify pair.2 = some (.verbal .atmane .uttama, .eka)) ↔
    joke = true ∧ verb = .manya := by
  cases joke <;> cases verb <;> simp [quotedPair, ordinary, agree, classifyVerbal]

theorem quotedContrasts :
    quotedPair true .manya .atmane .eka .eka =
      (.ting 12, .ting 15) ∧
    quotedPair false .manya .atmane .eka .eka =
      (.ting 15, .ting 12) ∧
    tingNames.get 12 = "thās" ∧ tingNames.get 15 = "iṭ" := by
  decide

/-!
## Neighbouring sounds in a single utterance

Times are in half-mora units following the Kāśikā's analysis of saṃhitā
as discussed in Ciotti, *On (the) sandhi between the Tamil and Sanskrit
grammatical traditions*, p. 97
<https://cris.unibo.it/bitstream/11585/945345/2/Ciotti_2017_On_the_Sandhi_between_the_Tamil_and_Sanskrit.pdf>.
For avasāna we choose the end-of-utterance reading, cf. Kāśikā on 1.4.110
<https://vedicreader.com/v/s/1.4.110>. A list is one independently delimited
utterance. No assumption about what constitutes a pause in real audio is made.
-/

structure Segment where
  sound : String
  onset : Nat
  duration : Nat
  deriving DecidableEq, Repr

inductive Junction where
  | samhita | avasana
  deriving DecidableEq, Repr

/-- Internal gaps other than half a mora receive neither designation here. -/
def boundary (x : Segment) : List Segment → Option Junction
  | [] => some .avasana
  | y :: _ => if y.onset = x.onset + x.duration + 1 then some .samhita else none

def boundaries : List Segment → List (Option Junction)
  | [] => []
  | x :: xs => boundary x xs :: boundaries xs

-- coverage: 1.4.109 | closestContact | Contact at the next sound exactly one half-mora after offset in an already segmented utterance.
theorem closestContact (x : Segment) (tail : List Segment) :
    boundary x tail = some .samhita ↔
    ∃ y rest, tail = y :: rest ∧ y.onset = x.onset + x.duration + 1 := by
  cases tail with
  | nil => simp [boundary]
  | cons y ys =>
    by_cases h : y.onset = x.onset + x.duration + 1 <;> simp [boundary, h]

theorem endOnly (x : Segment) (tail : List Segment) :
    boundary x tail = some .avasana ↔ tail = [] := by
  cases tail with
  | nil => simp [boundary]
  | cons y ys =>
    by_cases h : y.onset = x.onset + x.duration + 1 <;> simp [boundary, h]

-- coverage: 1.4.110 | oneFinalPause | Every nonempty supplied utterance has exactly one avasāna, independently of the internal gaps.
theorem oneFinalPause (x : Segment) (xs : List Segment) :
    (boundaries (x :: xs)).count (some .avasana) = 1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [boundaries, List.count_cons]
    by_cases h : y.onset = x.onset + x.duration + 1 <;> simp [boundary, h, ih]

theorem contactGapAndEnd :
    boundaries [⟨"i", 0, 2⟩, ⟨"a", 3, 2⟩, ⟨"t", 7, 1⟩] =
      [some .samhita, none, some .avasana] := by
  decide

/-!
## Connected words, vocative accent and compound headings

We use a direct dependency between two distinct word tokens as a restricted
witness of sāmarthya. The graph contains only relevant semantic relations
in a given analysis. Mere adjacency cannot create an edge. This does not
analyse ekārthībhāva in general. For 2.1.1–5 see the Kāśikā and Katre
on 2.1.2 <https://sanskritdictionary.com/panini/2-1-2>, the discussion of
ordinary subanta pairs in <https://learnsanskrit.org/vyakarana/samasa/introduction/>
and Siddhāntakaumudī 647–651
<https://www.premabase.com/siddhanta-kaumudi/p17/textbook/index.html>.

Only the 2.1 portion of the samāsa heading is modelled. The endpoint of
the avyayībhāva heading follows the pinned recension, with 2.1.22 opening
tatpuruṣa. No treatment of Vedic verbal compounds is attempted.
-/

structure Word where
  token : Nat
  stem : String
  ending : Affix
  deriving DecidableEq, Repr

abbrev Dependencies := List (Nat × Nat)

def linked (g : Dependencies) (x y : Word) : Bool :=
  decide (x.token ≠ y.token ∧
    ((x.token, y.token) ∈ g ∨ (y.token, x.token) ∈ g))

def nominalRow (w : Word) : Option (Fin 7) :=
  match classify w.ending with
  | some (.nominal r, _) => some r
  | _ => none

theorem nominalRowSup (t : Nat) (s : String) (i : Sup) :
    nominalRow ⟨t, s, .sup i⟩ = some (caseAt i) := rfl

theorem nominalRowExists (w : Word) :
    (nominalRow w).isSome = true ↔ ∃ i, w.ending = .sup i := by
  obtain ⟨t, s, a⟩ := w
  cases a <;> simp [nominalRow, classify]

inductive Operation where
  | accent | retroflexion
  deriving DecidableEq, Repr

/-- Restrict the left dependent to a genitive and the addressed nominal
to a prathamā form. Inputs are adjoining inflecting nouns. The output
partitions the two words into domains for just the queried operation. -/
def domains (g : Dependencies) (x y : Word) (addressed : Bool)
    (op : Operation) : List (List Word) :=
  if linked g x y && addressed && op == .accent &&
      nominalRow x == some 5 && nominalRow y == some 0 then
    [[x, y]]
  else
    [[x], [y]]

-- coverage: 2.1.2 | vocativeDomain | A connected genitive and following addressed prathamā noun form one accent domain only for the accent query.
theorem vocativeDomain (g : Dependencies) (i j : Nat) (s t : String) (v w : Vacana)
    (addressed : Bool) (op : Operation) :
    let x : Word := ⟨i, s, .sup (selectSup 5 v)⟩
    let y : Word := ⟨j, t, .sup (selectSup 0 w)⟩
    domains g x y addressed op = [[x, y]] ↔
      (i ≠ j ∧ ((i, j) ∈ g ∨ (j, i) ∈ g)) ∧ addressed = true ∧ op = .accent := by
  simp [domains, linked, nominalRowSup, (nominalColumns 5 v).1,
    (nominalColumns 0 w).1, and_assoc]

/-- The Kāśikā's madrāṇāṃ rājan. The token boundary survives for
non-accentual operations and for a non-vocative interpretation. -/
theorem madraKing :
    let x : Word := ⟨1, "madra", .sup (selectSup 5 .bahu)⟩
    let y : Word := ⟨2, "rājan", .sup (selectSup 0 .eka)⟩
    domains [(1, 2)] x y true .accent = [[x, y]] ∧
    domains [(1, 2)] x y true .retroflexion = [[x], [y]] ∧
    domains [(1, 2)] x y false .accent = [[x], [y]] := by
  decide

/-- The general label stands for samāsa without specifying a subtype. -/
inductive Label where
  | general | avyayibhava
  deriving DecidableEq, Repr

structure Compound where
  first : Word
  second : Word
  rule : Nat
  label : Label
  deriving DecidableEq, Repr

/-- Apply the common restrictions to an independently proposed formation
under rule 2.1.n. This function alone does not authorize a proposal.
The constituents retain their grammatical history before any sup-lopa. -/
def underHeadings (g : Dependencies) (x y : Word) (n : Nat) : Option Compound :=
  if linked g x y && (nominalRow x).isSome && (nominalRow y).isSome &&
      decide (3 < n ∧ n ≤ 72) then
    some ⟨x, y, n, if 5 < n ∧ n < 22 then .avyayibhava else .general⟩
  else none

-- coverage: 2.1.1 | unrelatedWords | In the direct-dependency model an unconnected pair can neither compound nor form a joint vocative accent domain.
theorem unrelatedWords (g : Dependencies) (x y : Word)
    (h : (x.token, y.token) ∉ g) (h' : (y.token, x.token) ∉ g)
    (n : Nat) (addressed : Bool) (op : Operation) :
    underHeadings g x y n = none ∧ domains g x y addressed op = [[x], [y]] := by
  simp [underHeadings, domains, linked, h, h']

-- coverage: 2.1.3 | samasaScope | The common heading admits independently proposed linked subanta pairs throughout its 2.1 portion after rule 3.
theorem samasaScope (g : Dependencies) (x y : Word) (n : Nat) :
    (underHeadings g x y n).isSome = true ↔
    linked g x y = true ∧ (∃ i, x.ending = .sup i) ∧ (∃ j, y.ending = .sup j) ∧
      3 < n ∧ n ≤ 72 := by
  simp [underHeadings, nominalRowExists, and_assoc]

-- coverage: 2.1.4 | bothMembersSubanta | Every successful ordinary binary proposal preserves both input members with their sup occurrences.
theorem bothMembersSubanta (g : Dependencies) (x y : Word) (n : Nat) (c : Compound)
    (h : underHeadings g x y n = some c) :
    c.first = x ∧ c.second = y ∧ ∃ i j, c.first.ending = .sup i ∧ c.second.ending = .sup j := by
  obtain ⟨_, ⟨i, hi⟩, ⟨j, hj⟩, _⟩ := (samasaScope g x y n).mp (by rw [h]; rfl)
  unfold underHeadings at h
  split at h
  · cases h
    exact ⟨rfl, rfl, i, j, hi, hj⟩
  · contradiction

-- coverage: 2.1.5 | avyayibhavaWindow | Among successful 2.1 proposals the additional avyayībhāva label is inherited precisely at rules 6 through 21.
theorem avyayibhavaWindow (g : Dependencies) (x y : Word) (n : Nat) (c : Compound)
    (h : underHeadings g x y n = some c) :
    c.label = .avyayibhava ↔ 6 ≤ n ∧ n ≤ 21 := by
  unfold underHeadings at h
  split at h
  · cases h
    by_cases hn : 5 < n ∧ n < 22 <;> simp [hn] <;> omega
  · contradiction

/-!
## A fragment of the avyayībhāva rules

See the Kāśikā on 2.1.6
<https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.6.htm>,
Siddhāntakaumudī 652, 658–663
<https://www.premabase.com/siddhanta-kaumudi/p17/textbook/index.html>,
and <https://learnsanskrit.org/vyakarana/samasa/avyayibhava/>.

The small lexicon uses a representative for each of the sixteen headings
in 2.1.6. Yogyatā (fitness), vīpsā (distribution) and non-excess belong to
the yathā heading. We distinguish them from resemblance. The semantic labels
are inputs. In particular, case licensing in the prior analysis is assumed.
The yāvat reading is restricted to
an exact correspondence between two given counts. Portion versus direction
is supplied semantically. We return ordered members as in the traditional
examples, using the normal upasarjana-first order (1.2.43, 2.2.30).
No surface sandhi, internal affix deletion or replacement of saha by sa
is performed. Failure means no analysis from these readings alone.
-/

inductive Particle where
  | adhi | upa | saha | yatha | yavat | prati
  | su | dur | nir | ati | iti | anu
  deriving DecidableEq, Repr

def Particle.name : Particle → String
  | .adhi => "adhi"
  | .upa => "upa"
  | .saha => "saha"
  | .yatha => "yathā"
  | .yavat => "yāvat"
  | .prati => "prati"
  | .su => "su"
  | .dur => "dur"
  | .nir => "nir"
  | .ati => "ati"
  | .iti => "iti"
  | .anu => "anu"

/-- Retain the underlying sup occurrence even for an indeclinable. -/
def particleWord (p : Particle) (t : Nat) (i : Sup) : Word :=
  ⟨t, p.name, .sup i⟩

inductive Reading where
  | locus | proximity | prosperity | adversity | absence | passing
  | untimely | utterance | after | fitness | distribution | withinLimit
  | succession | simultaneous | resemblance | attainment | totality | endpoint
  | correspondingCounts (standard measured : Nat)
  | smallPortion | direction
  deriving DecidableEq, Repr

def broadSense : Particle → Reading → Bool
  | .adhi, .locus | .upa, .proximity | .su, .prosperity | .dur, .adversity
  | .nir, .absence | .ati, .passing | .nir, .passing | .ati, .untimely
  | .iti, .utterance | .anu, .after | .anu, .fitness | .prati, .distribution
  | .anu, .succession | .saha, .simultaneous | .saha, .resemblance
  | .saha, .attainment | .saha, .totality | .saha, .endpoint
  | .yatha, .resemblance | .yatha, .withinLimit => true
  | _, _ => false

/-- One representative per sense in sūtra order. The tenth uses fitness
as in anurūpam. The remaining readings of yathā are tested separately. -/
def readingsOfSix : Vector (Particle × Reading) 16 :=
  #v[(.adhi, .locus), (.upa, .proximity), (.su, .prosperity), (.dur, .adversity),
     (.nir, .absence), (.ati, .passing), (.ati, .untimely), (.iti, .utterance),
     (.anu, .after), (.anu, .fitness), (.anu, .succession), (.saha, .simultaneous),
     (.saha, .resemblance), (.saha, .attainment), (.saha, .totality), (.saha, .endpoint)]

inductive License where
  | ordinary | yatha | yavat | prati
  deriving DecidableEq, Repr

def License.rule : License → Nat
  | .ordinary => 6
  | .yatha => 7
  | .yavat => 8
  | .prati => 9

def propose : Particle → Reading → Option License
  | .yatha, r =>
    if broadSense .yatha r && r != .resemblance then some .yatha else none
  | .yavat, .correspondingCounts a b => if a = b then some .yavat else none
  | .prati, .smallPortion => some .prati
  | p, r => if broadSense p r then some .ordinary else none

def License.members (q : License) (particle noun : Word) : Word × Word :=
  if q = .prati then (noun, particle) else (particle, noun)

def form (g : Dependencies) (p : Particle) (token : Nat) (i : Sup)
    (noun : Word) (r : Reading) : Option Compound :=
  (propose p r).bind fun q =>
    let members := q.members (particleWord p token i) noun
    underHeadings g members.1 members.2 q.rule

/-- The syntactic restrictions and subtype are inherited on every route,
including the one with the opposite member order. -/
theorem formationInvariant (g : Dependencies) (p : Particle) (t : Nat) (i : Sup)
    (w : Word) (r : Reading) (c : Compound) (h : form g p t i w r = some c) :
    c.label = .avyayibhava ∧
    ∃ j k, c.first.ending = .sup j ∧ c.second.ending = .sup k := by
  unfold form at h
  cases e : propose p r with
  | none => simp [e] at h
  | some q =>
    rw [e] at h
    let pair := q.members (particleWord p t i) w
    change underHeadings g pair.1 pair.2 q.rule = some c at h
    exact ⟨(avyayibhavaWindow _ _ _ _ _ h).mpr (by cases q <;> decide),
      (bothMembersSubanta _ _ _ _ _ h).2.2⟩

-- coverage: 2.1.6 | ordinaryFormation | For one representative per sense, each of the sixteen readings yields an indeclinable-first analysis exactly for a linked sup partner.
theorem ordinaryFormation (g : Dependencies) (k : Fin 16) (t : Nat) (i : Sup)
    (w : Word) :
    let sample := readingsOfSix.get k
    let x := particleWord sample.1 t i
    form g sample.1 t i w sample.2 = some ⟨x, w, 6, .avyayibhava⟩ ↔
      linked g x w = true ∧ ∃ j, w.ending = .sup j := by
  have samples : ∀ j : Fin 16,
      propose (readingsOfSix.get j).1 (readingsOfSix.get j).2 = some .ordinary := by
    decide
  simp [form, samples k, License.members, License.rule, underHeadings,
    particleWord, nominalRowExists]

-- coverage: 2.1.7 | yathaRestriction | Yathā loses the broad likeness route but keeps the within-limit reading with a linked nominal.
theorem yathaRestriction (g : Dependencies) (t : Nat) (i : Sup) (w : Word) :
    broadSense .yatha .resemblance = true ∧
    form g .yatha t i w .resemblance = none ∧
    (form g .yatha t i w .withinLimit =
      some ⟨particleWord .yatha t i, w, 7, .avyayibhava⟩ ↔
      linked g (particleWord .yatha t i) w = true ∧ ∃ j, w.ending = .sup j) := by
  simp [form, propose, broadSense, License.members, License.rule, underHeadings,
    particleWord, nominalRowExists]

-- coverage: 2.1.8 | yavatDelimitation | In a correspondence of counts the yāvat proposal succeeds exactly at equal counts with a linked nominal.
theorem yavatDelimitation (g : Dependencies) (t : Nat) (i : Sup) (w : Word)
    (a b : Nat) :
    form g .yavat t i w (.correspondingCounts a b) =
      some ⟨particleWord .yavat t i, w, 8, .avyayibhava⟩ ↔
      a = b ∧ linked g (particleWord .yavat t i) w = true ∧
        ∃ j, w.ending = .sup j := by
  by_cases h : a = b <;>
    simp [form, propose, h, License.members, License.rule, underHeadings,
      particleWord, nominalRowExists]

-- coverage: 2.1.9 | pratiPortion | The small-portion reading puts the linked sup partner before prati, while the directional reading fails in this fragment.
theorem pratiPortion (g : Dependencies) (t : Nat) (i : Sup) (w : Word) :
    form g .prati t i w .direction = none ∧
    (form g .prati t i w .smallPortion =
      some ⟨w, particleWord .prati t i, 9, .avyayibhava⟩ ↔
      linked g w (particleWord .prati t i) = true ∧ ∃ j, w.ending = .sup j) := by
  simp [form, propose, broadSense, License.members, License.rule, underHeadings,
    particleWord, nominalRowExists]

/-- Compare pratyartham (distributive) with śākaprati (a small portion).
Fixing the same tokens here isolates the change of order induced by sense.
The theorem concerns order at the compound stage, ignoring the case of
the earlier paraphrase. -/
theorem pratiOrderSwitch (g : Dependencies) (t : Nat) (i : Sup) (w : Word)
    (dep : linked g (particleWord .prati t i) w = true)
    (nom : ∃ j, w.ending = .sup j) :
    let a := particleWord .prati t i
    form g .prati t i w .distribution = some ⟨a, w, 6, .avyayibhava⟩ ∧
    form g .prati t i w .smallPortion = some ⟨w, a, 9, .avyayibhava⟩ := by
  have rev : linked g w (particleWord .prati t i) = true := by
    simp only [linked, decide_eq_true_eq] at dep ⊢
    exact ⟨Ne.symm dep.1, dep.2.symm⟩
  refine ⟨?_, (pratiPortion g t i w).2.mpr ⟨rev, nom⟩⟩
  have hn := (nominalRowExists w).mpr nom
  have hp : (nominalRow (particleWord .prati t i)).isSome = true := rfl
  simp [form, propose, broadSense, License.members, License.rule, underHeadings,
    dep, hn, hp]

def Compound.stems (c : Compound) : String × String := (c.first.stem, c.second.stem)

theorem exampleAnalyses :
    (form [(1, 2)] .adhi 1 0 ⟨2, "hari", .sup 18⟩ .locus).map Compound.stems =
      some ("adhi", "hari") ∧
    (form [(1, 2)] .yatha 1 0 ⟨2, "śakti", .sup 3⟩ .withinLimit).map Compound.stems =
      some ("yathā", "śakti") ∧
    (form [(1, 2)] .prati 1 0 ⟨2, "śāka", .sup 15⟩ .smallPortion).map Compound.stems =
      some ("śāka", "prati") := by
  decide

theorem excludedAnalyses :
    form [(1, 2)] .upa 1 0 ⟨2, "bhū", .ting 0⟩ .proximity = none ∧
    form [(1, 3)] .upa 1 0 ⟨2, "kṛṣṇa", .sup 15⟩ .proximity = none ∧
    form [(1, 2)] .yatha 1 0 ⟨2, "hari", .sup 0⟩ .resemblance = none ∧
    form [(1, 2)] .yavat 1 0 ⟨2, "śloka", .sup 2⟩ (.correspondingCounts 3 4) = none := by
  decide

end Panini.Batch.B018
