import Panini.Batch.B020
import Panini.Batch.B144
import Panini.Batch.B145
import Panini.Grammar.Compound
import Panini.Grammar.Obliques
import Panini.Grammar.Paradigm

/-!
# Internal locative retention in a tatpuruṣa

We request a compound of two adjacent subantas. The caller supplies a
direct dependency graph, an analysed first stem and the intended second
member. Its derivational identity distinguishes the two homonyms bandha.
The first ending is a proposed sup occurrence. Only locative singular is
supported for this position. We take the nominative head in the expansion.

The first member can be an ordinary short-a stem (supply the part before
the final a), or the i-final control gupti. The open short-a parameter
assumes a genuine stem and a semantically possible combination, without
other lexical exceptions. For naming we restrict the input to B020's
three examples. Only the tatpuruṣa readings of bandha and siddha under
2.1.41 and the naming construction of 2.1.44 are sought. No inference
about other compounds or the free paraphrase follows from rejection.

The outer paradigm assumes an ordinary masculine short-a head and no
further stem changes. In this restricted domain the internal locative
ends in e or disappears and all heads begin with consonants. We cite
unaccented IAST at pause. Neither Vedic options nor external sandhi
enter the search. The examples of the forest names are in the plural.

Kāśikāvṛtti and Nyāsa, using the pinned numbering where headings differ
* https://sanskritvidya.com/panini/2/1/41 (siddha and bandha)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.43.htm
  (the Kāśikā's saṃjñāyām, 2.1.44)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.13.htm
  (the ghañ qualification and gupti)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.19.htm
  (the ac analysis of cakrabandha and the exclusion with siddha)
-/

namespace Panini.Derivation.FirstMember

open Batch Grammar

inductive First where
  | shortA (body : String)
  | gupti
  deriving DecidableEq, Repr

def First.stem : First → String
  | .shortA body => body ++ "a"
  | .gupti => "gupti"

inductive Bandha where
  | ac | ghan
  deriving DecidableEq, Repr

inductive Head where
  | bandha (suffix : Bandha)
  | siddha
  | tilaka | masa | kimsuka
  deriving DecidableEq, Repr

def Head.body : Head → String
  | .bandha _ => "bandh" | .siddha => "siddh"
  | .tilaka => "tilak" | .masa => "māṣ" | .kimsuka => "kiṃśuk"

def Head.stem (y : Head) : String := y.body ++ "a"

def Head.analysis : Head → Option B145.LocativeHead
  | .bandha .ac => some .bandhaAc
  | .bandha .ghan => some .bandhaGhan
  | .siddha => some .siddha
  | _ => none

theorem head_agreement (y : Head) (h : B145.LocativeHead) (hh : y.analysis = some h) :
    h.stem = y.stem := by
  cases y with
  | bandha s => cases s <;> simp [Head.analysis] at hh <;> subst h <;> rfl
  | _ => simp [Head.analysis] at hh <;> subst h <;> rfl

structure Request where
  firstId : Nat
  headId : Nat
  edges : B018.Dependencies
  source : B018.Sup
  headNumber : B018.Vacana := .eka
  naming : Bool := false
  deriving Repr

def locSg : B018.Sup := B018.selectSup 6 .eka

def Request.lastSup (q : Request) := B018.selectSup 0 q.headNumber

def sourceCase (i : B018.Sup) : B020.Case :=
  match (B018.caseAt i).val with
  | 0 => .nom | 1 => .acc | 2 => .ins | 3 => .dat
  | 4 => .abl | 5 => .gen | _ => .loc

def pair (q : Request) (x : First) (y : Head) : B020.Pair :=
  { first := x.stem, second := y.stem, leftCase := sourceCase q.source
    reading := if q.naming then .name else .literal
    ending := if y = .siddha then .kta else .other }

def connected (q : Request) (x : First) (y : Head) :=
  B018.linked q.edges ⟨q.firstId, x.stem, .sup q.source⟩
    ⟨q.headId, y.stem, .sup q.lastSup⟩

def allowed (q : Request) (x : First) (y : Head) : Bool :=
  connected q x y && B018.numberAt q.source.val == .eka &&
    (B020.grounds (pair q x y)).contains (if y.analysis.isSome then 41 else 44)

abbrev Ready (q : Request) : Prop :=
  q.firstId ≠ q.headId ∧
    ((q.firstId, q.headId) ∈ q.edges ∨ (q.headId, q.firstId) ∈ q.edges) ∧
    q.source = locSg

def namePair (x : First) : Head → Bool
  | .tilaka | .masa => x.stem == "araṇya"
  | .kimsuka => x.stem == "vana"
  | _ => false

abbrev Licensed (q : Request) (x : First) (y : Head) : Prop :=
  Ready q ∧ (y.analysis.isSome = true ∨ (q.naming = true ∧ namePair x y = true))

theorem source_iff (i : B018.Sup) :
    B018.numberAt i.val = .eka ∧ sourceCase i = .loc ↔ i = locSg := by
  revert i
  decide

-- coverage: 2.1.1 | allowed_iff | The two distinct source tokens must be directly linked in the supplied graph.
-- coverage: 2.1.41 | allowed_iff | Both histories of bandha and the siddha head take the locative route independently of naming.
-- coverage: 2.1.44 | allowed_iff | The three forest pairs alone license the naming route with naming intent.
-- connects: Panini.Batch.B018 | Panini.Batch.B020 | allowed_iff | Classify the actual sup in the linked pair and recover the exact conditions of both compound licences.
theorem allowed_iff (q : Request) (x : First) (y : Head) :
    allowed q x y = true ↔ Licensed q x y := by
  have hr : (if y.analysis.isSome then 41 else 44) ∈ B020.grounds (pair q x y) ↔
      sourceCase q.source = .loc ∧
        (y.analysis.isSome = true ∨ (q.naming = true ∧ namePair x y = true)) := by
    cases y with
    | bandha s => cases s <;> simp [Head.analysis, B020.locative_four, pair,
        show (Head.bandha .ac).stem = "bandha" from rfl,
        show (Head.bandha .ghan).stem = "bandha" from rfl]
    | siddha => simp [Head.analysis, B020.locative_four, pair, show Head.siddha.stem = "siddha" from rfl]
    | _ =>
      cases hn : q.naming <;>
        simp [B020.mem_grounds, B020.conditions, B020.caseTest, B020.locative,
          Head.analysis, namePair, pair, hn, Head.stem, Head.body, and_assoc]
  simp only [allowed, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hr,
    connected, B018.linked, decide_eq_true_eq, Licensed, Ready, ← source_iff]
  simp [and_assoc, and_comm, and_left_comm]

/-! ## Decide aluk before interpreting either member's ending

The earlier spelling test for bandha proposes both choices for either
homonym. We use the later grammatical analysis to decide applicability.
For siddha an unclassified kṛt sample in B144 makes no decision. The
specific prohibition in B145 supplies ordinary deletion directly.
-/

abbrev Slots := List (Option B144.Sup)

def prior (q : Request) (x : First) (y : Head) : Slots :=
  B144.slots .locative x.stem (some y.stem)
    { use := if q.naming then .name else .ordinary, krtTatpurusa := y.analysis.isSome }

/-- Apply the prohibition to the entire choice set. In particular we
do not replace each former alternative with a copy of the bare stem. -/
def resolve (y : Head) (previous : Slots) : Slots :=
  match y.analysis with
  | some .siddha | some .bandhaAc => [none]
  | _ => previous

-- coverage: 6.3.19 | projection | The prohibition replaces the whole choice set for siddha and ac-bandha, preserving the ghañ options.
-- connects: Panini.Batch.B144 | Panini.Batch.B145 | projection | The slot transformation commutes with any first-member printer that sends deletion to the bare stem.
theorem projection (y : Head) (previous : Slots) (print : Option B144.Sup → String) :
    (resolve y previous).map print =
      match y.analysis with
      | some h => B145.locative .speech h (print none) (previous.map print)
      | none => previous.map print := by
  cases y with
  | bandha s => cases s <;> rfl
  | _ => rfl

def alternatives : First → Head → Slots
  | .shortA _, .bandha .ghan => [some .locative, none]
  | _, .bandha _ | _, .siddha => [none]
  | _, _ => [some .locative]

theorem boundary (b : String) : B144.halOrShortA (First.shortA b).stem = true := by
  have ha : "a".toList = ['a'] := rfl
  simp [First.stem, B144.halOrShortA, ha]

private theorem named_slots (q : Request) (x : First) (y : Head)
    (h : q.naming = true ∧ namePair x y = true) :
    resolve y (prior q x y) = alternatives x y := by
  obtain ⟨hn, hp⟩ := h
  cases y with
  | bandha | siddha => contradiction
  | _ =>
    simp [namePair] at hp
    rw [prior, hp, hn]
    cases x <;> rfl

-- coverage: 6.3.9 | slots_eq | All three licensed names require the locative to remain.
-- coverage: 6.3.13 | slots_eq | Ghañ-bandha allows retention for short a, with gupti as an i-final control.
-- connects: Panini.Batch.B020 | Panini.Batch.B144 | slots_eq | A naming licence forces the lexicon, usage and ending conditions for retention. A bandha licence alone leaves the derivation relevant.
theorem slots_eq (q : Request) (x : First) (y : Head) (ha : allowed q x y = true) :
    resolve y (prior q x y) = alternatives x y := by
  have h := (allowed_iff q x y).mp ha
  rcases h.2 with hh | hn
  · cases y with
    | bandha s =>
      cases s with
      | ac => cases x <;> rfl
      | ghan =>
        have hs : (Head.bandha .ghan).stem = "bandha" := rfl
        rw [prior, hs, B144.bandha_choice]
        cases x with
        | shortA b => rw [boundary]; rfl
        | gupti => rfl
    | siddha => cases x <;> rfl
    | _ => contradiction
  · exact named_slots q x y hn

/-- Underlying affix occurrences are available on the deletion branch
as well as on the retention branch. -/
def internal (i : B018.Sup) : B031.Action :=
  B031.internal .inPratipadika (Compound.asSup i)

def action (q : Request) (s : Option B144.Sup) : B031.Action :=
  if s.isSome then .keep else internal q.source

def tokens (i : B018.Sup) (a : B031.Action) :=
  a.visible (B018.supNames.get i)

-- coverage: 2.4.71 | default_luk | Internal sup disappears on the final member and by default on the first.
-- connects: Panini.Grammar.Compound | Panini.Batch.B031 | default_luk | For every sup position the ordinary internal action gives exactly the stripped result of Compound.interior.
theorem default_luk (i : B018.Sup) (id : Nat) (stem : String) :
    internal i = .luk ∧ tokens i (internal i) = [] ∧
    Compound.interior ⟨id, stem, .sup i⟩ = some [stem] := ⟨rfl, rfl, rfl⟩

def firstForm (q : Request) (x : First) (a : B031.Action) : String :=
  match x, tokens q.source a with
  | .shortA b, [citation] =>
    b ++ (Obliques.join 'a' (Obliques.expose citation).value).value
  | _, _ => x.stem

def lastBody (q : Request) (y : Head) : String :=
  let right := y.stem ++ String.join (tokens q.lastSup (internal q.lastSup))
  String.mk right.data.dropLast

theorem lastBody_eq (q : Request) (y : Head) : lastBody q y = y.body := by
  cases y <;> rfl

-- coverage: 6.1.87 | locative_form | With the retained locative singular, a meets i after the marker is removed and gives e.
-- connects: Panini.Batch.B018 | Panini.Grammar.Obliques | locative_form | The retained citation is ṅi and the computed member equals the regular locative of the same short-a stem.
theorem locative_form (q : Request) (b : String) (h : q.source = locSg) :
    tokens q.source .keep = ["ṅi"] ∧
    firstForm q (.shortA b) .keep = b ++ "e" ∧
    firstForm q (.shortA b) .keep = Obliques.form b .loc .sg := by
  simp only [firstForm, h]
  exact ⟨rfl, rfl, rfl⟩

structure Branch where
  left : B031.Action
  right : B031.Action
  first : String
  body : String
  deriving DecidableEq, Repr

def build (q : Request) (x : First) (y : Head) (s : Option B144.Sup) : Branch :=
  let a := action q s
  let l := firstForm q x a
  ⟨a, internal q.lastSup, l, l ++ lastBody q y⟩

def derive (q : Request) (x : First) (y : Head) : List Branch :=
  if allowed q x y then (resolve y (prior q x y)).map (build q x y) else []

def forms (q : Request) (x : First) (y : Head) (c : B063.Case) (n : B063.Count) :=
  (derive q x y).flatMap fun d => Paradigm.forms d.body .masc c n

-- connects: Panini.Batch.B145 | Panini.Grammar.Obliques | projected_first | With ordinary inflection of surviving slots the realized first members agree with the history-sensitive locative prohibition.
theorem projected_first (q : Request) (x : First) (y : Head) (hl : Licensed q x y)
    (h : B145.LocativeHead) (hh : y.analysis = some h) :
    let print := fun s => firstForm q x (action q s)
    (derive q x y).map Branch.first =
      B145.locative .speech h x.stem ((prior q x y).map print) := by
  intro print
  have he := projection y (prior q x y) print
  have hd : print none = x.stem := by cases x <;> rfl
  rw [hh, hd] at he
  rw [derive, if_pos ((allowed_iff ..).mpr hl), List.map_map]
  exact he

def bare (x : First) (y : Head) : Branch :=
  ⟨.luk, .luk, x.stem, x.stem ++ y.body⟩

def retained (b : String) (y : Head) : Branch :=
  ⟨.keep, .luk, b ++ "e", b ++ "e" ++ y.body⟩

/-- Independent specification, ordered and including multiplicity. -/
def expected (x : First) (y : Head) : List Branch :=
  match x, y with
  | .shortA b, .bandha .ghan => [retained b y, bare x y]
  | .shortA b, .tilaka | .shortA b, .masa | .shortA b, .kimsuka => [retained b y]
  | _, _ => [bare x y]

-- coverage: 6.3.1 | derive_eq | In this binary fragment the last sup always disappears, even when the first survives.
-- connects: Panini.Batch.B144 | Panini.Batch.B031 | derive_eq | Select retention before ordinary internal deletion. The exact branch list records the two actions and actual stems.
theorem derive_eq (q : Request) (x : First) (y : Head) :
    derive q x y = if Licensed q x y then expected x y else [] := by
  rw [derive]
  by_cases hl : Licensed q x y
  · have ha := (allowed_iff q x y).mpr hl
    rw [if_pos ha, if_pos hl, slots_eq q x y ha]
    have hs := hl.1.2.2
    have hg : x = .gupti → y.analysis.isSome = true := by
      rintro rfl
      rcases hl.2 with h | ⟨_, h⟩
      · exact h
      · cases y <;> contradiction
    rcases q with ⟨i, j, edges, source, n, naming⟩
    change source = locSg at hs
    subst source
    cases x with
    | shortA b =>
      cases y with
      | bandha s => cases s <;> rfl
      | _ => rfl
    | gupti =>
      specialize hg rfl
      cases y <;> first | rfl | contradiction
  · rw [if_neg (mt (allowed_iff ..).mp hl), if_neg hl]

theorem forms_rejected_iff (q : Request) (x : First) (y : Head)
    (c : B063.Case) (n : B063.Count) :
    forms q x y c n = [] ↔ ¬ Licensed q x y := by
  rw [forms, derive_eq]
  by_cases hl : Licensed q x y
  · rw [if_pos hl]
    have hn : expected x y ≠ [] := by unfold expected; split <;> simp
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hn
    constructor
    · intro he _
      have hw : Paradigm.form b.body .masc c n ∈
          (expected x y).flatMap (fun d => Paradigm.forms d.body .masc c n) :=
        List.mem_flatMap.mpr ⟨b, hb, Paradigm.form_mem ..⟩
      rw [he] at hw
      contradiction
    · exact fun h => False.elim (h hl)
  · simp [hl]

/-! ## Which analysis of bandha survives observation?

For fixed first lemma and graph this search varies the derivative and
all twenty-one outer slots. Even different outer slots cannot hide the
difference between internal a and e. The unretained branch is shared.
-/

def bareBody (b : String) := b ++ "a" ++ "bandh"
def keptBody (b : String) := b ++ "e" ++ "bandh"

-- connects: Panini.Batch.B145 | Panini.Grammar.Paradigm | bandha_iff | The ac form and ghañ forms share an entire bare paradigm. Only ghañ contributes a second paradigm.
theorem bandha_iff (q : Request) (b : String) (s : Bandha)
    (w : String) (c : B063.Case) (n : B063.Count) :
    w ∈ forms q (.shortA b) (.bandha s) c n ↔
      Ready q ∧ (w ∈ Paradigm.forms (bareBody b) .masc c n ∨
        s = .ghan ∧ w ∈ Paradigm.forms (keptBody b) .masc c n) := by
  have he : Licensed q (.shortA b) (.bandha s) ↔ Ready q := by
    cases s <;> simp [Licensed, Head.analysis]
  rw [forms, derive_eq]
  by_cases hr : Ready q
  · rw [if_pos (he.mpr hr), and_iff_right hr]
    cases s <;> simp [expected, bare, retained, First.stem, Head.body, bareBody, keptBody,
      or_comm]
  · rw [if_neg (mt he.mp hr)]
    simp [hr]

theorem disjoint {b w : String} {c d : B063.Case} {n m : B063.Count}
    (ha : w ∈ Paradigm.forms (bareBody b) .masc c n)
    (he : w ∈ Paradigm.forms (keptBody b) .masc d m) : False := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, h⟩ := List.mem_map.mp he
  have hc := congrArg String.data h
  simp only [bareBody, keptBody, String.data_append, List.append_assoc,
    List.append_cancel_left_eq] at hc
  have : 'e' = 'a' := congrArg (fun t => t.headD ' ') hc
  contradiction

def inverse (q : Request) (b : String) (s : Bandha) (word : String) :
    List Paradigm.Cell :=
  B063.allCells.filter (fun cn =>
    decide (word ∈ forms q (.shortA b) (.bandha s) cn.1 cn.2))

theorem bare_inverse (q : Request) (hr : Ready q) (s : Bandha)
    {b w : String} {c : B063.Case} {n : B063.Count}
    (hw : w ∈ Paradigm.forms (bareBody b) .masc c n) :
    inverse q b s w = Paradigm.readings .masc c n := by
  rw [← Paradigm.search_exact hw, Paradigm.search, inverse]
  apply congrArg (fun p => B063.allCells.filter p)
  funext cn
  have h : w ∉ Paradigm.forms (keptBody b) .masc cn.1 cn.2 := fun he => disjoint hw he
  simp [bandha_iff, hr, h]

theorem retained_inverse (q : Request) (hr : Ready q) (s : Bandha)
    {b w : String} {c : B063.Case} {n : B063.Count}
    (hw : w ∈ Paradigm.forms (keptBody b) .masc c n) :
    inverse q b s w = if s = .ghan then Paradigm.readings .masc c n else [] := by
  rw [← Paradigm.search_exact hw, Paradigm.search, inverse]
  have hn (cn : Paradigm.Cell) : w ∉ Paradigm.forms (bareBody b) .masc cn.1 cn.2 :=
    fun ha => disjoint ha hw
  cases s with
  | ac => simp [bandha_iff, hn]
  | ghan =>
    rw [if_pos rfl]
    apply congrArg (fun p => B063.allCells.filter p)
    funext cn
    simp [bandha_iff, hr, hn]

/-! ## Controls at the word level -/

def connectedPair : Request :=
  { firstId := 3, headId := 7, edges := [(7, 3)], source := locSg }

theorem wheel_and_hand :
    forms connectedPair (.shortA "cakr") (.bandha .ghan) .nom .sg =
      ["cakrebandhaḥ", "cakrabandhaḥ"] ∧
    forms connectedPair (.shortA "cakr") (.bandha .ac) .nom .sg =
      ["cakrabandhaḥ"] ∧
    forms connectedPair (.shortA "hast") (.bandha .ghan) .nom .sg =
      ["hastebandhaḥ", "hastabandhaḥ"] ∧
    forms connectedPair .gupti (.bandha .ghan) .nom .sg = ["guptibandhaḥ"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The earlier sample has no affirmative or negative evidence for
siddha here. B145 makes the later negative decision independently. -/
theorem siddha_override :
    prior connectedPair (.shortA "sāṅkāśy") .siddha = [] ∧
    forms connectedPair (.shortA "sāṅkāśy") .siddha .nom .sg = ["sāṅkāśyasiddhaḥ"] ∧
    forms connectedPair (.shortA "kāmpily") .siddha .nom .sg = ["kāmpilyasiddhaḥ"] := by
  exact ⟨rfl, rfl, rfl⟩

theorem forest_names :
    let q := { connectedPair with headNumber := .bahu, naming := true }
    forms q (.shortA "araṇy") .tilaka .nom .pl = ["araṇyetilakāḥ"] ∧
    forms q (.shortA "araṇy") .masa .nom .pl = ["araṇyemāṣāḥ"] ∧
    forms q (.shortA "van") .kimsuka .nom .pl = ["vanekiṃśukāḥ"] ∧
    forms q (.shortA "van") .tilaka .nom .pl = [] ∧
    forms connectedPair (.shortA "araṇy") .tilaka .nom .pl = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem rejection_controls :
    let run := fun q => forms q (.shortA "cakr") (.bandha .ghan) .nom .sg
    run {connectedPair with source := B018.selectSup 5 .eka} = [] ∧
    run {connectedPair with source := B018.selectSup 6 .dvi} = [] ∧
    run {connectedPair with edges := [(3, 9), (9, 7)]} = [] ∧
    run {connectedPair with headId := 3, edges := [(3, 3)]} = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pause_and_ambiguity :
    let cells : List Paradigm.Cell := [(.instr, .du), (.dat, .du), (.abl, .du)]
    forms connectedPair (.shortA "cakr") (.bandha .ghan) .abl .sg =
      ["cakrebandhāt", "cakrebandhād", "cakrabandhāt", "cakrabandhād"] ∧
    inverse connectedPair "cakr" .ghan "cakrebandhābhyām" = cells ∧
    inverse connectedPair "cakr" .ac "cakrebandhābhyām" = [] ∧
    inverse connectedPair "cakr" .ghan "cakrabandhābhyām" = cells ∧
    inverse connectedPair "cakr" .ac "cakrabandhābhyām" = cells := by
  dsimp only
  have h : Ready connectedPair := by decide
  have ha : "cakrabandhābhyām" ∈ Paradigm.forms (bareBody "cakr") .masc .instr .du :=
    List.mem_cons_self
  have he : "cakrebandhābhyām" ∈ Paradigm.forms (keptBody "cakr") .masc .instr .du :=
    List.mem_cons_self
  rw [retained_inverse _ h .ghan he, retained_inverse _ h .ac he, bare_inverse _ h .ghan ha,
    bare_inverse _ h .ac ha]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Panini.Derivation.FirstMember
