import Panini.Derivation.VerbalStem
import Panini.Integration.NumberCase
import Panini.Batch.B183
import Panini.Batch.B188
import Panini.Batch.B191

/-!
# Recovering agreement from the ending

Use one analysed participant, an ordinary count, and at most one potential
personal pronoun. The caller fixes the series and the invariant portion
before thematic a. We use VerbalStem's two grids, without tātāṅ, with
the ordinary second singular imperative and initially before final sandhi.
The series here is a coordinate. Whether a root in a particular sense
allows that coordinate is a separate question.

The Kāśikā and Nyāsa on 1.4.100–110 can be read from
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.99.htm
through
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.109.htm
The page headings have numbers one lower than the Kāśikā text and our
pinned recension here. For the two ordered inventories compare
https://learnsanskrit.org/vyakarana/tinanta/tin/
and https://learnsanskrit.org/vyakarana/subanta/sup/ .
-/

namespace Panini.Derivation.PersonNumber

open Batch Batch.B018 Grammar.Personal

/-- The thematic junction includes the stem's last vowel. -/
def junction (m : Mood) (i : Ting) : String :=
  VerbalStem.boundary (realize m ⟨personAt i, numberAt i.val⟩ (padaAt i))

/-- Only a verbal triplet can supply this finite junction. -/
def form (stem : String) (m : Mood) (a : Affix) : Option String :=
  match classify a with
  | some (.verbal d h, v) => some (stem ++ junction m (selectTing d h v))
  | _ => none

-- coverage: 1.4.100 | finite_gate | Both āna substitutes for l have the middle designation but lack the finite coordinates required for inflection here.
-- coverage: 1.4.104 | finite_gate | All and only the tiṅ members yield a finite word, excluding sup and participles even when a series is assigned.
-- connects: Panini.Batch.B018 | Panini.Derivation.VerbalStem | finite_gate | The triplet classifier gates actual thematic realization.
theorem finite_gate (s : String) (m : Mood) (a : Affix) :
    (form s m a ≠ none ↔ ∃ i, a = .ting i) ∧
    (padaOf a = some .atmane ∧ form s m a = none ↔ a = .shanac ∨ a = .kanac) := by
  cases a <;> simp [padaOf, form, classify]

theorem finite_form (s : String) (m : Mood) (i : Ting) :
    form s m (.ting i) = some (s ++ junction m i) := by
  have h : selectTing (padaAt i) (personAt i) (numberAt i.val) = i := by
    revert i
    decide
  simp [form, classify, h]

/-- In loṭ the two third-person occurrences of -atām have distinct
underlying positions, tas in the first series and ta in the second. -/
def shares (m : Mood) (i j : Ting) : Prop :=
  i = j ∨ m = .lot ∧ ((i = 1 ∧ j = 9) ∨ (i = 9 ∧ j = 1))

private theorem cancel (s x y : String) : s ++ x = s ++ y ↔ x = y := by
  cases s; cases x; cases y
  change String.mk (_ ++ _) = String.mk (_ ++ _) ↔ _
  simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
-- coverage: 1.4.101 | same_form | Recover the same person across all six verbal triplets even in the single pair of homophonous imperative positions.
-- coverage: 1.4.102 | same_form | With the series unknown, only third dual parasmai and third singular ātmane can share a junction within either grid.
-- connects: Panini.Grammar.Personal | Panini.Derivation.VerbalStem | same_form | Characterize every equality after personal material has undergone thematic junction edits.
theorem same_form (s : String) (m : Mood) (i j : Ting) :
    form s m (.ting i) = form s m (.ting j) ↔ shares m i j := by
  rw [finite_form, finite_form, Option.some.injEq, cancel]
  have spec (k : Ting) : junction m k =
      VerbalStem.expected m ⟨personAt k, numberAt k.val⟩ (padaAt k) :=
    (VerbalStem.boundary_grid _ _ _).2.2
  rw [spec, spec]
  unfold shares
  cases m <;> revert i j <;> decide

/-! ## A number witness for the inverse

For a separate nominal referring to the same group we assume the same
ordinary number. The clearest application is to a nominative controller.
We test all seven rows as inventories, without licensing oblique subjects.
The noun input is an underlying sup citation in B063's transcription.
It retains such distinctions as au and auṭ. -/

def row : B063.Case → Fin 7
  | .nom => 0 | .acc => 1 | .instr => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

def count : Vacana → B063.Count
  | .eka => .sg | .dvi => .du | .bahu => .pl

/-- Only remove the combining sign of nasalization in two citations. -/
def cite (i : Sup) : String := String.mk ((supNames.get i).toList.filter (· != '̐'))

-- coverage: 1.4.103 | nominal_reading | The numbered columns in each of the seven sup rows agree with the independent case inventory after transcription.
-- coverage: 4.1.2 | nominal_reading | Every reading of each citation has the original number even if several cases share it.
-- connects: Panini.Batch.B018 | Panini.Batch.B063 | nominal_reading | Reconcile occurrence indices, nasalization conventions and all recovered case readings.
theorem nominal_reading (c : B063.Case) (v : Vacana) :
    let i := selectSup (row c) v
    classify (.sup i) = some (.nominal (row c), v) ∧
    cite i = B063.sup c (count v) ∧
    (B063.readSup (cite i)).all (fun z => z.2 == count v) = true := by
  refine ⟨classifyMember (.nominal (row c)) v, ?_⟩
  cases c <;> cases v <;> decide

def compatible (noun : String) (i : Ting) : Bool :=
  (B063.readSup noun).any (fun z => z.2 == count (numberAt i.val))

theorem compatible_iff (c : B063.Case) (v : Vacana) (i : Ting) :
    compatible (B063.sup c (count v)) i = true ↔ numberAt i.val = v := by
  unfold compatible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z, hz, he⟩
    have h := (nominal_reading c v).2.2
    rw [(nominal_reading c v).2.1, List.all_eq_true] at h
    have eq := (beq_iff_eq.mp he).symm.trans (beq_iff_eq.mp (h z hz))
    cases v <;> cases hi : numberAt i.val <;> rw [hi] at eq <;> first | rfl | contradiction
  · intro h
    exact ⟨(c, count v), (B063.readSupIff _ _ _).mpr rfl, by simp [h]⟩

def parse (s : String) (m : Mood) (noun word : String) : List Ting :=
  (List.finRange 18).filter fun i => compatible noun i && form s m (.ting i) == some word

-- coverage: 1.4.104 | disambiguate | A number-matched sup citation resolves even imperative -atām to a unique tiṅ position for a fixed stem and mood.
-- connects: Panini.Batch.B063 | Panini.Derivation.VerbalStem | disambiguate | Recover a unique ending from thematic output and an agreeing nominal citation, without a supplied verbal series.
theorem disambiguate (s : String) (m : Mood) (c : B063.Case) (i j : Ting) :
    j ∈ parse s m (B063.sup c (count (numberAt i.val))) (s ++ junction m i) ↔ j = i := by
  have mem : ∀ k : Ting, k ∈ List.finRange 18 := by decide
  simp only [parse, List.mem_filter, mem, true_and, Bool.and_eq_true,
    beq_iff_eq, compatible_iff, ← finite_form, same_form, shares]
  constructor
  · rintro ⟨hn, h | ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩⟩
    · exact h
    · contradiction
    · contradiction
  · rintro rfl
    exact ⟨rfl, .inl rfl⟩

theorem atam :
    parse "pac" .lot "au" "pacatām" = [1] ∧
    parse "pac" .lot "su" "pacatām" = [9] ∧
    parse "pac" .lot "jas" "pacatām" = [] ∧
    parse "pac" .lat "su" "pacatām" = [] := by decide

/-! ## Ordinary deictic agreement

The party here is the participant expressed by the ending. Pronunciation
of an understood associate is immaterial. No coordinated pronouns or
honorific number are included.
-/

def speak (s : String) (m : Mood) (d : Pada) (x : Party)
    (a : Option Associate) : Option String :=
  (number x.count).bind fun v => form s m (ordinary d v x.id a)

def linked (id : Nat) (a : Option Associate) (p : Stem) : Prop :=
  ∃ r, a = some ⟨p, id, r⟩

def licensed (id : Nat) (a : Option Associate) : Person → Prop
  | .madhyama => linked id a .yusmad
  | .uttama => linked id a .asmad
  | .prathama => ¬linked id a .yusmad ∧ ¬linked id a .asmad

theorem person_iff (id : Nat) (a : Option Associate) (p : Person) :
    agree id a = p ↔ licensed id a p := by
  cases a with
  | none => cases p <;> simp [agree, licensed, linked]
  | some a =>
    rcases a with ⟨u, j, r⟩
    by_cases h : j = id <;> cases p <;> cases u <;> simp [agree, licensed, linked, h]

theorem number_iff (k : Nat) (v : Vacana) :
    number k = some v ↔ CountFits k v := by
  have h := controller_iff ⟨0,k⟩ none .prathama v
  simp only [controller, agree, true_and] at h
  rw [← h]
  cases number k <;> simp

private theorem fixed_series (s : String) (m : Mood) (d : Pada)
    (p q : Person) (u v : Vacana) :
    form s m (.ting (selectTing d p u)) = form s m (.ting (selectTing d q v)) ↔
    p = q ∧ u = v := by
  rw [same_form]
  unfold shares
  cases d <;> cases p <;> cases q <;> cases u <;> cases v <;> cases m <;> decide

-- coverage: 1.4.105 | ordinary_iff | At a fixed stem and series a madhyama word implies and requires coreferential yuṣmad with the matching count.
-- coverage: 1.4.107 | ordinary_iff | Uttama is equivalent to the corresponding overt or understood asmad reading and count.
-- coverage: 1.4.108 | ordinary_iff | Both moods have prathama exactly in the residual cases, including mistaken identity and absence of a personal pronoun.
-- connects: Panini.Batch.B018 | Panini.Derivation.VerbalStem | ordinary_iff | Invert the actual thematic form to necessary and sufficient pronoun and count conditions in one series.
theorem ordinary_iff (s : String) (m : Mood) (d : Pada) (x : Party)
    (a : Option Associate) (p : Person) (v : Vacana) :
    speak s m d x a = some (s ++ junction m (selectTing d p v)) ↔
    licensed x.id a p ∧ CountFits x.count v := by
  rw [← finite_form, ← number_iff, ← person_iff]
  unfold speak ordinary
  cases number x.count with
  | none => simp [finite_form]
  | some u => simp only [Option.bind, fixed_series, Option.some.injEq]

private theorem prediction (c : B063.Case) (k : Nat) :
    Integration.NumberCase.predict? c k =
      (number k).map (fun v => B063.sup c (count v)) := by
  unfold Integration.NumberCase.predict? number B014.select
  cases B014.column k with
  | none => rfl
  | some v => cases v <;> rfl

-- connects: Panini.Integration.NumberCase | Panini.Grammar.Personal | counted_parse | Independently predicted nominal and verbal outputs reconstruct the original occurrence for every positive ordinary count.
theorem counted_parse (s : String) (m : Mood) (d : Pada) (x : Party)
    (a : Option Associate) (c : B063.Case) (noun word : String) (i : Ting)
    (hn : Integration.NumberCase.predict? c x.count = some noun)
    (hw : speak s m d x a = some word) :
    i ∈ parse s m noun word ↔
    padaAt i = d ∧ licensed x.id a (personAt i) ∧ CountFits x.count (numberAt i.val) := by
  rw [prediction] at hn
  unfold speak ordinary at hw
  cases hv : number x.count with
  | none => simp [hv] at hn
  | some v =>
    simp only [hv, Option.map, Option.some.injEq] at hn
    simp only [hv, Option.bind, finite_form, Option.some.injEq] at hw
    subst noun word
    rw [← person_iff, ← number_iff, hv, Option.some.injEq]
    have inv := disambiguate s m c (selectTing d (agree x.id a) v) i
    rw [verbalColumns] at inv
    rw [inv]
    constructor
    · rintro rfl
      simp only [personTriplets, verbalColumns, and_true]
      generalize agree x.id a = p
      cases d <;> cases p <;> cases v <;> decide
    · rintro ⟨rfl, hp, rfl⟩
      rw [hp]
      exact (by decide : ∀ k : Ting, k = selectTing (padaAt k) (personAt k) (numberAt k.val)) i

/-- Supply just a controller's count and the invariant part of a stem,
with no tiṅ index, series or underlying person in the search input. -/
def readBranch (k : Nat) (s : String) (m : Mood) (word : String) : List Ting :=
  match Integration.NumberCase.predict? .nom k with
  | some noun => parse s m noun word
  | none => []

-- connects: Panini.Integration.NumberCase | Panini.Derivation.VerbalStem | branch_inverse | On every generated agent or patient branch, the independently predicted nominative resolves the rendered word to its actual tiṅ occurrence.
theorem branch_inverse (m : Mood) (q : Request) (x : Party) (b : VerbalStem.Branch)
    (i : Ting) (hx : (q.role = .agent ∧ x = q.agent) ∨
                       (q.role = .object ∧ q.patient = some x))
    (hb : b ∈ VerbalStem.derive m q) :
    i ∈ readBranch x.count (VerbalStem.front b.stem) m (VerbalStem.render b) ↔
      i = b.ending.index := by
  obtain ⟨p, hp, d, hd, he, _⟩ := (VerbalStem.mem_derive m q b).mp hb
  let a := p.agreement
  have ht : selectTing d a.person a.number ∈ (derive m q).map Result.index :=
    List.mem_map.mpr ⟨finish m p d, (mem_derive m q _).mpr ⟨p, hp, d, hd, rfl⟩, rfl⟩
  have hn : number x.count = some a.number := by
    rw [number_iff]
    rcases hx with ⟨hr, rfl⟩ | ⟨hr, hpat⟩
    · exact ((agent_slot_iff m q hr _ _ _).mp ht).2.2
    · obtain ⟨y, hy, _, _, hcount⟩ := (patient_slot_iff m q hr _ _ _).mp ht
      rw [hpat, Option.some.injEq] at hy
      exact hy.symm ▸ hcount
  have back : padaAt (selectTing d a.person a.number) = d := by
    generalize a.person = h
    generalize a.number = v
    cases d <;> cases h <;> cases v <;> decide
  have inv := disambiguate (VerbalStem.front b.stem) m .nom
    (selectTing d a.person a.number) i
  simp only [junction, verbalColumns, personTriplets, back] at inv
  rw [readBranch, prediction, hn, VerbalStem.render, he]
  exact inv

theorem ordinary_controls :
    speak "pac" .lat .parasmai ⟨0, 2⟩ (some ⟨.yusmad, 0, .understood⟩) = some "pacathas" ∧
    speak "pac" .lat .parasmai ⟨0, 2⟩ (some ⟨.yusmad, 1, .spoken⟩) = some "pacatas" ∧
    speak "pac" .lat .parasmai ⟨0, 4⟩ (some ⟨.asmad, 0, .spoken⟩) = some "pacāmas" ∧
    speak "pac" .lat .parasmai ⟨0, 0⟩ (some ⟨.asmad, 0, .spoken⟩) = none := by decide

/-! ## The person exchange and its accent consequence

Use the reported action and accompanying verb of B018's quoted pair.
The action's future stem up to the thematic vowel is supplied. We use
the laṭ grid for the shared endings of a thematic lṛṭ, as in Whitney,
https://en.wikisource.org/wiki/Sanskrit_Grammar_(Whitney)/Chapter_XII .
We do not generate the future stem. The accompanying verb is present.
The Nyāsa excludes the other √man and discusses dual and plural thinkers.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.105.htm
and https://sanskritvidya.com/panini/8/1/46 .
-/

def report (base : String) (joke : Bool) (verb : Accompaniment) (d : Pada)
    (u v : Vacana) : Option String :=
  form base .lat (quotedPair joke verb d u v).1

def thinker (joke : Bool) (v : Vacana) : Option String :=
  form "many" .lat (quotedPair joke .manya .atmane .eka v).2

-- coverage: 1.4.106 | switch_iff | The reported action uses madhyama precisely under both conditions. Only then does manya suppress the thinker's number contrast.
-- connects: Panini.Batch.B018 | Panini.Derivation.VerbalStem | switch_iff | Person exchange, preservation of the action's number and neutralization of the attendant's number are checked on inflected words.
theorem switch_iff (s : String) (joke : Bool) (verb : Accompaniment) (d : Pada)
    (u v w : Vacana) :
    (report s joke verb d u v = some (s ++ junction .lat (selectTing d .madhyama w)) ↔
      joke = true ∧ verb = .manya ∧ u = w) ∧
    (thinker joke v = some "manye" ↔ joke = true) ∧
    (thinker joke v = thinker joke w ↔ joke = true ∨ v = w) ∧
    form "many" .lat (quotedPair joke .manya d u v).2 = thinker joke v := by
  refine ⟨?_, ?_⟩
  · unfold report
    rw [← finite_form]
    cases joke <;> cases verb <;> simp [quotedPair, ordinary, agree, fixed_series]
  · cases joke <;> cases v <;> cases w <;> exact ⟨by decide, by decide, rfl⟩

/-- Recognize just the two adjacent words ehi and the derived singular
attendant. In this construction an ordinary nonfinite word intervenes
before the simple future. We keep the accent analysis independent so
that sense mismatches can be tested. -/
def accent (attendant : Option String) (mockery : Bool) (x : B183.Contour) :
    List B183.Contour :=
  let sense : B183.Sense := if mockery then .mockery else .neutral
  match attendant with
  | some "manye" => B183.outcomes (B183.ehi "एहि मन्ये" sense []) (.finite .lrt) x
  | some "manyase" => B183.outcomes (B183.ehi "एहि मन्यसे" sense []) (.finite .lrt) x
  | _ => []

-- coverage: 8.1.46 | ehi_accent | In these separated ehi frames a contour distinguishable from nighāta survives exactly with derived manye and mockery.
-- connects: Panini.Batch.B018 | Panini.Batch.B183 | ehi_accent | Feed the realized attendant from the person exchange into the simple future accent rule.
theorem ehi_accent (joke mockery : Bool) (x : B183.Contour) (hx : B183.nighata x ≠ x) :
    accent (thinker joke .eka) mockery x = [x] ↔ joke = true ∧ mockery = true := by
  cases joke <;> cases mockery
  all_goals first
    | exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    | change [B183.nighata x] = [x] ↔ _
      simp [hx]

theorem reports :
    (thinker true .dvi, report "bhokṣy" true .manya .atmane .eka .dvi) =
      (some "manye", some "bhokṣyase") ∧
    (thinker false .eka, report "bhokṣy" false .manya .atmane .eka .eka) =
      (some "manyase", some "bhokṣye") ∧
    report "yāsy" true .manya .parasmai .eka .eka = some "yāsyasi" ∧
    report "yāsy" true .other .parasmai .eka .eka = some "yāsyāmi" := by decide

/-! ## The s-final positions in speech

Use ordinary independent words and B018's half-mātrā clock. The option
for the next onset refers to the same delimited utterance. An omitted
onset means an actual stop. Other internal gaps give no decision here.
We only extract the intermediate visarga branch at 8.3.15. The treatments
before voiced sounds and the further changes of visarga are outside it.
See https://avg-sanskrit.org/sutras/8-2-66.html and
https://avg-sanskrit.org/sutras/8-3-15.html .
-/

/-- All s-final positions are detectable within the thematic junction.
No junction in these grids ends in ṣ, so no earlier material is needed
for the sajuṣ test. -/
def takesRu (m : Mood) (i : Ting) : Bool :=
  let chars := (junction m i).toList
  match chars.getLast? with
  | some c => decide (B188.ruAt true chars.dropLast c = .ru)
  | none => false

-- coverage: 8.2.66 | takesRu_iff | Across both grids ru arises exactly in the three present parasmai duals and the present parasmai uttama plural.
-- connects: Panini.Derivation.VerbalStem | Panini.Batch.B188 | takesRu_iff | Actual junction-final letters restrict ru to four positions before external contact is examined.
theorem takesRu_iff (m : Mood) (i : Ting) :
    takesRu m i = true ↔ m = .lat ∧ padaAt i = .parasmai ∧
      (numberAt i.val = .dvi ∨ personAt i = .uttama ∧ numberAt i.val = .bahu) := by
  unfold takesRu junction
  rw [(VerbalStem.boundary_grid _ _ _).2.2]
  cases m <;> revert i <;> decide

abbrev Next := Option (B191.Phone × Nat)

/-- The right phone has been identified independently. The time test
uses only its onset, so it requires no transcription or duration. -/
def site (start dur : Nat) (next : Next) : Option B191.Site :=
  let tail := next.toList.map fun y => Segment.mk "" y.2 0
  match boundary ⟨"s", start, dur⟩ tail, next with
  | some .avasana, none => some .pause
  | some .samhita, some (x, _) => some (.across x)
  | _, _ => none

def permits (start dur : Nat) (next : Next) : Bool :=
  match site start dur next with
  | some j => decide (B191.replaceLast .ru j = [.visarga])
  | none => false

def Context (start dur : Nat) : Next → Prop
  | none => True
  | some (x, t) => t = start + dur + 1 ∧ x.khar = true

-- coverage: 1.4.109 | permits_iff | With another word present, only half-mātrā contact can give the across-word khar environment.
-- coverage: 1.4.110 | permits_iff | Ending the delimited utterance always licenses visarga from ru, unlike a long internal gap.
-- connects: Panini.Batch.B018 | Panini.Batch.B191 | permits_iff | The timing distinction selects pause versus contact before the phonological khar test.
theorem permits_iff (start dur : Nat) (next : Next) :
    permits start dur next = true ↔ Context start dur next := by
  cases next with
  | none => exact iff_of_true rfl trivial
  | some y =>
    rcases y with ⟨x, t⟩
    have h := (B191.visargaAtBoundary .ru x rfl).2
    by_cases ht : t = start + dur + 1 <;> simp [permits, site, boundary, ht, Context, h]

def visarga (s : String) (m : Mood) (i : Ting) (start dur : Nat) (next : Next) :
    Option String :=
  if takesRu m i && permits start dur next then
    some (s ++ String.mk (junction m i).toList.dropLast ++ "ḥ")
  else none

-- coverage: 8.3.15 | visarga_iff | A given intermediate spelling with final ḥ is obtained exactly at an eligible finite position in a permitted context.
-- connects: Panini.Batch.B188 | Panini.Batch.B191 | visarga_iff | The ru calculation and boundary-sensitive replacement jointly determine when a finite form has a visarga branch.
theorem visarga_iff (s : String) (m : Mood) (i : Ting) (start dur : Nat)
    (next : Next) (w : String) :
    visarga s m i start dur next = some w ↔
    (m = .lat ∧ padaAt i = .parasmai ∧
      (numberAt i.val = .dvi ∨ personAt i = .uttama ∧ numberAt i.val = .bahu)) ∧
    Context start dur next ∧ s ++ String.mk (junction m i).toList.dropLast ++ "ḥ" = w := by
  simp [visarga, takesRu_iff, permits_iff, and_assoc]

theorem timing_controls :
    visarga "pac" .lat 1 5 1 none = some "pacataḥ" ∧
    visarga "pac" .lat 4 5 1 (some (B191.ka, 7)) = some "pacathaḥ" ∧
    visarga "pac" .lat 4 5 1 (some (B191.ka, 8)) = none ∧
    visarga "pac" .lat 4 5 1 (some (B191.ma, 7)) = none ∧
    visarga "pac" .lot 4 5 1 none = none := by decide

end Panini.Derivation.PersonNumber
