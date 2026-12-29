import Panini.Derivation.FirstMember
import Panini.Batch.B025
import Panini.Batch.B199

/-!
# Which internal case survives in a tatpuruṣa?

We seek the joined reading on a closed sample of pairs under 2.1.32–41.
The free phrase may also be available. The procedure takes the actual
first sup and checks its case and number. The dependencies are direct,
and token IDs identify the participants in the semantic frames. The
second member is nominative in the expansion. Its number also determines
the new, external nominative on the complete stem.

The caller supplies the lexical reading and the validity of the expansion
apart from the tests below. In particular, bhaya is fear of wolves,
patita describes a fall from the named place, akṣa denotes the dice on
which the person is keen and sthālī is the cooking vessel. The semantic
frames for the instrumental and the purpose dative are checked separately.
We do not derive participles, assign accents, or decide competing compound
types. Only ordinary speech and the cited numbers are sampled. Rejection
means absence of this particular analysis.

Kāśikā, Nyāsa and Bālamanoramā on the following pages. The URL and
some headings are one lower than the pinned text. Read in order from
kartṛkaraṇe kṛtā bahulam through siddhaśuṣkapakvabandhaiś ca.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.31.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.32.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.34.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.35.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.36.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.38.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.1.40.htm
-/

namespace Panini.Derivation.CompoundRoles

open Batch Grammar

inductive Item where
  | snake | claws | wind | curds | milk | sugar | gold | wolves
  | heaven | palace | wheel | little | toil | near | far | dice | pot
  deriving DecidableEq, Repr

def Item.left : Item → String
  | .snake => "ahi" | .claws => "nakha" | .wind => "vāta"
  | .curds => "dadhi" | .milk => "kṣīra" | .sugar => "guḍa"
  | .gold => "kuṇḍala" | .wolves => "vṛka"
  | .heaven => "svarga" | .palace => "prāsāda" | .wheel => "cakra"
  | .little => "stoka" | .toil => "kṛcchra" | .near => "antika" | .far => "dūra"
  | .dice => "akṣa" | .pot => "sthālī"

def Item.head : Item → String
  | .snake => "hata" | .claws => "nirbhinna" | .wind => "chedya"
  | .curds | .milk => "odana" | .sugar => "pṛthuka"
  | .gold => "hiraṇya" | .wolves => "bhaya"
  | .heaven | .palace => "patita" | .wheel | .little | .toil => "mukta"
  | .near | .far => "āgata" | .dice => "śauṇḍa" | .pot => "pakva"

def Item.ending : Item → B020.Ending
  | .wind => .nyat
  | .snake | .claws | .heaven | .palace | .wheel | .little | .toil
  | .near | .far | .pot => .kta
  | _ => .other

def Item.rule : Item → Nat
  | .snake | .claws => 32
  | .wind => 33
  | .curds | .milk => 34
  | .sugar => 35
  | .gold => 36
  | .wolves => 37
  | .heaven | .palace | .wheel => 38
  | .little | .toil | .near | .far => 39
  | .dice => 40
  | .pot => 41

def Item.number : Item → B018.Vacana
  | .claws | .wolves | .dice => .bahu
  | _ => .eka

def Item.headNumber : Item → B018.Vacana
  | .sugar => .bahu
  | _ => .eka

def Item.gender : Item → Paradigm.Gender
  | .wind | .gold | .wolves => .neuter
  | _ => .masc

structure Input where
  first : Nat
  second : Nat
  links : B018.Dependencies
  source : B018.Sup
  frame : B020.Frame := .ordinary
  reading : B020.Reading := .literal
  substantive : Bool := false
  deriving Repr

def pair (x : Item) (q : Input) : B020.Pair :=
  { first := x.left, second := x.head, leftCase := FirstMember.sourceCase q.source
    ending := x.ending, frame := q.frame, reading := q.reading
    leftId := q.first, rightId := q.second }

def leftWord (x : Item) (q : Input) : B018.Word := ⟨q.first, x.left, .sup q.source⟩

def rightWord (x : Item) (q : Input) : B018.Word :=
  ⟨q.second, x.head, .sup (B018.selectSup 0 x.headNumber)⟩

/-- For stoka and kṛcchra the quantity characterizes an instrument.
A substantive interpretation excludes the additional ablative. The
distance words have their own source of competing cases.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.35.htm -/
def offered (x : Item) (material : Bool) : List B025.Case :=
  match x with
  | .little => B025.quantityCases "स्तोक" material .means
  | .toil => B025.quantityCases "कृच्छ्र" material .means
  | .near => B025.distanceBase "अन्तिक" material
  | .far => B025.distanceBase "दूर" material
  | _ => []

def suitable (x : Item) (q : Input) : Bool :=
  x.rule != 39 || (offered x q.substantive).contains .abl

def allowed (x : Item) (q : Input) : Bool :=
  (B018.underHeadings q.links (leftWord x q) (rightWord x q) x.rule).isSome &&
    B018.numberAt q.source.val == x.number &&
    (B020.grounds (pair x q)).contains x.rule && suitable x q

/-- An independent account of the target expansion. -/
def Item.slot : Item → B144.Sup
  | .snake | .claws | .wind | .curds | .milk | .sugar => .instrumental
  | .gold => .dative
  | .wolves | .heaven | .palace | .wheel | .little | .toil | .near | .far => .ablative
  | .dice | .pot => .locative

def index : B144.Sup → Fin 7
  | .instrumental => 2 | .dative => 3 | .ablative => 4 | .locative => 6

def Item.required (x : Item) := B018.selectSup (index x.slot) x.number

def linked (q : Input) : Prop :=
  q.first ≠ q.second ∧
    ((q.first,q.second) ∈ q.links ∨ (q.second,q.first) ∈ q.links)

def participates (q : Input) : Prop :=
  match q.frame with
  | .action a t => a = some q.first ∨ t = some q.first
  | _ => False

def condition (q : Input) : Item → Prop
  | .snake | .claws => participates q
  | .wind => participates q ∧ (q.reading = .highPraise ∨ q.reading = .exaggeratedBlame)
  | .curds | .milk => q.frame = .dresses q.first q.second
  | .sugar => q.frame = .mixes q.first q.second
  | .gold => q.frame = .makes q.second q.first
  | .palace => False
  | .little | .toil | .near | .far => q.substantive = false
  | _ => True

def Licensed (x : Item) (q : Input) : Prop :=
  linked q ∧ q.source = x.required ∧ condition q x

private theorem participant (x : Item) (q : Input) :
    B020.participant (pair x q) = true ↔ participates q := by
  unfold B020.participant participates
  simp only [pair]
  cases q.frame <;> simp

private def grammaticalCase : B144.Sup → B020.Case
  | .instrumental => .ins | .dative => .dat | .ablative => .abl | .locative => .loc

private theorem source (x : Item) (s : B018.Sup) :
    B018.numberAt s.val = x.number ∧ FirstMember.sourceCase s = grammaticalCase x.slot ↔
      s = x.required := by
  have check : ∀ (i : B018.Sup) (r : B144.Sup) (n : B018.Vacana),
      B018.numberAt i.val = n ∧ FirstMember.sourceCase i = grammaticalCase r ↔
        i = B018.selectSup (index r) n := by
    intro i r n
    cases r <;> cases n <;> revert i <;> decide
  exact check s x.slot x.number

private theorem local_iff (x : Item) (q : Input) :
    (x.rule ∈ B020.grounds (pair x q) ∧ suitable x q = true) ↔
      FirstMember.sourceCase q.source = grammaticalCase x.slot ∧ condition q x := by
  rw [B020.mem_grounds]
  cases x <;> simp [Item.rule, B020.conditions, B020.caseTest, B020.instrumental,
    B020.dativeAblative, B020.locative, participant, suitable, offered, Item.slot,
    grammaticalCase, condition, B025.quantityCases, B025.distanceBase, B025.offer_iff,
    B025.smallQuantities, B025.distances, Item.left, Item.head, Item.ending, pair]
  · exact fun _ => participant .snake q
  · exact fun _ => participant .claws q
  · exact fun _ _ => participant .wind q

-- connects: Panini.Batch.B018 | Panini.Batch.B020 | allowed_iff | Check the linked subantas and the lexical ground on the very same sup occurrence.
-- connects: Panini.Batch.B025 | Panini.Batch.B020 | allowed_iff | Only the available ablative of the quantity or distance term reaches the kta compound.
-- coverage: 2.1.1 | allowed_iff | Direct dependency of two distinct source tokens in the supplied graph.
-- coverage: 2.1.32 | allowed_iff | Instrumental agent or instrument with the sampled kta heads hata and nirbhinna.
-- coverage: 2.1.33 | allowed_iff | Vāta with ṇyat chedya requires hyperbolic praise or blame and an agent or tool role.
-- coverage: 2.1.34 | allowed_iff | Curd or milk as the dressing for boiled rice, checked in the proper direction.
-- coverage: 2.1.35 | allowed_iff | Guḍa as the additive in the implied mixing with pṛthuka.
-- coverage: 2.1.36 | allowed_iff | Dative kuṇḍala is to be made from the second member hiraṇya.
-- coverage: 2.1.37 | allowed_iff | With bhaya itself the wolves must stand in the ablative in the expansion.
-- coverage: 2.1.38 | allowed_iff | Cakra with mukta, and svarga but not prāsāda with patita, in the restricted alpaśas list.
-- coverage: 2.1.39 | allowed_iff | Non-substantival stoka or kṛcchra with mukta and antika or dūra with āgata require the ablative.
-- coverage: 2.1.40 | allowed_iff | For the śauṇḍādi entry śauṇḍa, akṣa is a locative plural.
-- coverage: 2.1.41 | allowed_iff | The vessel sthālī stands in the locative with pakva.
theorem allowed_iff (x : Item) (q : Input) : allowed x q = true ↔ Licensed x q := by
  have range : 3 < x.rule ∧ x.rule ≤ 72 := by cases x <;> decide
  have heads :
      (B018.underHeadings q.links (leftWord x q) (rightWord x q) x.rule).isSome = true ↔
      linked q := by
    rw [B018.samasaScope]
    simp [leftWord, rightWord, B018.linked, range.1, range.2, linked]
  simp only [allowed, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, heads,
    and_assoc, local_iff, Licensed, ← source]

/-- In the amount and distance constructions being a possible free
case does not suffice. The additional ablative has to be available
and has to be the one actually proposed. -/
-- coverage: 2.3.33 | case_competition | The ordinary instrumental of stoka and kṛcchra survives outside the additional non-substantival ablative.
-- coverage: 2.3.35 | case_competition | The distance terms first allow accusative, instrumental and ablative in the non-substantival use.
theorem case_competition (x : Item) (h : x.rule = 39) (q : Input) :
    (offered x q.substantive =
      if x = .little ∨ x = .toil then
        if q.substantive then [.ins] else [.ins,.abl]
      else if q.substantive then [] else [.acc,.ins,.abl]) ∧
    (allowed x q = true ↔ linked q ∧ q.source = B018.selectSup 4 .eka ∧
      B025.Case.abl ∈ offered x q.substantive) := by
  rw [allowed_iff]
  cases x <;> first | contradiction | skip
  all_goals cases hq : q.substantive <;>
    simp [Licensed, Item.required, Item.slot, index, condition, Item.number, offered,
      hq, B025.quantityCases, B025.distanceBase, B025.offer, B025.smallQuantities,
      B025.distances]

/-!
## Two internal positions before the external nominative

B144 treats singular internal endings only. For the plural instrument
nakha, source vṛka and locus akṣa the cited examples directly exhibit
the default deletion. The only aluk branch here is singular ablative.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.2.htm
-/

def slots (x : Item) (s : B018.Sup) : List (Option B144.Sup) :=
  if B018.numberAt s.val = .eka then
    B144.slots x.slot x.left (some x.head) { krtTatpurusa := x.ending ≠ .other }
  else [none]

def prepare (x : Item) (q : Input) (slot : Option B144.Sup) :
    Option (String × String) := do
  let [r] ← Compound.interior (rightWord x q) | none
  let l := leftWord x q
  match slot with
  | some keep => return (B144.readFirst l.stem (some keep), r)
  | none =>
    let [bare] ← Compound.interior l | none
    return (bare, r)

def internal (x : Item) (q : Input) : List (String × String) :=
  if allowed x q then (slots x q.source).filterMap (prepare x q) else []

theorem first_form (x : Item) (q : Input) (s : Option B144.Sup) :
    prepare x q s = some (B144.readFirst x.left s, x.head) := by
  cases s <;> rfl

def boundary (x : Item) : String × String :=
  (if x.rule = 39 then x.left.dropRight 1 ++ "āt" else x.left, x.head)

-- connects: Panini.Batch.B020 | Panini.Batch.B144 | retention | Only one of the three ablative grounds keeps a singular ablative here.
-- coverage: 6.3.2 | retention | Stoka, kṛcchra, antika and dūra require aluk before the selected kta heads.
theorem retention (x : Item) (q : Input) (ha : allowed x q) :
    slots x q.source = [if x.rule = 39 then some .ablative else none] := by
  rw [((allowed_iff x q).mp ha).2.1]
  cases x <;> decide

-- connects: Panini.Grammar.Compound | Panini.Batch.B144 | internal_iff | Keep the left ending only under the independent aluk test. The right ending undergoes ordinary luk.
-- coverage: 2.4.71 | internal_iff | Both member stems are exposed in the default branch before applying the junction rules.
theorem internal_iff (x : Item) (q : Input) (p : String × String) :
    p ∈ internal x q ↔ Licensed x q ∧ p = boundary x := by
  rw [← allowed_iff]
  unfold internal
  split
  · rename_i h
    rw [retention x q h]
    simp only [List.mem_filterMap, List.mem_singleton, exists_eq_left, first_form,
      Option.some.injEq, h, true_and]
    split
    · rename_i hr
      rw [eq_comm, boundary, if_pos hr]
      rfl
    · rename_i hr
      rw [eq_comm, boundary, if_neg hr]
      rfl
  · rename_i h
    simp [h]

/-!
## Sound changes across the surviving boundary

Only the contact sites in this inventory are interpreted. At the end
of the retained ablative, voicing precedes optional nasal assimilation
before the initial m of a nominal member. It is not a nasal suffix.
At the vowel contacts, short i and a lead to different replacements
before o. The short a before ch takes tuk and then palatal agreement.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.45.htm
-/

private def atCh : List String :=
  (B126.junction true ⟨.wordEnd, .nominal, none⟩ [] (.p .a) (.p .ch) []).filterMap
    fun phones =>
      if phones = [.p .a, .p .t, .p .ch] then
        let out := B199.contact .word .dental (.stop .first) .palatal (.stop .second)
        if out.2 = .ch then some (String.mk ['a', B175.code out.1] ++ "ch") else none
      else none

private def beforeO : List String :=
  (B126.junction true ⟨.wordEnd, .nominal, none⟩ [] (.p .i) (.p .o) []).map
    fun phones => String.mk (phones.map fun p => B175.code p.radical)

def junction (l r : String) : List String :=
  match l.toList.reverse, r.toList with
  | 'i' :: ls, 'o' :: rs =>
    beforeO.map fun mid => String.mk ls.reverse ++ mid ++ String.mk rs
  | 'a' :: ls, 'o' :: rs =>
    (B127.alternatives (.pada .short) (.plain .o)).map fun mid =>
      String.mk ls.reverse ++ mid ++ String.mk rs
  | 'a' :: ls, 'c' :: 'h' :: rs =>
    atCh.map fun mid => String.mk ls.reverse ++ mid ++ String.mk rs
  | 't' :: ls, c :: _ =>
    let v := B187.wordVoice {padaEnd := true} ⟨[], 't', []⟩
    let finals := if v.last = 'd' ∧ c = 'm' then
        (B199.nasalChoices true (.coronal .dental) .third .m).map B175.code
      else [v.last]
    finals.map fun stop => String.mk (ls.reverse ++ [stop]) ++ r
  | _, _ => [l ++ r]

def stems (x : Item) (q : Input) : List String :=
  (internal x q).flatMap fun (l,r) => junction l r

-- connects: Panini.Batch.B126 | Panini.Batch.B127 | food | At odana a deleted instrumental exposes different vowels to the same initial o.
-- coverage: 6.1.77 | food | Dadhi before odana replaces i by y.
-- coverage: 6.1.88 | food | Final a in kṣīra and initial o in odana give au.
theorem food (q : Input) (h : allowed .curds q) :
    stems .curds q = ["dadhyodana"] ∧ stems .milk q = ["kṣīraudana"] := by
  have hm : allowed .milk q = true := (allowed_iff .milk q).mpr ((allowed_iff .curds q).mp h)
  unfold stems internal
  rw [if_pos h, if_pos hm, retention _ _ h, retention _ _ hm]
  exact ⟨rfl, rfl⟩

-- connects: Panini.Batch.B126 | Panini.Batch.B199 | wind | Tuk after the exposed final a creates the t that undergoes palatal agreement.
-- coverage: 6.1.73 | wind | Vāta supplies short a before ch in the hyperbolic ṇyat example.
-- coverage: 8.4.40 | wind | The inserted dental t becomes c before ch.
theorem wind (q : Input) (h : allowed .wind q) :
    stems .wind q = ["vātacchedya"] := by
  unfold stems internal
  rw [if_pos h, retention _ _ h]
  rfl

/-!
## The external word

The selected heads are ordinary short-a stems. We use only their
nominative endings at pause. The plural of pṛthuka is masculine.
The three neuter singulars describe something hypothetically cut by
the wind, gold and fear. No suffixal nasal alternation across a member
boundary is needed in these particular nominatives.
-/

def outside (x : Item) (stem : String) : List String :=
  let n : B063.Count := match x.headNumber with
    | .eka => .sg | .dvi => .du | .bahu => .pl
  (Paradigm.endings x.gender .nom n).map (stem.dropRight 1 ++ ·)

def forms (x : Item) (q : Input) : List String :=
  (stems x q).flatMap (outside x)

/-- Independent expected readings for comparing the derivations. The
nasal and oral alternatives follow B199's order. The Kāśikā cites
the nasal choice at the boundary before mukta. -/
def expected : Item → List String
  | .snake => ["ahihataḥ"]
  | .claws => ["nakhanirbhinnaḥ"]
  | .wind => ["vātacchedyam"]
  | .curds => ["dadhyodanaḥ"]
  | .milk => ["kṣīraudanaḥ"]
  | .sugar => ["guḍapṛthukāḥ"]
  | .gold => ["kuṇḍalahiraṇyam"]
  | .wolves => ["vṛkabhayam"]
  | .heaven => ["svargapatitaḥ"]
  | .palace => []
  | .wheel => ["cakramuktaḥ"]
  | .little => ["stokādmuktaḥ", "stokānmuktaḥ"]
  | .toil => ["kṛcchrādmuktaḥ", "kṛcchrānmuktaḥ"]
  | .near => ["antikādāgataḥ"]
  | .far => ["dūrādāgataḥ"]
  | .dice => ["akṣaśauṇḍaḥ"]
  | .pot => ["sthālīpakvaḥ"]

private theorem output (x : Item) (hp : x ≠ .palace) :
    (junction (boundary x).1 (boundary x).2).flatMap (outside x) = expected x := by
  revert hp
  cases x <;> decide +kernel

theorem accepted_forms (x : Item) (q : Input) (h : allowed x q) :
    forms x q = expected x := by
  have hp : x ≠ .palace := by
    rintro rfl
    exact ((allowed_iff .palace q).mp h).2.2
  unfold forms stems internal
  rw [if_pos h, retention x q h]
  simp only [List.filterMap_cons, first_form, List.filterMap_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← output x hp]
  split
  · rename_i hr
    rw [boundary, if_pos hr]
    rfl
  · rename_i hr
    rw [boundary, if_neg hr]
    rfl

-- connects: Panini.Batch.B020 | Panini.Grammar.Paradigm | forms_iff | The source sup and semantic relation jointly determine the set of externally inflected outputs.
theorem forms_iff (x : Item) (q : Input) (w : String) :
    w ∈ forms x q ↔ Licensed x q ∧ w ∈ expected x := by
  rw [← allowed_iff]
  by_cases h : allowed x q = true
  · simp only [accepted_forms x q h, h, true_and]
  · simp [forms, stems, internal, h]

-- connects: Panini.Batch.B187 | Panini.Batch.B199 | two_forms | After voicing, an initial m on a distinct nominal member permits the homorganic nasal.
-- connects: Panini.Batch.B144 | Panini.Batch.B199 | two_forms | The retained ablative supplies the target of assimilation only for the two mukta pairs.
-- coverage: 8.2.39 | two_forms | The retained internal āt has d before the following voiced onset, prior to optional nasalization.
-- coverage: 8.4.45 | two_forms | Before mukta the retained dental has both d and n outputs in the ordinary word-boundary treatment.
theorem two_forms (x : Item) (q : Input) :
    (forms x q).length = 2 ↔ Licensed x q ∧ x.rule = 39 ∧ x.head = "mukta" := by
  rw [← allowed_iff]
  by_cases h : allowed x q = true
  · rw [accepted_forms x q h, h]
    cases x <;> decide
  · simp [forms, stems, internal, h]

theorem nonempty (x : Item) (q : Input) :
    forms x q ≠ [] ↔ Licensed x q := by
  rw [← allowed_iff]
  by_cases h : allowed x q = true
  · simp only [accepted_forms x q h, h, iff_true]
    have hp : x ≠ .palace := by
      rintro rfl
      exact ((allowed_iff .palace q).mp h).2.2
    cases x <;> first | decide | contradiction
  · simp [forms, stems, internal, h]

/-! ## Inverting the closed sample -/

def entries : List Item :=
  [.snake, .claws, .wind, .curds, .milk, .sugar, .gold, .wolves, .heaven,
   .palace, .wheel, .little, .toil, .near, .far, .dice, .pot]

/-- This search compares the outputs of the actual derivation. -/
def readBack (q : Input) (w : String) : List Item :=
  entries.filter fun x => (forms x q).contains w

private theorem unique_reading (x : Item) :
    ∀ w ∈ expected x, (entries.filter fun y => (expected y).contains w) = [x] := by
  cases x <;> decide

theorem recover (x : Item) (q : Input) (w : String) (h : w ∈ forms x q) :
    readBack q w = [x] ∧ q.source = x.required ∧ condition q x := by
  obtain ⟨ok, hw⟩ := (forms_iff _ _ _).mp h
  refine ⟨?_, ok.2⟩
  have eq : readBack q w =
      (entries.filter fun y => (expected y).contains w).filter (fun y => allowed y q) := by
    rw [readBack, List.filter_filter]
    apply congrArg (fun f => entries.filter f)
    funext y
    rw [Bool.eq_iff_iff]
    simp [forms_iff, allowed_iff, and_comm]
  rw [eq, unique_reading x w hw]
  simp [(allowed_iff x q).mpr ok]

/-- Recover the first sup even when no source ending is provided.
The analysis supplies only the two IDs, direct links, frame and construal.
Trying just one ending per lexical proposal suffices by the converse
in allowed_iff. This search never looks up the expected spelling. -/
def sources (i j : Nat) (graph : B018.Dependencies) (frame : B020.Frame)
    (reading : B020.Reading) (substantive : Bool) (w : String) : List (Item × B018.Sup) :=
  entries.filterMap fun x =>
    let q : Input := ⟨i, j, graph, x.required, frame, reading, substantive⟩
    if w ∈ forms x q then some (x, x.required) else none

-- connects: Panini.Batch.B018 | Panini.Grammar.Paradigm | sources_iff | Testing one sup per analysis is complete for all 21 possible first-member occurrences and all generated spellings.
theorem sources_iff (x : Item) (q : Input) (w : String) :
    (x, q.source) ∈ sources q.first q.second q.links q.frame q.reading q.substantive w ↔
      w ∈ forms x q := by
  rw [sources, List.mem_filterMap]
  constructor
  · rintro ⟨y, _, h⟩
    dsimp only at h
    split at h
    · rename_i ok
      obtain ⟨rfl, he⟩ := Prod.mk.inj (Option.some.inj h)
      rw [he] at ok
      exact ok
    · contradiction
  · intro h
    have hx : x ∈ entries := by cases x <;> decide
    have eq := (recover x q w h).2.1
    refine ⟨x, hx, ?_⟩
    dsimp only
    rw [← eq]
    exact if_pos h

/-- The two possible observations can have different frame evidence.
Inverting the words nevertheless recovers the same proposal and sup
whenever both observations have any analysis in this sample. -/
theorem unique_source (x y : Item) (q t : Input) (w : String)
    (hx : w ∈ forms x q) (hy : w ∈ forms y t) :
    x = y ∧ q.source = t.source := by
  obtain ⟨a, ha⟩ := (forms_iff x q w).mp hx
  obtain ⟨b, hb⟩ := (forms_iff y t w).mp hy
  have h := (unique_reading x w ha).symm.trans (unique_reading y w hb)
  have same := (List.cons.inj h).1
  exact ⟨same, a.2.1.trans ((congrArg Item.required same).trans b.2.1.symm)⟩

/-! ## Positive and negative controls -/

def sample (x : Item) : Input :=
  { first := 11, second := 12, links := [(12,11)], source := x.required }

theorem role_controls :
    let agent := { sample .snake with frame := .action (some 11) none }
    let tool := { sample .claws with frame := .action none (some 11) }
    let image := { sample .wind with frame := .action none (some 11) }
    forms .snake agent = ["ahihataḥ"] ∧
    forms .claws tool = ["nakhanirbhinnaḥ"] ∧
    forms .claws { tool with frame := .action (some 7) (some 8) } = [] ∧
    forms .snake { agent with links := [(11,7),(7,12)] } = [] ∧
    forms .wind image = [] ∧
    forms .wind { image with reading := .highPraise } = ["vātacchedyam"] ∧
    forms .wind { image with reading := .exaggeratedBlame } = ["vātacchedyam"] := by
  decide +kernel

theorem food_and_gold :
    let poured := { sample .milk with frame := .dresses 11 12 }
    let mixed := { poured with frame := .mixes 11 12 }
    let made := { sample .gold with frame := .makes 12 11 }
    forms .milk poured = ["kṣīraudanaḥ"] ∧ forms .curds poured = ["dadhyodanaḥ"] ∧
    forms .sugar poured = [] ∧ forms .curds mixed = [] ∧
    forms .sugar mixed = ["guḍapṛthukāḥ"] ∧
    forms .gold made = ["kuṇḍalahiraṇyam"] ∧
    forms .gold { made with frame := .makes 11 12 } = [] ∧
    forms .gold { made with frame := .uses 12 11 } = [] := by decide +kernel

theorem ablative_controls :
    let singular := sample .heaven
    let plural := sample .wolves
    forms .wolves plural = ["vṛkabhayam"] ∧
    forms .wolves { plural with source := B018.selectSup 3 .bahu } = [] ∧
    forms .heaven singular = ["svargapatitaḥ"] ∧ forms .palace singular = [] ∧
    forms .wheel singular = ["cakramuktaḥ"] ∧
    forms .little singular = ["stokādmuktaḥ", "stokānmuktaḥ"] ∧
    forms .little { singular with source := B018.selectSup 2 .eka } = [] ∧
    forms .little { singular with substantive := true } = [] ∧
    forms .far singular = ["dūrādāgataḥ"] ∧
    forms .far { singular with source := B018.selectSup 1 .eka } = [] := by
  decide +kernel

theorem locative_controls :
    forms .dice (sample .dice) = ["akṣaśauṇḍaḥ"] ∧
    forms .pot (sample .pot) = ["sthālīpakvaḥ"] ∧
    forms .pot { sample .pot with source := B018.selectSup 2 .eka } = [] ∧
    forms .dice { sample .dice with links := [(11,13)] } = [] := by decide +kernel

/-- Even the free first *word* and the technical citation can agree
while only one of their histories supplies the compound. -/
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B020 | hidden_ablative | Vṛkebhyaḥ has the same sup name and spelling for dative and ablative, but the latter alone licenses vṛkabhayam here.
theorem hidden_ablative (q : Input) (h : linked q) :
    let d := B018.selectSup 3 .bahu
    let a := B018.selectSup 4 .bahu
    B018.supNames.get d = B018.supNames.get a ∧
    Paradigm.forms "vṛk" .masc .dat .pl = ["vṛkebhyaḥ"] ∧
    Paradigm.forms "vṛk" .masc .abl .pl = ["vṛkebhyaḥ"] ∧
    forms .wolves { q with source := d } = [] ∧
    forms .wolves { q with source := a } = ["vṛkabhayam"] := by
  dsimp only
  have ha : allowed .wolves { q with source := B018.selectSup 4 .bahu } = true :=
    (allowed_iff _ _).mpr ⟨h, rfl, trivial⟩
  have hd : ¬ Licensed .wolves { q with source := B018.selectSup 3 .bahu } :=
    fun no => (by decide : B018.selectSup 3 .bahu ≠ Item.wolves.required) no.2.1
  exact ⟨rfl, rfl, rfl, Classical.byContradiction (mt (nonempty _ _).mp hd),
    accepted_forms _ _ ha⟩

theorem inverse_examples :
    let test := sources 11 12 [(12,11)] .ordinary .literal false
    test "vṛkabhayam" = [(.wolves, B018.selectSup 4 .bahu)] ∧
    test "stokānmuktaḥ" = [(.little, B018.selectSup 4 .eka)] ∧
    test "stokamuktaḥ" = [] ∧ test "svargādpatitaḥ" = [] := by
  decide +kernel

end Panini.Derivation.CompoundRoles
