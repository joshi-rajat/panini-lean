import Panini.Certified.Nonfinite
import Panini.Certified.RootFormation
import Panini.Certified.Coordination
import Panini.Certified.StemChanges
import Panini.Certified.LexicalChanges
import Panini.Certified.VrddhiBases
import Panini.Certified.VerbAlternation
import Panini.Derivation.NamulObjects
import Panini.Whole.BhujAugment
import Panini.Whole.Pass

/-!
# A connected object construction for 3.4.29–33

The input is an interpretation with an oriented object link, a dependency
graph, and a lexical entry with its actual attachment history. We restrict
the formation to unprefixed simple roots or exactly one ṇic on pūr or knūy.
The cause or lexical origin of that attachment is upstream. We check
the history, sanādi status and realization, without deriving 3.1.26.
Object status (including temporal karman with jīv), the intended domains
of the two actions, lexical denotations and the measure conveyed by the
whole expression come from interpretation. Domain membership concerns
intended referents, including rhetorical uses. No observation of real
weather or of an actual survey is required.

We follow Certified.Nonfinite on same agent and anteriority at 29 alone,
and on all three transitive vid entries. Kāśikā provides the examples and
the Nyāsa explains why the ū of mūṣikābila survives. The supplied lemma
is also the IAST combining form except for carman and yāvat. Other first
members are assumed ready for concatenation with the consonant onset.
Output is the obligatory compound in isolation, before external sandhi.
No accents, competing ktvā constructions or analysis of an arbitrary
Sanskrit sentence are claimed.

* [Kāśikā 3.4.29–33](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
* [Nyāsa on 3.4.32](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.32.htm)
* [Bālamanoramā 3350–51](https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_उत्तर-४))
* [Kāśikā 7.3.36, 86](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/)
* [Kāśikā 6.4.51](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/)
-/

namespace Panini.Whole.ObjectKrt
open Batch Certified Derivation
open Nonfinite (Root Part Role Denotation Meaning Measure)

inductive Entry where
  | see | know | obtain | consider | live | fill | wet
  deriving DecidableEq

def Entry.key : Entry → Root
  | .see => .drsh
  | .know => .vidKnow
  | .obtain => .vidFind
  | .consider => .vidConsider
  | .live => .jiv
  | .fill => .purCaus
  | .wet => .knuCaus

def Entry.citation : Entry → String
  | .see => "dṛś"
  | .know | .obtain | .consider => "vid"
  | .live => "jīv"
  | .fill => "pūr"
  | .wet => "knūy"

structure Reading where
  entry : Entry
  history : List RootFormation.AttachmentKind := []
  lemma : String
  senses : List Denotation := []
  measure : Option Measure := none
  meaning : Meaning := .action
  noun : Nat
  head : Nat
  roles : List (Nat × Nat × Role)
  dependencies : List (Nat × Nat)
  finite : List Nat := []
  domain : List Nat := []
  selected : List Nat := []
  agent : Nat := 0
  mainAgent : Nat := 0
  time : Nat := 0
  mainTime : Nat := 0

inductive Route where
  | survey | extent | ordinary | rain (short : Bool) | garment
  deriving DecidableEq

def Route.source : Route → Nat
  | .survey => 29
  | .extent => 30
  | .ordinary => 31
  | .rain _ => 32
  | .garment => 33

def routes : List Route :=
  [.survey, .extent, .ordinary, .rain false, .rain true, .garment]

theorem searched (r : Route) : r ∈ routes := by
  cases r with
  | rain s => cases s <;> decide
  | _ => decide

/-! ## From history and events to one or more marked chains -/

def complex (x : Reading) : RootFormation.Complex := ⟨x.entry.citation, x.history⟩

def historyOK (x : Reading) :=
  if x.entry == .fill || x.entry == .wet then
    x.history == [.localAffix .nic] &&
      RootFormation.run RootFormation.giveStatus ⟨complex x, .dhatu (complex x)⟩
  else x.history.isEmpty

def History (x : Reading) :=
  x.history = if x.entry = .fill ∨ x.entry = .wet then [.localAffix .nic] else []

theorem history_iff (x : Reading) : historyOK x = true ↔ History x := by
  by_cases c : x.entry = .fill ∨ x.entry = .wet
  · simp only [historyOK, History, Bool.or_eq_true, beq_iff_eq, if_pos c, Bool.and_eq_true,
      RootFormation.exactRoot.iff_spec, RootFormation.stateSpec, and_true]
    exact ⟨And.left, fun h => ⟨h, [], .nic, h⟩⟩
  · simp [historyOK, History, c]

def full (e : Entry) : List Part :=
  Nonfinite.attach {root := e.key, out := .defer} .namul

def chain (e : Entry) (r : Route) : List Part :=
  if r == .rain true then (full e).map Nonfinite.dropLongU else full e

def proposal (x : Reading) (r : Route) : Nonfinite.Input :=
  {root := x.entry.key, sense := x.meaning, out := .build (chain x.entry r)}

def objectRole (x : Reading) : Role :=
  if x.roles.contains (x.noun, x.head, Role.object) then .object else .other

def quantifier (x : Reading) : Nonfinite.Quantifier :=
  if B059.coversAll x.domain x.selected then .all else .other

def Object (x : Reading) := (x.noun, x.head, Role.object) ∈ x.roles

def Total (x : Reading) :=
  x.domain ≠ [] ∧ ∀ a ∈ x.domain, a ∈ x.selected

theorem object_iff (x : Reading) : objectRole x = .object ↔ Object x := by
  simp [objectRole, Object]

theorem total_iff (x : Reading) : quantifier x = .all ↔ Total x := by
  simp [quantifier, B059.coversAll_iff, Total]

def partner (x : Reading) (r : Route) : Nonfinite.Partner :=
  {i := proposal x r, role := objectRole x, lemma := x.lemma,
    word := x.lemma, after := x.lemma, senses := x.senses, measure := x.measure}

def authorize (x : Reading) : Route → Bool
  | .survey => Nonfinite.exhaustive
      ⟨⟨proposal x .survey, objectRole x, quantifier x, x.lemma⟩,
       x.agent, x.mainAgent, x.time, x.mainTime⟩
  | .extent => Nonfinite.extent ⟨proposal x .extent, objectRole x, quantifier x, x.lemma⟩
  | .ordinary => Nonfinite.filling (partner x .ordinary)
  | .rain s => Nonfinite.rain (partner x (.rain s))
  | .garment => Nonfinite.garment (partner x .garment)

/-- Independent conditions on the reading, with no proposed suffix or word. -/
def Ground (x : Reading) : Route → Prop
  | .survey => Total x ∧ x.agent = x.mainAgent ∧ x.time < x.mainTime ∧
      (x.entry = .see ∨ x.entry = .know ∨ x.entry = .obtain ∨ x.entry = .consider)
  | .extent => x.lemma = "yāvat" ∧ (x.entry = .obtain ∨ x.entry = .live)
  | .ordinary => x.entry = .fill ∧ (x.lemma = "carman" ∨ x.lemma = "udara")
  | .rain _ => x.entry = .fill ∧ x.measure = some .rainfall
  | .garment => x.entry = .wet ∧ x.measure = some .rainfall ∧
      Denotation.garment ∈ x.senses

private theorem standard (x : Reading) (r : Route) (h : r ≠ .rain true) :
    Nonfinite.Takes (proposal x r) .namul := by
  refine ⟨full x.entry, ?_, ?_⟩
  · simp [proposal, chain, h]
  · rfl

private theorem rain_iff (x : Reading) (s : Bool) :
    authorize x (.rain s) = true ↔ Object x ∧ x.meaning = .action ∧ Ground x (.rain s) := by
  rw [authorize, Nonfinite.exactRain.iff_spec]
  simp only [Nonfinite.RainSpec, partner, proposal, object_iff, Ground, true_and]
  have key : x.entry.key = .purCaus ↔ x.entry = .fill := by
    cases x.entry <;> decide
  rw [key]
  constructor
  · rintro ⟨e, ob, m, a, _⟩
    exact ⟨ob, a, e, m⟩
  · rintro ⟨ob, a, e, m⟩
    refine ⟨e, ob, m, a, ?_⟩
    rw [e]
    cases s
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩

theorem authorize_iff (x : Reading) (r : Route) :
    authorize x r = true ↔ Object x ∧ x.meaning = .action ∧ Ground x r := by
  cases r with
  | rain s => exact rain_iff x s
  | survey =>
    rw [authorize, Nonfinite.exactExhaustive.iff_spec]
    simp only [Nonfinite.ExhaustiveSpec, object_iff, total_iff,
      standard x .survey (by decide), and_true, Ground]
    cases h : x.entry <;>
      simp [proposal, h, Entry.key, and_assoc, and_comm, and_left_comm]
  | extent =>
    rw [authorize, Nonfinite.exactExtent.iff_spec]
    simp only [Nonfinite.ExtentSpec, object_iff,
      standard x .extent (by decide), and_true, Ground]
    cases h : x.entry <;>
      simp [proposal, h, Entry.key, and_assoc, and_comm, and_left_comm]
  | ordinary =>
    rw [authorize, Nonfinite.exactFilling.iff_spec]
    simp only [Nonfinite.FillingSpec, Nonfinite.Controlled, partner, object_iff,
      standard x .ordinary (by decide), and_true, true_and, Ground]
    cases h : x.entry <;>
      simp [proposal, h, Entry.key, and_assoc, and_comm, and_left_comm]
  | garment =>
    rw [authorize, Nonfinite.exactGarment.iff_spec]
    simp only [Nonfinite.GarmentSpec, Nonfinite.Controlled, partner, object_iff,
      standard x .garment (by decide), and_true, true_and, Ground]
    cases h : x.entry <;>
      simp [proposal, h, Entry.key, and_assoc, and_comm, and_left_comm]

/-! ## A single prescription, including the two realizations of 32

The joint offer is taken from the actual successful proposal. Distinct
spellings under one rule never create a co-prescription of another affix.
We retain the full dependency check, including accidental identity of the
two occurrences and a finite member on either side.
-/

def namul : Coordination.Suffix := ⟨"ṇamul", (Bhuj.suffixText .namul).toList⟩

def granted (x : Reading) (r : Route) := historyOK x && authorize x r

def governor (x : Reading) : Coordination.Governor :=
  ⟨⟨⟨⟨x.noun, x.lemma, none⟩, ⟨x.head, x.entry.citation, none⟩, x.dependencies⟩,
    x.finite⟩, [(x.noun, x.head)]⟩

def gerund (x : Reading) (r : Route) : Coordination.Gerund :=
  ⟨governor x, if Bhuj.avyaya .namul then [x.head] else [],
    .thirdFourth r.source, if granted x r then [namul] else [], namul⟩

def Linked (x : Reading) :=
  x.noun ≠ x.head ∧ ((x.noun, x.head) ∈ x.dependencies ∨
    (x.head, x.noun) ∈ x.dependencies) ∧ x.noun ∉ x.finite ∧ x.head ∉ x.finite

def Domain (x : Reading) := Linked x ∧ History x ∧ Object x ∧ x.meaning = .action

def joined (x : Reading) := Coordination.Plan.join .tatpurusa [x.noun, x.head]

theorem outside (r : Route) : ¬ Coordination.Series (.thirdFourth r.source) := by
  rw [← Coordination.series_iff]
  cases r <;> exact Bool.false_ne_true

-- connects: Panini.Certified.Nonfinite | Panini.Certified.Coordination | structure_iff | A successful object grant induces a singleton am prescription at the very two linked, nonfinite occurrences.
theorem structure_iff (x : Reading) (r : Route) (p : Coordination.Plan) :
    Coordination.upapadaDecision ⟨gerund x r, p⟩ = true ↔
      Domain x ∧ Ground x r ∧ p = joined x := by
  have av := (Bhuj.stable .namul).2.2.1
  have active : (gerund x r).frame.context.words.y.id ∈ (gerund x r).indeclinables := by
    simp [gerund, governor, av]
  have sound : namul.audible = ['a','m'] := rfl
  rw [Coordination.before_series _ active (outside r)]
  have eq : granted x r = true ↔ History x ∧ Object x ∧ x.meaning = .action ∧ Ground x r := by
    rw [granted, Bool.and_eq_true, history_iff, authorize_iff]
  have main :
      Coordination.restrictionSpec ⟨gerund x r, p⟩ ↔
        Linked x ∧ granted x r = true ∧ p = joined x := by
    cases h : granted x r <;>
      simp [Coordination.restrictionSpec, gerund, av, h, Coordination.Bound,
        Coordination.Upapada, Coordination.Compatible, Coordination.Pair.ids, sound,
        governor, Linked, joined, and_assoc]
  rw [main, eq]
  simp [Domain, and_assoc]

/-! ## The causative base, vowel grade and loss of ṇi

In knūy the pre-ṇic p first adjoins to the base, then 6.1.66 removes
the internal y. The long ū grades only in the presence of puk.
The internal notation for these forms and the ṇi site is SLP1.
-/

def niLog := Markers.parse (.affix false false)
  [Eti.n, B008.oral .i, .c (.stop .palatal .voiceless)]

def niBody := (Markers.spell (Markers.audible niLog)).toList

def addP : VrddhiBases.Verb :=
  {key := "knUy", stem := ['k','n','U'], final := 'y',
   affix := ⟨.nic, ['R','c'], "Ric"⟩, out := "knUyp".toList}

def loseY : LexicalChanges.Loss :=
  ⟨[.p .k, .p .n, .uu], .p .y, [.p .p], .internal, [.p .k, .p .n, .uu, .p .p]⟩

def expanded := if VrddhiBases.pukRun addP then addP.out else addP.stem ++ [addP.final]

def beforeGrade :=
  if expanded.getLast? == some 'p' && LexicalChanges.loseGlide loseY then
    expanded.erase 'y' else expanded

def wetSite (puk : Bool) : VerbAlternation.Site :=
  let l := beforeGrade.take 2
  let v := beforeGrade[2]?.getD ' '
  let r := beforeGrade.drop 3
  {left := l, trial := v, right := r, a := {cls := .ardha, text := niBody, marks := [.nn]},
    out := l ++ B175.guna v ++ r, puk := puk}

def wetGrade := wetSite (VrddhiBases.pukRun addP)

def knop := if VerbAlternation.internalRun wetGrade then wetGrade.out else beforeGrade

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.VerbAlternation | wet_grade | After the loss of y in the augmented stem the p has to be the actual puk for grade on long ū.
theorem wet_grade :
    VrddhiBases.Puk addP ∧ expanded = "knUyp".toList ∧
    LexicalChanges.LostGlide loseY ∧ beforeGrade = "knUp".toList ∧
    VerbAlternation.Internal wetGrade ∧ ¬ VerbAlternation.Internal (wetSite false) ∧
    knop = "knop".toList := by
  rw [← VrddhiBases.exactPuk.iff_spec, ← LexicalChanges.exactGlide.iff_spec,
    ← VerbAlternation.exactInternal.iff_spec, ← VerbAlternation.exactInternal.iff_spec]
  exact ⟨rfl, rfl, rfl, rfl, rfl, Bool.false_ne_true, rfl⟩

def itQuery (b : List Char) : AugmentChoices.Query :=
  {root := String.mk (b ++ niBody), onset := Bhuj.initial .namul,
   tail := Bhuj.rest .namul, out := 'i' :: namul.audible}

def niSite (b : List Char) : StemChanges.NiSite :=
  {before := b, source := if niBody == ['i'] then .nic else .other,
   following :=
     {tag := .other, sounds := namul.audible, marks := ['R','u','l'],
      secondary := Absolutives.assigns (Bhuj.designation .namul) .ardhadhatuka,
      it := AugmentChoices.defaultRun (itQuery b)}, out := b}

def loseNi (b : List Char) :=
  if StemChanges.niRun
      (fun t => !t.following.it && ![StemChanges.Tag.kta, .ktavatu].contains t.following.tag)
      [[]] (niSite b) then (niSite b).out else b ++ niBody

-- connects: Panini.Whole.BhujSuffix | Panini.Certified.StemChanges | no_ni | The same audible vowel-initial ṇamul prevents default iṭ and licenses deletion of causative i after every radical.
theorem no_ni (b : List Char) :
    niBody = ['i'] ∧ Bhuj.Affix .namul ∧ ¬ AugmentChoices.DefaultIt (itQuery b) ∧
      StemChanges.PlainNi (niSite b) ∧ loseNi b = b := by
  have h : StemChanges.PlainNi (niSite b) :=
    ⟨⟨rfl, .inl rfl⟩, rfl, by simp [StemChanges.Nistha, niSite], rfl⟩
  refine ⟨rfl, Bhuj.affix .namul, ?_, h, ?_⟩
  · rw [← AugmentChoices.exactDefault.iff_spec]
    exact Bool.false_ne_true
  · exact if_pos ((StemChanges.exactNi.iff_spec _).mpr h)

/-! ## Reading the actual marked proposal

Only the selected chain reaches this operation. The radical in the
pūr branch is read back after optional deletion. A lexical knuCaus
stands for the complex licensed by the separately checked history.
Simple grades and the two yāvat junctions reuse NamulObjects. The
deliberative vid has the same sounds as the knowledge entry.
-/

def radicalSLP (cs : List Char) := cs.map fun c => if c == 'ū' then 'U' else c

def stem : List Part → Option (List Char)
  | [.radical cs, .affix .nic, .affix .namul] => some (loseNi (radicalSLP cs))
  | [.base .knuCaus, .affix .namul] => some (loseNi knop)
  | [.base .drsh, .affix .namul] => some (NamulObjects.base .see)
  | [.base .vidKnow, .affix .namul]
  | [.base .vidConsider, .affix .namul] => some (NamulObjects.base .know)
  | [.base .vidFind, .affix .namul] => some (NamulObjects.base .obtain)
  | [.base .jiv, .affix .namul] => some (NamulObjects.base .live)
  | _ => none

def right (ps : List Part) :=
  (stem ps).map fun b => NamulObjects.iast b ++ Bhuj.suffixText .namul

def left (x : Reading) :=
  if x.lemma == "carman" then NamulObjects.hide
  else if x.lemma == "yāvat" then
    match x.entry with
    | .live => NamulObjects.extentLeft .live
    | .see => NamulObjects.extentLeft .see
    | .obtain | .know | .consider => NamulObjects.extentLeft .obtain
    | .fill | .wet => x.lemma
  else x.lemma

def first (x : Reading) :=
  if x.lemma = "carman" then "carma"
  else if x.lemma = "yāvat" then
    match x.entry with
    | .live => "yāvaj"
    | .fill | .wet => x.lemma
    | _ => "yāvad"
  else x.lemma

def last (e : Entry) (r : Route) :=
  match e with
  | .see => "darśam"
  | .know | .obtain | .consider => "vedam"
  | .live => "jīvam"
  | .fill => if r = Route.rain true then "pram" else "pūram"
  | .wet => "knopam"

theorem left_text (x : Reading) : left x = first x := by
  simp only [left, first, NamulObjects.hide_measure.1, beq_iff_eq]
  cases x.entry <;> rfl

theorem right_text (e : Entry) (r : Route) :
    right (chain e r) = some (last e r) := by
  by_cases h : r = .rain true <;>
    simp only [chain, beq_iff_eq, h, ↓reduceIte] <;>
    cases e <;> simp only [last, h, ↓reduceIte] <;> rfl

def derive (x : Reading) : List (Route × String) :=
  routes.filterMap fun r =>
    if Coordination.upapadaDecision ⟨gerund x r, joined x⟩ then
      (right (chain x.entry r)).map fun tail => (r, left x ++ tail)
    else none

def Licensed (x : Reading) (r : Route) (w : String) :=
  Domain x ∧ Ground x r ∧ w = first x ++ last x.entry r

-- connects: Panini.Certified.Nonfinite | Panini.Whole.BhujSuffix | complete | Relate every tagged surface form to independent event, history, compound and orthographic conditions in both directions.
theorem complete (x : Reading) (r : Route) (w : String) :
    (r, w) ∈ derive x ↔ Licensed x r w := by
  simp only [derive, List.mem_filterMap, right_text, Option.map_some, left_text,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, structure_iff]
  simp [Licensed, searched, and_assoc, eq_comm (a := w)]
  intro _
  constructor
  · rintro ⟨_, g, rfl, e⟩
    exact ⟨g, e⟩
  · rintro ⟨g, e⟩
    exact ⟨_, g, rfl, e⟩

def grammar : Pass Reading Route String where
  accepts x := Domain x ∧ ∃ r, Ground x r
  allows := Licensed
  run := derive
  checked := complete
  progress x := by
    constructor
    · rintro ⟨d, r, g⟩
      exact ⟨r, _, d, g, rfl⟩
    · rintro ⟨r, _, d, g, _⟩
      exact ⟨d, r, g⟩

/-- A fixed pass over six branches, with structural scans of the supplied
finite lists and no recursive reintroduction of a deleted suffix. -/
theorem bounded (x : Reading) : (derive x).length ≤ 6 := by
  exact List.length_filterMap_le _ routes

theorem outputs (x : Reading) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ r, Licensed x r w := grammar.realizes x w

/-- Even if the ordinary filling condition is met as well, the left
member survives identically in both outputs. The short branch has
neither a shortened companion nor a surviving causative i. -/
theorem rain_language (x : Reading) (d : Domain x) (e : x.entry = .fill)
    (m : x.measure = some .rainfall) (w : String) :
    w ∈ grammar.outputs x ↔
      w = first x ++ "pūram" ∨ w = first x ++ "pram" := by
  rw [outputs]
  constructor
  · rintro ⟨r, _, _, rfl⟩
    rw [e]
    by_cases h : r = .rain true <;> simp [last, h]
  · rintro (rfl | rfl)
    · exact ⟨.rain false, d, ⟨e,m⟩, by rw [e]; rfl⟩
    · exact ⟨.rain true, d, ⟨e,m⟩, by rw [e]; rfl⟩

/-- Overlapping grounds may yield the same spelling. Precisely the
rainfall reading of causative pūr can supply two different words. -/
theorem distinct_iff (x : Reading) :
    (∃ u ∈ grammar.outputs x, ∃ v ∈ grammar.outputs x, u ≠ v) ↔
      Domain x ∧ x.entry = .fill ∧ x.measure = some .rainfall := by
  simp only [outputs, Licensed]
  constructor
  · rintro ⟨u, ⟨r, d, gr, rfl⟩, v, ⟨s, _, gs, rfl⟩, diff⟩
    refine ⟨d, ?_⟩
    by_cases a : r = .rain true
    · subst r
      exact gr
    by_cases b : s = .rain true
    · subst s
      exact gs
    exfalso
    apply diff
    cases x.entry <;> simp [last, a, b]
  · rintro ⟨d, e, m⟩
    refine ⟨_, ⟨.rain false, d, ⟨e,m⟩, rfl⟩, _, ⟨.rain true, d, ⟨e,m⟩, rfl⟩, ?_⟩
    rw [e]
    intro h
    have bad : "pūram" = "pram" :=
      String.ext (List.append_cancel_left (as := (first x).data) (congrArg String.data h))
    exact (by decide : "pūram" ≠ "pram") bad

/-! ## Checks on complete analyses

Both history controls retain the correct root name. The second also has
dhātu status, so status alone would admit a spurious causal analysis.
-/

def survey : Reading :=
  {entry := .see, lemma := "kanyā", noun := 4, head := 7,
   roles := [(4,7,.object)], dependencies := [(7,4)], domain := [8,6,8],
   selected := [6,8], agent := 5, mainAgent := 5, time := 2, mainTime := 3}

def extent : Reading :=
  {survey with entry := .live, lemma := "yāvat", domain := [], mainTime := 2}

def mouse : Reading :=
  {extent with
    entry := .fill, history := [.localAffix .nic],
    lemma := "mūṣikābila", measure := some .rainfall}

def cloth : Reading :=
  {mouse with entry := .wet, lemma := "vastra", senses := [.garment]}

theorem survey_controls :
    derive survey = [(.survey, "kanyādarśam")] ∧
    derive {survey with entry := .consider, lemma := "brāhmaṇa"} =
      [(.survey, "brāhmaṇavedam")] ∧
    derive {survey with selected := [6]} = [] ∧
    derive {survey with domain := []} = [] ∧
    derive {survey with mainAgent := 8} = [] ∧
    derive {survey with mainTime := 2} = [] := by decide +kernel

theorem extent_controls :
    derive extent = [(.extent, "yāvajjīvam")] ∧
    derive {extent with entry := .obtain} = [(.extent, "yāvadvedam")] ∧
    derive {extent with entry := .know} = [] ∧
    derive {extent with dependencies := [(4,8)]} = [] ∧
    derive {extent with finite := [7]} = [] := by decide +kernel

theorem rain_controls :
    derive mouse = [(.rain false, "mūṣikābilapūram"), (.rain true, "mūṣikābilapram")] ∧
    derive {mouse with measure := none} = [] ∧
    derive {mouse with roles := [(4,7,.instrument)]} = [] ∧
    derive {mouse with history := []} = [] ∧
    derive {mouse with history := [.localAffix .san]} = [] ∧
    derive {mouse with lemma := "carman", measure := none} = [(.ordinary, "carmapūram")] ∧
    derive {mouse with lemma := "udara", measure := none} = [(.ordinary, "udarapūram")] := by
  decide +kernel

theorem wet_controls :
    derive cloth = [(.garment, "vastraknopam")] ∧
    derive {cloth with measure := some .length} = [] ∧
    derive {cloth with senses := [.moistener]} = [] ∧
    derive {cloth with history := [.unrelated "ṇic"]} = [] ∧
    derive {cloth with roles := [(4,9,.object)]} = [] := by
  decide +kernel

end Panini.Whole.ObjectKrt
