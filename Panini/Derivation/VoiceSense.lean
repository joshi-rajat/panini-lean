import Panini.Derivation.VerbalStem
import Panini.Indeclinables
import Panini.Batch.B025
import Panini.Batch.B026
import Panini.Batch.B164
import Panini.Batch.B186

/-!
# Sense, argument structure and the endings of a present verb

Ordinary kartari laṭ, third person (prathama), with the lexical entries
and supported readings specified below. The strings show the verb *after*
the preverbs. These remain in the grammatical input. We retain final s
before pause, and omit accent, prefix phonology and external sandhi.
All role lists include understood objects. Extra roles never substitute
for an object. The order of alternative forms follows each source model.

B010 returns a *local* residual when no special middle applies. We reopen
that branch for the ordinary transitive reading of bare jñā and the
ordinary human apa-vad reading of B012. We do not use the fruit rule
to remove an independently required middle. The two categories of
evidence correspond to distinct analyses. Other exceptional readings
and other sources of pada choice are excluded.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
-/

namespace Panini.Derivation.VoiceSense

open Batch Grammar.Personal
open Batch.B018 (Pada Vacana)

def argument (x : B011.Argument) : Option B010.Argument :=
  match x.role with
  | .object => some (.object .other)
  | .instrument => some (.instrument .other)
  | _ => none

/-- The only information read here from a non-object is its absence
from the object projection. -/
def frame (p : B010.Preverbs) (xs : List B011.Argument) : B010.Frame :=
  ⟨0, p, xs.filterMap argument⟩

def transitive (xs : List B011.Argument) :=
  B011.Frame.transitive {args := xs}

-- connects: Panini.Batch.B010 | Panini.Batch.B011 | roles_agree | Projection from the argument records preserves object absence even for implicit roles.
theorem roles_agree (xs : List B011.Argument) :
    B010.objects (xs.filterMap argument) = [] ↔ transitive xs = false := by
  induction xs with
  | nil => simp [B010.objects, transitive, B011.Frame.transitive]
  | cons x xs ih =>
    rcases x with ⟨i, r, c, v⟩
    unfold B010.objects transitive B011.Frame.transitive at ih ⊢
    cases r <;> first | exact ih | simp [argument, B010.objectOf]

def fruitSite (v : B010.Use) (p : B010.Preverbs) : Prop :=
  (v = .jna .ordinary ∧ p = .bare) ∨ (v = .vad .human .plain ∧ p = .apa)

def fallback (v : B010.Use) (p : B010.Preverbs) (f : B012.Fruit) : List Pada :=
  if v = .jna .ordinary ∧ p = .bare then
    (B012.select .agent (.simple .jna .bare) f).map from12
  else if v = .vad .human .plain ∧ p = .apa then
    (B012.select .agent (.simple .vad .apa) f).map from12
  else [.parasmai]

def series (v : B010.Use) (p : B010.Preverbs) (xs : List B011.Argument)
    (f : B012.Fruit) : List Pada :=
  match B010.select v (frame p xs) with
  | .residual => fallback v p f
  | d => d.padas.map from10

theorem ordinary (v : B010.Use) (p : B010.Preverbs) (xs : List B011.Argument) :
    series v p xs .other = (B010.select v (frame p xs)).padas.map from10 := by
  unfold series
  cases B010.select v (frame p xs) with
  | residual =>
    change fallback v p .other = [.parasmai]
    unfold fallback
    split <;> first | rfl | split <;> rfl
  | _ => rfl

theorem outside (v : B010.Use) (p : B010.Preverbs) (xs : List B011.Argument)
    (f : B012.Fruit) (h : ¬ fruitSite v p) :
    series v p xs f = series v p xs .other := by
  rw [ordinary]
  unfold series
  cases B010.select v (frame p xs) with
  | residual =>
    rw [fallback, if_neg (fun h₁ => h (Or.inl h₁)), if_neg (fun h₂ => h (Or.inr h₂))]
    rfl
  | _ => rfl

-- coverage: 1.3.77 | two_series | An explicit benefit sign creates a second choice only at the two represented fruit sites and only after a local residual.
-- connects: Panini.Batch.B010 | Panini.Batch.B012 | two_series | Distinguish an earlier optional decision from a second branch contributed by an explicit indication of benefit.
theorem two_series (v : B010.Use) (p : B010.Preverbs) (xs : List B011.Argument)
    (f : B012.Fruit) :
    (series v p xs f).length = 2 ↔
      B010.select v (frame p xs) = .optional ∨
      (B010.select v (frame p xs) = .residual ∧ fruitSite v p ∧ f = .byWord) := by
  unfold series
  cases B010.select v (frame p xs) with
  | residual =>
    simp only [fallback, fruitSite]
    split
    · rename_i h
      simp [h]
      cases f <;> decide
    · rename_i h
      split
      · rename_i h'
        simp [h']
        cases f <;> decide
      · rename_i h'
        simp [h, h']
  | _ => simp [B010.Choice.padas]

def material (n : Vacana) (d : Pada) :=
  realize .lat ⟨.prathama, n⟩ d

def thematic (base : String) (n : Vacana) (d : Pada) :=
  base ++ VerbalStem.boundary (material n d)

theorem thematic_grid (b : String) (n : Vacana) (d : Pada) :
    thematic b n d = b ++ VerbalStem.expected .lat ⟨.prathama, n⟩ d := by
  exact congrArg (b ++ ·) (VerbalStem.boundary_grid .lat ⟨.prathama, n⟩ d).2.2

/-!
## Jñā and the apparent object

For this verb we realize the third singular only. The śnā sign in
B035 triggers jā in B174. The selected tiṅ contributes both its sounds
and its pit status to B156. Thus ā before ti and ī before te are outputs
from a single stem calculation. Only these strings need to be translated
between the SLP1 of B156 and IAST.

The examples use the prefixed denial with apa, bare ordinary cognition,
the noncognitive undertaking, and the sam/prati contrast with longing.
An input outside these examples tests local conditions, without asserting
that every sense occurs with every prefix or argument list.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
-/

def weakEnding (d : Pada) : Option B156.Ending := do
  let e := material .eka d
  let c :: cs := e.ending.toList | none
  let a := VerbalStem.personalAffix e c cs
  return ⟨c, String.mk cs, if a.ngit then .ngit else .plain, a.sarva⟩

def knowStem (a : B035.Stage) : Option B156.Stem :=
  if a.left = "jñā".toList ∧ a.sign = .shna ∧ a.right = [] then
    let root := B174.change ⟨"jñ", 'ā', ""⟩ {affix := .shna}
    some (.sna (String.mk (root.toList.map fun c => if c = 'ā' then 'A' else c)))
  else none

def knowForms (d : Pada) : List String :=
  let stages := B035.vikarana .kryadi "jñā" none .ordinary (.sarva .kartari)
  (stages.filterMap knowStem).flatMap fun stem =>
    (weakEnding d).toList.flatMap fun e =>
      (B156.derive stem e).map fun w =>
        String.mk (w.toList.map fun c => match c with | 'A' => 'ā' | 'I' => 'ī' | _ => c)

-- coverage: 1.2.4 | know_grid | Of the two ordinary third singular endings only the non-pit ending te supplies the weak environment.
-- coverage: 3.1.81 | know_grid | Agentive jñā receives śnā before the selected third singular ending.
-- coverage: 7.3.79 | know_grid | The śit affix licenses jā, preceding the further change of the theme.
-- coverage: 6.4.113 | know_grid | The weak consonant-initial middle ending gives jānīte against active jānāti.
-- connects: Panini.Batch.B035 | Panini.Batch.B174 | know_grid | The śnā stage of jñā supplies the environment for jā.
-- connects: Panini.Grammar.Personal | Panini.Batch.B156 | know_grid | The two singular candidates feed the actual pit-sensitive alternation in śnā.
theorem know_grid (d : Pada) :
    (B035.vikarana .kryadi "jñā" none .ordinary (.sarva .kartari)).filterMap knowStem =
      [.sna "jA"] ∧
    (weakEnding d).map B156.Ending.weak = some (decide (d = .atmane)) ∧
    knowForms d = [if d = .atmane then "jānīte" else "jānāti"] := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

def Mandatory (p : B010.Preverbs) (s : B010.JnaSense) (xs : List B011.Argument) :=
  (p ≠ .bare ∧ s = .deny) ∨ transitive xs = false ∨
  ((p = .sam ∨ p = .prati) ∧ s ≠ .rememberLongingly)

instance (p : B010.Preverbs) (s : B010.JnaSense) (xs : List B011.Argument) :
    Decidable (Mandatory p s xs) := by unfold Mandatory; infer_instance

def know (p : B010.Preverbs) (s : B010.JnaSense) (xs : List B011.Argument)
    (f : B012.Fruit := .other) :=
  (series (.jna s) p xs f).flatMap knowForms

def byBenefit (f : B012.Fruit) (active middle : String) :=
  match f with
  | .other => [active]
  | .agent => [middle]
  | .byWord => [active, middle]

-- coverage: 1.3.44 | know_eq | Prefixed denial mandates middle despite the presence of an object.
-- coverage: 1.3.45 | know_eq | Absence of any object forces jānīte independently of benefit and preverb in this model.
-- coverage: 1.3.46 | know_eq | With a direct object sam and prati exclude longing recollection from their middle prescription.
-- coverage: 1.3.76 | know_eq | Ordinary transitive bare jñā alone reaches the three benefit readings among the represented ordinary uses.
-- connects: Panini.Batch.B010 | Panini.Batch.B012 | know_eq | Earlier obligatory middle and later benefit assignments lead to different actual śnā forms.
theorem know_eq (p : B010.Preverbs) (s : B010.JnaSense) (xs : List B011.Argument)
    (f : B012.Fruit) :
    know p s xs f =
      if Mandatory p s xs then ["jānīte"]
      else if s = .ordinary ∧ p = .bare then byBenefit f "jānāti" "jānīte"
      else ["jānāti"] := by
  have forced : B010.select (.jna s) (frame p xs) = .required ↔ Mandatory p s xs := by
    simp [B010.select, frame, Mandatory, roles_agree]
  have single : B010.select (.jna s) (frame p xs) ≠ .optional := by simp [B010.select]
  simp only [← forced, know, series]
  cases h : B010.select (.jna s) (frame p xs) with
  | required => rfl
  | optional => contradiction
  | residual =>
    simp only [fallback, B010.Use.jna.injEq, reduceCtorEq, false_and, if_false]
    split <;> cases f <;> rfl

theorem denial_and_longing (who : Nat) (form : B011.CaseForm) :
    let xs : List B011.Argument := [⟨who, .object, form, false⟩]
    know .apa .deny xs = ["jānīte"] ∧
    know .apa .ordinary xs = ["jānāti"] ∧
    know .prati .ordinary xs = ["jānīte"] ∧
    know .sam .rememberLongingly xs = ["jānāti"] ∧
    know .bare .ordinary xs .byWord = ["jānāti", "jānīte"] ∧
    know .bare .ordinary [] .byWord = ["jānīte"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
### A case ending does not identify the role

For sam-jñā and prati-jñā we probe the ordinary non-recollective
transitive readings. For bare jñā the knowledge example has an object
in addition to the instrument, while undertaking has only the latter.
An empty list of dependent readings means no grant from the particular
case rules being tested.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.51.htm
-/

def objectReadings (sam : Bool) (i : Nat) : List (B025.Case × String) :=
  let p := if sam then B010.Preverbs.sam else .prati
  let pre := if sam then "सम्" else "प्रति"
  (B025.objectCases (some pre) "ज्ञा").flatMap fun c =>
    let form := if c = .ins then B011.CaseForm.third else .second
    (know p .ordinary [⟨i, .object, form, false⟩]).map (c, ·)

-- coverage: 2.3.22 | object_iff | The extra instrumental object of sam-jñā preserves the same transitive middle form as the accusative.
-- connects: Panini.Batch.B025 | Panini.Batch.B010 | object_iff | The sam/prati split affects object marking even where both verbs receive the same middle.
theorem object_iff (sam : Bool) (i : Nat) (c : B025.Case) (w : String) :
    (c, w) ∈ objectReadings sam i ↔
      (c = .acc ∨ (sam = true ∧ c = .ins)) ∧ w = "jānīte" := by
  have exactList : objectReadings sam i =
      if sam then [(.acc, "jānīte"), (.ins, "jānīte")] else [(.acc, "jānīte")] := by
    cases sam <;> rfl
  rw [exactList]
  cases sam <;> cases c <;> simp

def instrumentReadings (recognize : Bool) (mode : B026.Construal) :
    List (B026.Vibhakti × String) :=
  let v : B026.Verb := ⟨.jna, if recognize then .know else .undertake, [], .entity⟩
  (B026.governed v .instrument mode).flatMap fun c =>
    let ins : B011.Argument := ⟨1, .instrument, if c = .ins then .third else .other, false⟩
    let patient : B011.Argument := ⟨2, .object, .second, false⟩
    (know .bare .ordinary (if recognize then [ins, patient] else [ins])).map (c, ·)

-- coverage: 2.3.51 | instrument_iff | The special relational genitive accompanies jānīte for undertaking. Direct instrumental with recognition and an object instead accompanies jānāti.
-- connects: Panini.Batch.B026 | Panini.Batch.B010 | instrument_iff | Role structure determines both the availability of a relational dependent and the presence of an object.
theorem instrument_iff (recog : Bool) (mode : B026.Construal) (c : B026.Vibhakti)
    (w : String) :
    (c, w) ∈ instrumentReadings recog mode ↔
      ((mode = .direct ∧ c = .ins) ∨ (mode = .relational ∧ recog = false ∧ c = .gen)) ∧
      w = (if recog then "jānāti" else "jānīte") := by
  have cells : instrumentReadings recog mode =
      match recog, mode with
      | false, .direct => [(.ins, "jānīte")]
      | false, .relational => [(.gen, "jānīte")]
      | true, .direct => [(.ins, "jānāti")]
      | true, .relational => [] := by
    cases recog <;> cases mode <;> rfl
  rw [cells]
  cases recog <;> cases mode <;> simp

/-!
### The inherited route in an anu desiderative

Restrict to ordinary jñā with at most the attached anu, no competing
benefit condition. We supply the reduplicated material jijñās before
the thematic boundary. The calculation concerns pada and realization
after san, and does not derive the reduplicated base.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
-/

def context (anu : Bool) (xs : List B011.Argument) : B011.Frame :=
  { modifiers := if anu then [.upasarga .anu] else [], args := xs }

def from11 : B011.Pada → Pada
  | .parasmai => .parasmai
  | .atmane => .atmane

def desire (anu : Bool) (xs : List B011.Argument) : String :=
  thematic "jijñās" .eka (from11 (B011.choose .jna (context anu xs) .san))

-- coverage: 1.3.57 | desiderative | Ordinary bare transitive jñā gains the middle on the san route.
-- coverage: 1.3.58 | desiderative | Attached anu suppresses the additional san permission, including when the object is unspoken.
-- coverage: 1.3.62 | desiderative | The inherited intransitive middle survives that suppression, checked against the simple present on the same role list.
-- connects: Panini.Batch.B010 | Panini.Batch.B011 | desiderative | Compare the actual ordinary forms and the recomputed desiderative, keeping implicit arguments in both tests.
theorem desiderative (anu : Bool) (xs : List B011.Argument) :
    let p := if anu then B010.Preverbs.anu else .bare
    know p .ordinary xs = (if transitive xs then ["jānāti"] else ["jānīte"]) ∧
    desire anu xs = (if anu && transitive xs then "jijñāsati" else "jijñāsate") := by
  have ht : (context anu xs).transitive = transitive xs := rfl
  simp only [know_eq, Mandatory, desire, B011.choose, B011.licensed, B011.base,
    B011.localGround, B011.forAgent, B011.mark, ht, B011.extraSan]
  cases anu <;> cases transitive xs <;>
    simp [context, B011.Frame.preverbs, byBenefit] <;> rfl

theorem hidden_object (x : Nat) :
    desire true [⟨x, .object, .implicitArg, false⟩] = "jijñāsati" ∧
    desire true [⟨x, .instrument, .third, false⟩] = "jijñāsate" ∧
    desire false [⟨x, .object, .implicitArg, false⟩] = "jijñāsate" := ⟨rfl, rfl, rfl⟩

/-!
## One speaker and two speakers

An utterance is human, avian or a sound from a lute in this sample.
Use the six special senses of 47 on the human branch. The paired test
concerns ordinary speech, separate from vimati of 47. Two distinct
speakers control a single dual verb. Concurrent human utterances have
the earlier middle requirement. Only mutually opposed assertions about
the same claim relax it. The preverb choices vi-pra and sam-pra reflect
the particular examples. We do not infer disagreement from the prefix.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.47.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
-/

def vad (n : Vacana) (d : Pada) :=
  (B035.vikarana .bhvadi "vad" none .ordinary (.sarva .kartari)).map
    fun t => thematic (VerbalStem.front t) n d

def speaker (source : B010.Source) (act : B010.SpeechAct) (p : B010.Preverbs)
    (xs : List B011.Argument) (f : B012.Fruit) :=
  (series (.vad source act) p xs f).flatMap (vad .eka)

-- coverage: 1.3.47 | solo_eq | All six special human uses of vad yield vadate in the third singular.
-- coverage: 1.3.49 | solo_eq | For ordinary anu-vad require a human speaker and the absence of an object, including an implicit one.
-- coverage: 1.3.73 | solo_eq | The ordinary apa-vad fallback distinguishes agent benefit, an explicit signal, and another's benefit.
-- connects: Panini.Batch.B010 | Panini.Derivation.VerbalStem | solo_eq | Role-sensitive speech licenses determine the list of realized third singulars.
theorem solo_eq (s : B010.Source) (a : B010.SpeechAct) (p : B010.Preverbs)
    (xs : List B011.Argument) (f : B012.Fruit) :
    speaker s a p xs f =
      if s = .human ∧ (a ≠ .plain ∨ (p = .anu ∧ transitive xs = false)) then ["vadate"]
      else if s = .human ∧ a = .plain ∧ p = .apa then byBenefit f "vadati" "vadate"
      else ["vadati"] := by
  have h : B010.select (.vad s a) (frame p xs) = .required ↔
      s = .human ∧ (a ≠ .plain ∨ (p = .anu ∧ transitive xs = false)) := by
    cases a <;> simp [B010.select, frame, roles_agree]
  have single : B010.select (.vad s a) (frame p xs) ≠ .optional := by simp [B010.select]
  simp only [speaker, series, ← h]
  cases hd : B010.select (.vad s a) (frame p xs) with
  | required => rfl
  | optional => contradiction
  | residual =>
    simp only [fallback, B010.Use.vad.injEq, reduceCtorEq, false_and, if_false, and_assoc]
    split <;> cases f <;> rfl

def concurrent (a b : B010.Utterance) :=
  decide (a.source = .human ∧ b.source = .human ∧ a.tick = b.tick)

def opposed (a b : B010.Utterance) := decide (a.claim = b.claim ∧ a.affirm ≠ b.affirm)

def debateSeries (a b : B010.Utterance) : List Pada :=
  let prior := concurrent a b
  (Indeclinables.vibhasa (prior && opposed a b) prior).reverse.map
    fun yes => if yes then .atmane else .parasmai

-- coverage: 1.1.44 | debate_equivalence | Cancelling and reopening a previous obligation recovers exactly the ordinary paired vad branches.
-- connects: Panini.Indeclinables | Panini.Batch.B010 | debate_equivalence | Compare a scope-first calculation with the earlier local choice for every pair and preverb.
theorem debate_equivalence (a b : B010.Utterance) (p : B010.Preverbs) :
    debateSeries a b = series (.vadPair a b) p [] .other := by
  rw [ordinary]
  change debateSeries a b = (B010.pairChoice a b).padas.map from10
  unfold B010.pairChoice
  split
  · rename_i h
    split <;> rename_i g <;>
      simp only [debateSeries, concurrent, opposed, decide_eq_true h] <;>
      simp [g, Indeclinables.vibhasa, B010.Choice.padas, from10]
  · rename_i h
    simp only [debateSeries, concurrent, decide_eq_false h]
    rfl

def duet (i j : Nat) (a b : B010.Utterance) : List String :=
  if i = j then [] else
    let count := [i, j].length
    (controller ⟨0, count⟩ none).toList.flatMap fun ctrl =>
      (debateSeries a b).flatMap (vad ctrl.number)

-- coverage: 1.3.48 | duet_eq | Simultaneous ordinary human speakers share the dual middle, with non-human and sequential controls.
-- coverage: 1.3.50 | duet_eq | Simultaneous human contradiction on one claim admits vadatas alongside vadete, requiring two speakers.
-- connects: Panini.Batch.B010 | Panini.Grammar.Personal | duet_eq | Two distinct speakers set the number used for both alternatives of a single utterance pair.
theorem duet_eq (i j : Nat) (a b : B010.Utterance) :
    duet i j a b =
      if i = j then []
      else if concurrent a b then
        if opposed a b then ["vadete", "vadatas"] else ["vadete"]
      else ["vadatas"] := by
  unfold duet
  split
  · rfl
  · unfold debateSeries
    cases concurrent a b <;> cases opposed a b <;> rfl

theorem duet_iff (i j : Nat) (a b : B010.Utterance) :
    duet i j a b = ["vadete", "vadatas"] ↔
      i ≠ j ∧ a.source = .human ∧ b.source = .human ∧ a.tick = b.tick ∧
        a.claim = b.claim ∧ a.affirm ≠ b.affirm := by
  have h : duet i j a b = ["vadete", "vadatas"] ↔
      i ≠ j ∧ concurrent a b = true ∧ opposed a b = true := by
    rw [duet_eq]
    by_cases he : i = j <;> cases concurrent a b <;> cases opposed a b <;> simp [he]
  simp [h, concurrent, opposed, and_assoc]

theorem speech_controls :
    let u : B010.Utterance := ⟨.human, 5, 6, true⟩
    let v := {u with affirm := false}
    duet 0 1 u v = ["vadete", "vadatas"] ∧
    duet 0 1 u {v with tick := 6} = ["vadatas"] ∧
    duet 0 1 u {v with claim := 7} = ["vadete"] ∧
    duet 0 1 u {v with source := .bird} = ["vadatas"] ∧
    duet 0 0 u v = [] ∧
    speaker .human .plain .anu [] .other = ["vadate"] ∧
    speaker .lute .plain .anu [] .other = ["vadati"] ∧
    speaker .human .plain .anu [⟨1, .object, .implicitArg, false⟩] .other = ["vadati"] ∧
    speaker .human .plain .apa [⟨1, .object, .second, false⟩] .byWord =
      ["vadati", "vadate"] := by decide

/-!
## Gṝ: two root shapes, a single pada

Take the tudādi entry gṝ nigaraṇe in ordinary variable environments
of 8.2.21, including its pledge reading in 1.3.52. We omit nominal and
fixed lexical exceptions. The śa body, not the initial of the personal
ending, supplies the vowel for the liquid choice. The lexical control
is the homonymous kryādi entry. We *withhold* forms on that branch.
In particular, the Kāśikā on 51 says ava with that entry is unused.
A residual pada at an isolated rule test cannot license that expression.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.21.htm
-/

def grPhone : Char → Option B186.Phone
  | 'g' => some (.basic .g) | 'i' => some (.basic .i) | 'r' => some (.basic .r)
  | 'a' => some (.basic .a)
  | _ => none

def grLetter : B186.Phone → Option Char
  | .basic .g => some 'g' | .basic .i => some 'i'
  | .basic .r => some 'r' | .basic .l => some 'l'
  | _ => none

def alternants (a : B035.Stage) : List String :=
  if a.sign ≠ .sha ∨ a.left ≠ "gṝ".toList then [] else
  let donor := (B164.longR .root "gF".toList).mapM grPhone
  let following := (B035.body a.sign).toList.mapM grPhone
  match donor, following with
  | some root, some xs =>
    (B186.liquids .swallow root (.derivative xs)).filterMap
      fun w => (w.mapM grLetter).map String.mk
  | _, _ => []

def grBases (e : B010.GrEntry) :=
  let classOf := if e = .tudadi then B035.Gana.tudadi else .kryadi
  (B035.vikarana classOf "gṝ" none .ordinary (.sarva .kartari)).flatMap alternants

-- coverage: 3.1.77 | gr_bases | Only the tudādi śa branch reaches these liquid choices.
-- coverage: 7.1.100 | gr_bases | Root-final ṝ supplies ir in this nonlabial entry.
-- coverage: 8.2.21 | gr_bases | The vowel of śa licenses the optional replacement of r by l in the selected variable entry.
-- connects: Panini.Batch.B164 | Panini.Batch.B186 | gr_bases | Convert the actual gir output into phones before the liquid test.
-- connects: Panini.Batch.B035 | Panini.Batch.B186 | gr_bases | Read the vowel-initial theme from the class-specific formation.
theorem gr_bases (e : B010.GrEntry) :
    grBases e = if e = .tudadi then ["gir", "gil"] else [] := by
  cases e <;> rfl

def grWords (e : B010.GrEntry) (p : B010.Preverbs) (s : B010.GrSense)
    (n : Vacana) : List (Pada × String) :=
  let ds := series (.gr e s) p [⟨1, .object, .implicitArg, false⟩] .other
  ds.flatMap fun d => (grBases e).map (fun b => (d, thematic b n d))

def grExpected (n : Vacana) (d : Pada) :=
  [(d, thematic "gir" n d), (d, thematic "gil" n d)]

-- coverage: 1.3.51 | gr_eq | Ava requires a middle for the tudādi entry and receives no realization on the excluded homonym.
-- coverage: 1.3.52 | gr_eq | Sam plus a pledge or assent requires middle in both liquid variants. Ordinary swallowing keeps the active.
-- connects: Panini.Batch.B010 | Panini.Batch.B186 | gr_eq | Both liquid spellings realize the same selected pada in all three numbers.
theorem gr_eq (e : B010.GrEntry) (p : B010.Preverbs) (s : B010.GrSense) (n : Vacana) :
    grWords e p s n =
      if e = .kryadi then []
      else if p = .ava ∨ (p = .sam ∧ s ≠ .swallow) then grExpected n .atmane
      else grExpected n .parasmai := by
  rw [grWords, ordinary]
  cases e <;> cases p <;> cases s <;> rfl

theorem gr_middle_iff (e : B010.GrEntry) (p : B010.Preverbs) (s : B010.GrSense)
    (n : Vacana) :
    (grWords e p s n).map Prod.fst = [.atmane, .atmane] ↔
      e = .tudadi ∧ (p = .ava ∨ (p = .sam ∧ s ≠ .swallow)) := by
  rw [gr_eq]
  by_cases h : p = .ava ∨ (p = .sam ∧ s ≠ .swallow) <;>
    cases e <;> simp [h, grExpected]

theorem gr_controls :
    (grWords .tudadi .ava .swallow .eka).map Prod.snd = ["girate", "gilate"] ∧
    (grWords .tudadi .ava .swallow .dvi).map Prod.snd = ["girete", "gilete"] ∧
    (grWords .tudadi .ava .swallow .bahu).map Prod.snd = ["girante", "gilante"] ∧
    (grWords .tudadi .sam .swallow .eka).map Prod.snd = ["girati", "gilati"] ∧
    (grWords .tudadi .sam .pledge .eka).map Prod.snd = ["girate", "gilate"] ∧
    grWords .kryadi .ava .swallow .eka = [] := by decide

/-!
## Kram: adding a choice to the residual domain

For this comparison keep both śyan and śap as in VerbalStem. The prior
requirements, including the three senses of 38, are evaluated before
the new option. This scope is complementary to the kind of option in
the paired speech test. Examples include the common beginning sense
with pra and upa, and their differing motion readings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.70.htm
https://sanskritvidya.com/panini/7/3/76
-/

def earlier (p : B010.Preverbs) (s : B010.KramSense) : Bool :=
  decide ((p ∈ [B010.Preverbs.bare, .upa, .para] ∧
            s ∈ [B010.KramSense.unimpeded, .zeal, .expansion]) ∨
    (p = .aa ∧ s = .rise) ∨ (p = .vi ∧ s = .stride) ∨
    ((p = .pra ∨ p = .upa) ∧ s = .begin))

def motionSeries (p : B010.Preverbs) (s : B010.KramSense) : List Pada :=
  let prior := earlier p s
  (Indeclinables.vibhasa (decide (p = .bare) && !prior) prior).reverse.map
    fun yes => if yes then .atmane else .parasmai

-- coverage: 1.3.43 | motion_agreement | Unprefixed kram acquires a new option only when the prior requirements all fail.
-- connects: Panini.Indeclinables | Panini.Batch.B010 | motion_agreement | Compare independently scoped vibhāṣā with pada selection for every kram sense and prefix.
theorem motion_agreement (p : B010.Preverbs) (s : B010.KramSense) :
    motionSeries p s = series (.kram s) p [] .other := by
  rw [ordinary]
  cases p <;> cases s <;> rfl

def move (p : B010.Preverbs) (s : B010.KramSense) :=
  (motionSeries p s).flatMap fun d =>
    (VerbalStem.branches (.kram p s) .agent d).map fun b =>
      thematic (VerbalStem.front b) .eka d

-- coverage: 7.3.76 | motion_forms | Two vikaraṇas give distinct presents in each available series. Only parasmaipada lengthens the root.
-- connects: Panini.Batch.B010 | Panini.Derivation.VerbalStem | motion_forms | Reconstruct the independently graded third singular word list from the earlier pada choice.
theorem motion_forms (p : B010.Preverbs) (s : B010.KramSense) :
    move p s = match B010.select (.kram s) (frame p []) with
      | .required => ["kramyate", "kramate"]
      | .optional => ["kramyate", "kramate", "krāmyati", "krāmati"]
      | .residual => ["krāmyati", "krāmati"] := by
  rw [move, motion_agreement, ordinary]
  cases B010.select (.kram s) (frame p []) <;> rfl

theorem full_derivation (p : B010.Preverbs) (s : B010.KramSense) :
    move p s = VerbalStem.forms .lat {verb := .kram p s, agent := ⟨0, 1⟩} := by
  rw [motion_forms, VerbalStem.forms_exact]
  change _ = VerbalStem.seriesForms .lat (.kram p s) .agent
    ⟨⟨.prathama, .eka⟩, .stride (B010.select (.kram s) (frame p []))⟩
  cases B010.select (.kram s) (frame p []) <;> rfl

-- coverage: 1.3.42 | meaning_recovery | Among the seven readings only beginning gives the two short-root presents with both pra and upa.
theorem meaning_recovery (s : B010.KramSense) :
    ("kramate" ∈ move .pra s ∧ "kramyate" ∈ move .upa s) ↔ s = .begin := by
  cases s <;> decide

theorem no_unrestricted_option :
    move .bare .zeal = ["kramyate", "kramate"] ∧
    move .bare .go = ["kramyate", "kramate", "krāmyati", "krāmati"] ∧
    move .upa .go = ["krāmyati", "krāmati"] ∧
    move .upa .zeal = ["kramyate", "kramate"] ∧
    move .pra .zeal = ["krāmyati", "krāmati"] := by decide

end Panini.Derivation.VoiceSense
