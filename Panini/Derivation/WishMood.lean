import Panini.Batch.B011
import Panini.Batch.B033
import Panini.Batch.B056
import Panini.Batch.B057
import Panini.Batch.B061
import Panini.Batch.B062
import Panini.Batch.B168
import Panini.Batch.B187
import Panini.Batch.B192
import Panini.Batch.B194
import Panini.Batch.B199
import Panini.Batch.B200
import Panini.Derivation.ClassSigns
import Panini.Derivation.Krtya
import Panini.Grammar.Paradigm
import Panini.Grammar.Visarga

/-!
# What can be read off an optative?

Kāśikā on 3.3.153–166, especially the contrasts between the wish itself,
its complement, and the case frames for making a mat.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.157.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.159.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.66.htm

The analyses are supplied, including sense, disclosure, participant
indices and particle scope. Exclude counterfactuals. Negatives delimit
the contribution of these rules only. Display isolated IAST words before
external sandhi, without accent. Matrix citations and input cues retain
B056's spelling. The examples fix two person frames. The distinct eater
is referred to as bhavān, the controlled eater speaks as "I" inside the
quotation before iti. Person recovery below depends on this convention.
No claim that sharing an actor itself changes grammatical person.
-/
namespace Panini.Derivation.WishMood

open Panini.Batch Panini.Grammar
open B056 (Form Predicate)

def slp : B062.Sound → Char
  | .a => 'a' | .aa => 'A' | .i => 'i' | .ii => 'I' | .u => 'u' | .e => 'e'
  | .ai => 'E' | .t => 't' | .th => 'T' | .dh => 'D' | .jh => 'J' | .s => 's'
  | .n => 'n' | .m => 'm' | .v => 'v' | .h => 'h' | .r => 'r' | .y => 'y'

/-- Non-a bases only. In the third singular middle, loss of s brings
the y of sīyuṭ into contact with t. The quoted first singular keeps y. -/
def ling (p : B062.Pada) (who : B062.Person) : List Char :=
  let out := B168.processEnding [] .optative ((B062.ling .potential p who .sg).sounds.map slp)
  match out with
  | ['I','y','t','a'] =>
    if B126.glideResidue (.p .y) [.p .t, .p .a] = [] then ['I','t','a'] else out
  | _ => out

def lot (p : B062.Pada) := B062.imperative .ordinary p .prathama .sg

-- coverage: 7.2.79 | exponentContrast | Compare nonfinal s loss in three potential singulars before the glide check on īyta.
-- connects: Panini.Batch.B062 | Panini.Batch.B168 | exponentContrast | The same augment and ending assembly feeds s deletion in the middle and active.
theorem exponentContrast :
    ling .atma .prathama = "Ita".toList ∧ ling .atma .uttama = "Iya".toList ∧
    ling .para .prathama = "yAt".toList ∧
    (lot .atma).body.map slp = "tAm".toList ∧ (lot .para).body.map slp = "tu".toList := by
  decide

/-- Common class formation for the selected finite cells. -/
def bases (g : B035.Gana) (root : String) (pit : Bool) (ending : List Char) :=
  match ending with
  | [] => []
  | c :: cs =>
    (B035.vikarana g root none .ordinary (.sarva .kartari)).flatMap fun st =>
      (ClassSigns.build {stage := st}).flatMap fun b =>
        B156.stems b ⟨c, String.mk cs, if pit then .plain else .ngit, true⟩ false

/-- For bhuj 'eat', take the internal joint through the change of final
j before a stop. Use ścutva before retained j, anusvāra and parasavarṇa
before the resulting k. The bridge recognizes only these joints. -/
def nasalJoint (base : String) (ending : List Char) : List String :=
  match base.toList.reverse with
  | [] => []
  | last :: rev =>
    (B187.forms (B187.verb "Buj") ⟨rev.reverse, last, ending⟩).filterMap fun
    | 'B' :: 'u' :: 'n' :: 'j' :: tail =>
      let pair := B199.contact .internal .dental (.stop .nasal) .palatal (.stop .third)
      some ("bhu" ++ Visarga.iast pair.1 ++ Visarga.iast pair.2 ++ ClassSigns.spell tail)
    | 'B' :: 'u' :: 'n' :: 'g' :: 't' :: tail =>
      let stop := B200.before .velar true false .t
      match B192.nasals .internal [] .dental (.stop .velar .tenuis) [],
          B200.parasavarna .anusvara stop false with
      | [.anusvara], [.bare nasal] =>
        some ("bhu" ++ Visarga.iast nasal ++ Visarga.iast stop ++ "t" ++ ClassSigns.spell tail)
      | _, _ => none
    | _ => none

def eatFinite (ending : List Char) (pit : Bool) :=
  (bases .rudhadi "bhuj" pit ending).flatMap (fun b => nasalJoint b ending)

/-- Take the aniṭ analysis and the visible residue tum as given. The
future marker is obtained from the lṛṭ construction. -/
def strongJoint (c : Char) (cs : List Char) :=
  let before := B175.regular "Buj".toList .simple {kind := .ardha, first := c, rest := cs}
  match before.reverse with
  | [] => []
  | last :: rev => B187.forms (B187.verb "Buj") ⟨rev.reverse, last, c :: cs⟩

def infinitive : List String :=
  (strongJoint 't' ['u','m']).filterMap fun
  | 'B' :: 'o' :: 'g' :: 't' :: cs =>
    some ("bho" ++ Visarga.iast (B200.before .velar true false .t) ++ "t" ++ String.mk cs)
  | _ => none

def futureEat : List String :=
  match B033.future (B033.root "Buj") .lfT with
  | some (.add (.bare (.verb "Buj")) .sya) =>
    (strongJoint 's' ['y','a']).filterMap fun
    | ['B','o','g','s','y','a'] =>
      let sib := (B194.internal .affix [.sound .g] [.sound .y]).pick false
      let stop := B200.before .velar true false sib
      let te := B061.replaceTi (B061.basic .atmane .praSg).text.toList
      some ("bho" ++ Visarga.iast stop ++ Visarga.iast sib ++ "ya" ++ String.mk te)
    | _ => none
  | _ => []

def middle (l : B011.Lakara) (words : List String) :=
  if B011.choose .bhujRudh {sense := .consumption} (.finite l) = .atmane then words else []

def eat (quoted : Bool) : Form → List String
  | .lin => middle .vidhiLing (eatFinite (ling .atma (if quoted then .uttama else .prathama)) false)
  | .lot => middle .lot (eatFinite ((lot .atma).body.map slp) (lot .atma).pit)
  | .lrt => middle .lrt futureEat
  | .tumun => infinitive
  | _ => []

-- coverage: 1.3.66 | eatingCells | Restrict the finite options to the middle under the rudhādi consumption reading.
-- connects: Panini.Derivation.ClassSigns | Panini.Batch.B062 | eatingCells | Śnam before the middle optative and imperative gives two distinct nasal contacts.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | eatingCells | The final velar appears devoiced in the imperative, infinitive and future.
theorem eatingCells :
    eat false .lin = ["bhuñjīta"] ∧ eat true .lin = ["bhuñjīya"] ∧
    eat false .lot = ["bhuṅktām"] ∧ eat false .tumun = ["bhoktum"] ∧
    eat false .lrt = ["bhokṣyate"] := by
  decide

/-! ## Reading a clause position -/

/-- The output of the third-person citation frame can be queried
without retaining the derivational labels, for any input menu. -/
theorem observe (tags : List Form) :
    ("bhuñjīta" ∈ tags.flatMap (eat false) ↔ Form.lin ∈ tags) ∧
    ("bhokṣyate" ∈ tags.flatMap (eat false) ↔ Form.lrt ∈ tags) := by
  have hl (f : Form) : "bhuñjīta" ∈ eat false f ↔ f = .lin := by cases f <;> decide
  have hf (f : Form) : "bhokṣyate" ∈ eat false f ↔ f = .lrt := by cases f <;> decide
  simp [List.mem_flatMap, hl, hf]

def simple (spoken : Bool) (words : List String) :=
  (B056.disclose spoken words).flatMap (eat false)

def able (sufficient : Bool) (governor : String) (words : List String) :=
  (B056.capability sufficient governor words).flatMap (eat false)

-- coverage: 3.3.153 | simpleOrAble | Simple disclosure without kaccit can yield the same third singular as an ability construction.
-- coverage: 3.3.154 | simpleOrAble | A sufficient implicit alam reading licenses bhuñjīta regardless of the governor.
-- coverage: 3.3.155 | simpleOrAble | The additional observed future distinguishes an expectation governor without yad from the bare optative case.
-- connects: Panini.Batch.B056 | Panini.Batch.B033 | simpleOrAble | The prospective alternative is identified by the inflected sya form.
theorem simpleOrAble (spoken sufficient : Bool) (g : String) (ws : List String) :
    ("bhuñjīta" ∈ simple spoken ws ↔ spoken = true ∧ "कच्चित्" ∉ ws) ∧
    ("bhuñjīta" ∈ able sufficient g ws ↔ sufficient = true ∧ "अलम्" ∉ ws) ∧
    ("bhokṣyate" ∈ able sufficient g ws ↔
      (sufficient = true ∧ "अलम्" ∉ ws) ∧ (g ∈ B056.expectationVerbs ∧ "यद्" ∉ ws)) := by
  unfold simple able
  rw [(observe _).1, (observe _).1, (observe _).2]
  exact ⟨B056.wishWithoutKaccit .., B056.implicitAbility .., B056.optionalExpectation ..⟩

/-- Project a prospective cause or effect onto a single eating predicate.
There is no inference here about mixing the two moods across the link. -/
def linked (future : Nat → Bool) (x y i : Nat) :=
  (B056.causal future (x, y) i).flatMap (eat false)

-- coverage: 3.3.156 | linkedChoices | The joint availability of bhuñjīta and bhokṣyate detects either endpoint of a prospective causal link.
theorem linkedChoices (future : Nat → Bool) (x y i : Nat) :
    ("bhuñjīta" ∈ linked future x y i ∧ "bhokṣyate" ∈ linked future x y i) ↔
      (future x = true ∧ future y = true) ∧ (i = x ∨ i = y) := by
  unfold linked
  rw [(observe _).1, (observe _).2]
  exact B056.causalPositions ..

/-- An infinitive or the first-person quotation when the actor is shared,
and a third-person form in the distinct participant frame. -/
def wish (spoken : Bool) (head : Predicate) (eater : Nat) :=
  if spoken then
    (B056.complement head ⟨.bhujEat, eater⟩).flatMap (eat (decide (head.agent = eater)))
  else []

def verbal (spoken : Bool) (head : Predicate) : Bool :=
  spoken && (B056.desirePair head.verb).isSome

-- coverage: 3.3.157 | wish_eq | Disclosed desire with a different eater permits the two third-person alternatives under the bhavān convention.
-- coverage: 3.3.158 | wish_eq | Shared agents replace the imperative alternative with the graded infinitive bhoktum.
-- coverage: 3.3.159 | wish_eq | The liṅ option alongside tumun is realized in the first-person quotation frame.
-- connects: Panini.Batch.B056 | Panini.Batch.B062 | wish_eq | Co-reference chooses the menu and the person frame for the selected middle endings.
theorem wish_eq (spoken : Bool) (head : Predicate) (eater : Nat) :
    wish spoken head eater =
      if verbal spoken head then
        if head.agent = eater then ["bhoktum", "bhuñjīya"] else ["bhuñjīta", "bhuṅktām"]
      else [] := by
  cases spoken <;> cases hd : (B056.desirePair head.verb).isSome <;>
    by_cases ha : head.agent = eater <;>
      simp [verbal, wish, B056.complement, hd, ha] <;> decide

/-- Project back from an unlabelled citation. By contrast the liṅ label
alone cannot distinguish the shared and nonshared cases. -/
theorem recover (spoken : Bool) (head : Predicate) (eater : Nat) :
    ("bhoktum" ∈ wish spoken head eater ↔ verbal spoken head ∧ head.agent = eater) ∧
    ("bhuñjīya" ∈ wish spoken head eater ↔ verbal spoken head ∧ head.agent = eater) ∧
    ("bhuñjīta" ∈ wish spoken head eater ↔ verbal spoken head ∧ head.agent ≠ eater) ∧
    ("bhuṅktām" ∈ wish spoken head eater ↔ verbal spoken head ∧ head.agent ≠ eater) ∧
    (Form.lin ∈ B056.complement head ⟨.bhujEat, eater⟩ ↔
      (B056.desirePair head.verb).isSome = true) := by
  rw [wish_eq]
  cases hv : verbal spoken head <;> by_cases ha : head.agent = eater <;>
    simp [ha, B056.complement]

/-- Position-wise observations. The matrix uses B056's third singular
citations. No Cartesian product of sentence readings is assumed. -/
-- coverage: 3.3.160 | positions | Under a disclosed wish, a matrix present pair plus complement bhoktum detects a present desire governor with the same actor.
theorem positions (present : Bool) (head : Predicate) (eater : Nat) :
    ((B056.matrix present head).map Prod.fst = [.lat, .lin] ∧
      "bhoktum" ∈ wish true head eater) ↔
      present = true ∧ (B056.desirePair head.verb).isSome = true ∧ head.agent = eater := by
  rw [B056.matrixOption, (recover ..).1]
  simp [verbal, and_assoc]

theorem ambiguous (i j : Nat) (hne : i ≠ j) :
    simple true [] = able true "सम्भावयामि" ["यद्"] ∧
    "bhuñjīta" ∈ simple true [] ∧
    "bhuñjīta" ∈ wish true ⟨.ishDesire, i⟩ j ∧
    "bhuñjīta" ∉ wish true ⟨.ishDesire, i⟩ i ∧
    wish false ⟨.ishDesire, i⟩ j = [] ∧ wish true ⟨.adhiStudy, i⟩ i = [] := by
  simp only [wish_eq, verbal, B056.desirePair, hne]
  decide


/-! ## Computing the two case frames for making a mat

Use the active parasmaipada reading of kṛ. The agent's two honorific
case forms are supplied. Generate the masculine patient forms and
masculine agreeing gerundives. The inventory is the ordinary, non-feminine
one from Krtya. The surface projection forgets the two accents of tavya.
-/

def make (pit : Bool) (ending : List Char) :=
  match ending with
  | [] => []
  | c :: cs =>
    (bases .tanadi "kṛ" pit ending).map fun (b : String) =>
      let e : B175.Affix := {kind := .sarvaTin, first := c, rest := cs, pit := pit}
      ClassSigns.spell (B175.regular b.toList .simple e ++ ending)

def kuryat := make false (ling .para .prathama)
def karotu := make (lot .para).pit ((lot .para).body.map slp)

-- coverage: 6.4.110 | makeCells | Kṛ plus u has kur before the weak y-initial singular, against the strong third-person imperative.
-- connects: Panini.Batch.B156 | Panini.Batch.B062 | makeCells | The two endings give different weak-status inputs to the same u class stem.
theorem makeCells : kuryat = ["kuryāt"] ∧ karotu = ["karotu"] := by decide

def adjective (a : B036.Affix) : Option String :=
  match a with
  | .tavyat | .tavya | .aniyar =>
    match a.residue.toList with
    | [] => none
    | c :: cs =>
      let e : B175.Affix := {kind := .ardha, first := c, rest := cs}
      let base := B175.regular (Krtya.code .kr) .simple e
      some (ClassSigns.spell (ClassSigns.retroflex (base ++ e.text)))
  | .kyap => some (Krtya.finish .kr .kyap)
  | .nyat => some (Krtya.finish .kr .nyat)
  | _ => none

def gerunds : List (B036.Affix × String) :=
  (Krtya.menu (Krtya.base .kr) .kr).filterMap fun a => do
    let stem ← adjective a
    let base ← Panini.Integration.Retroflex.base? stem
    return (a, Paradigm.form base .masc .nom .sg)

-- connects: Panini.Derivation.Krtya | Panini.Grammar.Paradigm | gerunds_eq | The kṛ menu yields five affix analyses but just four masculine singular patient predicates.
theorem gerunds_eq : gerunds =
    [(.tavyat, "kartavyaḥ"), (.tavya, "kartavyaḥ"), (.aniyar, "karaṇīyaḥ"),
     (.kyap, "kṛtyaḥ"), (.nyat, "kāryaḥ")] := by
  unfold gerunds
  rw [Krtya.menu_eq]
  decide

/-- Keep the technical ambiguity visible to an inverse query. -/
def readings (word : String) := (gerunds.filter (fun p => p.2 == word)).map Prod.fst

theorem readings_eq (word : String) :
    readings word = if word = "kartavyaḥ" then [.tavyat, .tavya]
      else if word = "karaṇīyaḥ" then [.aniyar]
      else if word = "kṛtyaḥ" then [.kyap]
      else if word = "kāryaḥ" then [.nyat] else [] := by
  unfold readings
  rw [gerunds_eq]
  by_cases ht : word = "kartavyaḥ"
  · subst word
    decide
  by_cases ha : word = "karaṇīyaḥ"
  · subst word
    decide
  by_cases hk : word = "kṛtyaḥ"
  · subst word
    decide
  by_cases hn : word = "kāryaḥ"
  · subst word
    decide
  simp [Ne.symm ht, Ne.symm ha, Ne.symm hk, Ne.symm hn, ht, ha, hk, hn]

def mat : B056.Paradigm :=
  ⟨"bhavān", "bhavatā",
   Paradigm.form "kaṭ" .masc .acc .sg, Paradigm.form "kaṭ" .masc .nom .sg,
   kuryat.headD "", karotu.headD "", (gerunds.map Prod.snd).eraseDups⟩

theorem mat_eq :
    mat.patientAcc = "kaṭam" ∧ mat.patientNom = "kaṭaḥ" ∧
    mat.optative = "kuryāt" ∧ mat.imperative = "karotu" ∧
    mat.gerundives = ["kartavyaḥ", "karaṇīyaḥ", "kṛtyaḥ", "kāryaḥ"] := by
  simp only [mat, gerunds_eq, makeCells.1, makeCells.2]
  decide


-- coverage: 3.3.161 | finitePair | Six readings give kuryāt with a nominative agent and accusative patient in this active frame.
-- coverage: 3.3.162 | finitePair | The second finite alternative karotu retains both arguments under each of the six readings.
-- connects: Panini.Batch.B056 | Panini.Grammar.Paradigm | finitePair | Supply the inflected patient to the six-way active construction.
theorem finitePair (f : B056.Force) :
    ((Form.lin, ["bhavān", "kaṭam", "kuryāt"]) ∈ B056.prescriptions f mat ∧
     (Form.lot, ["bhavān", "kaṭam", "karotu"]) ∈ B056.prescriptions f mat) ↔
     f ∈ [.injunction, .summons, .invitation, .respectfulRequest, .deliberation, .plea] := by
  have h := B056.activeOptative f mat
  have h1 : mat.agentNom = "bhavān" := rfl
  rw [h1, mat_eq.1, mat_eq.2.2.1] at h
  refine ⟨fun p => h.mp p.1, fun p => ⟨h.mpr p, ?_⟩⟩
  have h2 := (B056.activeImperative _ _ _ (h.mpr p)).2
  rwa [h1, mat_eq.1, mat_eq.2.2.2.1] at h2

/-- Preserve the differences between commission and injunction, and
between a respectful request and a plea. Only five senses are common
to these two batch interfaces. -/
def align : B057.Force → B056.Force
  | .command => .commission
  | .permission => .permission
  | .due => .properTime
  | .request => .respectfulRequest
  | .assertion => .statement

def frame (p : B056.Paradigm) : B057.Affix → List B056.Utterance
  | .finite .ling => [(.lin, [p.agentNom, p.patientAcc, p.optative])]
  | .finite .lot => [(.lot, [p.agentNom, p.patientAcc, p.imperative])]
  | .krtya => p.gerundives.map (fun w => (.krtya, [p.agentInst, p.patientNom, w]))
  | _ => []

/-- The orders of the two enumerations differ. Compare all tagged outputs
by membership for an arbitrary transitive paradigm. -/
-- coverage: 3.3.163 | agreement | With no delay and no sma, the independent affix menu and transitive prescription agree, including the passive alternatives.
-- connects: Panini.Batch.B056 | Panini.Batch.B057 | agreement | Exact comparison on all five shared readings after expanding affixes into words and cases.
theorem agreement (p : B056.Paradigm) (f : B057.Force) (u : B056.Utterance) :
    u ∈ (B057.directives f false []).flatMap (frame p) ↔
    u ∈ B056.prescriptions (align f) p := by
  cases f <;>
    simp [B057.directives, B057.directiveSense, frame, B056.prescriptions, align, or_comm]

/-- Project away the mood, timing and particle labels. Return just the
three words of the selected case frame, even if sma occurs elsewhere. -/
def phrases (f : B057.Force) (later : Bool) (ws : List B057.Word) : List (List String) :=
  ((B057.directives f later ws).flatMap (frame mat)).map Prod.snd

def passive (phrase : List String) :=
  ∃ w ∈ mat.gerundives, phrase = ["bhavatā", "kaṭaḥ", w]

-- coverage: 3.3.164 | parse | Beyond a muhūrta the three directive senses permit kuryāt alongside karotu and the passive adjectives in the absence of sma.
-- coverage: 3.3.165 | parse | With sma a delayed directive retains only the imperative phrase, excluding even the gerundive frame.
-- coverage: 3.3.166 | parse | In a respectful request sma excludes kuryāt independently of the timing bit.
-- connects: Panini.Batch.B057 | Panini.Derivation.Krtya | parse | Recover all possible timing and particle conditions for an observed active or agreeing gerundive phrase.
theorem parse (f : B057.Force) (later : Bool) (ws : List B057.Word) (phrase : List String) :
    phrase ∈ phrases f later ws ↔
      (phrase = ["bhavān", "kaṭam", "karotu"] ∧ f ≠ .assertion) ∨
      (phrase = ["bhavān", "kaṭam", "kuryāt"] ∧ B057.Word.sma ∉ ws ∧
        (f = .request ∨ (B057.directiveSense f ∧ later))) ∨
      (passive phrase ∧ B057.directiveSense f ∧ ¬(later = true ∧ B057.Word.sma ∈ ws)) := by
  have h1 : mat.agentNom = "bhavān" := rfl
  have h2 : mat.agentInst = "bhavatā" := rfl
  cases f <;> cases later <;> by_cases hs : B057.Word.sma ∈ ws <;>
    simp [phrases, B057.directives, B057.directiveSense, frame, hs, h1, h2,
      mat_eq.1, mat_eq.2.1, mat_eq.2.2.1, mat_eq.2.2.2.1, passive,
      or_assoc, or_left_comm, or_comm, eq_comm]


/-- Listening only for kuryāt leaves a respectful request possible.
Checking whether the corresponding passive is also licensed settles
the timing and excludes that reading, but still leaves three senses. -/
theorem pairedTest (f : B057.Force) (later : Bool) (ws : List B057.Word) (w : String) :
    (["bhavān", "kaṭam", "kuryāt"] ∈ phrases f later ws ∧
     ["bhavatā", "kaṭaḥ", w] ∈ phrases f later ws) ↔
    B057.directiveSense f = true ∧ later = true ∧ B057.Word.sma ∉ ws ∧
      w ∈ mat.gerundives := by
  rw [parse, parse]
  cases f <;> cases later <;> by_cases hs : B057.Word.sma ∈ ws <;>
    simp [passive, B057.directiveSense, hs]

def forces : List B057.Force := [.command, .permission, .due, .request, .assertion]

def interpret (later : Bool) (ws : List B057.Word) (phrase : List String) :=
  forces.filter (fun f => phrase ∈ phrases f later ws)

theorem interpret_exact (f : B057.Force) (later : Bool) (ws : List B057.Word)
    (phrase : List String) :
    f ∈ interpret later ws phrase ↔ phrase ∈ phrases f later ws := by
  have hf : f ∈ forces := by cases f <;> decide
  simp [interpret, hf]

theorem ambiguityShift :
    interpret false [] ["bhavān", "kaṭam", "kuryāt"] = [.request] ∧
    interpret true [] ["bhavān", "kaṭam", "kuryāt"] =
      [.command, .permission, .due, .request] ∧
    interpret true [] ["bhavatā", "kaṭaḥ", "kartavyaḥ"] = [.command, .permission, .due] ∧
    interpret true [.sma] ["bhavatā", "kaṭaḥ", "kartavyaḥ"] = [] ∧
    interpret true [.sma] ["bhavān", "kaṭam", "karotu"] =
      [.command, .permission, .due, .request] ∧
    interpret true [] ["bhavān", "kaṭam", "kartavyaḥ"] = [] := by
  simp only [interpret, phrases, mat, makeCells.1, makeCells.2, gerunds_eq]
  decide


end Panini.Derivation.WishMood
