import Panini.Derivation.Purpose
import Panini.Derivation.VerbalCompound
import Panini.Derivation.ItAugment
import Panini.Batch.B031
import Panini.Batch.B035
import Panini.Batch.B158
import Panini.Batch.B169
import Panini.Batch.B187
import Panini.Grammar.Personal
import Panini.Integration.Nasal
import Panini.Batch.B172
import Panini.Batch.B159
import Panini.Batch.B160

/-!
# Reading the future from a word

One ordinary unprefixed transitive pac, third singular, no separate
expression of the beneficiary, no exception to 1.3.72. The actor and
intended recipient of the principal fruit are indices. The time scale
is B049's nonempty set of possible delays, in half-muhūrtas. Supply
the last tick of today. There is no lamentation or near-present usage.
Speech cues are alternative analyses, each assumed to modify this verb.
An incentive presupposes assertion of a reward, and the instruction
cue belongs to its condition. We inspect *finite* utterances first,
then participles of the plain future and separate purpose constructions.

Kāśikā on 3.3.1–15, especially the homonyms at 4, the question and
reward restrictions at 6–7, the two thresholds at 9 and 15, and the
obligatory and optional branches at 14
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.14.htm
The two finite paradigms of pac, including its accent and aniṭ reading
https://sanskrit.uohyd.ac.in/scl/dhaatupaatha/files/mA646.html
-/

namespace Panini.Derivation.FutureSpeech

open Panini.Batch Panini.Grammar
open B049 (Forecast Cue Pada Lakara)

def voice (actor beneficiary : Nat) : Pada :=
  if B011.forAgent .pac {actor, beneficiary} then .atmane else .parasmai

theorem middle_iff (a b : Nat) : voice a b = .atmane ↔ a = b := by
  simp [voice, B011.forAgent_iff, B011.mark]
  exact eq_comm

def primary : Pada → String
  | .parasmai => Personal.spell (B062.raw .para .prathama .sg)
  | .atmane => Personal.spell (B062.middleE .prathama .sg)

/-- A local contraction after the two liṅ operations. The y before t
disappears and either a+i or a+ī yields e. The two endings differ at
the other edge. No general vowel combination or y-deletion engine. -/
def potential (p : Pada) (stem : String) : Option String := do
  let d := if p = .atmane then B062.Pada.atma else .para
  let input := (B062.ling .potential d .prathama .sg).sounds.map ItAugment.code
  match stem.toList.reverse, B168.processEnding stem.toList .optative input with
  | 'a' :: xs, v :: 'y' :: 't' :: tail =>
      guard (v = 'i' ∨ v = 'I')
      return String.mk (xs.reverse ++ ['e','t'] ++ tail)
  | _, _ => none

def theme : List String :=
  (B035.vikarana .bhvadi "pac" none .ordinary (.sarva .kartari)).map B035.Stage.join

def joinPac (tail : List Char) : List (List Char) :=
  B187.forms (B187.verb "pac") ⟨['p','a'], 'c', tail⟩

/-- Read the velar in the result of 8.2.30 to determine the input to
8.3.59. Only the seam of this particular sya is transcribed. -/
def syaSite : List Char → Option String
  | ['p','a','k','s','y','a'] =>
    match B194.inflect .affix [.sound .k] [.sound .y] with
    | [.sound .k, .sound .«ṣ», .sound .y] => some "pakṣya"
    | [.sound .k, .sound .s, .sound .y] => some "paksya"
    | _ => none
  | _ => none

def futureWord (p : Pada) : B033.Stem → List String
  | .add (.bare (.verb "pac")) .sya =>
      ((joinPac "sya".toList).filterMap syaSite).map (· ++ primary p)
  | .add (.bare (.verb "pac")) .tAsi =>
      let d := if p = .atmane then B031.Pada.atmane else .parasmai
      match B031.lut ⟨d,.third,.sg⟩ with
      | .da => (joinPac (B158.ditEdit true "tAs".toList ++ ['ā'])).map String.mk
      | _ => []
  | _ => []

def say (p : Pada) : Lakara → List String
  | .lat => theme.map (· ++ primary p)
  | .ling => theme.filterMap (potential p)
  | .lrt => (B033.future (B033.root "pac") .lfT).toList.flatMap (futureWord p)
  | .lut => (B033.future (B033.root "pac") .luT).toList.flatMap (futureWord p)

def hear : Pada → Lakara → String
  | .parasmai, .lat => "pacati"
  | .atmane, .lat => "pacate"
  | .parasmai, .ling => "pacet"
  | .atmane, .ling => "paceta"
  | .parasmai, .lrt => "pakṣyati"
  | .atmane, .lrt => "pakṣyate"
  | _, .lut => "paktā"

-- coverage: 3.1.33 | paradigm | For aniṭ pac only sya yields the retroflex and tāsi supplies the common third singular.
-- connects: Panini.Batch.B062 | Panini.Batch.B168 | paradigm | The two liṅ augment and ending combinations pass through s deletion and the short-a test.
-- connects: Panini.Batch.B033 | Panini.Batch.B031 | paradigm | Only the tāsi branch of pac calls for third singular ḍā.
-- connects: Panini.Batch.B187 | Panini.Batch.B194 | paradigm | The velar replacing c triggers retroflexion in the sya future.
theorem paradigm (p : Pada) (k : Lakara) : say p k = [hear p k] := by
  cases p <;> cases k <;> rfl

theorem homophones (p q : Pada) (k j : Lakara) :
    hear p k = hear q j ↔ k = j ∧ (k = .lut ∨ p = q) := by
  cases p <;> cases q <;> cases k <;> cases j <;> decide

def finite (t : Forecast) (day : Nat) (c : Cue) (p : Pada) : List String :=
  (B049.finite t day c).flatMap (say p)

def forces : Cue → Bool
  | .word w true => decide (w = "yāvat" ∨ w = "purā")
  | _ => false

def permits : Cue → Bool
  | .word w _ => decide (w = "kadā" ∨ w = "karhi")
  | .question s wants => wants && decide (s ∈ ["kim","katara","katama"])
  | .incentive item basis => decide (item = some basis)
  | .antecedent .instruction => true
  | _ => false

def conditionOfOrder : Cue → Bool
  | .antecedent .instruction => true
  | _ => false

/-- Exact display order. An optional present and an optional optative
can coexist. There is always just one regular future in that case. -/
theorem alternatives (t : Forecast) (day : Nat) (c : Cue) (p : Pada) :
    finite t day c p =
      if B049.beyond t 0 then
        if forces c then [hear p .lat] else
        (if conditionOfOrder c && B049.beyond t 2 then [hear p .ling] else []) ++
        (if permits c then [hear p .lat] else []) ++ [hear p (B049.regular t day)]
      else [] := by
  unfold finite B049.finite
  cases hf : B049.beyond t 0
  · rfl
  cases c with
  | plain => simp [forces, permits, conditionOfOrder, paradigm]
  | word w part =>
    cases part <;> simp [forces, permits, conditionOfOrder] <;>
      split <;> simp_all [paradigm] <;> split <;> simp_all [paradigm]
  | question s wants =>
    cases wants <;> simp [forces, permits, conditionOfOrder, paradigm] <;>
      split <;> simp_all [paradigm]
  | incentive x y =>
    by_cases h : x = some y <;> simp [forces, permits, conditionOfOrder, h, paradigm]
  | antecedent act =>
    cases act <;> cases hl : B049.beyond t 2 <;>
      simp [forces, permits, conditionOfOrder, hl, paradigm]

def Eligible (t : Forecast) (day : Nat) (c : Cue) : Lakara → Prop
  | .lat => forces c ∨ permits c
  | .ling => conditionOfOrder c ∧ ∀ d ∈ B049.delays t, 2 < d
  | .lut => forces c = false ∧ ∀ d ∈ B049.delays t, day < d
  | .lrt => forces c = false ∧ ∃ d ∈ B049.delays t, d ≤ day

private theorem regular_guard (t : Forecast) (day : Nat) :
    (∃ d ∈ B049.delays t, d ≤ day) ↔ ¬ B049.beyond t day = true := by
  simp [B049.beyond_iff]

private theorem no_overlap (c : Cue) (h : forces c = true) :
    conditionOfOrder c = false := by
  cases c <;> simp_all [conditionOfOrder, forces]

theorem recover (t : Forecast) (day : Nat) (c : Cue) (p q : Pada) (k : Lakara) :
    hear q k ∈ finite t day c p ↔
      (∀ d ∈ B049.delays t, 0 < d) ∧ Eligible t day c k ∧ (k = .lut ∨ q = p) := by
  rw [alternatives, ← B049.beyond_iff]
  split
  · rename_i hf
    rw [and_iff_right hf]
    cases h : forces c
    · cases hl : B049.beyond t day <;> cases k <;>
        simp [List.mem_ite_nil_right, homophones, Eligible, h, B049.regular, hl,
          ← B049.beyond_iff, regular_guard, and_assoc]
    · have hc := no_overlap c h
      cases k <;> simp [homophones, Eligible, h, hc]
  · rename_i h
    simp [h]

/-- Total inverse including unknown input words. The same luṭ token is
analyzed twice when the beneficiary is left unspecified. -/
def analyze (t : Forecast) (day : Nat) (c : Cue) (w : String) : List (Pada × Lakara) :=
  [Pada.parasmai, .atmane].flatMap fun p =>
    ((B049.finite t day c).filter fun k => w ∈ say p k).map (p, ·)

theorem finite_iff (t : Forecast) (day : Nat) (c : Cue) (p : Pada) (w : String) :
    w ∈ finite t day c p ↔
      (∀ d ∈ B049.delays t, 0 < d) ∧ ∃ k, Eligible t day c k ∧ w = hear p k := by
  constructor
  · intro hw
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hw
    rw [paradigm, List.mem_singleton] at hk
    subst w
    have h := (recover t day c p p k).mp hw
    exact ⟨h.1, k, h.2.1, rfl⟩
  · rintro ⟨hf, k, hk, rfl⟩
    exact (recover ..).mpr ⟨hf, hk, .inr rfl⟩

theorem analyze_iff (t : Forecast) (day : Nat) (c : Cue) (p : Pada) (k : Lakara) (w : String) :
    (p,k) ∈ analyze t day c w ↔ w = hear p k ∧
      (∀ d ∈ B049.delays t, 0 < d) ∧ Eligible t day c k := by
  have h : (p,k) ∈ analyze t day c w ↔ w = hear p k ∧ k ∈ B049.finite t day c := by
    cases p <;> simp [analyze, paradigm, and_comm]
  have hk : hear p k ∈ finite t day c p ↔ k ∈ B049.finite t day c := by
    simp [finite, List.mem_flatMap, paradigm, homophones]
  rw [h, ← hk, recover]
  simp

-- coverage: 1.3.72 | ambiguity | The two principal-fruit assignments on bare pac change every finite word except third singular luṭ.
-- coverage: 3.3.15 | ambiguity | The one neutral form requires a wholly later-day forecast without a laṭ-forcing particle.
-- connects: Panini.Batch.B011 | Panini.Batch.B049 | ambiguity | Varying the beneficiary while keeping the future cue fixed exposes exactly where pada cannot be heard.
theorem ambiguity (t : Forecast) (day : Nat) (c : Cue) (a b : Nat) (hne : a ≠ b)
    (w : String) :
    (w ∈ finite t day c (voice a a) ∧ w ∈ finite t day c (voice a b)) ↔
      w = "paktā" ∧ forces c = false ∧ ∀ d ∈ B049.delays t, day < d := by
  have h : voice a a ≠ voice a b := by
    rw [(middle_iff a a).mpr rfl]
    exact Ne.symm (mt (middle_iff a b).mp hne)
  constructor
  · rintro ⟨hw, hw'⟩
    obtain ⟨_, k, hk, rfl⟩ := (finite_iff ..).mp hw
    have hl := ((recover ..).mp hw').2.2.resolve_right h
    subst k
    exact ⟨by cases voice a a <;> rfl, hk⟩
  · rintro ⟨rfl,hc,ht⟩
    have both (p : Pada) : "paktā" ∈ finite t day c p :=
      (finite_iff ..).mpr ⟨fun d hd => Nat.lt_of_le_of_lt (Nat.zero_le day) (ht d hd),
        .lut, ⟨hc,ht⟩, by cases p <;> rfl⟩
    exact ⟨both _, both _⟩

-- coverage: 3.3.4 | word_choice | Particle yāvat or purā suppresses even an otherwise licensed paktā, unlike the homonyms.
-- coverage: 3.3.5 | word_choice | Kadā or karhi keeps the regular future beside the corresponding laṭ form in either pada.
theorem word_choice (t : Forecast) (day : Nat) (p : Pada) (w : String) (particle : Bool)
    (hf : B049.beyond t 0 = true) :
    finite t day (.word w particle) p =
      if particle ∧ w ∈ ["yāvat","purā"] then [hear p .lat]
      else if w ∈ ["kadā","karhi"] then [hear p .lat, hear p (B049.regular t day)]
      else [hear p (B049.regular t day)] := by
  cases particle <;> simp [alternatives, hf, conditionOfOrder, permits, forces] <;>
    split <;> simp_all <;> split <;> simp_all

-- coverage: 3.3.6 | desire | Future laṭ in these questions requires both a licensed interrogative stem and the desire to obtain.
-- coverage: 3.3.7 | desire | In the separate reward construction laṭ requires the reward to depend on the desired item itself.
theorem desire (t : Forecast) (day : Nat) (p : Pada) (s : String) (wants : Bool)
    (object : Option Nat) (basis : Nat) (hf : B049.beyond t 0 = true) :
    (hear p .lat ∈ finite t day (.question s wants) p ↔
      wants = true ∧ s ∈ ["kim","katara","katama"]) ∧
    (hear p .lat ∈ finite t day (.incentive object basis) p ↔ object = some basis) := by
  simp [recover, Eligible, forces, permits, ← B049.beyond_iff, hf]

-- coverage: 3.3.8 | conditional | Finite laṭ in the future condition identifies the instructional consequent among the two speech acts.
-- coverage: 3.3.9 | conditional | Exactly the conditions beyond a muhūrta support the optative, including mixed today-or-tomorrow cases.
theorem conditional (t : Forecast) (day : Nat) (p : Pada) (act : B049.Act)
    (hf : B049.beyond t 0 = true) :
    (hear p .lat ∈ finite t day (.antecedent act) p ↔ act = .instruction) ∧
    (hear p .ling ∈ finite t day (.antecedent act) p ↔
      act = .instruction ∧ ∀ d ∈ B049.delays t, 2 < d) := by
  cases act <;> simp [recover, Eligible, forces, permits, conditionOfOrder, ← B049.beyond_iff, hf]

/-! ## From the time of a plain assertion to the modifier of its agent

Restrict the contrast to ordinary nominative versus accusative masculine
singular agreement with a co-referential noun. The accusative option is
tested only on the lṛṭ route. We do not let a competing luṭ masquerade as
an accusative modifier. The last conversion of -ant to -an and accusative
-am after -ant are local spelling conventions for these cells.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.82.htm
-/

open Panini.Integration
open B049 (Position Sat)

def activeSat (pos : Position) (base : String) : List String :=
  let xs : B163.Stem := [.listed .p, .listed .a, .listed .k, .listed .«ṣ», .listed .y, .listed .a]
  if Nasal.spell xs = base then
    let ending := if pos = .ordinary then B163.Ending.su else .am
    (B163.satr xs .other false false ending).map fun st =>
      let strong := Nasal.spell st.body
      if pos = .ordinary then strong.dropRight 1 else strong ++ "am"
  else []

def middleSat (pos : Position) (base : String) : List String :=
  let (front,tail) := B169.participial base.toList "āna".toList
  match tail with
  | ['ā','n','a'] =>
    let left := String.mk (front ++ ['ā'])
    let stem := left ++ (if Retroflex.nasalAfter left = 'R' then "ṇa" else "na")
    (Paradigm.derive? stem .masc (if pos = .ordinary then .nom else .acc) 1).getD []
  | _ => []

def replace (pos : Position) (s : Sat) : List String :=
  match B033.future (B033.root "pac") .lfT with
  | some (.add _ .sya) =>
    ((joinPac "sya".toList).filterMap syaSite).flatMap
      (if s = .satr then activeSat pos else middleSat pos)
  | _ => []

def modifier : Pada → Position → String
  | .parasmai, .ordinary => "pakṣyan"
  | .parasmai, .obliqueAgreement => "pakṣyantam"
  | .atmane, .ordinary => "pakṣyamāṇaḥ"
  | .atmane, .obliqueAgreement => "pakṣyamāṇam"

-- connects: Panini.Batch.B049 | Panini.Batch.B163 | replacements | Śatṛ in the sya branch has num in both strong masculine singulars tested.
-- connects: Panini.Batch.B169 | Panini.Integration.Retroflex | replacements | Muk in future śānac does not prevent ṣ from changing the suffix nasal.
theorem replacements (pos : Position) (p : Pada) :
    replace pos (B049.satFor p) = [modifier p pos] := by
  cases pos <;> cases p <;> rfl

def agreement (t : Forecast) (day : Nat) (pos : Position) (p : Pada) : List String :=
  ((B049.finite t day .plain).flatMap (B049.substitute p pos)).flatMap fun
    | .finite k => if pos = .ordinary then say p k else []
    | .participle s => replace pos s

-- coverage: 3.3.14 | agreement_eq | Lṛṭ has a finite alternative only in the nominative contrast. The accusative requires the pada-specific participle.
-- connects: Panini.Batch.B049 | Panini.Batch.B169 | agreement_eq | Future reference and accusative agreement can jointly force the śānac form with muk.
theorem agreement_eq (t : Forecast) (day : Nat) (pos : Position) (p : Pada) :
    agreement t day pos p =
      (if pos = .ordinary then finite t day .plain p else []) ++
      (if B049.beyond t 0 && !B049.beyond t day then [modifier p pos] else []) := by
  cases pos <;> cases h : B049.beyond t 0 <;> cases g : B049.beyond t day <;>
    simp [agreement, finite, B049.finite, B049.regular, h, g, B049.substitute, replacements]

theorem modifier_iff (t : Forecast) (day : Nat) (pos : Position) (p q : Pada)
    (whereSeen : Position) :
    modifier q whereSeen ∈ agreement t day pos p ↔
      (∀ d ∈ B049.delays t, 0 < d) ∧ (∃ d ∈ B049.delays t, d ≤ day) ∧
        q = p ∧ whereSeen = pos := by
  have inv : modifier q whereSeen = modifier p pos ↔ q = p ∧ whereSeen = pos := by
    cases q <;> cases p <;> cases pos <;> cases whereSeen <;> decide
  have disjoint (k : Lakara) : modifier q whereSeen ≠ hear p k := by
    cases q <;> cases p <;> cases k <;> cases whereSeen <;> decide
  simp [agreement_eq, List.mem_ite_nil_right, inv, finite_iff, disjoint,
    regular_guard, ← B049.beyond_iff, and_assoc]

/-!
## Is the cooking itself the point of another action?

Use Purpose's independent agent, free rice object and intention analysis.
We give the dependent words separately, before external sandhi. The
governing verb and the quotation frame of 3.3.13 are left implicit. The
finite reading is a report about the same third person. For incorporation
we return the agent suffix only, since the object is no longer a free word.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.13.htm
-/

open Purpose (Event)
open B049 (Governor)

def report (e : Event) (g : Governor) (b : Nat) : List String :=
  (Purpose.finiteStems e g .cook).flatMap (futureWord (voice e.actor b))

-- coverage: 3.3.13 | report_eq | The same finite pac prediction survives a change from a residual to a purposive analysis.
-- connects: Panini.Derivation.Purpose | Panini.Batch.B049 | report_eq | Ordinary finite selection directly from the speech cue agrees with the finite stems of the purposive proposal list.
theorem report_eq (e : Event) (g : Governor) (b : Nat) :
    report e g b = if Purpose.active e then
      finite e.forecast e.lastToday .plain (voice e.actor b) else [] := by
  rw [report, Purpose.finite_eq]
  cases h : Purpose.active e <;> cases hf : B049.beyond e.forecast 0 <;>
    cases hl : B049.beyond e.forecast e.lastToday <;>
    simp [h, Purpose.future, hf, hl, finite, B049.finite, B049.regular] <;> rfl

def cookingAgent : List String :=
  let tail := B159.glideAffix true "vu".toList
  (B172.forms "pac" .Rvul).flatMap fun stem =>
    (Paradigm.derive? (VerbalCompound.iast (stem.toList ++ tail)) .masc .nom 1).getD []

def complement (e : Event) (g : Governor) : Purpose.Form → List String
  | .infinitive => (joinPac "tum".toList).map String.mk
  | .agentNoun => cookingAgent
  | .actionNoun => (Purpose.dative e g .cook e.id).map Prod.snd
  | .ellipsis => [""]

def phrases (e : Event) (g : Governor) (x : Nat) (f : Purpose.Form) :
    List (String × String) :=
  (Purpose.words e g .cook x f).flatMap fun obj =>
    (complement e g f).map (obj, ·)

def wording : Purpose.Form → String × String
  | .infinitive => ("odanam","paktum")
  | .agentNoun => ("odanam","pācakaḥ")
  | .actionNoun => ("odanasya","pākāya")
  | .ellipsis => ("odanāya","")

-- coverage: 3.3.10 | phrases_eq | Paktum and pācakaḥ remain distinct even though both take the same accusative rice object.
-- coverage: 3.3.11 | phrases_eq | A co-referential action noun gives a dative pāka form with its own genitive object.
-- connects: Panini.Batch.B172 | Panini.Batch.B159 | phrases_eq | The marked root grade and vu replacement both contribute to the agent form opposing paktum.
-- connects: Panini.Derivation.Purpose | Panini.Batch.B187 | phrases_eq | The intended-event test licenses paktum with the same c-to-k change as paktā.
theorem phrases_eq (e : Event) (g : Governor) (x : Nat) (f : Purpose.Form) :
    phrases e g x f =
      if Purpose.admits e g ∧ x ∈ e.scene.objects then [wording f] else [] := by
  rw [phrases, Purpose.words, Purpose.object_cases]
  split
  · rename_i h
    cases f <;> simp only [complement, Purpose.dative_eq, h.1, and_self, ↓reduceIte] <;> rfl
  · rfl

theorem phrase_inverse (e : Event) (g : Governor) (x : Nat) (f k : Purpose.Form) :
    wording k ∈ phrases e g x f ↔
      Purpose.Intended e g ∧ x ∈ e.scene.objects ∧ k = f := by
  have h : wording k = wording f ↔ k = f := by cases k <;> cases f <;> decide
  simp [phrases_eq, List.mem_ite_nil_right, h, Purpose.admits_iff, and_assoc]

-- coverage: 3.3.12 | incorporation | With the same intended activity and recognized rice object aṇ replaces ṇvul on the incorporated agent route only.
-- connects: Panini.Derivation.Purpose | Panini.Batch.B172 | incorporation | The agentive free-object phrase diagnoses eligibility of the competing incorporated route.
theorem incorporation (e : Event) (g : Governor) (x : Nat) :
    (.agent .an ∈ Purpose.proposals e g .cook (some x) ↔
      ("odanam","pācakaḥ") ∈ phrases e g x .agentNoun) ∧
    .agent .nvul ∉ Purpose.proposals e g .cook (some x) := by
  obtain ⟨h,hn⟩ := Purpose.object_agent e g .cook x
  refine ⟨?_, hn⟩
  change _ ↔ wording .agentNoun ∈ _
  rw [h, phrase_inverse]
  simp

/-- Full recovery of the time restriction and the event link from a
finite alternative and an observed phrase. The dative of the action
cannot force luṭ, and a later day cannot create an intention. -/
theorem coexist (e : Event) (g : Governor) (x b : Nat) (f : Purpose.Form) (k : Lakara) :
    (wording f ∈ phrases e g x f ∧
     hear (voice e.actor b) k ∈ report e g b) ↔
      Purpose.Intended e g ∧ x ∈ e.scene.objects ∧ Eligible e.forecast e.lastToday .plain k := by
  rw [phrase_inverse, report_eq]
  by_cases hi : Purpose.Intended e g
  · have ha := (Purpose.admits_iff e g).mpr hi
    simp only [Purpose.admits, Bool.and_eq_true, Purpose.future] at ha
    simp [hi, ha.1.1, recover, ← B049.beyond_iff, ha.1.2]
  · simp [hi]

/-!
## When the derivative itself carries the time reading

Only the nine lexical analyses of B048 are in the inverse dictionary.
Treat the three masculine uṇ forms as designations in present use and
the three past manin examples as neuter. For gam, ā-gam and bhū the
future reading belongs to ini without sya or tāsi. Use the Kāśikā's
later-day extension for gamī. The u-stems use the ordinary isolated
singular visarga. For -man, neuter luk exposes n without strong
lengthening. For -in, the masculine suffix licenses lengthening first.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
-/

inductive Entry where
  | kr | va | pa | vrt | car | bhas | gam | agam | bhu
  deriving DecidableEq, Repr

def citation : Entry → String × String
  | .kr => ("","kṛ") | .va => ("","vā") | .pa => ("","pā")
  | .vrt => ("","vṛt") | .car => ("","car") | .bhas => ("","bhas")
  | .gam => ("","gam") | .agam => ("ā","gam") | .bhu => ("","bhū")

def reading : Entry → B048.Time
  | .kr | .va | .pa => .present
  | .vrt | .car | .bhas => .past
  | _ => .future

def nominative : Entry → String
  | .kr => "kāruḥ" | .va => "vāyuḥ" | .pa => "pāyuḥ"
  | .vrt => "vartma" | .car => "carma" | .bhas => "bhasma"
  | .gam => "gamī" | .agam => "āgāmī" | .bhu => "bhāvī"

def inflect : B048.Affix × String → List String
  | (.un, stem) => [stem ++ "ḥ"]
  | (.manin, stem) =>
      let endings := B160.rewriteSup .ordinary ⟨stem.toList,.common,true⟩ (.direct .nom .sg)
      let exposed := endings == [.luk]
      if stem.toList.getLast? = some 'n' ∧ (B185.nLopa ⟨[], .n⟩ true exposed .other).isEmpty
      then [stem.dropRight 1] else []
  | (.ini, stem) => (B151.noun .ordinary .su stem).filterMap VerbalCompound.finishN
  | _ => []

def lexical (u : Entry) (t : B048.Time) (name : Bool) : List String :=
  (B048.unadiForms t (citation u).1 (citation u).2 name).flatMap inflect

-- coverage: 3.3.1 | lexical_eq | The three present uṇ forms in this dictionary require the naming condition.
-- coverage: 3.3.2 | lexical_eq | Past manin alone gives the three short neuter nominatives here.
-- coverage: 3.3.3 | lexical_eq | Future ini gives gamī, āgāmī and bhāvī after the masculine strong operation.
-- connects: Panini.Batch.B048 | Panini.Batch.B151 | lexical_eq | The future ini branch supplies an in-stem for strong singular lengthening.
-- connects: Panini.Batch.B160 | Panini.Batch.B185 | lexical_eq | Neuter singular luk exposes n in the three retrospective forms.
theorem lexical_eq (u : Entry) (t : B048.Time) (name : Bool) :
    lexical u t name =
      if t = reading u ∧ (t = .present → name = true) then [nominative u] else [] := by
  cases u <;> cases t <;> cases name <;> rfl

theorem lexical_inverse (u v : Entry) (t : B048.Time) (name : Bool) :
    nominative v ∈ lexical u t name ↔
      t = reading v ∧ (t = .present → name = true) ∧ u = v := by
  have hinj : nominative v = nominative u ↔ u = v := by cases v <;> cases u <;> decide
  simp only [lexical_eq, List.mem_ite_nil_right, List.mem_singleton, hinj]
  by_cases h : u = v <;> simp [h]

/-- Give the accusative object and nominative agent as separate words. -/
def journey (e : Event) (x : Nat) : List (String × String) :=
  (Purpose.motion e x).flatMap fun (stem, c) =>
    ((Paradigm.derive? "grāma" .masc c 1).getD []).flatMap fun goal =>
      (inflect (.ini, stem)).map (goal, ·)

-- connects: Panini.Derivation.Purpose | Panini.Derivation.VerbalCompound | journey_iff | The future motion stem from the event analysis passes through the same masculine n-stem finishing operation as the compound agents.
theorem journey_iff (e : Event) (x : Nat) (goal agent : String) :
    (goal, agent) ∈ journey e x ↔
      Purpose.active e ∧ x ∈ e.scene.objects ∧ (∀ d ∈ B049.delays e.forecast, 0 < d) ∧
      goal = "grāmam" ∧ agent = "gamī" := by
  have hg : Paradigm.derive? "grāma" .masc .acc 1 = some ["grāmam"] := rfl
  have hi : inflect (.ini,"gamin") = ["gamī"] := rfl
  simp only [journey, List.mem_flatMap, Prod.exists, Purpose.motion_iff]
  constructor
  · rintro ⟨stem,c,⟨ha,hx,hf,rfl,rfl⟩,h⟩
    exact ⟨ha,hx,hf,by simpa [hg,hi] using h⟩
  · rintro ⟨ha,hx,hf,rfl,rfl⟩
    exact ⟨"gamin",.acc,⟨ha,hx,hf,rfl,rfl⟩,by simp [hg,hi]⟩

/-- The forecast permits a later-day reading of gamī. If any proposed
time is now, neither a future finite report nor this derivative survives.
This is a comparison of two verbs sharing time and participant inputs. -/
theorem temporal_contrast (e : Event) (g : Governor) (x b : Nat)
    (ha : Purpose.active e = true) (hx : x ∈ e.scene.objects) :
    (("grāmam","gamī") ∈ journey e x ↔
      ∃ w, w ∈ report e g b) ∧
    ("paktā" ∈ report e g b ↔ ∀ d ∈ B049.delays e.forecast, e.lastToday < d) := by
  rw [journey_iff, report_eq, if_pos ha]
  have hw (k : Lakara) : hear (voice e.actor b) k = "paktā" ↔ k = .lut := by
    cases voice e.actor b <;> cases k <;> decide
  have guard : B049.beyond e.forecast e.lastToday = true →
      B049.beyond e.forecast 0 = true := by
    rw [B049.beyond_iff, B049.beyond_iff]
    exact fun h d hd => Nat.lt_of_le_of_lt (Nat.zero_le _) (h d hd)
  rw [← B049.beyond_iff, ← B049.beyond_iff, alternatives]
  have hit (k : Lakara) : "paktā" = hear (voice e.actor b) k ↔ k = .lut :=
    eq_comm.trans (hw k)
  cases hf : B049.beyond e.forecast 0 <;>
    cases hl : B049.beyond e.forecast e.lastToday <;>
    simp_all [B049.regular, forces, permits, conditionOfOrder, hit]

private def sample (t : Forecast) : Event :=
  { id := 5, actor := 1, scene := {participants := [1,2], controls := [], objects := [2]},
    forecast := t, lastToday := 4 }

example :
    finite ⟨3,[5]⟩ 4 (.antecedent .instruction) .atmane = ["paceta","pacate","pakṣyate"] ∧
    finite ⟨3,[2]⟩ 4 (.antecedent .instruction) .atmane = ["pacate","pakṣyate"] ∧
    finite ⟨3,[0]⟩ 4 (.antecedent .instruction) .atmane = [] ∧
    finite ⟨6,[]⟩ 4 (.antecedent .instruction) .parasmai = ["pacet","pacati","paktā"] := by
  decide

example :
    analyze ⟨5,[]⟩ 4 (.word "purā" true) "paktā" = [] ∧
    analyze ⟨5,[]⟩ 4 (.word "purā" false) "paktā" =
      [(.parasmai,.lut),(.atmane,.lut)] ∧
    analyze ⟨5,[]⟩ 4 (.word "kadā" true) "pacate" = [(.atmane,.lat)] ∧
    analyze ⟨5,[]⟩ 4 (.question "kim" false) "pacate" = [] ∧
    analyze ⟨5,[]⟩ 4 (.incentive (some 8) 7) "pacati" = [] ∧
    analyze ⟨5,[]⟩ 4 (.incentive (some 7) 7) "pacati" = [(.parasmai,.lat)] := by
  decide

example :
    agreement ⟨5,[4]⟩ 4 .ordinary .parasmai = ["pakṣyati","pakṣyan"] ∧
    agreement ⟨5,[4]⟩ 4 .obliqueAgreement .atmane = ["pakṣyamāṇam"] ∧
    agreement ⟨5,[6]⟩ 4 .obliqueAgreement .atmane = [] := by decide

example : let e := sample ⟨5,[]⟩
    phrases e (.activity (some 5)) 2 .infinitive = [("odanam","paktum")] ∧
    phrases e (.activity (some 5)) 2 .agentNoun = [("odanam","pācakaḥ")] ∧
    phrases e (.activity (some 5)) 2 .actionNoun = [("odanasya","pākāya")] ∧
    phrases e (.activity (some 6)) 2 .actionNoun = [] ∧
    phrases e (.thing (some 5)) 2 .agentNoun = [] ∧
    report e (.thing (some 5)) 1 = ["paktā"] ∧
    journey e 2 = [("grāmam","gamī")] := by decide

end Panini.Derivation.FutureSpeech
