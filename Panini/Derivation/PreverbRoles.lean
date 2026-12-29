import Panini.Derivation.CaseRealization
import Panini.Grammar.Personal
import Panini.Batch.B017
import Panini.Batch.B035
import Panini.Batch.B156
import Panini.Batch.B162
import Panini.Batch.B185
import Panini.Batch.B192
import Panini.Batch.B194
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Which effects survive the designation karmapravacanīya?

Three continuations of B017's decision on an analysed particle. A linked
nominal can acquire a case, a verbal link can cease to affect accent, and
an s-initial root can cease to undergo prefix-triggered retroflexion.
The inputs give meanings, lexical affiliation and syntactic links.
A missing case branch means no case from that construction. It does not
supply a nominative by default. The examples use separate words before
external sandhi except for an explicitly attached upasarga.

The Kāśikā pages on Sanskrit Documents number the rules 1.4.92–99 of the
pinned text one lower, from pratiḥ pratinidhipratidānayoḥ onwards here.
References are to those pages by their own numbers.
-/

namespace Panini.Derivation.PreverbRoles

open Batch Grammar Integration

/-! ## Relational prati and adhi

We distinguish a landmark, the primary or original item in the two
exchange readings, and the side of a ruler–ruled relation marked by adhi.
Only one term is the selected dependent. Token IDs are distinct for
distinct occurrences. The generated words are citation forms at pause,
including the two ablative singular spellings available in Paradigm.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.91.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.96.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.11.htm
-/

inductive Relation where
  | landmark | exchange (use : B017.Exchange) | authority
  deriving Repr, DecidableEq

def Relation.frame : Relation → B017.Frame
  | .landmark => .reference .landmark
  | .exchange e => .exchange e
  | .authority => .authority .independent

def Relation.sense : Relation → B024.Sense
  | .landmark => .indication
  | .exchange .substitute => .substitution
  | .exchange .returnGift => .repayment
  | .authority => .lordship

def marker : B024.Particle → B017.Particle
  | .anu => .anu | .prati => .prati | .pari => .pari | .upa => .upa
  | .adhi => .adhi | .apa => .apa | .ang => .ang

def row : B017.Case → B063.Case
  | .accusative => .acc | .instrumental => .instr
  | .ablative => .abl | .locative => .loc

def casesFor (p : B024.Particle) (r : Relation) (linked queried : Nat) :
    List B063.Case :=
  if linked = queried then
    (B017.analyses (marker p) r.frame none).filterMap fun
      | .kp (some c) => some (row c)
      | _ => none
  else []

/-- The case decision also follows from the independent governor
analysis. This includes failures, such as adhi in the exchange frame. -/
-- coverage: 1.4.92 | case_agreement | In the common inventory only prati designates the original in substitution and repayment.
-- coverage: 1.4.97 | case_agreement | Independent authority licenses the locative designation for adhi, with one relatum selected.
-- connects: Panini.Batch.B017 | Panini.Batch.B024 | case_agreement | Recover exactly the token-indexed particle cases from candidate designation and its governed case.
theorem case_agreement (p : B024.Particle) (r : Relation) (d x : Nat) :
    casesFor p r d x =
      (B024.govern (.particle p r.sense) d x).map Roles.localRow := by
  by_cases h : d = x
  · subst x
    simp only [casesFor, B024.govern, decide_true, ↓reduceIte, B024.guarded]
    cases r with
    | exchange e => cases e <;> cases p <;> rfl
    | _ => cases p <;> rfl
  · simp [casesFor, h, B024.unrelated_token _ h]

def dependent (p : B024.Particle) (r : Relation) (d x : Nat)
    (stem : String) (g : Paradigm.Gender) (count : Nat) :=
  CaseRealization.generate (CaseRealization.fixed (casesFor p r d x)) stem g count

/-- The inverse takes a word, not an externally supplied case. -/
def readings (p : B024.Particle) (r : Relation) (d x : Nat)
    (stem : String) (g : Paradigm.Gender) (word : String) :=
  CaseRealization.analyze (CaseRealization.fixed (casesFor p r d x)) stem g word

theorem dependent_iff (p : B024.Particle) (r : Relation) (d x : Nat)
    (stem word : String) (g : Paradigm.Gender) (k : Nat) (c : B063.Case) (n : B063.Count) :
    ((c, n), word) ∈ dependent p r d x stem g k ↔
      NumberCase.number? k = some n ∧ (c, n) ∈ readings p r d x stem g word :=
  CaseRealization.generate_iff _ _ _ _ _ _ _

-- coverage: 2.3.11 | original_iff | Either prati exchange reading admits a nominal analysis exactly for the linked original, with ablative inflection.
-- connects: Panini.Batch.B024 | Panini.Derivation.CaseRealization | original_iff | Restrict all case and number parses of a noun to those licensed by the particle and the token ID.
theorem original_iff (p : B024.Particle) (e : B017.Exchange) (d x : Nat)
    (stem word : String) (g : Paradigm.Gender) (c : B063.Case) (n : B063.Count) :
    (c, n) ∈ readings p (.exchange e) d x stem g word ↔
      (c, n) ∈ Paradigm.analyze stem g word ∧ d = x ∧ p = .prati ∧ c = .abl := by
  unfold readings
  rw [CaseRealization.mem_analyze, CaseRealization.fixed, case_agreement]
  apply and_congr_right
  intro _
  by_cases h : d = x
  · cases e <;> cases p <;>
      simp [Relation.sense, B024.govern, B024.guarded, B024.recognized, B024.particleCase,
        h, Roles.localRow]
  · simp [B024.unrelated_token _ h, h]

-- coverage: 2.3.8 | prati_rows | Landmark prati gives an accusative while either exchange reading gives an ablative on exactly the same token.
theorem prati_rows (e : B017.Exchange) (d : Nat) :
    casesFor .prati .landmark d d = [.acc] ∧
    casesFor .prati (.exchange e) d d = [.abl] := by
  simp only [casesFor, ↓reduceIte]
  cases e <;> exact ⟨rfl, rfl⟩

/-- Each argument is an ordinary short-a noun, here with positive count.
The unmarked other term is independently supplied as nominative. -/
structure Noun where
  stem : String
  gender : Paradigm.Gender
  count : Nat
  deriving DecidableEq, Repr

def nameForms (x : Noun) : List String :=
  (CaseRealization.generate (CaseRealization.fixed [.nom]) x.stem x.gender x.count).map Prod.snd

def authority (x y : Noun) : List (String × String) :=
  (dependent .adhi .authority 0 0 x.stem x.gender x.count).flatMap fun z =>
    (nameForms y).map (z.2, ·)

/-- In both orders the marked term is first. -/
def rulership (owner domain : Noun) : List (String × String) :=
  authority owner domain ++ authority domain owner

def agrees (x : Noun) (c : B063.Case) (word : String) : Prop :=
  ∃ n, NumberCase.number? x.count = some n ∧
    (c, n) ∈ Paradigm.analyze x.stem x.gender word

theorem case_word (x : Noun) (c : B063.Case) (w : String) :
    w ∈ (CaseRealization.generate (CaseRealization.fixed [c]) x.stem x.gender x.count).map
      Prod.snd ↔ agrees x c w := by
  simp only [List.mem_map, Prod.exists, CaseRealization.generate_iff,
    CaseRealization.mem_analyze, CaseRealization.fixed, List.mem_singleton, agrees]
  constructor
  · rintro ⟨a, n, y, ⟨hn, hw, rfl⟩, rfl⟩
    exact ⟨n, hn, hw⟩
  · rintro ⟨n, hn, hw⟩
    exact ⟨c, n, w, ⟨hn, hw, rfl⟩, rfl⟩

theorem authority_iff (x y : Noun) (u v : String) :
    (u, v) ∈ authority x y ↔ agrees x .loc u ∧ agrees y .nom v := by
  rw [← case_word, ← case_word]
  change (u, v) ∈
    ((CaseRealization.generate (CaseRealization.fixed [.loc]) x.stem x.gender x.count).flatMap
      fun z => (nameForms y).map (z.2, ·)) ↔ _ ∧ v ∈ nameForms y
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hz, w, hw, rfl, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hw⟩
  · rintro ⟨⟨z, hz, rfl⟩, hv⟩
    exact ⟨z, hz, v, hv, rfl, rfl⟩

-- coverage: 2.3.9 | either_relatum | A locative of either the owner or the domain can combine with the other term's supplied nominative.
-- connects: Panini.Batch.B017 | Panini.Grammar.Paradigm | either_relatum | Both adhi constructions check each participant's own count and inflection, with recovery from the two observed spellings.
theorem either_relatum (x y : Noun) (u v : String) :
    (u, v) ∈ rulership x y ↔
      (agrees x .loc u ∧ agrees y .nom v) ∨ (agrees y .loc u ∧ agrees x .nom v) := by
  simp only [rulership, List.mem_append, authority_iff]

example : rulership ⟨"brahmadatta", .masc, 1⟩ ⟨"pañcāla", .masc, 5⟩ =
    [("brahmadatte", "pañcālāḥ"), ("pañcāleṣu", "brahmadattaḥ")] := by rfl

example : dependent .prati (.exchange .returnGift) 2 2 "tila" .masc 8 =
    [((.abl, .pl), "tilebhyaḥ")] ∧
    dependent .prati (.exchange .returnGift) 2 3 "māṣa" .masc 8 = [] := ⟨rfl, rfl⟩

/-! ## A separate effect of adhi, with the accent of a finite verb

For the optional construction we take only adhi expressing authority
before kṛ, as in B017. The question is whether its prior gati status
survives to nighāta. We infer no case of an object of kṛ from that choice.
The following tracks already reflect the accent decision of the verb.
An intervening track is another contiguous gati, as with ā in the
redundant adhi and pari examples. Track values are prior to vowel sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.92.htm
* https://sanskritdictionary.com/panini/1-4-98
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.1.71.htm
-/

open B185 (Track)

def accent (own : Track) (next : List Track) (verb : Track) :
    B017.Analysis → List Track
  | .fallback (some .gati) => B185.gatiChain verb (own :: next)
  | _ => own :: B185.gatiChain verb next

def accents (p : B017.Particle) (f : B017.Frame) (own : Track)
    (next : List Track) (verb : Track) :=
  (B017.analyses p f (some .gati)).map (accent own next verb)

/-- A prior gati is lowered before the next gati, even when the
following verb is entirely low. Redundant adhi and pari escape this
first lowering. The rest of the chain receives the same treatment. -/
-- coverage: 1.4.93 | redundant | Adhi and pari in the non-contributory reading suppress the first gati lowering before another preverb.
-- coverage: 8.1.70 | redundant | The following gati chain still undergoes its own lowering independently.
-- connects: Panini.Batch.B017 | Panini.Batch.B185 | redundant | The first particle's designation determines whether a preceding track is part of the lowering domain.
theorem redundant (p : B017.Particle) (own a : Track) (rest : List Track) (verb : Track) :
    accents p .noAddedMeaning own (a :: rest) verb =
      [(if p = .adhi ∨ p = .pari then own else B185.lower own) ::
        B185.gatiChain verb (a :: rest)] := by
  cases p <;> rfl

-- coverage: 1.4.98 | adhi_kr | The authority reading before kṛ keeps both analyses, with distinct accents precisely under the stated two pitch conditions.
-- coverage: 8.1.71 | adhi_kr | Only the surviving gati branch lowers adhi before a high anywhere in finite kṛ.
-- connects: Panini.Batch.B017 | Panini.Batch.B185 | adhi_kr | Optional designation can outlive a merger of the two readings in pitch.
theorem adhi_kr (own root ending : Track) :
    let outcomes := accents .adhi (.authority .beforeKr) own [] (root ++ ending)
    outcomes = [[own], [if .high ∈ root ∨ .high ∈ ending then B185.lower own else own]] ∧
    (outcomes.Nodup ↔
      (.high ∈ root ∨ .high ∈ ending) ∧ B185.lower own ≠ own) := by
  have hr : accents .adhi (.authority .beforeKr) own [] (root ++ ending) =
      [[own], [if .high ∈ root ++ ending then B185.lower own else own]] := rfl
  dsimp only
  simp only [hr, List.mem_append]
  split <;> simp_all [ne_comm]

/-- On an isolated preverb, two different accent outputs reconstruct
the optional lexical environment as well as both pitch conditions.
This statement compares the whole B017 inventory, with a gati fallback
supplied independently and no intervening preverb. -/
theorem recover_option (p : B017.Particle) (f : B017.Frame) (own verb : Track) :
    (∃ xs ∈ accents p f own [] verb, ∃ ys ∈ accents p f own [] verb, xs ≠ ys) ↔
      p = .adhi ∧ f = .authority .beforeKr ∧ .high ∈ verb ∧ B185.lower own ≠ own := by
  by_cases h : f = .authority .beforeKr
  · subst f
    by_cases hp : p = .adhi
    · subst p
      have eq : accents .adhi (.authority .beforeKr) own [] verb =
          [[own], [if .high ∈ verb then B185.lower own else own]] := rfl
      rw [eq]
      split <;> simp_all [ne_comm]
    · simp [accents, B017.analyses, B017.candidates, hp]
  · unfold accents B017.analyses
    simp only [if_neg h, List.append_nil]
    split <;> simp [h]

example : accents .adhi (.authority .beforeKr) [.high, .low] [] [.low, .high, .low] =
    [[[.high, .low]], [[.low, .low]]] := rfl
example : accents .adhi (.authority .beforeKr) [.high, .low] [] [.low, .low, .low] =
    [[[.high, .low]], [[.high, .low]]] := rfl

/-! ## The imperative used with api

Start afresh at the 1.4.99 domain boundary. The input is a selected
finite l-substitute. Its classification as parasmaipada or ātmanepada
does not depend on whether api is present. We reconstruct all ordinary
loṭ slots and carry only second-person singular hi into the next step.
For the two Kāśikā commands the chosen voice is parasmaipada. We assume
the ordinary weak adādi stem stu after śap-luk. The tudādi stem of sic
is derived here. We omit Vedic variants and tātāṅ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

def series (i : B018.Ting) : B018.Pada :=
  match B017.pada (.ting i) with
  | .parasmai => .parasmai
  | .atmane => .atmane

def lot (i : B018.Ting) : Personal.Material :=
  Personal.realize .lot ⟨B018.personAt i, B018.numberAt i.val⟩ (series i)

-- coverage: 1.4.99 | recover_slot | Apply the finite parasmaipada default after the taṄ exception, recovering all three active rows.
-- coverage: 1.4.100 | recover_slot | The middle exception on exactly the last nine finite positions survives through ordinary loṭ realization.
-- connects: Panini.Batch.B017 | Panini.Grammar.Personal | recover_slot | Determine the series from the index before computing the imperative ending.
-- connects: Panini.Batch.B017 | Panini.Batch.B018 | recover_slot | Forward selection of one of eighteen finite slots inverts the series classification.
theorem recover_slot (d : B018.Pada) (p : B018.Person) (n : B018.Vacana) :
    series (B018.selectTing d p n) = d ∧
    lot (B018.selectTing d p n) = Personal.realize .lot ⟨p, n⟩ d := by
  cases d <;> cases p <;> cases n <;> exact ⟨rfl, rfl⟩

def sip := B018.selectTing .parasmai .madhyama .eka

-- coverage: 3.4.87 | hi_iff | In the full ordinary loṭ grid, only the sip slot yields non-pit hi.
theorem hi_iff : ∀ i : B018.Ting,
    ((lot i).ending = "hi" ∧ (lot i).pit = false) ↔ i = sip := by decide

inductive Root where
  | sic | stu
  deriving Repr, DecidableEq

def imperativeStems : Root → List String
  | .stu => ["stu"]
  | .sic =>
    (B035.vikarana .tudadi "sic" none .ordinary (.sarva .kartari)).filterMap fun st =>
      if st.sign = .sha then
        some (String.mk (B162.rootStep ⟨st.left, [], true⟩ .sha) ++ B035.body st.sign)
      else none

/-- The only internal nasal site in the two forms is n before c.
Keep an intermediate anusvāra distinct from the palatal nasal. -/
def nasal : List B200.Segment :=
  (B192.nasals .internal [.sib .dental, .vowel .i] .dental (.stop .palatal .tenuis)
    [.vowel .a]).flatMap fun
      | .anusvara => B200.parasavarna .anusvara .c false
      | .nasal .dental => [.bare .n]
      | _ => []

def spellBase (s : String) : List String :=
  match s.toList with
  | ['s', 'i', 'n', 'c', 'a'] => nasal.filterMap fun
      | .bare .«ñ» => some "siñca"
      | .bare .n => some "sinca"
      | .anusvara => some "siṃca"
      | _ => none
  | _ => [s]

def commands (r : Root) (i : B018.Ting) : List String :=
  let e := lot i
  if e.ending = "hi" ∧ e.pit = false then
    (imperativeStems r).flatMap fun base =>
      let after := B156.suffix (.root "" base) B156.hi false
      (spellBase base).map (· ++ after)
  else []

-- coverage: 3.1.77 | imperative_iff | Tudādi sic selects śa in the agentive imperative, feeding num.
-- coverage: 7.1.59 | imperative_iff | The root sic gains n before śa, before the ending disappears.
-- coverage: 6.4.105 | imperative_iff | Hi is lost after short a of siñca, contrasted with stuhi.
-- coverage: 8.3.24 | imperative_iff | Medial n before c in siñca passes through anusvāra.
-- coverage: 8.4.58 | imperative_iff | The internal anusvāra before c yields only ñ in the output.
-- connects: Panini.Batch.B035 | Panini.Batch.B162 | imperative_iff | Retain the śa tag while testing the eligibility of sic for num.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | imperative_iff | The nasal substitution of the internal n is the input to obligatory parasavarṇa.
-- connects: Panini.Grammar.Personal | Panini.Batch.B156 | imperative_iff | Only the recovered non-pit hi enters the stem-sensitive deletion decision here.
theorem imperative_iff (r : Root) (i : B018.Ting) :
    commands r i =
      if i = sip then [if r = .sic then "siñca" else "stuhi"] else [] := by
  unfold commands
  simp only [hi_iff]
  split <;> cases r <;> rfl

example : commands .sic (B018.selectTing .atmane .madhyama .eka) = [] := rfl

/-! ## Dental and retroflex outcomes

Su, ati and api are absent from B194's closed preverb list. For these
three we extend only the adjacent sic and stu case using the same iṇ
test on their actual final sounds. Neither aṭ nor reduplication is
present. The two pre-specified kta forms are siktam and stutam. For
api we realize only permission and the conjunctive commands, since
an elliptical quantity need not even have a sic or stu predicate.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.95.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

inductive Front where
  | su | ati | api
  deriving DecidableEq, Repr

def Front.particle : Front → B017.Particle
  | .su => .su | .ati => .ati | .api => .api

def Front.text : Front → String
  | .su => "su" | .ati => "ati" | .api => "api"

def Front.lastSound : Front → Sound
  | .su => .u | .ati | .api => .i

def Root.entry : Root → B194.Verb
  | .sic => .sic | .stu => .stu

def adjacent (last : Sound) (a : B017.Analysis) : B194.Mode :=
  match a with
  | .fallback (some .upasarga) =>
    if B194.trigger (.sound last) then .replace else .retain
  | _ => .retain

theorem adjacent_agreement (p : B194.Preverb) (r : Root) :
    adjacent p.lastSound (.fallback (some .upasarga)) =
      B194.prefixed p (.verb r.entry) .adjacent := by
  cases p <;> cases r <;> rfl

def initial (r : Root) (m : B194.Mode) : List Sound :=
  let sib := m.pick false
  match r with
  | .sic => [sib]
  | .stu =>
    let place := if sib = .«ṣ» then B199.Coronal.retroflex else .dental
    let pair := B199.contact .internal place .sib .dental (.stop .first)
    [pair.1, pair.2]

def onsets (p : Front) (f : B017.Frame) (r : Root) : List (List Sound) :=
  (B017.analyses p.particle f (some .upasarga)).map fun a =>
    initial r (adjacent p.lastSound a)

/-- The three particles share the prefix trigger but none participates
in the optional adhi construction. In particular, when stu loses the
ṣ-condition its t loses the retroflex condition too. -/
-- coverage: 8.3.65 | onset_iff | Adjacent sic and stu after these three verbal prefixes, excluding interveners and later lexical exceptions.
-- coverage: 8.4.41 | onset_iff | After ṣ in stu the adjacent internal t becomes ṭ, whereas the dental branch retains st.
-- connects: Panini.Batch.B017 | Panini.Batch.B194 | onset_iff | The particle's semantic designation gates the iṇ-conditioned transformation of the root onset.
-- connects: Panini.Batch.B194 | Panini.Batch.B199 | onset_iff | The actual sibilant output determines whether the following t assimilates.
theorem onset_iff (p : Front) (f : B017.Frame) (r : Root) :
    onsets p f r = [if p.particle ∈ B017.candidates f then
      (if r = .sic then [.s] else [.s, .t])
    else (if r = .sic then [.«ṣ»] else [.«ṣ», .«ṭ»])] := by
  unfold onsets B017.analyses
  split
  · rename_i h
    have hf : f ≠ .authority .beforeKr := by
      rintro rfl
      cases p <;> contradiction
    rw [if_neg hf]
    cases p <;> cases r <;> rfl
  · cases p <;> cases r <;> rfl

private def spellOnset (xs : List Sound) : String :=
  String.join (xs.map fun
    | .s => "s" | .«ṣ» => "ṣ" | .t => "t" | .«ṭ» => "ṭ"
    | _ => "")

/-- Only the root beginning changes. Keep the independently derived
remainder of the input. The space records a separate particle. -/
private def attach (p : Front) (f : B017.Frame) (r : Root) (word : String) : List String :=
  (B017.analyses p.particle f (some .upasarga)).map fun a =>
    let start := initial r (adjacent p.lastSound a)
    let gap := match a with
      | .fallback (some .upasarga) => ""
      | _ => " "
    p.text ++ gap ++ spellOnset start ++ String.mk (word.toList.drop start.length)

inductive Evaluation where
  | su | ati
  deriving DecidableEq, Repr

def Evaluation.front : Evaluation → Front
  | .su => .su | .ati => .ati

def result (p : Evaluation) (praised : Bool) (extra : Nat) (r : Root) :=
  attach p.front (.performance praised extra) r
    (match r with | .sic => "siktam" | .stu => "stutam")

-- coverage: 1.4.94 | performance_iff | Praising the action with su blocks both changes. Extra activity alone does not.
-- coverage: 1.4.95 | performance_iff | Ati shares the praise use and additionally blocks ṣatva when action continues past completion.
theorem performance_iff (p : Evaluation) (praised : Bool) (extra : Nat) :
    let detached := praised = true ∨ (p = .ati ∧ 0 < extra)
    result p praised extra .sic =
      [p.front.text ++ (if detached then " siktam" else "ṣiktam")] ∧
    result p praised extra .stu =
      [p.front.text ++ (if detached then " stutam" else "ṣṭutam")] := by
  cases p <;> cases praised <;> cases extra <;>
    simp [result, attach, B017.analyses, B017.candidates, Evaluation.front, Front.particle] <;>
    exact ⟨rfl, rfl⟩

/-- Two particles allow the number test to be inferred when there is
no praise. In the presence of praise they cannot distinguish zero extra
steps from any positive number. -/
theorem infer_excess (praised : Bool) (extra : Nat) :
    (result .su praised extra .stu = ["suṣṭutam"] ∧
     result .ati praised extra .stu = ["ati stutam"]) ↔
      praised = false ∧ 0 < extra := by
  cases praised <;> cases extra <;> simp [performance_iff, Evaluation.front, Front.text]

-- coverage: 1.4.96 | api_five | In all five readings, api suppresses prefix-dependent retroflexion of sic and stu where such a verbal target is present.
theorem api_five (u : B017.ApiUse) (r : Root) :
    onsets .api (.utterance u) r = [if r = .sic then [.s] else [.s, .t]] ∧
    onsets .api .other r = [if r = .sic then [.«ṣ»] else [.«ṣ», .«ṭ»]] := by
  cases r <;> exact ⟨rfl, rfl⟩

def apiCommand (u : B017.ApiUse) (r : Root) (i : B018.Ting) : List String :=
  if u = .permission ∨ u = .conjunction then
    (commands r i).flatMap (attach .api (.utterance u) r)
  else []

-- connects: Panini.Batch.B017 | Panini.Batch.B156 | api_command_iff | Api preserves dental s independently of whether hi survives, with wrong imperative slots rejected.
-- connects: Panini.Batch.B162 | Panini.Batch.B194 | api_command_iff | Preserve the nasalized sic stem through the decision not to apply prefix-dependent ṣatva.
theorem api_command_iff (u : B017.ApiUse) (r : Root) (i : B018.Ting) (out : String) :
    out ∈ apiCommand u r i ↔
      ((u = .permission ∨ u = .conjunction) ∧ i = sip) ∧
        out = (if r = .sic then "api siñca" else "api stuhi") := by
  unfold apiCommand
  simp only [imperative_iff]
  by_cases h : u = .permission ∨ u = .conjunction
  · rw [if_pos h]
    by_cases hi : i = sip
    · rw [if_pos hi]
      cases r
      · change out ∈ ["api siñca"] ↔ _
        simp [h, hi]
      · change out ∈ ["api stuhi"] ↔ _
        simp [h, hi]
    · simp [hi]
  · simp [h]

example : apiCommand .conjunction .sic sip ++ apiCommand .conjunction .stu sip =
    ["api siñca", "api stuhi"] := rfl
example : result .su false 4 .sic = ["suṣiktam"] ∧
    result .ati false 4 .sic = ["ati siktam"] := ⟨rfl, rfl⟩

end Panini.Derivation.PreverbRoles
