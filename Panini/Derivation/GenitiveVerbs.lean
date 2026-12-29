import Panini.Grammar.Roles
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction
import Panini.Batch.B027
import Panini.Batch.B186

/-!
# Verbal complements, 2.3.51–61

Inputs are analysed, including the sense, identity of an argument, whether
a role is construed directly or as a relation, and any prior expression of
that role. We work within B026's finite list of specific genitives.
For 51–57 an unsuccessful relational proposal leaves independent grounds
under 2.3.50 open. A direct reading is a separate input. In 58–59 we use
the reading without śeṣa, so the same input can license both case rows.
An already expressed argument is outside our fragment. We test that
restriction with B024, without deriving any replacement case for it.

We compare B026 and B027 on the object staked with div. Dice as the
instruments of play would be different participants. Outside ordinary
language the stake is our only div construction. B027 prescribes nothing
for it in mantra and uses the accusative for Brāhmaṇa prose. For 61 we
take just the two commands preṣya, anubrūhi and a finite control. The
offering and its recipient have distinct slots.

The spelling interface inherits Paradigm's ordinary common short-a domain.
Count, register of the syntax, and lexical gender are independent inputs.
Even for ritual use we give unaccented citation forms, without Vedic
inflectional variants or external sandhi. A separate two-cell calculation
handles mātṛ. Predicate inflection, choice of nouns suited to the event
and compounding are outside the calculation.

Kāśikā and its contrasts for instruments, objects, meanings and preverbs
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.57.htm
Bālamanoramā and Tattvabodhinī on 58, Kāśikā on the preverb and register
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.60.htm
Kāśikā and Mahābhāṣya on the unrealized offering condition
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.61.htm
* https://sanskritvidya.com/hi/panini/2/3/61
-/
namespace Panini.Derivation.GenitiveVerbs

open Panini.Batch Panini.Grammar Panini.Integration

inductive Argument where
  | object | instrument
  deriving DecidableEq, Repr

def Argument.asRole : Argument → B026.Role
  | .object => .object | .instrument => .instrument

def Argument.slot : Argument → B024.Role
  | .object => .karman | .instrument => .karana

inductive Frame where
  | verbal (v : B026.Verb) (role : Argument) (mode : B026.Construal)
  | offering (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient)

def Frame.role : Frame → Argument
  | .verbal _ r _ => r
  | .offering .. => .object

structure Context where
  event : Nat
  participant : Nat
  marks : List B024.Mark
  deriving DecidableEq, Repr

def Context.slot (x : Context) (r : B024.Role) : B024.Slot :=
  ⟨x.event,x.participant,r⟩

def plain (x : Context) (r : B024.Role) : List B063.Case :=
  (B024.assign x.marks (x.slot r) .plain).map Roles.localRow

def Available (x : Context) (r : Argument) : Prop :=
  B024.expressed x.marks (x.slot r.slot) = false

instance (x : Context) (r : Argument) : Decidable (Available x r) := by
  unfold Available
  infer_instance

def row : B027.Vibhakti → B063.Case
  | .gen => .gen | .acc => .acc | .instr => .instr | .dat => .dat

def stake (p : List B026.Preverb) (a : B026.Agent) (m : B026.Construal) : Frame :=
  .verbal ⟨.div,.wager,p,a⟩ .object m

/-- For the ordinary language, run B026 on the actual list of preverbs.
For the same staked object in Brāhmaṇa prose use the later prescription.
No fallback to the ordinary genitive in a register outside this domain. -/
def choices (reg : B027.Register) : Frame → List B063.Case
  | .verbal v r m =>
    if reg = .ordinary then (B026.governed v r.asRole m).map Roles.nominalRow
    else if v.root = .div ∧ v.sense = .wager ∧ r = .object then
      (B027.contextualCases reg (.stakeOfDiv (!v.preverbs.isEmpty))).map row
    else []
  | .offering v o d => (B027.contextualCases reg (.sentObject v o d)).map row

def rows (x : Context) (reg : B027.Register) (f : Frame) : List B063.Case :=
  if plain x f.role.slot = [] then [] else choices reg f

-- coverage: 2.3.1 | rows_eq | Restrict the analyzed role by identity of event, participant and relation, ignoring a sup-only mark.
-- connects: Panini.Batch.B024 | Panini.Batch.B026 | rows_eq | The plain assignment test at the actual slot screens the special verbal cases.
theorem rows_eq (x : Context) (reg : B027.Register) (f : Frame) :
    rows x reg f = if Available x f.role then choices reg f else [] := by
  simp only [rows, plain, List.map_eq_nil_iff, B024.suppressed_iff, ← B024.expressed_iff,
    Available]
  split <;> simp_all

-- coverage: 2.3.2 | direct | Direct ordinary objects outside div use the unexpressed accusative.
-- coverage: 2.3.18 | direct | Direct instruments outside div use the same slot test and the instrumental.
-- connects: Panini.Batch.B026 | Panini.Grammar.Roles | direct | The independently computed direct rows agree for both roles when no div override applies.
theorem direct (x : Context) (v : B026.Verb) (r : Argument) (h : v.root ≠ .div) :
    rows x .ordinary (.verbal v r .direct) = plain x r.slot := by
  rw [rows_eq]
  cases r <;> simp [choices, B026.ordinaryUnlessDiv _ _ h, Frame.role,
    Available, Argument.asRole, plain, B024.assign, B024.roleCases,
    B024.objectCases, B024.optionalDative, Argument.slot, Roles.nominalRow,
    Roles.localRow, B026.ordinary, Context.slot] <;> split <;> simp_all [Roles.localRow]

def Relates (x : Context) (v : B026.Verb) (r : Argument) : Prop :=
  rows x .ordinary (.verbal v r .relational) = [.gen]

theorem relational (x : Context) (v : B026.Verb) (r : Argument) (h : v.root ≠ .div) :
    Relates x v r ↔ Available x r ∧ B026.specificRelation v r.asRole = true := by
  unfold Relates
  rw [rows_eq]
  by_cases hx : Available x r <;> cases hs : B026.specificRelation v r.asRole <;>
    simp [Frame.role, choices, B026.governed, h, hs, hx, Roles.nominalRow]

-- coverage: 2.3.51 | noncognitive | Only an unexpressed instrument interpreted relationally with jñā in the two selected noncognitive uses receives this genitive.
theorem noncognitive (x : Context) (v : B026.Verb) :
    Relates x v .instrument ↔ Available x .instrument ∧ v.root = .jna ∧
      (v.sense = .undertake ∨ v.sense = .misapprehend) := by
  unfold Relates
  rw [rows_eq]
  by_cases h : Available x .instrument <;>
    simp [Frame.role, choices, B026.governed, B026.specificRelation,
      Argument.asRole, Roles.nominalRow, h]
  split <;> simp_all [Roles.nominalRow]

-- coverage: 2.3.52 | memory | In the remembrance reading adhi is required on ik. Smṛ has no such preverb condition.
theorem memory (x : Context) (s : B026.Sense) (p : List B026.Preverb) (a : B026.Agent) :
    (Relates x ⟨.ik,s,p,a⟩ .object ↔
      Available x .object ∧ p = [.adhi] ∧ s = .remember) ∧
    (Relates x ⟨.smr,s,p,a⟩ .object ↔ Available x .object ∧ s = .remember) := by
  simp [relational, B026.specificRelation, Argument.asRole]

/-- The remaining two roots in B026's reading of 2.3.52 are
distinguished by their own sense tests. -/
theorem giving_and_rule (x : Context) (s : B026.Sense) (p : List B026.Preverb)
    (a : B026.Agent) :
    (Relates x ⟨.day,s,p,a⟩ .object ↔ Available x .object ∧ s = .give) ∧
    (Relates x ⟨.ish,s,p,a⟩ .object ↔ Available x .object ∧ s = .rule) := by
  simp [relational, B026.specificRelation, Argument.asRole]

-- coverage: 2.3.53 | object_tests | Kṛ in the quality reading needs a preexisting object.
-- coverage: 2.3.54 | object_tests | Pain with ruj and āmay requires an event as agent and excludes jvar in this lexicon.
-- coverage: 2.3.55 | object_tests | Nāth requires a wish, excluding mere requests.
theorem object_tests (x : Context) (s : B026.Sense) (p : List B026.Preverb) (a : B026.Agent) :
    (Relates x ⟨.kr,s,p,a⟩ .object ↔ Available x .object ∧ s = .addQuality true) ∧
    (Relates x ⟨.ruj,s,p,a⟩ .object ↔ Available x .object ∧ s = .causePain ∧ a = .event) ∧
    (Relates x ⟨.amay,s,p,a⟩ .object ↔ Available x .object ∧ s = .causePain ∧ a = .event) ∧
    ¬ Relates x ⟨.jvar,s,p,a⟩ .object ∧
    (Relates x ⟨.nath,s,p,a⟩ .object ↔ Available x .object ∧ s = .wish) := by
  simp [relational, B026.specificRelation, B026.injuryVerb, Argument.asRole]

-- coverage: 2.3.56 | injury | Require harm and one of the four licensed arrangements of ni and pra before han.
theorem injury (x : Context) (s : B026.Sense) (p : List B026.Preverb) (a : B026.Agent) :
    Relates x ⟨.han,s,p,a⟩ .object ↔ Available x .object ∧
      p ∈ [[.ni], [.pra], [.ni,.pra], [.pra,.ni]] ∧ s = .harm := by
  simp [relational, B026.specificRelation, B026.injuryVerb, Argument.asRole]

theorem injury_classes (x : Context) (s : B026.Sense) (p : List B026.Preverb)
    (a : B026.Agent) (r : B026.Root)
    (hr : r ∈ [.jasCuradi, .jasDivadi, .natCuradi, .krath, .pish]) :
    Relates x ⟨r,s,p,a⟩ .object ↔
      Available x .object ∧ r ≠ .jasDivadi ∧ s = .harm := by
  simp at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;>
    simp [relational, B026.specificRelation, B026.injuryVerb, Argument.asRole]

-- coverage: 2.3.57 | transaction | Only the shared trade and wager senses, and vi-ava with hṛ, license the relational object here.
theorem transaction (x : Context) (s : B026.Sense) (p : List B026.Preverb) (a : B026.Agent) :
    (Relates x ⟨.hr,s,p,a⟩ .object ↔
       Available x .object ∧ p = [.vi,.ava] ∧ (s = .trade ∨ s = .wager)) ∧
    (Relates x ⟨.pan,s,[],a⟩ .object ↔
       Available x .object ∧ (s = .trade ∨ s = .wager)) := by
  simp [relational, B026.specificRelation, B026.transactional, Argument.asRole]


-- coverage: 2.3.58 | stake_agrees | Bare div takes the genitive of the stake even on direct construal in ordinary language.
-- coverage: 2.3.59 | stake_agrees | A nonempty preverb list adds the accusative in ordinary language.
-- coverage: 2.3.60 | stake_agrees | The corresponding Brāhmaṇa stake has just the accusative, with or without a preverb.
-- connects: Panini.Batch.B026 | Panini.Batch.B027 | stake_agrees | The ordinary verb and register analyses agree on every prefix history for the stake.
theorem stake_agrees (reg : B027.Register) (p : List B026.Preverb) (a : B026.Agent)
    (m : B026.Construal) :
    choices reg (stake p a m) =
      (B027.contextualCases reg (.stakeOfDiv (!p.isEmpty))).map row := by
  cases reg <;> cases p <;> rfl

theorem stake_exact (x : Context) (reg : B027.Register) (p : List B026.Preverb)
    (a : B026.Agent) (m : B026.Construal) :
    let cs := rows x reg (stake p a m)
    (.gen ∈ cs ↔ Available x .object ∧ reg = .ordinary) ∧
    (.acc ∈ cs ↔ Available x .object ∧
      (reg = .brahmana ∨ reg = .ordinary ∧ p ≠ [])) := by
  dsimp only
  rw [rows_eq, stake_agrees]
  change (B063.Case.gen ∈ (if Available x .object then _ else _) ↔ _) ∧
    (B063.Case.acc ∈ (if Available x .object then _ else _) ↔ _)
  by_cases hx : Available x .object <;> cases reg <;> cases p <;>
    simp [hx, B027.contextualCases, B027.choices, row]

def Ritual (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient) : Prop :=
  (v = .presya ∨ v = .anubruhi) ∧ o = .awaitingPresentation ∧ d = .deity

instance (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient) :
    Decidable (Ritual v o d) := by unfold Ritual; infer_instance

/-- A single event with two distinct nominals. Both roles must still be
open for this two-word result. An unavailable one blocks only the pair
query, leaving a question about the other role possible separately. -/
def pairRows (x : Context) (recipient : Nat) (reg : B027.Register)
    (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient) :
    List (B063.Case × B063.Case) :=
  if x.participant = recipient then []
  else
    (plain { x with participant := recipient } .sampradana).flatMap fun c =>
      (rows x reg (.offering v o d)).map fun b => (c,b)

-- coverage: 2.3.61 | pairing | Two imperatives, deity recipient and an offering awaiting presentation jointly select genitive instead of accusative.
-- coverage: 2.3.13 | pairing | The recipient retains its dative independently of the exceptional object's case.
-- connects: Panini.Batch.B024 | Panini.Batch.B027 | pairing | Recipient and offering share an event, but only the offering is affected by these command and presentation tests.
theorem pairing (x : Context) (recipient : Nat) (reg : B027.Register)
    (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient) :
    pairRows x recipient reg v o d =
      if x.participant ≠ recipient ∧ Available x .object ∧
         B024.expressed x.marks ⟨x.event,recipient,.sampradana⟩ = false then
        [(.dat, if Ritual v o d then .gen else .acc)]
      else [] := by
  unfold pairRows
  rw [rows_eq]
  by_cases same : x.participant = recipient
  · simp [same]
  cases hr : B024.expressed x.marks ⟨x.event,recipient,.sampradana⟩ <;>
    by_cases hx : Available x .object <;>
      simp [same, Frame.role, hx, plain, B024.assign, Context.slot, hr,
        B024.roleCases, Roles.localRow, choices, B027.contextualCases, Ritual]
  split <;> simp [row]

/-- The possible complete lists will be useful for proving both recovery
of the case and the absence of an accidental second spelling. -/
def Shape (cs : List B063.Case) : Prop :=
  cs = [] ∨ cs = [.acc] ∨ cs = [.instr] ∨ cs = [.gen] ∨ cs = [.gen,.acc]

instance (cs : List B063.Case) : Decidable (Shape cs) := by
  unfold Shape
  infer_instance

theorem shape (x : Context) (reg : B027.Register) (f : Frame) :
    Shape (rows x reg f) := by
  rw [rows_eq]
  split
  · cases f with
    | verbal v r m =>
      cases reg with
      | ordinary =>
        simp only [choices, if_true, B026.governed]
        split
        · split <;> decide
        · cases m with
          | direct => cases r <;> simp [Argument.asRole, Roles.nominalRow, B026.ordinary, Shape]
          | relational =>
            cases hs : B026.specificRelation v r.asRole <;>
              simp [hs, Roles.nominalRow, Shape]
      | brahmana | mantra =>
        simp only [choices, reduceCtorEq, if_false]
        split <;> simp [B027.contextualCases, Shape, row]
    | offering v o d =>
      simp only [choices, B027.contextualCases]
      split <;> decide
  · exact .inl rfl

-- connects: Panini.Batch.B026 | Panini.Batch.B027 | both_iff | Only ordinary prefixed transactional div provides two simultaneous case alternatives across these frames.
theorem both_iff (x : Context) (reg : B027.Register) (f : Frame) :
    rows x reg f = [.gen,.acc] ↔ Available x .object ∧ reg = .ordinary ∧
      ∃ v m, f = .verbal v .object m ∧ v.root = .div ∧
        (v.sense = .trade ∨ v.sense = .wager) ∧ v.preverbs ≠ [] := by
  rw [rows_eq]
  cases f with
  | offering v o d =>
    simp only [Frame.role, choices, B027.contextualCases]
    split <;> try split
    all_goals simp
  | verbal v r m =>
    cases reg with
    | brahmana | mantra =>
      simp [choices, B027.contextualCases] <;> split <;> try split
      all_goals simp
    | ordinary =>
      have key := B026.optionalWithPreverb v r.asRole m
      have back : ((B026.governed v r.asRole m).map Roles.nominalRow = [.gen,.acc]) ↔
          B026.governed v r.asRole m = [.gen,.acc] := by
        simp only [B026.governed]
        split
        · split <;> decide
        · cases m with
          | direct => cases r <;> simp [Argument.asRole, Roles.nominalRow, B026.ordinary, Shape]
          | relational =>
            cases hs : B026.specificRelation v r.asRole <;>
              simp [hs, Roles.nominalRow, Shape]
      simp only [Frame.role, choices, if_true]
      split
      · rw [back, key]
        cases r <;> simp_all [Argument.asRole]
      · cases r <;> simp_all


/-! ## Realization and recovery of case and number -/

structure Trace where
  gramCase : B063.Case
  number : B063.Count
  suffix : String
  surface : String
  deriving DecidableEq, Repr

def cell (b : String) (g : Paradigm.Gender) (n : B063.Count) (c : B063.Case) : Trace :=
  ⟨c,n,B063.sup c n,Paradigm.form b g c n⟩

def derive (x : Context) (reg : B027.Register) (f : Frame)
    (stem : String) (g : Paradigm.Gender) (k : Nat) : List Trace :=
  (Retroflex.base? stem).toList.flatMap fun b =>
    (NumberCase.number? k).toList.flatMap fun n =>
      (rows x reg f).map (cell b g n)

def analyze (x : Context) (reg : B027.Register) (f : Frame)
    (stem : String) (g : Paradigm.Gender) (word : String) : List Paradigm.Cell :=
  (Paradigm.analyze stem g word).filter fun cn => decide (cn.1 ∈ rows x reg f)

theorem mem_derive (x : Context) (reg : B027.Register) (f : Frame)
    (stem : String) (g : Paradigm.Gender) (k : Nat) (t : Trace) :
    t ∈ derive x reg f stem g k ↔
      ∃ b n c, Retroflex.base? stem = some b ∧ NumberCase.number? k = some n ∧
       c ∈ rows x reg f ∧ t = cell b g n c := by
  cases hb : Retroflex.base? stem <;> cases hn : NumberCase.number? k <;>
    simp [derive,hb,hn,eq_comm]

theorem little_domain {x : Context} {reg : B027.Register} {f : Frame} {c : B063.Case}
    (hc : c ∈ rows x reg f) : c = .acc ∨ c = .instr ∨ c = .gen := by
  rcases shape x reg f with h|h|h|h|h <;> simp [h] at hc <;> simp_all [or_comm]
  rcases hc with rfl|rfl <;> simp

/-- The ablative singular has spelling choices, but it cannot occur in
this calculation. Keeping the first member of the spelling list therefore
loses no realization. -/
theorem singleton {x : Context} {reg : B027.Register} {f : Frame} {c : B063.Case}
    (hc : c ∈ rows x reg f) (b : String) (g : Paradigm.Gender) (n : B063.Count) :
    Paradigm.forms b g c n = [Paradigm.form b g c n] := by
  have neq : c ≠ .abl := by
    rcases little_domain hc with rfl|rfl|rfl <;> decide
  have one := Paradigm.alternatives b g c n
  have mem := Paradigm.form_mem b g c n
  simp [neq] at one
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp one
  rw [hz] at mem ⊢
  rw [List.mem_singleton.mp mem]

-- connects: Panini.Integration.NumberCase | Panini.Grammar.Paradigm | certified | Each trace has the independently predicted technical sup and the only surface licensed for the given count in its row.
theorem certified {x : Context} {reg : B027.Register} {f : Frame} {stem : String}
    {g : Paradigm.Gender} {k : Nat} {t : Trace} (h : t ∈ derive x reg f stem g k) :
    NumberCase.predict? t.gramCase k = some t.suffix ∧
    Paradigm.derive? stem g t.gramCase k = some [t.surface] := by
  obtain ⟨b,n,c,hb,hn,hc,rfl⟩ := (mem_derive ..).mp h
  simp [cell, NumberCase.predict_eq, hn, Paradigm.derive?, hb, singleton hc]

/-- Recover one cell from a local word without first being told its
number. The restriction on cases eliminates all competitors in these
paradigms, including the locative dual for a genitive dual. -/
theorem filter_readings (g : Paradigm.Gender) (n : B063.Count) (c : B063.Case)
    (cs : List B063.Case) (ok : Shape cs) (hc : c ∈ cs) :
    ((Paradigm.readings g c n).filter fun cn => decide (cn.1 ∈ cs)) = [(c,n)] := by
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> simp at hc
  all_goals
    first | subst c | rcases hc with rfl|rfl
    all_goals cases g <;> cases n <;> decide

-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | recover | Filtering full paradigm readings by the verbal rows gives exactly one case and number on each generated word.
theorem recover {x : Context} {reg : B027.Register} {f : Frame} {stem : String}
    {g : Paradigm.Gender} {k : Nat} {t : Trace} (h : t ∈ derive x reg f stem g k) :
    analyze x reg f stem g t.surface = [(t.gramCase,t.number)] := by
  obtain ⟨b,n,c,hb,hn,hc,rfl⟩ := (mem_derive ..).mp h
  dsimp only [cell, analyze]
  rw [Paradigm.analyze_exact hb (Paradigm.form_mem b g c n)]
  exact filter_readings g n c _ (shape x reg f) hc

/-- Conversely every surviving analysis can generate the word when the
count selects that number. This includes failure on malformed inputs. -/
theorem inverse (x : Context) (reg : B027.Register) (f : Frame) (stem : String)
    (g : Paradigm.Gender) (k : Nat) (word : String) (c : B063.Case) (n : B063.Count) :
    (⟨c,n,B063.sup c n,word⟩ : Trace) ∈ derive x reg f stem g k ↔
      NumberCase.number? k = some n ∧ (c,n) ∈ analyze x reg f stem g word := by
  constructor
  · intro h
    have read := recover h
    obtain ⟨b,n',c',hb,hn,hc,eq⟩ := (mem_derive ..).mp h
    have en : n = n' := congrArg Trace.number eq
    subst n'
    exact ⟨hn, by simp [read]⟩
  · rintro ⟨hn,h⟩
    simp only [analyze, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨hw,hc⟩ := h
    cases hb : Retroflex.base? stem with
    | none => simp [Paradigm.analyze, hb] at hw
    | some b =>
      simp only [Paradigm.analyze, hb, Paradigm.mem_search_iff, singleton hc,
        List.mem_singleton] at hw
      exact (mem_derive ..).mpr ⟨b,n,c,hb,hn,hc,by rw [hw]; rfl⟩

-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | two_words | Exactly two distinct spellings survive iff the same ordinary verbal input permits both transactional cases, for any admitted stem and count.
theorem two_words (x : Context) (reg : B027.Register) (f : Frame)
    {stem b : String} (hb : Retroflex.base? stem = some b) (g : Paradigm.Gender)
    {k : Nat} {n : B063.Count} (hn : NumberCase.number? k = some n) :
    (∃ u v, derive x reg f stem g k = [u,v] ∧ u.surface ≠ v.surface) ↔
      Available x .object ∧ reg = .ordinary ∧
       ∃ w m, f = .verbal w .object m ∧ w.root = .div ∧
         (w.sense = .trade ∨ w.sense = .wager) ∧ w.preverbs ≠ [] := by
  rw [← both_iff]
  have proj : derive x reg f stem g k = (rows x reg f).map (cell b g n) := by
    simp [derive,hb,hn]
  constructor
  · rintro ⟨u,v,h,_⟩
    have len := congrArg List.length h
    rw [proj,List.length_map] at len
    rcases shape x reg f with he|he|he|he|he <;> simp_all
  · intro h
    have eq : derive x reg f stem g k = [cell b g n .gen, cell b g n .acc] := by
      rw [proj,h]
      rfl
    refine ⟨_,_,eq,?_⟩
    intro clash
    have l := recover (show cell b g n .gen ∈ derive x reg f stem g k by simp [eq])
    have r := recover (show cell b g n .acc ∈ derive x reg f stem g k by simp [eq])
    rw [clash, r] at l
    simp [cell] at l


/-! ## Two cells beyond short a

For mātṛ and pitṛ in the singular, retain the ordinary non-neuter
kinship reading. The initial material up to t is fixed. We first
distinguish am and ṅas by the different strong-slot behavior of ṛ.
The genitive path converts just the changing tail into B186's phones,
then uses the surviving r for the pause decision in B191.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

def endPhone : Char → Option B186.Phone
  | 'u' => some (.basic .u)
  | 'r' => some (.basic .r)
  | 's' => some (.basic .s)
  | _ => none

def paused (tail : List Char) : Option String := do
  let phones ← tail.mapM endPhone
  match B186.padaLopa phones with
  | [.basic .u, .basic .r] =>
    match B191.replaceLast .r .pause with
    | [.visarga] => some "uḥ"
    | _ => none
  | _ => none

def genitiveR (f : B176.Form) : Option String :=
  if f.last = "ṛ" ∧ f.aug = "" ∧ f.ending = "as" then
    (paused (B128.oblique [] (.simple .r .short) .ngas)).map (f.base ++ ·)
  else none

def kinCell (b : String) : B063.Case → List String
  | .acc => (B176.decline (.vocalicR b) .acc).map fun f =>
      f.base ++ (f.last ++ f.aug ++ f.ending)
  | .gen => (B176.decline (.vocalicR b) (.ngit .gen)).filterMap genitiveR
  | _ => []

-- coverage: 7.3.110 | kin_cells | Non-neuter singular am gives ar, while ṅas leaves ṛ for the oblique contact.
-- coverage: 6.1.111 | kin_cells | The retained ṛ and opening vowel of ṅas give ur before s.
-- coverage: 8.2.24 | kin_cells | Final s drops after r in the newly created urs cluster.
-- coverage: 8.3.15 | kin_cells | The r surviving cluster loss gives visarga at pause.
-- connects: Panini.Batch.B176 | Panini.Batch.B128 | kin_cells | Genitive ṅas preserves ṛ for the ur operation, unlike strong am.
-- connects: Panini.Batch.B128 | Panini.Batch.B186 | kin_cells | The oblique contact produces the actual final cluster consumed by pada loss.
-- connects: Panini.Batch.B186 | Panini.Batch.B191 | kin_cells | Surviving final r supplies the pause replacement.
theorem kin_cells (b : String) :
    kinCell b .acc = [b ++ "aram"] ∧ kinCell b .gen = [b ++ "uḥ"] ∧
    B128.oblique [] (.simple .r .short) .ngas = ['u','r','s'] ∧
    B186.padaLopa [.basic .u,.basic .r,.basic .s] = [.basic .u,.basic .r] ∧
    paused ['u','r','s'] = some "uḥ" := by
  exact ⟨rfl,rfl,rfl,by decide,by decide⟩

def remember (m : B026.Construal) : Frame :=
  .verbal ⟨.smr,.remember,[],.entity⟩ .object m

def kin (x : Context) (b : String) (m : B026.Construal) : List String :=
  (rows x .ordinary (remember m)).flatMap (kinCell b)

-- connects: Panini.Batch.B026 | Panini.Batch.B176 | remembering | One semantic change controls case, strength and the resulting kinship word.
theorem remembering (x : Context) (b : String) :
    kin x b .direct = (if Available x .object then [b ++ "aram"] else []) ∧
    kin x b .relational = (if Available x .object then [b ++ "uḥ"] else []) := by
  unfold kin
  rw [rows_eq,rows_eq]
  by_cases h : Available x .object <;> simp [h,remember,Frame.role,choices,B026.governed,
    B026.specificRelation,B026.ordinary,Argument.asRole,Roles.nominalRow,
    (kin_cells b).1,(kin_cells b).2.1]

/-! ## Simultaneous realization of the recipient and the offering

Take Agni as the deity, māṇavaka as the human control. We choose a
singular short-a object and give both citation forms with the dative
recipient first. We stop before accents, pluta and sentence sandhi.
-/

def ghiDative (b : String) : List String :=
  (B176.decline (.short b .i .masc) (.ngit .dat)).flatMap fun t =>
    if t.last = "e" ∧ t.aug = "" ∧ t.ending = "e" then
      (VowelJunction.primary .internal .e .e).map (fun z => z.surface t.base "")
    else []

-- coverage: 7.3.111 | ghi | Dative ṅe produces guṇa of masculine ghi i in this sample.
-- coverage: 6.1.78 | ghi | The resulting e before e expands to ay in the dative singular.
-- connects: Panini.Batch.B176 | Panini.Grammar.VowelJunction | ghi | The stem operation in the dative of agni creates the internal e + e contact.
theorem ghi (b : String) :
    ghiDative b = [b ++ "aye"] := by
  have h : VowelJunction.primary .internal .e .e = [⟨.expand, "aye"⟩] := by decide
  simp [ghiDative, B176.decline, B176.oblique, B176.ghiForm, B176.IU.guna,
    B176.Ngit.sound, h, VowelJunction.Result.surface]

def recipientWords (d : B027.Recipient) : B063.Case → List String
  | .dat =>
    match d with
    | .deity => ghiDative "agn"
    | .human => Paradigm.forms "māṇavak" .masc .dat .sg
  | _ => []

def pairForms (x : Context) (recipient : Nat) (reg : B027.Register)
    (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient)
    (b : String) (g : Paradigm.Gender) : List (String × String) :=
  (pairRows x recipient reg v o d).flatMap fun p =>
    (recipientWords d p.1).flatMap fun r =>
      (Paradigm.forms b g p.2 .sg).map (r, ·)

theorem pair_spellings (x : Context) (recipient : Nat) (reg : B027.Register)
    (v : B027.PredicateForm) (o : B027.Offering) (d : B027.Recipient)
    (b : String) (g : Paradigm.Gender) :
    pairForms x recipient reg v o d b g =
      if x.participant ≠ recipient ∧ Available x .object ∧
         B024.expressed x.marks ⟨x.event,recipient,.sampradana⟩ = false then
        [(if d = .deity then "agnaye" else "māṇavakāya",
          b ++ (if Ritual v o d then "asya" else "am"))]
      else [] := by
  have forms (c : B063.Case) (h : c = .gen ∨ c = .acc) :
      Paradigm.forms b g c .sg = [b ++ (if c = .gen then "asya" else "am")] := by
    unfold Paradigm.forms
    rcases h with rfl|rfl <;> cases g <;> cases (Retroflex.nasalAfter b == 'R') <;> rfl
  have recips : recipientWords d .dat = [if d = .deity then "agnaye" else "māṇavakāya"] := by
    cases d <;> decide
  unfold pairForms
  rw [pairing]
  split
  · by_cases hr : Ritual v o d <;>
      simp [hr,recips,forms .gen (.inl rfl),forms .acc (.inr rfl)]
  · rfl


/-! ## Contrasts on the same inputs

The finite predicate and lexical fit are supplied. For 51 the instrumental
form svareṇa is the Kāśikā's recognition example. For the noncognitive
use and the wish we take ghṛta as a regular short-a word for ghee.
For 53 take a mat already made versus a newly produced mat.
-/

def active : Context := ⟨0,1,[⟨⟨0,2,.kartr⟩,.ting⟩]⟩

def obj (root : B026.Root) (s : B026.Sense) (p : List B026.Preverb := [])
    (a : B026.Agent := .entity) (m : B026.Construal := .relational) : Frame :=
  .verbal ⟨root,s,p,a⟩ .object m

def means (s : B026.Sense) (m : B026.Construal) : Frame :=
  .verbal ⟨.jna,s,[],.entity⟩ .instrument m

def words (f : Frame) (stem : String) (g : Paradigm.Gender)
    (k : Nat := 1) (reg : B027.Register := .ordinary) : List String :=
  (derive active reg f stem g k).map Trace.surface

theorem readings :
    words (means .know .direct) "svara" .masc = ["svareṇa"] ∧
    words (means .know .relational) "svara" .masc = [] ∧
    words (means .undertake .relational) "ghṛta" .neuter = ["ghṛtasya"] ∧
    words (means .undertake .direct) "ghṛta" .neuter = ["ghṛtena"] ∧
    kin active "māt" .relational = ["mātuḥ"] ∧
    kin active "māt" .direct = ["mātaram"] ∧
    words (obj .kr (.addQuality true) [.upa]) "kaṭa" .masc = ["kaṭasya"] ∧
    words (obj .kr (.addQuality false) [.upa]) "kaṭa" .masc = [] ∧
    words (obj .nath .wish) "ghṛta" .neuter = ["ghṛtasya"] ∧
    words (obj .nath .request) "ghṛta" .neuter = [] := by decide

theorem patients :
    words (obj .ruj .causePain [] .event) "caura" .masc = ["caurasya"] ∧
    words (obj .ruj .causePain [] .event .direct) "caura" .masc = ["cauram"] ∧
    words (obj .ruj .causePain [] .entity) "caura" .masc = [] ∧
    words (obj .jvar .causePain [] .event) "caura" .masc = [] ∧
    words (obj .han .harm [.pra,.ni]) "caura" .masc = ["caurasya"] ∧
    words (obj .han .harm [.ni,.pra]) "caura" .masc = ["caurasya"] ∧
    words (obj .han .harm [.ni,.ni]) "caura" .masc = [] ∧
    words (obj .pish .grind) "yava" .masc 3 = [] := by decide

/-- For the attested śata examples we use a single stake amounting to
a hundred. We apply only the matching singular endings checked below
against the two words in Kāśikā 2.3.57–59. No general extension of the
common-noun paradigm to numerals is intended. -/
def hundred (r : B027.Register) (f : Frame) : List String :=
  (rows active r f).flatMap fun c =>
    match c with
    | .gen | .acc => Paradigm.forms "śat" .neuter c .sg
    | _ => []

theorem wager :
    hundred .ordinary (obj .hr .wager [.vi,.ava]) = ["śatasya"] ∧
    hundred .ordinary (obj .hr .wager [.ava,.vi]) = [] ∧
    hundred .ordinary (obj .pan .trade) = ["śatasya"] ∧
    hundred .ordinary (obj .pan .trade [] .entity .direct) = ["śatam"] ∧
    hundred .ordinary (stake [] .entity .direct) = ["śatasya"] ∧
    hundred .ordinary (stake [.prati] .entity .direct) = ["śatasya","śatam"] ∧
    hundred .brahmana (stake [] .entity .direct) = ["śatam"] ∧
    hundred .brahmana (stake [.prati] .entity .direct) = ["śatam"] ∧
    hundred .mantra (stake [.prati] .entity .direct) = [] := by decide

theorem ambiguity :
    let wagered := stake [.prati] .entity .direct
    derive active .ordinary wagered "dhana" .neuter 2 =
      [⟨.gen,.du,"os","dhanayoḥ"⟩,⟨.acc,.du,"auṭ","dhane"⟩] ∧
    Paradigm.analyze "dhana" .neuter "dhanayoḥ" = [(.gen,.du),(.loc,.du)] ∧
    analyze active .ordinary wagered "dhana" .neuter "dhanayoḥ" = [(.gen,.du)] ∧
    analyze active .ordinary wagered "dhana" .neuter "dhane" = [(.acc,.du)] ∧
    analyze active .brahmana wagered "dhana" .neuter "dhanayoḥ" = [] ∧
    words wagered "dhana" .neuter 0 = [] ∧ words wagered "madhu" .neuter = [] := by decide

theorem oblations :
    pairForms active 3 .brahmana .presya .awaitingPresentation .deity "chāg" .masc =
      [("agnaye","chāgasya")] ∧
    pairForms active 3 .brahmana .anubruhi .awaitingPresentation .deity "chāg" .masc =
      [("agnaye","chāgasya")] ∧
    pairForms active 3 .brahmana .presya .presented .deity "chāg" .masc =
      [("agnaye","chāgam")] ∧
    pairForms active 3 .brahmana .presyati .awaitingPresentation .deity "chāg" .masc =
      [("agnaye","chāgam")] ∧
    pairForms active 3 .brahmana .presya .awaitingPresentation .human "puroḍāś" .masc =
      [("māṇavakāya","puroḍāśam")] := by decide

theorem identity_checks :
    let f := stake [.prati] .entity .direct
    let prior : B024.Mark := ⟨⟨0,1,.karman⟩,.ting⟩
    rows ⟨0,1,[prior]⟩ .ordinary f = [] ∧
    rows ⟨0,1,[{ prior with via := .sup }]⟩ .ordinary f = [.gen,.acc] ∧
    rows ⟨1,1,[prior]⟩ .ordinary f = [.gen,.acc] ∧
    rows ⟨0,2,[prior]⟩ .ordinary f = [.gen,.acc] ∧
    rows ⟨0,1,[prior]⟩ .ordinary (means .undertake .relational) = [.gen] ∧
    pairRows active 1 .ordinary .presya .awaitingPresentation .deity = [] ∧
    pairRows ⟨0,1,[⟨⟨0,3,.sampradana⟩,.krt⟩]⟩ 3
      .ordinary .presya .awaitingPresentation .deity = [] := by decide

end Panini.Derivation.GenitiveVerbs
