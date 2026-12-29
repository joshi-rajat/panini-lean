import Panini.Grammar.Compound
import Panini.Batch.B002
import Panini.Batch.B003
import Panini.Batch.B015
import Panini.Batch.B027
import Panini.Batch.B058
import Panini.Batch.B163
import Panini.Derivation.Adverbs
import Panini.Derivation.Participles

/-!
# What an indeclinable analysis predicts

We probe *external* endings. A probe asks what happens to a candidate,
without licensing it. In particular, an ordinary indeclinable uses the
default singular su in the examples. Keeping an affix here means surviving
the operations at 2.4.82–84. No claim is made about its final spelling or
about a distinct source of lopa. The empty list of tokens records loss.
An empty list of analyses instead records failure of the preceding license.

Kāśikā on the general loss and the two short-a exceptions
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm
and on the compound designation
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.41.htm .
The choice of readings of bahulam is B031's. Input stems for the final
test use IAST with precomposed vowels, after relevant stem operations.
-/

namespace Panini.Derivation.IndeclinablePractice

open Batch Indeclinables

structure Item where
  lex : Lexicon
  word : String
  formation : Formation
  kind : B031.CompoundKind := .proximity

def Item.indecl (x : Item) := avyaya x.lex x.word x.formation

def Item.host (x : Item) : B031.Host :=
  if x.indecl then
    if x.formation = .compound .avyayibhava then .avyayibhava x.word x.kind
    else .simpleAvyaya
  else .ordinary

def actions (x : Item) (a : B031.NominalAffix) := B031.external x.host a

def seen (x : Item) (a : B031.NominalAffix) (original : String) :=
  (actions x a).map (fun act => act.visible original)

/-- The condition is sensitive to the *analysis* as well as the last
sound. The same final a on a noncompound indeclinable gives no rescue. -/
def protectsSup (x : Item) : Prop :=
  x.formation = .compound .avyayibhava ∧ x.word.toList.getLast? = some 'a'

-- coverage: 2.4.82 | loss_iff | Exact test for an empty affix realization from an analysed stem, including the separate āp candidate.
-- coverage: 2.4.83 | loss_iff | A short a protects external sup precisely in the avyayībhāva analysis, leaving āp outside the exception.
-- connects: Panini.Indeclinables | Panini.Batch.B031 | loss_iff | Lexical and derived names feed the test for loss of the supplied external affix.
theorem loss_iff (x : Item) (a : B031.NominalAffix) (tag : String) :
    [] ∈ seen x a tag ↔ x.indecl = true ∧
      (a = .ap ∨ (¬ protectsSup x ∧ ∃ c n, a = .sup c n)) := by
  by_cases hi : x.indecl = true
  · by_cases hc : x.formation = .compound .avyayibhava
    · by_cases hl : x.word.data.getLast? = some 'a'
      · cases a with
        | sup c n =>
          by_cases hk : x.kind = .proximity <;>
            cases c <;> simp [seen, actions, Item.host, hi, hc, hl, protectsSup,
              B031.external, B031.aFinalCases, hk, B031.Action.visible]
        | _ => simp [seen, actions, Item.host, hi, hc, B031.external, B031.Action.visible]
      · cases a <;> simp [seen, actions, Item.host, hi, hc, hl, protectsSup,
          B031.external, B031.Action.visible]
    · cases a <;> simp [seen, actions, Item.host, hi, hc, protectsSup,
        B031.external, B031.Action.visible]
  · simp [seen, actions, Item.host, hi, B031.external, B031.Action.visible]

-- coverage: 2.4.84 | visible_pair_iff | A short-a avyayībhāva with instrumental or proximity locative is precisely the two-output domain among these analyses.
theorem visible_pair_iff (x : Item) (c : B031.Case) (n : B031.Num) (tag : String) :
    seen x (.sup c n) tag = [[tag], ["am"]] ↔
      protectsSup x ∧ (c = .ins ∨ (c = .loc ∧ x.kind = .proximity)) := by
  by_cases hc : x.formation = .compound .avyayibhava
  · have hi : x.indecl = true := by simp [Item.indecl, hc, avyaya, derivedAvyaya]
    by_cases hl : x.word.data.getLast? = some 'a'
    · by_cases hk : x.kind = .proximity <;> cases c <;>
        simp [seen, actions, Item.host, hi, hc, hl, protectsSup, B031.external,
          B031.aFinalCases, hk, B031.Action.visible]
    · simp [seen, actions, Item.host, hi, hc, hl, protectsSup, B031.external]
  · cases hi : x.indecl <;> simp [seen, actions, Item.host, hi, hc, protectsSup, B031.external]

def sup (x : Item) (i : B018.Sup) :=
  seen x (Grammar.Compound.asSup i) (B018.supNames.get i)

def defaultSu (x : Item) := sup x (B018.selectSup 0 .eka)

/-- A derived item with no separate lexical license. For kṛts the word
field may be omitted since no independent final-a test applies. -/
def derived (f : Formation) (w : String := "") : Item := ⟨⟨[], []⟩, w, f, .proximity⟩

theorem no_compound (x : Item) (h : x.formation ≠ .compound .avyayibhava)
    (i : B018.Sup) :
    sup x i = if x.indecl then [[]] else [[B018.supNames.get i]] := by
  cases hi : x.indecl <;> simp [sup, seen, actions, Item.host, h, hi,
    Grammar.Compound.asSup, B031.external, B031.Action.visible]

open Grammar.Compound in
-- coverage: 1.1.41 | compound_recovery | External actions after two internal sup losses agree with the designation route for both selected compound senses.
-- connects: Panini.Grammar.Compound | Panini.Indeclinables | compound_recovery | Recover the ordered action list from the full joined outcomes, even when a sup escapes deletion.
theorem compound_recovery (c : B018.Compound) (s : Sense) (i : B018.Sup)
    (h : c.label = .avyayibhava) (h₁ : ∃ j, c.first.ending = .sup j)
    (h₂ : ∃ j, c.second.ending = .sup j) (lex : Lexicon) :
    (finish c s i).filterMap Outcome.action? =
      IndeclinablePractice.actions ⟨lex, stem c, .compound .avyayibhava, s.kind⟩ (asSup i) := by
  rw [finish_eq _ _ _ h h₁ h₂, action_recovery]
  simp [IndeclinablePractice.actions, Item.host, Item.indecl, avyaya, derivedAvyaya,
    Grammar.Compound.actions]

/-!
## Contextual particles and a locative derivative

Read the nipāta part of the lexicon afresh at the supplied use. Only
the cādi and prādi vocabulary of B015 is tested by this route. A separate
svarādi list can still supply an independent license.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.57.htm
https://sanskritdictionary.com/panini/1-4-58

For 1.1.38 we use only the uncontroversial tral and the full-paradigm
control of the earlier model. The base case in 5.3.10 is a *source*
locative. The later candidate su follows the derivative. No general
inference from a missing member of an inflectional paradigm is intended.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.10.htm
-/

def lexical (known : List String) (w : String) (u : B015.Use) : Item :=
  ⟨⟨known, if .nipata ∈ B015.tags w u then [w] else []⟩, w, .simple, .proximity⟩

-- coverage: 1.1.37 | contextual_loss | Nipāta feeds the loss of su exactly under the listed contextual readings, with a separate svarādi route.
-- coverage: 1.4.57 | contextual_loss | The B015 cādi vocabulary adds loss only in a non-substantial use.
-- coverage: 1.4.58 | contextual_loss | Non-substantial prādi retains the nipāta effect even in a preverb reading.
-- connects: Panini.Batch.B015 | Panini.Indeclinables | contextual_loss | Compute the lexical license from the use-sensitive tags.
theorem contextual_loss (known : List String) (w : String) (u : B015.Use) :
    defaultSu (lexical known w u) = [[]] ↔
      w ∈ known ∨ (u ≠ .substance ∧ (w ∈ B015.cadi ∨ w ∈ B015.pradi)) := by
  unfold defaultSu
  rw [no_compound _ (by simp [lexical])]
  by_cases hp : w ∈ B015.pradi <;> by_cases hc : w ∈ B015.cadi <;>
    cases u <;> simp [Item.indecl, lexical, avyaya, derivedAvyaya, lexicalAvyaya,
      B015.tags, B015.inContext, hp, hc]

theorem same_spelling :
    defaultSu (lexical [] "paśu" .substance) = [["su̐"]] ∧
    defaultSu (lexical [] "paśu" .separate) = [[]] ∧
    defaultSu (lexical sampleLexicon.svaradi "prātar" .separate) = [[]] ∧
    defaultSu (lexical [] "pra" .withAction) = [[]] := by decide

/-- Restrict the existing derivations to tral before testing the
external ending. Other spatial adverbs stay outside this projection. -/
def spatial (p : Adverbs.Pronoun) (c : Adverbs.SourceCase) (r : Adverbs.Register)
    (d : Adverbs.Day) : List (String × List (List String)) :=
  ((Adverbs.derive p c .place r d).filter (fun e => e.affix == .tral)).map
    fun e => (e.word, defaultSu (derived (.taddhita .defaultSingular) e.word))

-- coverage: 1.1.38 | spatial_iff | In the numberless tral branch the ending is absent, with the locative requirement still enforced.
-- coverage: 5.3.10 | spatial_iff | Recover the source pronoun and case of kutra, tatra and yatra among the five bases of Adverbs.
-- connects: Panini.Derivation.Adverbs | Panini.Indeclinables | spatial_iff | Filter the actual spatial analyses by suffix before applying the number profile.
theorem spatial_iff (p : Adverbs.Pronoun) (c : Adverbs.SourceCase) (r : Adverbs.Register)
    (d : Adverbs.Day) (w : String) (a : List (List String)) :
    (w, a) ∈ spatial p c r d ↔ c = .loc ∧ a = [[]] ∧
      ((p = .kim ∧ w = "kutra") ∨ (p = .tad ∧ w = "tatra") ∨
       (p = .yad ∧ w = "yatra")) := by
  have table : spatial p c r d =
      if c = .loc then
        match p with
        | .kim => [("kutra", [[]])]
        | .tad => [("tatra", [[]])]
        | .yad => [("yatra", [[]])]
        | _ => []
      else [] := by
    cases p <;> cases c <;> cases r <;> rfl
  rw [table]
  cases p <;> cases c <;> simp [and_comm]

theorem profile_matters :
    defaultSu (derived (.taddhita .allThree) "aupagava") = [["su̐"]] ∧
    spatial .idam .loc .ordinary .outsideToday = [] ∧
    Adverbs.forms .idam .loc .place .ordinary .outsideToday = ["iha"] := by decide

theorem same_final :
    let loc := B018.selectSup 6 .eka
    let upa := derived (.compound .avyayibhava) "upakumbha"
    let su := {upa with word := "sumadra", kind := .prosperity}
    sup upa loc = [["ṅi"], ["am"]] ∧ sup su loc = [["am"]] ∧
      sup (derived (.taddhita .defaultSingular) "tatra") loc = [[]] ∧
      seen upa .ap "āp" = [[]] ∧ seen upa .other "x" = [["x"]] := by decide

/-!
## Two consequences of the kṛt analysis

An affix's own last sound suffices for the m/eC test. The three named
suffixes instead retain their identity. For dependent case marking we
ask only about an otherwise open agent or object at 2.3.65, with no
competing object and no special restoration. For kta we take the past
patient reading. The separate prohibition for u is included. The
Kāśikā explicitly exempts tosun and kasun from the avyaya prohibition.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
-/

def suffix : B002.Krt → Krt
  | .ktva => .ktva
  | .tosun => .tosun
  | .kasun => .kasun
  | k => .other [B002.originalFinal k]

def governor (k : B002.Krt) := derived (.krt (suffix k))

def forbids (k : B002.Krt) :=
  B002.nistha k || k == .u ||
    ((governor k).indecl && k != .tosun && k != .kasun)

-- connects: Panini.Batch.B002 | Panini.Indeclinables | affix_agreement | On the twelve sampled suffixes the identity or sound route predicts both the designation and the ban.
theorem affix_agreement (k : B002.Krt) :
    (governor k).indecl = B002.krtIndeclinable k ∧ forbids k = B002.genitiveBan k := by
  cases k <;> decide

-- coverage: 1.1.39 | krt_observations | Except for ktvā, ending loss together with the dependent genitive ban identifies the original m/eC group on this inventory.
-- coverage: 1.1.40 | krt_observations | Named tosun and kasun lose the same ending as ktvā but alone escape the ban among the sampled indeclinables.
-- connects: Panini.Batch.B002 | Panini.Batch.B031 | krt_observations | Characterize simultaneous observations on the kṛt governor's su and the dependent's genitive.
theorem krt_observations (k : B002.Krt) :
    (defaultSu (governor k) = [[]] ∧ forbids k = true ↔
      k = .ktva ∨ B002.originalFinal k ∈ [.m, .e, .o, .ai, .au]) ∧
    (defaultSu (governor k) = [[]] ∧ forbids k = false ↔
      k = .tosun ∨ k = .kasun) := by
  have hs : defaultSu (governor k) = [[]] ↔ B002.krtIndeclinable k = true := by
    unfold defaultSu
    rw [no_compound _ (by simp [governor, derived]), (affix_agreement k).1]
    cases B002.krtIndeclinable k <;> simp
  rw [hs, (affix_agreement k).2]
  refine ⟨?_, (B002.vedicExceptions k).1⟩
  by_cases ht : k = .ktva
  · subst k
    decide
  · simpa [ht] using B002.krtSoundEffect k

/-- A fallback is used only for an unexpressed participant. This function
does not decide whether a particular role is available in the first place. -/
def dependent (k : B002.Krt) (r : B027.Role) : B027.Vibhakti :=
  match r with
  | .instrument => .instr
  | .agent => if forbids k then .instr else .gen
  | .object => if forbids k then .acc else .gen

def commonHead : B002.Krt → Option B027.Head
  | .kta => some (.kta .pastPatient)
  | .ktavatu => some .ktavatu
  | .ktva => some .ktva
  | .trc => some .trc
  | .u => some .u
  | _ => none

-- coverage: 2.3.65 | dependent_agrees | An isolated open object of tṛc receives genitive in the common inventory.
-- coverage: 2.3.69 | dependent_agrees | Check the ktvā, u and niṣṭhā exclusions against independent role-sensitive case assignment.
-- connects: Panini.Batch.B002 | Panini.Batch.B027 | dependent_agrees | The prohibition computed on a kṛt affix predicts the independent case result for five shared heads.
theorem dependent_agrees (k : B002.Krt) (h : B027.Head) (r : B027.Role)
    (hit : commonHead k = some h) (i : Nat) :
    B027.markKrt h ⟨i, r⟩ [] =
      if B027.openRole h r then [dependent k r] else [] := by
  cases k <;> simp [commonHead] at hit <;> subst h <;> cases r <;> rfl

/-!
We now restrict the two exemptions by actual event and root licenses.
The Vedic layer reads tumarthe with B058 and omits preverbs on the root.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.17.htm
-/

abbrev Reading := B002.Krt × List (List String) × B027.Vibhakti

def trace (k : B002.Krt) (role : B027.Role) : Reading :=
  (k, defaultSu (governor k), dependent k role)

def boundary (r : B058.Register) (u : B058.Reading) (t : B058.Timing) (root : String) :
    Option Reading := do
  let a ← B058.boundaryAffix r u t root
  if a = "तोसुन्" then some (trace .tosun .agent)
  else if a = "कसुन्" then some (trace .kasun .agent)
  else none

-- coverage: 3.4.16 | boundary_iff | Exact tosun license for timed Vedic events, followed by su loss and a possible genitive agent.
-- coverage: 3.4.17 | boundary_iff | Sṛp and tṛd select kasun with the same downstream consequences, separate from licensing failure.
-- connects: Panini.Batch.B058 | Panini.Indeclinables | boundary_iff | Invert the complete event, affix, external ending and dependent case trace.
theorem boundary_iff (r : B058.Register) (u : B058.Reading) (t : B058.Timing)
    (root : String) (z : Reading) :
    boundary r u t root = some z ↔
      (r = .vedic ∧ u = .tum ∧ t ≠ .unmarked) ∧
      ((root ∈ B058.tosunRoots ∧ z = (.tosun, [[]], .gen)) ∨
       (root ∈ B058.kasunRoots ∧ z = (.kasun, [[]], .gen))) := by
  have step : boundary r u t root = some z ↔
      (B058.boundaryAffix r u t root = some "तोसुन्" ∧ z = (.tosun, [[]], .gen)) ∨
      (B058.boundaryAffix r u t root = some "कसुन्" ∧ z = (.kasun, [[]], .gen)) := by
    unfold boundary
    cases B058.boundaryAffix r u t root with
    | none => simp
    | some a =>
      have ht : trace .tosun .agent = (.tosun, [[]], .gen) := rfl
      have hk : trace .kasun .agent = (.kasun, [[]], .gen) := rfl
      by_cases h : a = "तोसुन्"
      · subst a
        simp [ht, show "तोसुन्" ≠ "कसुन्" by decide, eq_comm]
      · by_cases f : a = "कसुन्" <;> simp [h, f, ht, hk, eq_comm]
  rw [step, B058.tosunBoundary, B058.kasunBoundary]
  simp only [and_assoc, and_or_left]

theorem agent_controls :
    boundary .vedic .tum .beforeEvent "इ" = some (.tosun, [[]], .gen) ∧
    boundary .vedic .tum .beforeEvent "सृप्" = some (.kasun, [[]], .gen) ∧
    boundary .ordinary .tum .beforeEvent "सृप्" = none ∧
    boundary .vedic .tum .unmarked "इ" = none ∧
    trace .ktva .object = (.ktva, [[]], .acc) ∧
    trace .trc .object = (.trc, [["su̐"]], .gen) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-!
## A substitute keeps the designation

The first event is ordinary, affirmative kṛ. We restrict to the plain,
unrepeated reading and B016's two possible right members. A gati
compound is the sole reason for lyap here. No independent formation of
the left member, accent or sandhi is attempted. We use B003's inherited
identity test only. Its separate probe of iṭ is irrelevant to this root.
The URL for vibhāṣā kṛñi carries 1.4.71 in its path but the commentary
prints 1.4.72, the numbering of the pinned text.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.44.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
https://brijs.github.io/ashtadhyayi-explorer/sutra/1.1.56/
-/

def decisions (x : B016.Expression) (v : B016.Verb) : List Bool :=
  vibhasa (!B016.isPreverb x && B016.optionalWithKr x && decide (v = .kr))
    (B016.isPreverb x || B016.obligatoryBase v x)

-- coverage: 1.1.44 | gati_agreement | Apply cancellation and choice to prior gati decisions, preserving obligatory preverbs and both sorts of optionality.
-- connects: Panini.Indeclinables | Panini.Batch.B016 | gati_agreement | Vibhāṣā reconstructs the gati paths, with reversal matching the earlier ordering of choices.
theorem gati_agreement (x : B016.Expression) (v : B016.Verb) :
    (decisions x v).reverse = B016.paths x v := by
  simp only [decisions, B016.paths, B016.classify]
  cases B016.isPreverb x <;> cases B016.optionalWithKr x <;>
    cases B016.obligatoryBase v x <;> cases decide (v = .kr) <;> rfl

def script (gati : Bool) : B003.Script := if gati then B003.lyap else B003.ktva

/-- The second branch is a diagnostic: erase the source and treat a
replacement as an unrelated, non-m/eC kṛt. -/
def inherited (source : B003.Script) (gati : Bool) : Item :=
  if (B003.gerundStep source (script gati)).1 then governor .ktva
  else derived (.krt (.other [.a]))

def rightMember (gati : Bool) : String × List (List String) :=
  (if gati then "kṛtya" else "kṛtvā", defaultSu (inherited B003.ktva gati))

def gerunds (x : B016.Expression) (a b : B058.Event) :=
  if B058.sequenceForms a b (.plain 0) = [.single .ktva] then
    (decisions x .kr).reverse.map rightMember
  else []

-- coverage: 1.1.56 | gerund_agreement | Retaining ktvā identity under lyap predicts uniform ending loss on all licensed right members.
-- coverage: 3.4.21 | gerund_agreement | In a plain unrepeated sequence require identical actors and strict precedence before gati or ending realization.
-- connects: Panini.Batch.B003 | Panini.Batch.B016 | gerund_agreement | The inherited gerund identity preserves deletion under both gati decisions.
-- connects: Panini.Batch.B058 | Panini.Batch.B016 | gerund_agreement | Event licensing gates the entire list of gati outputs.
theorem gerund_agreement (x : B016.Expression) (a b : B058.Event) :
    gerunds x a b =
      if a.actor = b.actor ∧ a.finish < b.start then
        (B016.gerunds x).map (fun w => (w, [[]]))
      else [] := by
  have hr : rightMember =
      fun g : Bool => (if g then "kṛtya" else "kṛtvā", [[]]) := by
    funext g
    cases g <;> rfl
  rw [gerunds, gati_agreement, hr, B016.gerunds, List.map_map]
  simp [B058.earlierAgent, Function.comp_def]

-- coverage: 1.4.72 | two_gerunds | In the tiras concealment branch kṛ overrides an obligatory gati. Both right members keep su loss.
theorem two_gerunds (x : B016.Expression) (a b : B058.Event) :
    gerunds x a b = [("kṛtya", [[]]), ("kṛtvā", [[]])] ∧
      B016.obligatoryBase .kr x = true ↔
    (a.actor = b.actor ∧ a.finish < b.start) ∧
      ∃ m, x = .lexical .tiras m .concealment := by
  have splitPaths : (B016.paths x .kr).map rightMember =
      [("kṛtya", [[]]), ("kṛtvā", [[]])] ↔ B016.paths x .kr = [true, false] := by
    unfold B016.paths
    cases (B016.classify x (some .kr)).gati <;> decide
  rw [gerunds, gati_agreement]
  split
  · rename_i h
    simp [splitPaths, B016.soleOverride, (B058.earlierAgent a b).mp h]
  · rename_i h
    rw [B058.earlierAgent] at h
    simp [h]

theorem losing_identity_changes_output :
    defaultSu (inherited B003.ktva true) = [[]] ∧
    defaultSu (inherited B003.lyap true) = [["su̐"]] ∧
    decisions (B016.particle .tiras .concealment) .kr = [false, true] ∧
    decisions (B016.particle .pra) .kr = [true] ∧
    decisions (B016.particle .tiras) .kr = [false] := by decide

/-!
## A declined kṛt, two kinds of strong ending, and optional num

We take the final t of an already licensed śatṛ stem. The section
projects masculine and neuter nominative, accusative and instrumental
sup. The output is the stem after num, before subsequent phonology.
Base formation, abhyasta status and the class of the theme are the
inputs of B163. No feminine formation, Vedic variant, or claim about
all effects of a vanished ending is intended. The śī test is kept
separate from the śi designation throughout.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.81.htm
-/

inductive Row where
  | nom | acc | ins
  deriving DecidableEq

def slot (c : Row) (n : Number) : Slot :=
  ⟨match c with
   | .nom => .nominative
   | .acc => .accusative
   | .ins => .instrumental, n⟩

def position (c : Row) (n : Number) : B018.Sup :=
  B018.selectSup (match c with | .nom => 0 | .acc => 1 | .ins => 2)
    (match n with | .singular => .eka | .dual => .dvi | .plural => .bahu)

def ending : Row → Number → B163.Ending
  | .nom, .singular => .su | .nom, .dual => .au | .nom, .plural => .jas
  | .acc, .singular => .am | .acc, .dual => .auT | .acc, .plural => .shas
  | .ins, .singular => .taa | .ins, .dual => .bhyaam | .ins, .plural => .bhis

def participle (base : B163.Stem) :=
  derived (.krt (.other ((B163.satrStem base).map B163.Phone.base)))

theorem final_t (base : B163.Stem) :
    (B163.satrStem base).getLast? = some (.listed .t) := by
  unfold B163.satrStem
  split <;> simp [List.getLast?_append]

theorem declines (base : B163.Stem) : (participle base).indecl = false := by
  simp [participle, derived, Item.indecl, avyaya, lexicalAvyaya, derivedAvyaya,
    krtAvyaya, mej, final_t, B163.Phone.base]
  decide

def retainedStrong (x : Item) (g : Gender) (c : Row) (n : Number) : Bool :=
  decide (.keep ∈ actions x (Grammar.Compound.asSup (position c n))) &&
    sarvanamasthana g (shiStage g (slot c n))

def gender (neuter : Bool) : Gender := if neuter then .neuter else .masculine

-- coverage: 1.1.42 | strong_agreement | The retained śatṛ plurals receive the neuter designation through śi in both direct cases.
-- coverage: 1.1.43 | strong_agreement | The masculine śatṛ branch admits exactly the five suṬ positions, excluding śas and the instrumental.
-- coverage: 7.1.20 | strong_agreement | Apply the neuter śi stage to the underlying sup slot before comparison with B163.
-- connects: Panini.Indeclinables | Panini.Batch.B163 | strong_agreement | The independent designation after the ending test reproduces B163.strong for nine positions per gender.
theorem strong_agreement (base : B163.Stem) (neuter : Bool) (c : Row) (n : Number) :
    retainedStrong (participle base) (gender neuter) c n = B163.strong neuter (ending c n) := by
  simp only [retainedStrong, actions, Item.host, declines, Bool.false_eq_true, if_false,
    B031.external]
  cases neuter <;> cases c <;> cases n <;> decide

/-- Strong positions ordinarily take num. An abhyasta base first
cancels it, then a neuter strong position readmits it as an option.
Dual śī after an a-theme has a separate rule. Here vibhāṣā supplies
a list of decisions for vā, without asserting that 7.1.79 contains
the word vibhāṣā. -/
def numChoices (strong beforeShiiA abhyasta neuter : Bool) (theme : B163.Theme) :=
  if beforeShiiA then vibhasa (decide (theme ≠ .shap ∧ theme ≠ .shyan)) true
  else vibhasa (abhyasta && neuter && strong) (strong && !abhyasta)

def dualShii (neuter : Bool) (c : Row) (n : Number) : Bool :=
  neuter && decide (c ≠ .ins ∧ n = .dual)

def stems (base : B163.Stem) (theme : B163.Theme) (abhyasta neuter : Bool)
    (c : Row) (n : Number) : List B163.Form :=
  let strong := retainedStrong (participle base) (gender neuter) c n
  let dualA := dualShii neuter c n && B163.endsInA base
  let raw := B163.satrStem base
  (numChoices strong dualA abhyasta neuter theme).flatMap fun yes =>
    B163.one (if yes then B163.num raw else raw)

theorem ordinary_num (base : B163.Stem) (neuter : Bool) (e : B163.Ending) :
    (if neuter then B163.neuterBase (B163.satrStem base) e
     else B163.nonNeuter (B163.satrStem base) (.affix (some .«ṛ»)) e) =
    B163.one (if B163.strong neuter e then B163.num (B163.satrStem base)
      else B163.satrStem base) := by
  have ht : B163.jhal (.listed .t) = true := by decide
  have hi : B163.ik (.listed .t) = false := by decide
  have hu : B163.Origin.eligible (.affix (some .«ṛ»)) = true := by decide
  cases neuter
  · simp [B163.nonNeuter, hu]
    split <;> rfl
  · simp [B163.neuterBase, final_t, ht, hi]
    split <;> rfl

-- coverage: 7.1.70 | num_agreement | Ordinary masculine śatṛ gets num on the retained strong positions.
-- coverage: 7.1.72 | num_agreement | The t-final neuter ordinary stem admits num before either śi.
-- coverage: 7.1.78 | num_agreement | Abhyasta precludes ordinary strong num in the masculine sample.
-- coverage: 7.1.79 | num_agreement | Both stem alternatives are preserved at a neuter strong abhyasta position.
-- coverage: 7.1.80 | num_agreement | The short and long a themes have the separate dual śī option, subject to theme class.
-- coverage: 7.1.81 | num_agreement | Śap and śyan remove the option in the modeled a-final dual śī environment.
-- connects: Panini.Indeclinables | Panini.Batch.B163 | num_agreement | Reconstruct the complete ordered list of śatṛ stems from retained endings, designation and optionality.
theorem num_agreement (base : B163.Stem) (theme : B163.Theme) (abhyasta neuter : Bool)
    (c : Row) (n : Number) :
    stems base theme abhyasta neuter c n =
      B163.satr base theme abhyasta neuter (ending c n) := by
  have hd : dualShii neuter c n = B163.shiiOrNadi neuter (ending c n) := by
    cases neuter <;> cases c <;> cases n <;> decide
  simp only [stems, strong_agreement, hd, B163.satr, ordinary_num]
  have disjoint := B163.strong_excludes_shii neuter (ending c n)
  generalize B163.strong neuter (ending c n) = strong at disjoint ⊢
  generalize B163.shiiOrNadi neuter (ending c n) = shii at disjoint ⊢
  generalize B163.endsInA base = a
  cases strong <;> cases shii <;> first
    | contradiction
    | cases a <;> cases abhyasta <;> cases neuter <;> first | rfl | cases theme <;> rfl

/-!
### Realization and an inverse test

For three supplied theme stages compare the neuter accusative with
the existing pac implementation. The stems here need no general sandhi
to display the attached vowel. We use unaccented forms before changes at
pause. In particular, the singular ending can now disappear at 7.1.23
even though it survived the earlier *avyaya* test.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
-/

inductive Sample where
  | dad | tuda | paca
  deriving DecidableEq

def Sample.base : Sample → B163.Stem
  | .dad => [.listed .d, .listed .a, .listed .d]
  | .tuda => [.listed .t, .listed .u, .listed .d, .listed .a]
  | .paca => [.listed .p, .listed .a, .listed .c, .listed .a]

def Sample.theme : Sample → B163.Theme
  | .dad => .other
  | .tuda => .sha
  | .paca => .shap

def number : Fruit.Number → Number
  | .singular => .singular | .dual => .dual | .plural => .plural

def realize (x : Sample) (n : Fruit.Number) : List Participles.Result :=
  let old := Integration.Direct.initial .acc n
  (stems x.base x.theme (decide (x = .dad)) true .acc (number n)).flatMap fun form =>
    let stem := Integration.Nasal.spell form.body
    (B160.rewriteSup .ordinary ⟨stem.data, .common, true⟩ old).filterMap fun a =>
      (Participles.audible? a).map fun tail => ⟨.satr, old, stem, a, stem ++ tail⟩

def words (x : Sample) (n : Fruit.Number) :=
  (realize x n).map Participles.Result.word

-- connects: Panini.Derivation.Participles | Panini.Indeclinables | pac_agreement | From paca the designation-based reconstruction agrees on every field with the existing verbal and nominal history.
theorem pac_agreement (n : Fruit.Number) :
    realize .paca n = Participles.inflect n .satr := by
  rw [Participles.satr_cells]
  cases n <;> decide

-- coverage: 7.1.23 | singular_contrast | Each participle retains am at the avyaya test, then loses it as a neuter consonant stem.
-- connects: Panini.Batch.B031 | Panini.Batch.B160 | singular_contrast | Separate two possible causes of a missing accusative singular ending.
theorem singular_contrast (x : Sample) :
    sup (participle x.base) (position .acc .singular) = [["am"]] ∧
    (realize x .singular).map Participles.Result.replacement = [.luk] ∧
    sup (governor .ktva) (position .acc .singular) = [[]] := by
  cases x <;> decide

-- coverage: 7.1.19 | two_words_iff | On this sample two forms with long ī identify the tuda dual. Short i identifies the dad plural.
-- connects: Panini.Batch.B163 | Panini.Batch.B160 | two_words_iff | Invert distinct spellings after optional num and the surviving substitute, across three neuter accusative paradigms.
theorem two_words_iff (x : Sample) (n : Fruit.Number) (w v : String) :
    words x n = [w, v] ↔
      (x = .dad ∧ n = .plural ∧ w = "dadati" ∧ v = "dadanti") ∨
      (x = .tuda ∧ n = .dual ∧ w = "tudatī" ∧ v = "tudantī") := by
  have cells : words x n = (match x, n with
    | .dad, .singular => ["dadat"]
    | .dad, .dual => ["dadatī"]
    | .dad, .plural => ["dadati", "dadanti"]
    | .tuda, .singular => ["tudat"]
    | .tuda, .dual => ["tudatī", "tudantī"]
    | .tuda, .plural => ["tudanti"]
    | .paca, .singular => ["pacat"]
    | .paca, .dual => ["pacantī"]
    | .paca, .plural => ["pacanti"]) := by
    cases x <;> cases n <;> decide
  rw [cells]
  cases x <;> cases n <;> simp [eq_comm]

end Panini.Derivation.IndeclinablePractice
