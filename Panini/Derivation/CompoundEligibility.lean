import Panini.Grammar.Compound
import Panini.Grammar.VowelJunction
import Panini.Batch.B132
import Panini.Batch.B187
import Panini.Batch.B192
import Panini.Batch.B200

/-!
# Which two words can form one unit?

Kāśikā ad 2.1.1–11, 14, with the examples of yathā, yāvat and prati
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.7.htm
The next link's header uses 1.4.89 and its Kāśikā text uses 1.4.90.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.89.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/

The input distinguishes token identity, direct semantic dependence
and nominal case. As in B018 this is a restricted witness of sāmarthya.
The reading is supplied. We do not infer a semantic relation from
adjacency, or a general compound permission from an accent grouping.
We treat the three prati constructions, selected uses of yathā, and
the equal-count analysis of yāvat. A free syntactic alternative under
the heading 2.1.11 is introduced only for 2.1.14 here. A paraphrase of
one of the earlier compounds does not itself introduce that alternative.
-/

namespace Panini.Derivation.CompoundEligibility

open Panini.Batch Panini.Grammar
open B018 (Word Dependencies Particle Sup Vacana)
open Compound (Pair)

inductive Use where
  | distribution
  | portion
  | facing (landmark : Bool)
  | withinLimit
  | likeness
  | citedYatha
  | count (available requested : Nat)
  deriving DecidableEq, Repr

def Use.particle : Use → Particle
  | .distribution | .portion | .facing _ => .prati
  | .withinLimit | .likeness | .citedYatha => .yatha
  | .count .. => .yavat

def Use.number : Use → Nat
  | .distribution => 6
  | .withinLimit | .likeness | .citedYatha => 7
  | .count .. => 8
  | .portion => 9
  | .facing _ => 14

/-- Only the explicit distribution and landmark readings ask the
karmapravacanīya analysis for a case. The nominal status of the
small-portion partner is required independently. -/
def governed (q : Pair) (ref : B017.Reference) : Bool :=
  (B017.analyses .prati (.reference ref) none).any fun
    | .kp (some k) => B018.nominalRow q.noun == some (Compound.caseRow k)
    | _ => false

-- coverage: 1.4.90 | governed_iff | For prati as a reference particle, the analysis yields the accusative requirement.
-- coverage: 2.3.8 | governed_iff | Check that requirement against an actual sup occurrence on the partner.
-- connects: Panini.Batch.B017 | Panini.Batch.B018 | governed_iff | The particle's case prediction and the nominal column decoder must agree.
theorem governed_iff (q : Pair) (ref : B017.Reference) :
    governed q ref = true ↔ ∃ i, q.noun.ending = .sup i ∧ B018.caseAt i = 1 := by
  have e : B017.analyses .prati (.reference ref) none = [.kp (some .accusative)] := by
    cases ref <;> decide
  simp only [governed, e, List.any_cons, List.any_nil, Bool.or_false]
  cases hx : q.noun.ending <;> simp [B018.nominalRow, B018.classify, hx, Compound.caseRow]

def proposed (q : Pair) (u : Use) : Option B018.Compound :=
  let via := B018.form q.graph u.particle q.particleToken q.particleSup q.noun
  match u with
  | .distribution => via .distribution
  | .portion => via .smallPortion
  | .withinLimit => via .withinLimit
  | .likeness => via .resemblance
  | .count a b => via (.correspondingCounts a b)
  | .citedYatha =>
    -- Kāśikā gives these two non-likeness examples. B018.propose reserves
    -- yathā for the within-limit test. Add only the cited examples.
    if q.noun.stem ∈ ["vṛddha","adhyāpaka"] then B018.underHeadings q.graph (q.particle .yatha) q.noun 7
    else none
  | .facing _ => B018.underHeadings q.graph (q.particle .prati) q.noun 14

def options (q : Pair) : Use → List B019.Form
  | .distribution => if governed q .distribution then [.joined .avyayibhava] else []
  | .facing landmark =>
    if governed q .landmark then B019.oriented .prati .facing landmark else []
  | _ => [.joined .avyayibhava]

inductive Plan where
  | compound (c : B018.Compound)
  | phrase (noun particle : Word)
  deriving DecidableEq, Repr

def plans (q : Pair) (u : Use) : List Plan :=
  (proposed q u).toList.flatMap fun c =>
    (options q u).filterMap fun
      | .joined .avyayibhava => some (.compound c)
      | .phrase => some (.phrase q.noun (q.particle u.particle))
      | _ => none

/-- The connection and subanta tests are invariant under the switch
from particle-first to particle-last. -/
def syntactic (q : Pair) : Bool :=
  decide (q.particleToken ≠ q.noun.token ∧
    ((q.particleToken,q.noun.token) ∈ q.graph ∨
     (q.noun.token,q.particleToken) ∈ q.graph)) && (B018.nominalRow q.noun).isSome

def semantic (q : Pair) : Use → Bool
  | .likeness => false
  | .citedYatha => decide (q.noun.stem ∈ ["vṛddha","adhyāpaka"])
  | .count a b => a == b
  | _ => true

def context (q : Pair) : Use → Bool
  | .distribution => B018.nominalRow q.noun == some 1
  | .facing landmark => landmark && B018.nominalRow q.noun == some 1
  | _ => true

def allowed (q : Pair) (u : Use) : Bool :=
  syntactic q && semantic q u && context q u

def ordered (q : Pair) (u : Use) : B018.Compound :=
  if u = .portion then ⟨q.noun, q.particle .prati, 9, .avyayibhava⟩
  else q.ordered u.particle u.number

theorem reversed_heading (q : Pair) :
    B018.underHeadings q.graph q.noun (q.particle .prati) 9 =
      if syntactic q then some (ordered q .portion) else none := by
  have hs : (B018.nominalRow (q.particle .prati)).isSome = true := rfl
  have he : q.noun.token = q.particleToken ↔ q.particleToken = q.noun.token := eq_comm
  simp [B018.underHeadings, hs, B018.linked, syntactic, ordered, Compound.Pair.particle,
    B018.particleWord, B018.nominalRow, B018.classify, he,
    or_comm, and_comm]

-- coverage: 2.1.3 | proposal_eq | Each successful route satisfies the common compound heading in its actual member order.
-- coverage: 2.1.4 | proposal_eq | Only a pair with a nominal partner and a retained nominal position on the particle passes the heading.
-- coverage: 2.1.5 | proposal_eq | Every successful construction in this selection receives the avyayībhāva subtype.
-- connects: Panini.Batch.B018 | Panini.Grammar.Compound | proposal_eq | Recover the proposed ordered pair on the forward and reversed routes, including failed semantic proposals.
theorem proposal_eq (q : Pair) (u : Use) :
    proposed q u =
      if syntactic q && semantic q u then some (ordered q u) else none := by
  have head (p : Particle) (n : Nat) (lo : 6 ≤ n) (hi : n ≤ 21) :
      B018.underHeadings q.graph (B018.particleWord p q.particleToken q.particleSup) q.noun n =
        if syntactic q then some (q.ordered p n) else none := Compound.heading q p n lo hi
  have n6 := head .prati 6 (by decide) (by decide)
  have n7 := head .yatha 7 (by decide) (by decide)
  have n8 := head .yavat 8 (by decide) (by decide)
  have n14 := head .prati 14 (by decide) (by decide)
  have n9 := reversed_heading q
  unfold Compound.Pair.particle at n9
  cases u with
  | count a b =>
    by_cases ha : a = b <;>
      simp [proposed, Use.particle, B018.form, B018.propose, ha, B018.License.members,
        B018.License.rule, n8, semantic, ordered, Use.number]
  | citedYatha =>
    by_cases h : q.noun.stem ∈ ["vṛddha","adhyāpaka"] <;>
      simp only [proposed, semantic, h, if_true, if_false, decide_true, decide_false] <;>
      simp [proposed, h, Compound.Pair.particle, n7, semantic, ordered, Use.particle, Use.number]
  | portion => simpa only [semantic, Bool.and_true] using n9
  | _ =>
    simp [proposed, Use.particle, B018.form, B018.propose, B018.broadSense,
      B018.License.members, B018.License.rule, Compound.Pair.particle, n6, n7, n14,
      ordered, Use.number, semantic]


private theorem options_eq (q : Pair) (u : Use) :
    options q u = if context q u then
      if u = .facing true then [.joined .avyayibhava,.phrase] else [.joined .avyayibhava]
      else [] := by
  have e (r : B017.Reference) :
      governed q r = (B018.nominalRow q.noun == some 1) := by
    have e : B017.analyses .prati (.reference r) none = [.kp (some .accusative)] := by
      cases r <;> decide
    simp [governed, e, Compound.caseRow]
  cases u with
  | facing b =>
    cases b <;> cases h : (B018.nominalRow q.noun == some 1) <;>
      simp only [options, e, context, h] <;> rfl
  | _ => simp only [options, e, context] <;> rfl

def openPart (q : Pair) : Plan := .phrase q.noun (q.particle .prati)

-- coverage: 2.1.6 | plans_eq | The distributive construction puts prati before a linked accusative partner.
-- coverage: 2.1.7 | plans_eq | Yathā retains the limit and two additional Kāśikā readings but excludes pure resemblance.
-- coverage: 2.1.8 | plans_eq | Yāvat requires equality of the two supplied counts in this delimiting use.
-- coverage: 2.1.9 | plans_eq | A small amount reverses the order and gives no phrase option under 2.1.11.
-- coverage: 2.1.11 | plans_eq | Only the later facing construction retains a free phrase among the selected readings.
-- coverage: 2.1.14 | plans_eq | With prati, directedness needs a landmark and a matching accusative for either construction.
-- connects: Panini.Batch.B018 | Panini.Batch.B019 | plans_eq | Extend the early prati analyses with the later oriented alternatives without transferring their optionality to the earlier rules.
theorem plans_eq (q : Pair) (u : Use) :
    plans q u = if allowed q u then
        Plan.compound (ordered q u) :: (if u = .facing true then [openPart q] else [])
      else [] := by
  rw [plans, proposal_eq, options_eq]
  unfold allowed
  cases (syntactic q && semantic q u) <;> cases context q u <;>
    by_cases h : u = .facing true <;> simp [h, openPart, Use.particle]

-- coverage: 2.1.1 | admission_iff | The token identifiers must be distinct with a direct edge in at least one direction.
-- coverage: 2.1.4 | admission_iff | The supplied sup on the particle alone never suffices.
theorem admission_iff (q : Pair) (u : Use) :
    plans q u ≠ [] ↔
      q.particleToken ≠ q.noun.token ∧
      ((q.particleToken,q.noun.token) ∈ q.graph ∨
       (q.noun.token,q.particleToken) ∈ q.graph) ∧
      (∃ j, q.noun.ending = .sup j) ∧ semantic q u = true ∧ context q u = true := by
  rw [plans_eq]
  simp [allowed, syntactic, B018.nominalRowExists, and_assoc]

theorem phrase_iff (q : Pair) (u : Use) (noun particle : Word) :
    .phrase noun particle ∈ plans q u ↔
      u = .facing true ∧ syntactic q = true ∧
      B018.nominalRow q.noun = some 1 ∧ noun = q.noun ∧ particle = q.particle .prati := by
  rw [plans_eq]
  by_cases hu : u = .facing true
  · subst u
    simp [allowed, semantic, context, openPart, and_assoc]
  · simp [hu]

/-- With an accusative in the same graph the two forward proposals
agree on word order but differ on alternatives. The third proposal
uses the same word identifiers in the opposite order. -/
-- connects: Panini.Batch.B017 | Panini.Batch.B019 | prati_triple | Keep the same accusative and compare distribution, the small portion and a landmark facing construction.
theorem prati_triple (q : Pair) (h : syntactic q = true)
    (hc : B018.nominalRow q.noun = some 1) :
    plans q .distribution = [.compound (q.ordered .prati 6)] ∧
    plans q .portion = [.compound ⟨q.noun,q.particle .prati,9,.avyayibhava⟩] ∧
    plans q (.facing true) = [.compound (q.ordered .prati 14),openPart q] ∧
    plans q (.facing false) = [] := by
  simp [plans_eq, allowed, h, semantic, context, hc, ordered, Use.number, Use.particle]

theorem yatha_extension (q : Pair) (h : syntactic q = true) (hs : q.noun.stem = "vṛddha") :
    B018.propose .yatha .distribution = none ∧
    plans q .citedYatha = [.compound (q.ordered .yatha 7)] ∧
    plans q .likeness = [] := by
  rw [plans_eq, plans_eq]
  simp only [allowed, h, semantic, context, hs]
  exact ⟨rfl,rfl,rfl⟩


/-!
## An accent domain that does not erase sup

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.198.htm
Take an addressed prathamā and immediately preceding genitive, with
nonempty lists of syllable accents. We compute the local vocative
accent before sentence-level lowering. The ending may have vanished.
If the pair is split the genitive keeps its input pattern.
-/

def asNumber : Vacana → B132.Number
  | .eka => .sg | .dvi => .du | .bahu => .pl

def address (g : Dependencies) (x y : Word) (n : Vacana) (visible : Bool)
    (left right : B132.Pattern) : B132.Pattern :=
  let reset := B132.nominal .other (.address (asNumber n) visible)
  match B018.domains g x y true .accent with
  | [[_,_]] => reset (left ++ right)
  | _ => left ++ reset right

private theorem peak_separates (xs ys : B132.Pattern) :
    xs ++ .udatta :: B132.lows ys.length ≠
      B132.lows (xs.length + (ys.length + 1)) := by
  intro h
  have e := congrArg (List.drop xs.length) h
  simp only [List.drop_left, B132.lows, List.drop_replicate, Nat.add_sub_cancel_left,
    List.replicate_succ] at e
  cases e

-- coverage: 2.1.2 | address_iff | On an addressed pair, a linked genitive shares the initial accent of the entire domain, but boundaries remain separate for a non-accent query.
-- coverage: 6.1.198 | address_iff | A single initial peak extends across the two nonempty syllable patterns exactly on the linked reading, even with an elided address ending.
-- connects: Panini.Batch.B018 | Panini.Batch.B132 | address_iff | Use the direct dependency to determine the span affected by the vocative accent reset.
theorem address_iff (g : Dependencies) (i j : Nat) (s t : String) (m n : Vacana)
    (visible : Bool) (a b : B132.Tone) (xs ys : B132.Pattern) :
    let x : Word := ⟨i,s,.sup (B018.selectSup 5 m)⟩
    let y : Word := ⟨j,t,.sup (B018.selectSup 0 n)⟩
    (address g x y n visible (a :: xs) (b :: ys) =
        .udatta :: B132.lows (xs.length + (ys.length + 1)) ↔ B018.linked g x y = true) ∧
    B018.domains g x y true .retroflexion = [[x],[y]] ∧
    B018.underHeadings g x y 2 = none := by
  intro x y
  have hx : B018.nominalRow x = some 5 := congrArg some (B018.nominalColumns 5 m).1
  have hy : B018.nominalRow y = some 0 := congrArg some (B018.nominalColumns 0 n).1
  cases h : B018.linked g x y <;>
    simp [address, B018.domains, hx, hy, h, B018.underHeadings,
      B132.vocative_resets, peak_separates]


/-!
## The internal pair and an outside accusative

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm

We assume ordinary internal sup-luk, no aluk exception, and an external
accusative singular. This last restriction avoids the sense-dependent
locative. B031's kind parameter is irrelevant in this position, as
proved below. No proximity or prosperity reading is ascribed to these
compounds. Assume further boundary changes leave the final sound intact.
-/

def outside := B018.selectSup 1 .eka

def action (s : String) : B031.Action :=
  if s.toList.getLast? = some 'a' then .replaceAm else .luk

-- coverage: 2.4.82 | external_eq | Non-a-final avyayībhāva loses the external accusative singular.
-- coverage: 2.4.83 | external_eq | Final short a leaves am visible in that slot for every B031 kind.
-- connects: Panini.Batch.B031 | Panini.Grammar.Compound | external_eq | The outside slot computed from the 21-way series eliminates the kind parameter.
theorem external_eq (s : String) (kind : B031.CompoundKind) :
    B031.external (.avyayibhava s kind) (Compound.asSup outside) = [action s] := by
  rw [outside, Compound.slot_agrees]
  change (if s.toList.getLast? = some 'a' then B031.aFinalCases kind .acc else [.luk]) = _
  unfold action
  split <;> rfl

/-- The arbitrary sample kind in this implementation is eliminated
before the characterization of all possible outcomes. -/
def applyPlan : Plan → List Compound.Outcome
  | .phrase noun p => [.phrase noun p]
  | .compound c => Compound.finish c .proximity outside

def derive (q : Pair) (u : Use) := (plans q u).flatMap applyPlan

def joined (c : B018.Compound) :=
  Compound.expose c [c.first.stem,c.second.stem] outside (action (Compound.stem c))

-- coverage: 2.4.71 | strip_eq | Both internal sup positions disappear regardless of the selected member order.
-- coverage: 1.1.41 | strip_eq | The inherited subtype supplies the indeclinable designation before the separate external action.
-- connects: Panini.Batch.B018 | Panini.Grammar.Compound | strip_eq | Produce exactly the two ordered stems, with both original nominal positions witnessed, even on the reversed portion path.
-- connects: Panini.Batch.B031 | Panini.Grammar.Compound | strip_eq | Both sample kind parameters agree after internal stripping and the accusative test.
theorem strip_eq (q : Pair) (u : Use) (h : syntactic q = true) (s : Compound.Sense) :
    let c := ordered q u
    Compound.prepare c = some [c.first.stem,c.second.stem] ∧
    Compound.finish c s outside = [joined c] := by
  intro c
  obtain ⟨i,hi⟩ := (B018.nominalRowExists q.noun).mp (Bool.and_eq_true_iff.mp h).2
  have parts : c.label = .avyayibhava ∧ (∃ j, c.first.ending = .sup j) ∧
      (∃ k, c.second.ending = .sup k) := by
    unfold c ordered
    split
    · exact ⟨rfl, ⟨i,hi⟩, ⟨q.particleSup,rfl⟩⟩
    · exact ⟨rfl, ⟨q.particleSup,rfl⟩, ⟨i,hi⟩⟩
  refine ⟨(Compound.prepare_iff _ _).mpr ⟨parts.1,parts.2.1,parts.2.2,rfl⟩, ?_⟩
  rw [Compound.finish_eq c s outside parts.1 parts.2.1 parts.2.2, Compound.actions, external_eq]
  rfl

-- connects: Panini.Batch.B019 | Panini.Grammar.Compound | derive_eq | Only the compound gets external case treatment, while the facing phrase keeps both original tokens.
theorem derive_eq (q : Pair) (u : Use) :
    derive q u = if allowed q u then
      joined (ordered q u) ::
        (if u = .facing true then [Compound.Outcome.phrase q.noun (q.particle .prati)] else [])
      else [] := by
  rw [derive, plans_eq]
  cases h : allowed q u
  · rfl
  have hs := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  by_cases he : u = .facing true <;>
    simp [he, applyPlan, openPart, (strip_eq q u hs .proximity).2,
      (strip_eq q (.facing true) hs .proximity).2]

-- connects: Panini.Batch.B018 | Panini.Batch.B031 | order_controls_case | For a final-a noun, the change of order alone changes the external action on the same two sup-bearing words.
theorem order_controls_case (q : Pair) (h : syntactic q = true)
    (hc : B018.nominalRow q.noun = some 1)
    (ha : q.noun.stem.toList.getLast? = some 'a') :
    (derive q .distribution).filterMap Compound.Outcome.action? = [.replaceAm] ∧
    (derive q .portion).filterMap Compound.Outcome.action? = [.luk] ∧
    (derive q (.facing true)).filterMap Compound.Outcome.action? = [.replaceAm] := by
  have hn : q.noun.stem.toList ≠ [] := by
    intro hnil
    rw [hnil] at ha
    contradiction
  simp [derive_eq, allowed, h, hc, semantic, context, joined, ordered, Use.particle,
    Compound.Pair.ordered, Compound.stem, Compound.expose, Compound.Outcome.action?,
    Compound.Pair.particle, B018.particleWord, B018.Particle.name, action, List.getLast?_append, hn, ha]
  cases hx : q.noun.stem.data with
  | nil => exact False.elim (hn hx)
  | cons x xs =>
    change q.noun.stem.data.getLast? = _ at ha
    rw [hx] at ha
    exact ha


/-!
## A small realization lexicon

We print only the listed contacts. A failure to print is independent
of the grammatical record returned by derive. We keep the common primary
vowel operation only, without hiatus. For the shared a and m boundary
both B128 gender settings yield the same answer. They do not designate
the compound's gender. In the free phrase example we take masculine
agni, accusative singular. Spaces preserve the word division even
after the two alternatives for the nasal at this junction.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
https://avg-sanskrit.org/sutras/8-3-23.html
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

open Panini.Integration

def meet (pre : String) (v : B127.V) (rest : String) :=
  (VowelJunction.primary .word v .a).map fun result => result.surface pre rest

/-- The last t is a pada-final stop. Only this sound is passed through
the SLP1 voicing map. The IAST flanks are copied verbatim. -/
def tBeforeA (pre rest : String) :=
  String.mk (B187.wordVoice {padaEnd := true} ⟨pre.toList,'t','a' :: rest.toList⟩).sounds

-- coverage: 8.2.39 | voiced_boundary | The final t in the yāvat example gives d before the following short a.
theorem voiced_boundary (pre rest : String) :
    tBeforeA pre rest = pre ++ "da" ++ rest := by
  apply String.ext
  simp [tBeforeA, B187.wordVoice, B187.Joint.sounds]
  rfl

def contact : List String → List String
  | ["prati","artha"] => meet "prat" .i "rtha"
  | ["prati","agni"] => meet "prat" .i "gni"
  | ["yathā","adhyāpaka"] => meet "yath" .aa "dhyāpaka"
  | ["yāvat","amatra"] => [tBeforeA "yāva" "matra"]
  | ["yathā",w] => if w ∈ ["vṛddha","śakti"] then ["yathā" ++ w] else []
  | [w,"prati"] => if w ∈ ["śāka","sūpa"] then [w ++ "prati"] else []
  | _ => []

def attachAm (g : B128.Gender) (w : String) :=
  if w.toList.getLast? = some 'a' then
    FirstVowel.amForms (String.mk w.toList.dropLast) .a .short g
  else []

-- coverage: 6.1.107 | one_am | At every short-a boundary in this fragment the substituted am contributes only m.
-- connects: Panini.Batch.B128 | Panini.Integration.FirstVowel | one_am | Apply the ordinary am operation to the last vowel, retaining an arbitrary IAST prefix.
theorem one_am (pre : String) (g : B128.Gender) :
    attachAm g (pre ++ "a") = [pre ++ "am"] := by
  simp [attachAm, FirstVowel.amForms,
    B128.am_keeps_quantity .a (by decide) .short g]
  rfl

def nasal : List String :=
  (B192.nasals B192.ordinary
    [.vowel .a,.stop .velar .voiced,.nasal .dental,.vowel .i]
    .labial (.stop .labial .tenuis) [.r,.vowel .a,.stop .dental .tenuis,.vowel .i]).flatMap fun
      | .anusvara => (B200.parasavarna .anusvara .p true).filterMap fun
        | .anusvara => some "ṃ"
        | .bare .m => some "m"
        | _ => none
      | _ => []

def phraseText (w p : Word) : List String :=
  if w.stem = "agni" ∧ w.ending = .sup outside ∧ p.stem = "prati" then
    (FirstVowel.amForms "agn" .i .short .masc).flatMap fun original =>
      if original.toList.getLast? = some 'm' then
        nasal.map fun n => String.mk original.toList.dropLast ++ n ++ " " ++ p.stem
      else []
  else []

def spell : Compound.Outcome → List String
  | .joined _ parts .luk [] => contact parts
  | .joined _ parts .replaceAm ["am"] => (contact parts).flatMap (attachAm .masc)
  | .phrase w p => phraseText w p
  | _ => []

def texts (q : Pair) (u : Use) := (derive q u).flatMap spell

theorem text_equation (q : Pair) (u : Use) :
    texts q u = if allowed q u then
      spell (joined (ordered q u)) ++
        (if u = .facing true then phraseText q.noun (q.particle .prati) else [])
      else [] := by
  rw [texts, derive_eq]
  cases allowed q u <;> by_cases h : u = .facing true <;> simp [h, spell]

def sample (g : Dependencies) (s : String) (i : Sup := outside) : Pair :=
  ⟨g,1,B018.selectSup 0 .eka,⟨2,s,.sup i⟩⟩

-- coverage: 6.1.77 | agni_paths | The compound path gives y at the i-a boundary, independently of the free phrase nasal.
-- coverage: 8.3.23 | agni_paths | In the free phrase, m of agnim precedes p and becomes anusvāra.
-- coverage: 8.4.59 | agni_paths | Both the anusvāra and the labial homorganic variant survive in the free phrase.
-- connects: Panini.Batch.B019 | Panini.Grammar.VowelJunction | agni_paths | The licensed compound alone uses the internal prati-agni glide junction.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | agni_paths | The optional phrase permits two local nasal outcomes after ordinary accusative formation.
theorem agni_paths (g : Dependencies) (landmark : Bool) :
    texts (sample g "agni") (.facing landmark) =
      if ((1,2) ∈ g ∨ (2,1) ∈ g) ∧ landmark then
        ["pratyagni","agniṃ prati","agnim prati"] else [] := by
  rw [text_equation]
  have eq : allowed (sample g "agni") (.facing landmark) = true ↔
      ((1,2) ∈ g ∨ (2,1) ∈ g) ∧ landmark = true := by
    simp [allowed, syntactic, semantic, context, sample, outside, B018.nominalRowSup,
      (B018.nominalColumns 1 .eka).1]
  simp only [eq]
  cases landmark
  · simp
  · split <;> rfl

-- coverage: 2.1.8 | count_text | On the amatra example, exactly matched counts and an actual dependency yield yāvadamatram.
-- connects: Panini.Batch.B018 | Panini.Batch.B187 | count_text | The two-count restriction licenses the dental voicing step, with am supplied after the second member.
theorem count_text (g : Dependencies) (a b : Nat) :
    texts (sample g "amatra") (.count a b) =
      if ((1,2) ∈ g ∨ (2,1) ∈ g) ∧ a = b then ["yāvadamatram"] else [] := by
  rw [text_equation]
  have eq : allowed (sample g "amatra") (.count a b) = true ↔
      ((1,2) ∈ g ∨ (2,1) ∈ g) ∧ a = b := by
    simp [allowed, syntactic, semantic, context, sample, B018.nominalRowSup]
  simp only [eq]
  split <;> rfl

-- coverage: 6.1.101 | yatha_examples | The ā plus initial short a contact in yathādhyāpakam gives one long ā.
-- connects: Panini.Batch.B018 | Panini.Grammar.VowelJunction | yatha_examples | Contrast the admitted vowel contact with blocked resemblance on the same tokens.
theorem yatha_examples :
    texts (sample [(1,2)] "adhyāpaka") .citedYatha = ["yathādhyāpakam"] ∧
    texts (sample [(1,2)] "adhyāpaka") .likeness = [] ∧
    texts (sample [(2,1)] "vṛddha") .citedYatha = ["yathāvṛddham"] ∧
    texts (sample [(1,2)] "śakti") .withinLimit = ["yathāśakti"] := by decide

theorem prati_examples :
    texts (sample [(1,2)] "artha") .distribution = ["pratyartham"] ∧
    texts (sample [(1,2)] "artha" (B018.selectSup 5 .eka)) .distribution = [] ∧
    texts (sample [] "śāka") .portion = [] ∧
    texts (sample [(1,2)] "śāka") .portion = ["śākaprati"] ∧
    texts (sample [(2,1)] "sūpa") .portion = ["sūpaprati"] := by decide

end Panini.Derivation.CompoundEligibility
