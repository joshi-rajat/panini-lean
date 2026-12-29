import Panini.Batch.B030
import Panini.Batch.B032
import Panini.Batch.B033
import Panini.Batch.B034
import Panini.Batch.B124
import Panini.Batch.B125
import Panini.Batch.B172

/-!
# Which root remains visible before ṇi, san and caṅ?

The three lexical readings here are adhi + iṅ ‘study’, hve ‘call’ and
śvi ‘swell’. The preverb of iṅ is external throughout. We contrast
direct desideration, causation, desideration of causation, and the
ordinary agentive causative aorist. In the nested desire the agent of
the desired action is the causer. No identity with the causee is assumed.

B032 restricts its examples to simple roots. We apply its 3.1.7 test
once to a causative too, using the dhātu designation of 3.1.32 and the
explicit ṇi-san examples in the Kāśikā. We do not iterate san. The cli
request tests a supplied third-person slot as in B034. It presupposes
independent eligibility of the ending and asserts nothing about other
ways to express a non-agentive aorist.

Output strings in SLP1 represent the selected root material, including
the indicated p or y augment. They precede subsequent grades, doubling,
deletion of ṇi, iṭ, inflection and sandhi. Suffixes remain a separate
record of the intended formation. No finished verb is claimed.

Kāśikāvṛtti on the formation and ordering conditions
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.32.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.37.htm
-/

namespace Panini.Derivation.DerivationalBase

open Batch

inductive Root where
  | study | call | swell
  deriving DecidableEq, Repr

def Root.stem : Root → String
  | .study => "i"
  | .call => "hve"
  | .swell => "Svi"

inductive Request where
  | cause
  | wish (caused : Bool) (role : B032.Role) (wisher agent : Nat)
  | cli (tense : B034.Lakara) (role : B034.Role) (ending : B034.Ending)

def Request.caused : Request → Bool
  | .wish b _ _ _ => b
  | _ => true

inductive Plan where
  | ni | san | niSan | niCang (ending : B034.Ending)
  deriving DecidableEq, Repr

/-- Only the selected san outcome advances to root replacement.
`none` records declining the desiderative construction. -/
def wish (caused : Bool) (r : B032.Role) (a b : Nat) : List (Option Plan) :=
  (B032.choose .root r (.wish a b)).filterMap fun
    | none => some none
    | some .san => some (some (if caused then .niSan else .san))
    | _ => none

def aorist (l : B034.Lakara) (r : B034.Role) (e : B034.Ending) : List (Option Plan) :=
  if B034.cangMode (.ni .other) .ordinary r = .obligatory then
    (B034.derive (.ni .other) .ordinary l e).filterMap fun f =>
      if f.infixSlot = .cang then some (some (.niCang f.ending)) else none
  else []

/-- Read the actual derived node, without inferring ṇi from a final i. -/
def continueWith (x : B033.Stem) (q : Request) : List (Option Plan) :=
  if B033.isDhatu x then
    match x, q with
    | .bare _, .wish false r a b => wish false r a b
    | .add _ (.sanadi .Ric), .wish true r a b => wish true r a b
    | .add _ (.sanadi .Ric), .cause => [some .ni]
    | .add _ (.sanadi .Ric), .cli l r e => aorist l r e
    | _, _ => []
  else []

def attempts (b : B033.Base) (q : Request) :=
  let xs := if q.caused then B033.derive b .cause .ardhadhatuka else [.bare b]
  xs.flatMap fun x => continueWith x q

-- coverage: 3.1.26 | cause_eq | The verbal causative supplies ṇi while the same text analysed as a noun cannot start this route
theorem cause_eq (s : String) :
    attempts (.verb s) .cause = [some .ni] ∧ attempts (.noun s) .cause = [] := by
  simp [attempts, Request.caused, (B033.causative_nic s .ardhadhatuka).1,
    (B033.causative_nic s .ardhadhatuka).2, continueWith, B033.extended, B033.isDhatu]

-- coverage: 3.1.7 | wish_eq | Direct and causative desideration require an object and the same agent, and allow declining san
-- coverage: 3.1.32 | wish_eq | A selected ṇic stem passes the dhātu check for a subsequent desiderative construction
-- connects: Panini.Batch.B032 | Panini.Batch.B033 | wish_eq | The status of a derived verbal stem supplies the root input to the optional san selection
theorem wish_eq (s : String) (c : Bool) (r : B032.Role) (a b : Nat) :
    attempts (.verb s) (.wish c r a b) =
      if r = .object ∧ a = b then [none, some (if c then .niSan else .san)] else [none] := by
  by_cases h : r = .object ∧ a = b <;> cases c <;>
    simp [attempts, Request.caused, (B033.causative_nic s .ardhadhatuka).1,
      continueWith, B033.extended, B033.isDhatu, wish, B032.choose, h, B032.optional]

-- coverage: 3.1.43 | cli_eq | The tested causative cli route requires luṅ and preserves the chosen third-person ending
-- coverage: 3.1.48 | cli_eq | Only ordinary agentive luṅ produces ṇi-caṅ through the causative route in this fragment
-- connects: Panini.Batch.B033 | Panini.Batch.B034 | cli_eq | Feed the ṇic node to the insertion and caṅ replacement stages
theorem cli_eq (s : String) (l : B034.Lakara) (r : B034.Role) (e : B034.Ending) :
    attempts (.verb s) (.cli l r e) =
      if l = .lung ∧ r = .agent then [some (.niCang e)] else [] := by
  simp only [attempts, Request.caused, if_true, (B033.causative_nic s .ardhadhatuka).1]
  cases l <;> cases r <;> rfl

theorem no_noun (s : String) (q : Request) : attempts (.noun s) q = [] := by
  cases q with
  | wish c r a b =>
    cases c <;> simp [attempts, Request.caused, (B033.causative_nic s .ardhadhatuka).2,
      continueWith, B033.isDhatu]
  | _ => simp [attempts, Request.caused, (B033.causative_nic s .ardhadhatuka).2]

/-- The selected single derivative, omitting a possible decision to decline. -/
def licensed : Request → Option Plan
  | .cause => some .ni
  | .wish c r a b =>
    if r = .object ∧ a = b then some (if c then .niSan else .san) else none
  | .cli l r e => if l = .lung ∧ r = .agent then some (.niCang e) else none

theorem plans_eq (s : String) (q : Request) :
    (attempts (.verb s) q).filterMap id = (licensed q).toList := by
  cases q with
  | cause => rw [(cause_eq s).1]; rfl
  | wish c r a b => rw [wish_eq, licensed]; split <;> rfl
  | cli l r e => rw [cli_eq, licensed]; split <;> rfl

/-! ## Share the same suffix order between the two substitution systems

`barrier` is a nontrigger represented by a sārvadhātuka in B030 and
`other` in B124. Arbitrary tails test locality of the rules. The only
chains we license as actual derivations are the four sorts in Plan.
-/

inductive Link where
  | ni | san | cang | barrier
  deriving DecidableEq, Repr

def Link.following : Link → B030.Following
  | .ni => .ardha .ni
  | .san => .ardha .san
  | .cang => .ardha .cang
  | .barrier => .sarva

def Link.affix : Link → B124.Affix
  | .ni => .ni
  | .san => .san
  | .cang => .cang
  | .barrier => .other

def Plan.chain : Plan → Link × List Link
  | .ni => (.ni, [])
  | .san => (.san, [])
  | .niSan => (.ni, [.san])
  | .niCang _ => (.ni, [.cang])

/-- Retain markers on iṅ and gāṅ until the next stage. B030 preserves
the external adhi. It is never part of the root string passed to B125. -/
def selected (r : Root) (first : Link) (tail : List Link) : List String :=
  match r with
  | .study =>
    let v : B030.Verb := ⟨["adhi"], .iNg, first.following :: tail.map Link.following⟩
    ((B030.rewriteVerb v).getD []).filterMap fun x =>
      match x.root with
      | .gam => some "gam"
      | .gANg => some "gāṅ"
      | .iNg => some "iṅ"
      | _ => none
  | .call => [B124.hve first.affix (tail.map Link.affix)]
  | .swell => B124.shvi first.affix (tail.map Link.affix)

def adjacent (xs : List Link) : Bool :=
  match xs with
  | .san :: _ | .cang :: _ => true
  | _ => false

def withOuter : Root → List String
  | .study => ["gāṅ", "iṅ"]
  | .call => ["hu"]
  | .swell => ["śvi", "śu"]

def unchanged : Root → String
  | .study => "iṅ"
  | .call => "hve"
  | .swell => "śvi"

-- coverage: 2.4.51 | after_ni | Only immediately adjacent san or caṅ enables marked gāṅ alongside iṅ
-- coverage: 6.1.31 | after_ni | In the same environments śvi gains the additional śu alternative
-- coverage: 6.1.32 | after_ni | In contrast to śvi, hve obligatorily gives hu in both environments
-- connects: Panini.Batch.B030 | Panini.Batch.B124 | after_ni | One immediate-successor test predicts all three distinct substitution lists for arbitrary tails
theorem after_ni (r : Root) (xs : List Link) :
    selected r .ni xs = if adjacent xs then withOuter r else [unchanged r] := by
  cases xs with
  | nil => cases r <;> rfl
  | cons x xs => cases x <;> cases r <;> rfl

-- coverage: 2.4.48 | direct_san | The direct san formation of iṅ selects gam instead of either causative base
-- coverage: 6.1.33 | direct_san | Direct san requires hu for hve before reduplication
theorem direct_san (xs : List Link) :
    selected .study .san xs = ["gam"] ∧ selected .call .san xs = ["hu"] ∧
    selected .swell .san xs = ["śvi"] := ⟨rfl, rfl, rfl⟩

theorem adjacency_iff (r : Root) (xs : List Link) :
    selected r .ni xs ≠ [unchanged r] ↔
      xs.head? = some .san ∨ xs.head? = some .cang := by
  rw [after_ni]
  have ne : withOuter r ≠ [unchanged r] := by cases r <;> decide
  cases xs with
  | nil => simp [adjacent]
  | cons x xs => cases x <;> simp [adjacent, ne]

theorem intervention (r : Root) (x : Link) (xs : List Link)
    (h : x = .san ∨ x = .cang) :
    selected r .ni (x :: xs) ≠ selected r .ni (.barrier :: x :: xs) := by
  rw [after_ni r (.barrier :: _), if_neg (by simp [adjacent])]
  apply (adjacency_iff r _).mpr
  simpa using h

/-! ## Root material entering the remainder of the derivation

The ec test uses the actual hve stem only on the retained branch.
In particular hu does not receive the y augment of hvā. For study,
ā from iṅ and the ā of substituted gāṅ both feed puk. These are the
only ā-final inputs besides hvā. Non-ā branches pass through unchanged
at this stage. The transcription covers just the spellings above.
-/

private def slp (s : String) : String :=
  String.mk (s.toList.map fun c =>
    match c with | 'ā' => 'A' | 'ś' => 'S' | _ => c)

private def beforeNi : String → List String
  | "iṅ" => B125.forms .ing .nic {preverb := "adhi"}
  | "gāṅ" => ["gā"]
  | "hve" =>
    let x : B125.Stem := ⟨"hv", "e", ""⟩
    ((B125.lexicalA x .nic).apply x x.longA).map B125.Stem.spell
  | w => [w]

private def augment (s : String) : List String :=
  let w := slp s
  if w.toList.getLast? = some 'A' then B172.forms w .Ric else [w]

def causativeBases (r : Root) (xs : List Link) : List String :=
  ((selected r .ni xs).flatMap beforeNi).flatMap augment

def bases (r : Root) (p : Plan) : List String :=
  let (a, xs) := p.chain
  if a = .ni then causativeBases r xs else (selected r a xs).map slp

def derive (r : Root) (q : Request) : List (Plan × String) :=
  ((attempts (.verb r.stem) q).filterMap id).flatMap fun p =>
    (bases r p).map fun w => (p, w)

-- coverage: 6.1.48 | study_bases | Retained iṅ becomes ā before ṇic even when a gāṅ alternative exists
-- coverage: 7.3.36 | study_bases | Puk joins both resulting ā-final bases and preserves the distinction between them
-- connects: Panini.Batch.B030 | Panini.Batch.B125 | study_bases | Root selection decides whether the original iṅ is present for its special ā treatment
-- connects: Panini.Batch.B125 | Panini.Batch.B172 | study_bases | The mandatory ā replacement of iṅ creates an input for p augmentation
theorem study_bases (xs : List Link) :
    causativeBases .study xs = if adjacent xs then ["gAp", "Ap"] else ["Ap"] := by
  rw [causativeBases, after_ni]
  cases adjacent xs <;> rfl

-- coverage: 6.1.45 | call_bases | The retained ec-final hve branch supplies hvā before ṇic
-- coverage: 7.3.37 | call_bases | Hvā gains y before ṇic while an earlier change to hu removes that opportunity
-- connects: Panini.Batch.B124 | Panini.Batch.B172 | call_bases | Saṃprasāraṇa before san or caṅ blocks the y augmentation of the simple causative
theorem call_bases (xs : List Link) :
    causativeBases .call xs = if adjacent xs then ["hu"] else ["hvAy"] := by
  rw [causativeBases, after_ni]
  cases adjacent xs <;> rfl

/-! ## How much can be recovered from the alternatives?

For this inventory the complete ordered list for study distinguishes
the three environments below. A single observed form need not distinguish
even those. Neither the nested suffix nor the aorist ending can be
recovered from these lists alone.
-/

inductive Environment where
  | directSan | simpleNi | extendedNi
  deriving DecidableEq, Repr

def Plan.environment : Plan → Environment
  | .san => .directSan
  | .ni => .simpleNi
  | .niSan | .niCang _ => .extendedNi

def inventory : Root → Environment → List String
  | .study, .directSan => ["gam"]
  | .study, .simpleNi => ["Ap"]
  | .study, .extendedNi => ["gAp", "Ap"]
  | .call, .directSan | .call, .extendedNi => ["hu"]
  | .call, .simpleNi => ["hvAy"]
  | .swell, .directSan | .swell, .simpleNi => ["Svi"]
  | .swell, .extendedNi => ["Svi", "Su"]

theorem bases_eq (r : Root) (p : Plan) :
    bases r p = inventory r p.environment := by
  cases p <;> cases r <;> rfl

-- connects: Panini.Batch.B032 | Panini.Batch.B124 | derive_eq | A licensed desiderative changes the input of the vocalization rule while declining it supplies no derived word
-- connects: Panini.Batch.B034 | Panini.Batch.B030 | derive_eq | An agentive causative cli request licenses caṅ and thus makes the optional study substitution available
theorem derive_eq (r : Root) (q : Request) :
    derive r q =
      match licensed q with
      | none => []
      | some p => (inventory r p.environment).map fun w => (p, w) := by
  rw [derive, plans_eq]
  cases licensed q <;> simp [bases_eq]

/-- An inverse with all the information retained, including which
third-person ending was supplied if the request was for an aorist. -/
theorem member_iff (r : Root) (q : Request) (p : Plan) (s : String) :
    (p, s) ∈ derive r q ↔ licensed q = some p ∧ s ∈ inventory r p.environment := by
  rw [derive_eq]
  cases licensed q with
  | none => simp
  | some a =>
    by_cases h : a = p
    · simp [h]
    · simp [h]

theorem nonempty_iff (r : Root) (q : Request) :
    derive r q ≠ [] ↔ licensed q ≠ none := by
  rw [derive_eq]
  cases licensed q with
  | none => simp
  | some p =>
    have h : inventory r p.environment ≠ [] := by
      cases p.environment <;> cases r <;> decide
    simp [h]

/-- An ordinary causative and a nested one cannot be told apart from
Ap alone. The extra gAp in the entire list makes the difference. -/
theorem observation_iff (p t : Plan) :
    (∀ r, bases r p = bases r t) ↔ p.environment = t.environment := by
  constructor
  · intro h
    have hs := h .study
    rw [bases_eq, bases_eq] at hs
    revert hs
    cases p.environment <;> cases t.environment <;> decide
  · intro he r
    rw [bases_eq, bases_eq, he]

-- coverage: 2.4.51 | nested_iff | The extra gAp reading after puk identifies precisely an accepted causative desire or agentive causative aorist
-- coverage: 6.1.31 | nested_iff | The optional śu base in the same two requests agrees exactly with the gAp test
theorem nested_iff (q : Request) :
    ("gAp" ∈ (derive .study q).map Prod.snd ↔
      "Su" ∈ (derive .swell q).map Prod.snd) ∧
    ("Su" ∈ (derive .swell q).map Prod.snd ↔
      ∃ p, licensed q = some p ∧ p.environment = .extendedNi) := by
  rw [derive_eq, derive_eq]
  cases licensed q with
  | none => simp
  | some p =>
    simp only [Option.some.injEq, exists_eq_left']
    cases p.environment <;> simp [inventory]

/-- After forgetting the record of the suffixes, the two licensed
requests agree in every base. Their complete records are disjoint. -/
-- connects: Panini.Batch.B032 | Panini.Batch.B034 | distinct_routes | Accepted san and agentive luṅ reach different suffixes even when their projection onto root material agrees
theorem distinct_routes (r : Root) (a : Nat) (e : B034.Ending) :
    let desire := derive r (.wish true .object a a)
    let past := derive r (.cli .lung .agent e)
    desire ≠ [] ∧ (desire.map Prod.snd = past.map Prod.snd) ∧
      ∀ z ∈ desire, z ∉ past := by
  dsimp only
  refine ⟨(nonempty_iff _ _).mpr (by simp [licensed]), ?_, ?_⟩
  · simp [derive_eq, licensed, Plan.environment, Function.comp_def]
  · rintro ⟨p, w⟩ h k
    have hw := ((member_iff _ _ _ _).mp h).1
    have hk := ((member_iff _ _ _ _).mp k).1
    have clash := hw.trans hk.symm
    simp [licensed] at clash

example :
    derive .study (.wish false .object 8 8) = [(.san, "gam")] ∧
    derive .study (.wish true .object 8 8) = [(.niSan, "gAp"), (.niSan, "Ap")] ∧
    derive .study (.wish true .object 8 9) = [] ∧
    derive .study (.wish true .instrument 8 8) = [] := by decide

example :
    derive .call .cause = [(.ni, "hvAy")] ∧
    derive .call (.cli .lung .agent .tip) = [(.niCang .tip, "hu")] ∧
    derive .swell (.cli .lung .agent .tip) = [(.niCang .tip, "Svi"), (.niCang .tip, "Su")] ∧
    derive .swell (.cli .lung .object .tip) = [] ∧
    derive .call (.cli .lat .agent .tip) = [] := by decide

end Panini.Derivation.DerivationalBase
