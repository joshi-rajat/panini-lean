import Panini.Batch.B002
import Panini.Batch.B005
import Panini.Batch.B008
import Panini.Batch.B027
import Panini.Batch.B032
import Panini.Batch.B033
import Panini.Batch.B047
import Panini.Batch.B048
import Panini.Batch.B151
import Panini.Batch.B153
import Panini.Batch.B164
import Panini.Batch.B175
import Panini.Batch.B178
import Panini.Batch.B180
import Panini.Batch.B189
import Panini.Batch.B194
import Panini.Batch.B198
import Panini.Derivation.AgentNoun
import Panini.Derivation.ZeroNouns
import Panini.Grammar.Phonemes

/-!
# From the object of a wish to an agent stem

Two different predicates matter. An action desired by its own agent
can receive san in 3.1.7. Deriving a u-stem from that result requires
a present habitual, characteristic or proficient agent in 3.2.168.
For a nominal object the comparable kyac route to u requires Vedic
usage. The register restriction does not continue after 3.2.171.

We return unaccented stems in IAST, with SLP1 for individual internal
operations. No nominative, pause or accent rule is implicit in the
returned words. Tests of alternative kṛts concern only the explicit
families below, without automatic fallback or other senses. A Vedic
query includes rules available in both registers, not a claim that
every possible token is cited in a Vedic text.

Kāśikā on the source of san and on the two readings of san, including
the examples of kṛ and hṛ, and the separate use of prefixed śaṃs.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.168.htm
https://www.sanskritdictionary.com/panini/3-2-169
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.170.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.171.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.4.35.htm
-/

namespace Panini.Derivation.Desiderative

open Batch Grammar
open B048 (Context characteristicAgent)
open AgentNoun (middle reference)

inductive Action where
  | kr | hr
  deriving DecidableEq, Repr

def Action.onset : Action → Sound
  | .kr => .k | .hr => .h

def Action.root (r : Action) : String := String.mk [B175.code r.onset, 'f']

/-! ### Verbal input

The roots are aniṭ before san here. Supply the palatal onset of the
copy and use the actual root's ṛ for the reduplicative vowel. Length
and sibilant calculations are confined to their local windows. The
input accent to the length operation is immaterial to this spelling.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

def copies (r : Action) : List String :=
  let onset := if r = .kr then "c" else "j"
  let following := if r = .kr then B180.C.other else .h
  (B180.sanStage .san (B180.reduced onset .r) (.single following) .ii).map B180.Copy.text

def mark (r : Action) (sound : Sound) : B175.ItMark :=
  if B005.san ⟨[r.onset], .«ṛ», []⟩ sound = .kit then .kit else .free

def host (r : Action) (it : Bool) : String :=
  let sound := if it then Sound.i else .s
  String.mk (B175.regular r.root.data .simple
    {kind := .ardha, first := B175.code sound, mark := mark r sound})

def ir (r : Action) : List (List Char) :=
  (B151.verb (.san false) (host r false)).map (B164.longR .root ·.data)

-- coverage: 1.2.9 | open_roots | On kṛ and hṛ, s-initial san prevents guṇa while the i-initial local control does not.
-- coverage: 6.4.16 | open_roots | Direct san lengthens the protected final ṛ of the two roots.
-- coverage: 7.1.100 | open_roots | Ṝ derived by lengthening becomes ir after either of the two nonlabials.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | open_roots | Compute the effective marker before testing guṇa in the same root and onset environment.
-- connects: Panini.Batch.B151 | Panini.Batch.B164 | open_roots | A newly produced long ṝ, absent in the lexical root, supplies the input to ir.
theorem open_roots (r : Action) :
    host r false = r.root ∧ host r true = String.mk [B175.code r.onset,'a','r'] ∧
    B151.verb (.san false) (host r false) = [String.mk [B175.code r.onset,'F']] ∧
    ir r = [[B175.code r.onset,'i','r']] := by
  cases r <;> decide +kernel

/-- The overt s left from san is still followed by a vowel in either
derivation. In the u derivative the final short a has already gone. -/
def next (u : Bool) : List Char :=
  if u then B153.loseA ['s','a'] ++ ['u'] else ['s','a']

def finish (hostChars : List Char) (u : Bool) : Option String := do
  let [c, 'i', 'r'] := hostChars | none
  let x ← Phonemes.readSound? c
  let ['s', vowel] := next u | none
  let tail ← Phonemes.readSound? vowel
  let [.c initial, .v .i .long _, .c glide, .c .s, .v z .short _] :=
    B189.lengthen B189.withinRootWord [.c x] (B189.shortV .i)
      [.c .r] [.c .s, B189.shortV tail] | none
  let [.sound liquid, .sound sibilant, .sound last] :=
    B194.inflect .affix [.sound glide] [.sound z] | none
  Phonemes.slpToIAST? (String.mk [B175.code initial, 'I', B175.code liquid,
    B175.code sibilant, B175.code last])

def verbal (r : Action) (u : Bool) : List String :=
  (copies r).flatMap fun syllable =>
    ((ir r).filterMap (finish · u)).map (syllable ++ ·)

def Action.radical : Action → String
  | .kr => "cikīrṣ" | .hr => "jihīrṣ"

-- coverage: 7.4.79 | verbal_forms | In both san copies the reduced vowel a gives i.
-- coverage: 8.2.77 | verbal_forms | Root-internal ir gives īr before the s of san.
-- coverage: 8.3.59 | verbal_forms | The r triggers ṣ for the affixal s in both nonfinal environments.
-- connects: Panini.Batch.B180 | Panini.Batch.B189 | verbal_forms | The reduced copy has i and the derived root has ī in the same result.
-- connects: Panini.Batch.B153 | Panini.Batch.B194 | verbal_forms | After removal of the last a before u the sibilant is still nonfinal.
theorem verbal_forms (r : Action) :
    verbal r false = [r.radical ++ "a"] ∧ verbal r true = [r.radical ++ "u"] := by
  cases r <;> decide +kernel

def primary (v : Bool) : B047.Context := {vedic := v}

theorem shared_gate (c : Context) (v : Bool) (b : B047.Base) (k : B047.Krt) :
    B047.derive (middle c v) b k =
      if characteristicAgent c then B047.derive (primary v) b k else none := by
  obtain ⟨t,r,p⟩ := c
  cases t <;> cases r <;> cases p <;> rfl

-- coverage: 6.4.48 | san_contact | For every a-final analysed san base the B047 clipping operation agrees with dropping short a immediately before u.
-- connects: Panini.Batch.B047 | Panini.Batch.B153 | san_contact | Present agent licensing supplies the suffix that deletes final a. The entire preceding string is preserved.
theorem san_contact (c : Context) (v : Bool) (x : String) :
    B047.derive (middle c v) (B047.secondary .san (x ++ "a")) .u =
      if characteristicAgent c then
        some (String.mk (B153.loseA (x.data ++ ['a'])) ++ "u") else none := by
  rw [shared_gate]
  have hx : B047.ends (x ++ "a") "a" = true := by
    simp [B047.ends, String.data_append]
  rw [primary, B047.sanU _ _ hx]
  simp [B047.clip, B153.loseA, String.data_append]


/-! ### One base across the two suffix lists

The bridge to the later list deliberately excludes san, the three
kya branches and special senses. It projects primary stems and yaṅ
only, the two stages distinguished by B048. Thus a lexical test for
the simple verb cannot see through a secondary suffix.

For najiṅ the intervening i of the citation supplies pronunciation
only. The ṅ suppresses guṇa and n is subject to ṇatva. For bhī the
initial k of both suffixes also suppresses guṇa. The kvip calculation
stops before final consonant alternations, e.g. yuj rather than the
nominative singular at pause. From 177 we use bhās, vi + dyut and
grāva + stu, and from 178 the three initial examples only.
https://akshara.ru/sutraani/3/2/172
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.173.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.174.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.175.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.176.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.177.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.178.htm
-/

inductive Suffix where
  | first (k : B047.Krt)
  | second (k : B048.Affix)
  deriving DecidableEq, Repr

abbrev Form := Suffix × String

def earlier : List B047.Krt := [.u, .ki, .kin, .sakan, .kurac, .ghurac, .kvarap]

def firstList (c : Context) (v : Bool) (b : B047.Base) : List Form :=
  earlier.filterMap fun k =>
    (B047.derive (middle c v) b k).map fun w => (.first k, w)

def later? (b : B047.Base) : Option B048.Base :=
  if b.sense = .ordinary ∧ (b.stage = .primary ∨ b.stage = .yang)
  then some {root := b.text, prior := b.pre, yang := b.stage == .yang}
  else none

theorem stage_preserved (b : B047.Base) (d : B048.Base) (h : later? b = some d) :
    AgentNoun.projected d = b := by
  obtain ⟨x,p,st,sense⟩ := b
  cases st <;> simp [later?, apply_ite (· = some d)] at h
  all_goals rcases h with ⟨rfl,rfl⟩ <;> rfl

def graded (root : String) (onset : Char) (mark : B175.ItMark) : List Char :=
  B175.regular root.data .simple {kind := .ardha, first := onset, mark := mark}

def naj (root : String) : Option String := do
  let s ← match root with
    | "svap" => some "svap"
    | "tṛṣ" => some "tfz"
    | _ => none
  let stem := graded s 'n' .ngit
  let n := if B198.pending (String.mk stem) then 'R' else 'n'
  Phonemes.slpToIAST? (String.mk (stem ++ [n,'a','j']))

def aru (root : String) : Option String := do
  let s ← match root with
    | "śṝ" => some "SF" | "vand" => some "vand" | _ => none
  Phonemes.slpToIAST? (String.mk (graded s 'A' .free ++ "Aru".data))

def fear (onset : Char) (body : String) : Option String :=
  Phonemes.slpToIAST? (String.mk (graded "BI" onset .kit ++ body.data))

def withKvip (b : B048.Base) : Option String := do
  let s ← match b.root with
    | "bhās" => some "BAs" | "stu" => some "stu" | "dyut" => some "dyut"
    | "yuj" => some "yuj" | "chid" => some "Cid" | "bhid" => some "Bid"
    | _ => none
  let aff := ZeroNouns.affix (← ZeroNouns.citation .kvip)
  let ps ← Phonemes.readSLP? s
  let x :: pre := (ps.map Phonemes.to126).reverse | none
  let stem := B126.beforeKrt pre.reverse x aff
  return b.prior ++ AgentNoun.spell (stem ++ B126.viResidue aff.body)

def varac (b : B048.Base) : Option String := do
  let e ← AgentNoun.entries.find? fun e =>
    e.kind == .varac && AgentNoun.projected e.base == AgentNoun.projected b
  AgentNoun.render? e .varac

def realize (b : B048.Base) : B048.Affix → Option String
  | .najing => if b.prior = "" then naj b.root else none
  | .aaru => if b.prior = "" then aru b.root else none
  | .kru => if b.root = "bhī" ∧ b.prior = "" then fear 'r' "ru" else none
  | .klukan => if b.root = "bhī" ∧ b.prior = "" then fear 'l' "luka" else none
  | .varac => varac b
  | .kvip => withKvip b
  | _ => none

def secondList (c : Context) (b : B047.Base) : List Form :=
  (later? b).toList.flatMap fun d =>
    (B048.agentAffixes c d).filterMap fun k =>
      (realize d k).map fun w => (.second k, w)

def forms (c : Context) (v : Bool) (b : B047.Base) : List Form :=
  firstList c v b ++ secondList c b

-- coverage: 3.2.134 | scope | The present characteristic-agent guard distributes over the combined list without suppressing either register.
-- connects: Panini.Batch.B047 | Panini.Batch.B048 | scope | Both families reject non-agent, non-present and single-occasion contexts on a shared analysed base.
theorem scope (c : Context) (v : Bool) (b : B047.Base) :
    forms c v b = if characteristicAgent c then forms reference v b else [] := by
  unfold forms secondList
  cases h : later? b <;> obtain ⟨t,r,p⟩ := c <;>
    cases t <;> cases r <;> cases p <;> rfl

theorem first_iff (c : Context) (v : Bool) (b : B047.Base) (k : B047.Krt) (w : String) :
    (.first k, w) ∈ forms c v b ↔
      k ∈ earlier ∧ B047.derive (middle c v) b k = some w := by
  simp [forms, firstList, secondList, Option.map_eq_some']

theorem second_iff (c : Context) (v : Bool) (b : B047.Base) (k : B048.Affix) (w : String) :
    (.second k, w) ∈ forms c v b ↔ ∃ d, later? b = some d ∧
      k ∈ B048.agentAffixes c d ∧ realize d k = some w := by
  simp [forms, firstList, secondList, Option.map_eq_some']

/-- Later suffixes carry no inherited Vedic restriction. -/
theorem register_independent (c : Context) (b : B047.Base) (k : B048.Affix) (w : String) :
    (.second k,w) ∈ forms c true b ↔ (.second k,w) ∈ forms c false b := by
  rw [second_iff, second_iff]


/-! ### A shared desire frame

The unexpressed alternative at the first step merely declines that
derivation. Kāmyac is retained among the initial choices for mitra.
Neither route supplies a san or kya analysis to 168–170. B032 supplies
the ordinary eligibility test. On this single Vedic nominal reading
we apply that same test and the Vedic stem treatment of B178.
-/

inductive Object where
  | action (r : Action)
  | friend
  deriving Repr, DecidableEq

def Object.domain : Object → B032.Base
  | .action _ => .root | .friend => .subanta

def friend (v : Bool) : B047.Base :=
  let u := if v then B178.Usage.vedic .otherVedic else .speech .ordinaryWish
  B047.secondary (.kya .kyac) (B178.kyacBase ⟨"mitr", .a⟩ u ++ "ya")

def continueWish (v : Bool) : Object → Option B032.Affix → List B047.Base
  | .action r, some .san => (verbal r false).map (B047.secondary .san)
  | .friend, some .kyac => [friend v]
  | _, _ => []

def desire (c : Context) (v : Bool) (x : Object) (role : B032.Role)
    (wisher participant : Nat) : List Form :=
  (B032.choose x.domain role (.wish wisher participant)).flatMap fun k =>
    (continueWish v x k).flatMap (forms c v)

-- coverage: 3.1.7 | action_desire | From optional san with an action object to an agent noun, requiring identity of wisher and agent.
-- coverage: 3.2.168 | action_desire | Both kṛ and hṛ with san reach u in either register exactly in the sampled agent context.
-- connects: Panini.Batch.B032 | Panini.Batch.B047 | action_desire | The first selection of san feeds its complete reduplicated stem into a second selection for u.
-- connects: Panini.Batch.B180 | Panini.Batch.B194 | action_desire | The copy and the retroflex outcome persist whether the final a is removed before or after computing the sibilant.
theorem action_desire (c : Context) (v : Bool) (r : Action) (role : B032.Role) (i j : Nat) :
    desire c v (.action r) role i j =
      if role = .object ∧ i = j ∧ characteristicAgent c = true then
        (verbal r true).map (Suffix.first .u, ·) else [] := by
  have h : forms reference v (B047.secondary .san (r.radical ++ "a")) =
      [(.first .u, r.radical ++ "u")] := by
    cases r <;> cases v <;> decide +kernel
  by_cases h₁ : role = .object ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h₁
    simp only [desire, Object.domain, B032.choose, and_self, if_true,
      B032.optional, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      continueWish, (verbal_forms r).1, (verbal_forms r).2, List.append_nil, List.nil_append]
    rw [scope, h]
    simp
  · have h₂ : ¬(role = .object ∧ i = j ∧ characteristicAgent c = true) :=
      fun p => h₁ ⟨p.1,p.2.1⟩
    simp [desire, Object.domain, B032.choose, h₁, h₂, B032.optional, continueWish]

-- coverage: 3.1.8 | friend_desire | Mitra as the desired subanta takes kyac for the same-participant object relation.
-- coverage: 3.1.9 | friend_desire | Kāmyac remains in the initial options without entering the kyac continuation.
-- coverage: 7.4.35 | friend_desire | The Vedic mitra branch keeps a in contrast to ordinary mitrīya.
-- coverage: 3.2.170 | friend_desire | Only the Vedic kyac continuation yields mitrayu, with both wish and agent guards in force.
-- connects: Panini.Batch.B032 | Panini.Batch.B178 | friend_desire | Restrict the pre-kyac vowel computation to the selected nominal wish branch.
-- connects: Panini.Batch.B178 | Panini.Batch.B047 | friend_desire | In Vedic usage the unlengthened base survives before yu. A spoken īya stem fails the u guard.
theorem friend_desire (c : Context) (v : Bool) (role : B032.Role) (i j : Nat) :
    friend false = B047.secondary (.kya .kyac) "mitrīya" ∧
    friend true = B047.secondary (.kya .kyac) "mitraya" ∧
    (B032.choose .subanta role (.wish i j) = [none, some .kyac, some .kamyac] ↔
      role = .object ∧ i = j) ∧
    desire c v .friend role i j =
      (if role = .object ∧ i = j ∧ v = true ∧ characteristicAgent c = true
        then [(.first .u, "mitrayu")] else []) := by
  refine ⟨rfl, rfl, B032.nominal_choices _ _ _, ?_⟩
  have h : forms reference v (friend v) = if v then [(.first .u, "mitrayu")] else [] := by
    cases v <;> decide +kernel
  by_cases h₁ : role = .object ∧ i = j
  · obtain ⟨rfl,rfl⟩ := h₁
    simp only [desire, Object.domain, B032.choose, and_self, if_true,
      B032.optional, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      continueWish, List.append_nil, List.nil_append]
    rw [scope, h]
    cases v <;> simp
  · have h₂ : ¬(role = .object ∧ i = j ∧ v = true ∧ characteristicAgent c = true) :=
      fun p => h₁ ⟨p.1,p.2.1⟩
    simp [desire, Object.domain, B032.choose, h₁, h₂, B032.optional, continueWish]

/-- Lexical san on gup in the disparaging sense uses the supplied
palatal onset j. No wish, object or second participant is required.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.5.htm
https://akshara.ru/kosha/w/jugupsu
https://avg-sanskrit.org/2012/07/24/जुगुप्सया-fis/ -/
def lexical (c : Context) (v : Bool) (s : B032.Sense) : List Form :=
  (B032.lexicalSan .gup s).toList.flatMap fun pair =>
    match pair with
    | (.san, vowel) => forms c v (B047.secondary .san (String.mk ['j',vowel] ++ "gupsa"))
    | _ => []

-- coverage: 3.1.5 | lexical_san | The separate lexical rule gives jugupsu only on the nindā reading of gup in the agent context.
-- connects: Panini.Batch.B032 | Panini.Batch.B047 | lexical_san | Lexically assigned san also qualifies for the u derivative independently of an identity-of-agents test.
theorem lexical_san (c : Context) (v : Bool) (s : B032.Sense) :
    lexical c v s =
      if s = .ninda ∧ characteristicAgent c = true then [(.first .u,"jugupsu")] else [] := by
  cases s <;> try rfl
  change forms c v (B047.secondary .san "jugupsa") ++ [] = _
  rw [scope, List.append_nil]
  cases v <;> cases characteristicAgent c <;> decide +kernel

-- coverage: 3.2.169 | senses | Irregular vindu and icchu require the exact senses of knowledge and desire, with vidura independently retained.
theorem senses (v : Bool) :
    forms reference v (B047.simple "san") = [] ∧
    forms reference v (B047.simple "bhikṣ") =
      [(.first .u, "bhikṣu"), (.first .sakan, "bhikṣāka")] ∧
    forms reference v { text := "śaṃs", pre := "ā", sense := .desire } =
      [(.first .u, "āśaṃsu")] ∧
    forms reference v { text := "śaṃs", pre := "ā", sense := .praise } = [] ∧
    forms reference v (B047.readAs "vid" .know) =
      [(.first .u,"vindu"), (.first .kurac,"vidura")] ∧
    forms reference v (B047.readAs "vid" .acquire) = [] ∧
    forms reference v (B047.readAs "iṣ" .desire) = [(.first .u,"icchu")] ∧
    forms reference v (B047.readAs "iṣ" .motion) = [] := by
  cases v <;> decide +kernel


/-- The separate object of doing or taking, as opposed to the
action itself which is the object of wishing. The head suffix u
licenses an accusative dependent even though it is declinable.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm -/
def dependent (governor : Nat) (role : B027.Role) (links : List B027.Link)
    (f : Form) : List (String × B027.Vibhakti) :=
  if f.1 = .first .u then (B027.markKrt .u ⟨governor,role⟩ links).map (f.2, ·)
  else []

-- coverage: 2.3.69 | object_case | In the two transitive agent nouns the open object slot gets accusative. There is no further agent slot.
-- connects: Panini.Batch.B047 | Panini.Batch.B027 | object_case | The u suffix on an actually licensed san noun determines the open-slot case computation for every sibling list.
theorem object_case (c : Context) (v : Bool) (r : Action) (i n : Nat)
    (links : List B027.Link) (h : characteristicAgent c = true) :
    let fs := desire c v (.action r) .object i i
    B002.krtIndeclinable .u = false ∧ B002.genitiveBan .u = true ∧
    fs.flatMap (dependent n .object links) = [(r.radical ++ "u", .acc)] ∧
    fs.flatMap (dependent n .agent links) = [] := by
  dsimp only
  rw [action_desire, (verbal_forms r).2]
  simp only [h, and_self, if_true]
  exact ⟨by decide, rfl, rfl, rfl⟩

/-! ### Vedic ki and kin

Their segmental identity persists even if all letters of the derived
stem are available. Accent is outside the comparison. -/

def kiReading (n : Bool) : B047.Krt := if n then .kin else .ki

def kiAnalysis (n : Bool) :=
  let k := B008.Phone.c (.stop .velar .voiceless)
  let last := B008.Phone.c (.stop .dental .nasal)
  B008.analyse (.affix false false)
    ([k, B008.oral .i] ++ (if n then [last] else []))

-- coverage: 3.2.171 | ki_equivalence | In this unaccented model ki and kin share every Vedic result including the weak perfect stem, and neither survives the ordinary register filter.
-- connects: Panini.Batch.B008 | Panini.Batch.B047 | ki_equivalence | The two actual marker histories leave identical i and cannot be distinguished in the computed forms.
theorem ki_equivalence (c : Context) (b : B047.Base) (w : String) :
    (kiAnalysis false).flatMap B008.Piece.lost ≠
      (kiAnalysis true).flatMap B008.Piece.lost ∧
    (kiAnalysis false).flatMap B008.Piece.overt = [B008.oral .i] ∧
    (kiAnalysis true).flatMap B008.Piece.overt = [B008.oral .i] ∧
    ((.first .ki,w) ∈ forms c true b ↔ (.first .kin,w) ∈ forms c true b) ∧
    (.first .ki,w) ∉ forms c false b ∧ (.first .kin,w) ∉ forms c false b := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  have hp := B047.perfectRegister (middle c false) b rfl
  simp [first_iff, earlier, hp.1, hp.2, B047.perfectPair]

-- coverage: 7.1.103 | rounded | The same two Vedic ki stems taturi and jaguri arise by the exceptional ur replacement and by the reduplicated suffix model.
-- connects: Panini.Batch.B047 | Panini.Batch.B164 | rounded | Compare the two independent productions for both ki and kin, rejecting the ordinary ir realization.
theorem rounded (n : Bool) :
    let k := kiReading n
    let derive := fun r d => (B164.kiStem d r).bind fun xs => Phonemes.slpToIAST? (String.mk xs)
    let words := fun x => B047.derive B047.chandas (B047.simple x) k
    words "tṝ" = derive ['t','F'] .vedicKi ∧ words "gṝ" = derive ['g','F'] .vedicKi ∧
    words "tṝ" = some "taturi" ∧ words "gṝ" = some "jaguri" ∧
    words "tṝ" ≠ derive ['t','F'] .root ∧ words "gṝ" ≠ derive ['g','F'] .root := by
  cases n <;> decide +kernel

theorem gam_contrast :
    forms reference false (B047.simple "gam") = [(.first .kvarap, "gatvara")] ∧
    forms reference true (B047.simple "gam") =
      [(.first .ki, "jagmi"), (.first .kin, "jagmi"), (.first .kvarap, "gatvara")] ∧
    forms reference true (B047.simple "han") =
      [(.first .ki, "jaghni"), (.first .kin, "jaghni")] ∧
    forms reference true (B047.simple "jan") =
      [(.first .ki, "jajñi"), (.first .kin, "jajñi")] := by decide +kernel

-- coverage: 3.2.172 | resumed | Svap and tṛṣ have najiṅ even outside Vedic usage. Their stems have distinct dental and retroflex outcomes.
-- coverage: 3.2.173 | resumed | Śṝ and vand take āru with the guṇa rule applied to the final ṝ.
-- coverage: 3.2.174 | resumed | Bhī admits both kru and klukan with a protected ī, excluding the additional vārttika.
-- connects: Panini.Batch.B048 | Panini.Batch.B175 | resumed | Distinguish ṅit and kit from open-grade āru after suffix selection.
-- connects: Panini.Batch.B048 | Panini.Batch.B198 | resumed | The surviving ṛ and ṣ of tṛṣ condition the n of najiṅ, in contrast to svap.
theorem resumed (v : Bool) :
    forms reference v (B047.simple "svap") = [(.second .najing,"svapnaj")] ∧
    forms reference v (B047.simple "tṛṣ") = [(.second .najing,"tṛṣṇaj")] ∧
    forms reference v (B047.simple "śṝ") = [(.second .aaru,"śarāru")] ∧
    forms reference v (B047.simple "vand") = [(.second .aaru,"vandāru")] ∧
    forms reference v (B047.simple "bhī") =
      [(.second .kru,"bhīru"),(.second .klukan,"bhīluka")] := by
  cases v <;> decide +kernel

def intensive (c : Context) (v : Bool) (reading : B033.Meaning) : List Form :=
  (B033.derive (.verb "yA") reading .ardhadhatuka).flatMap fun stem =>
    match stem with
    | .add (.bare (.verb s)) (.sanadi .yaN) =>
      (Phonemes.slpToIAST? s).toList.flatMap fun w =>
        forms c v (B047.secondary .yang w)
    | _ => []

-- coverage: 3.2.176 | intensive_only | Repeated or intense yā reaches yāyāvara via yaṅ. The unextended yā and an unrelated secondary base do not receive varac.
-- connects: Panini.Batch.B033 | Panini.Batch.B048 | intensive_only | Preserve the actual selected yaṅ history for the exceptional varac condition.
-- connects: Panini.Batch.B048 | Panini.Derivation.AgentNoun | intensive_only | The exceptional varac is realized by the same marker-aware renderer as ordinary varac.
theorem intensive_only (c : Context) (v : Bool) (reading : B033.Meaning) :
    intensive c v reading =
      (if B033.select (.verb "yA") reading = some .yaN ∧ characteristicAgent c = true
       then [(.second .varac, "yāyāvara")] else []) ∧
    B033.select (.verb "yA") .repeated = some .yaN ∧
    B033.select (.verb "yA") .intense = some .yaN ∧
    forms reference v (B047.simple "yā") = [] ∧
    forms reference v (B047.secondary .yang "sthā") = [] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · have h : forms reference v (B047.secondary .yang "yā") = [(.second .varac,"yāyāvara")] :=
      by cases v <;> decide +kernel
    unfold intensive B033.derive
    cases B033.select (.verb "yA") reading with
    | none => simp
    | some k =>
      cases k <;> try rfl
      change (forms c v (B047.secondary .yang "yā") ++ []) ++ [] = _
      rw [scope, h]
      simp
  · cases v <;> decide +kernel


-- coverage: 3.2.175 | ranges | The five varac roots include the shared bhās input and the prefixed example vi + kas.
-- coverage: 3.2.177 | ranges | Kvip on bhās, vi + dyut and grāva + stu, including tuk only after the short u, with missing-prior controls.
-- coverage: 3.2.178 | ranges | The three additional characteristic-agent kvip stems yuj, chid and bhid before final consonant sandhi.
-- connects: Panini.Batch.B047 | Panini.Batch.B048 | ranges | Bhās has live results across both families, with the same lexical key producing ghurac, varac and kvip.
-- connects: Panini.Batch.B048 | Panini.Derivation.ZeroNouns | ranges | Pass the licensed kvip through the technical marker analysis to distinguish t augmentation from a silent affix.
-- connects: Panini.Batch.B048 | Panini.Batch.B126 | ranges | The grāva + stu combination licenses the kṛt whose p marker gives t before its residual v disappears.
theorem ranges (v : Bool) :
    forms reference v (B047.simple "bhās") =
      [(.first .ghurac,"bhāsura"), (.second .varac,"bhāsvara"), (.second .kvip,"bhās")] ∧
    [B047.simple "sthā", B047.simple "īś", B047.simple "pis", B047.joined "vi" "kas"].flatMap
      (forms reference v) =
        [(.second .varac,"sthāvara"), (.second .varac,"īśvara"),
         (.second .varac,"pesvara"), (.second .varac,"vikasvara")] ∧
    forms reference v (B047.joined "grāva" "stu") = [(.second .kvip,"grāvastut")] ∧
    forms reference v (B047.joined "vi" "dyut") = [(.second .kvip,"vidyut")] ∧
    forms reference v (B047.simple "stu") = [] ∧ forms reference v (B047.simple "dyut") = [] ∧
    ["yuj","chid","bhid"].flatMap (fun s => forms reference v (B047.simple s)) =
      [(.second .kvip,"yuj"), (.second .kvip,"chid"), (.second .kvip,"bhid")] := by
  cases v <;> decide +kernel

/-- For the two additional Vedic witnesses take B047's prior
analysis and already formed bases as input. -/
theorem other_kya (v : Bool) :
    forms reference v (B047.secondary (.kya .kyang) "sumnaya") =
      (if v then [(.first .u, "sumnayu")] else []) ∧
    forms reference v (B047.secondary (.kya .kyash) "saṃsvedaya") =
      (if v then [(.first .u, "saṃsvedayu")] else []) := by
  cases v <;> decide +kernel

/-! ### Inverse on the sample

Retain the full base and suffix identity. A comparison modulo the
ki/kin pair is used only in the proof of uniqueness, never to discard
a result returned to the caller. -/

def vocabulary (v : Bool) : List B047.Base :=
  ((verbal .kr false ++ verbal .hr false ++ ["jugupsa"]).map (B047.secondary .san)) ++
  [friend v, B047.secondary (.kya .kyang) "sumnaya",
    B047.secondary (.kya .kyash) "saṃsvedaya",
    {text := "śaṃs", pre := "ā", sense := .desire},
    B047.readAs "vid" .know, B047.readAs "iṣ" .desire,
    B047.joined "vi" "kas", B047.secondary .yang "yā",
    B047.joined "grāva" "stu", B047.joined "vi" "dyut"] ++
  (["bhikṣ","gam","pā","dā","tṝ","gṝ","han","jan","svap","tṛṣ","śṝ","vand",
    "bhī","sthā","īś","bhās","pis","yuj","chid","bhid"].map B047.simple)

abbrev Analysis := B047.Base × Suffix

def inventory (v : Bool) : List (Analysis × String) :=
  (vocabulary v).flatMap fun b =>
    (forms reference v b).map fun f => ((b,f.1),f.2)

def search (c : Context) (v : Bool) (w : String) : List Analysis :=
  if characteristicAgent c then
    (inventory v).filterMap fun pair => if pair.2 = w then some pair.1 else none
  else []

theorem inventory_iff (v : Bool) (b : B047.Base) (k : Suffix) (w : String) :
    ((b,k), w) ∈ inventory v ↔ b ∈ vocabulary v ∧ (k,w) ∈ forms reference v b := by
  simp only [inventory, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, ⟨_,_⟩, hw, ⟨rfl,rfl⟩, rfl⟩
    exact ⟨h,hw⟩
  · rintro ⟨h,hw⟩
    exact ⟨b,h,(k,w),hw,⟨rfl,rfl⟩,rfl⟩

theorem search_iff (c : Context) (v : Bool) (w : String) (b : B047.Base) (k : Suffix) :
    (b,k) ∈ search c v w ↔ b ∈ vocabulary v ∧ (k,w) ∈ forms c v b := by
  rw [scope, search]
  split
  · rw [← inventory_iff, List.mem_filterMap]
    constructor
    · rintro ⟨⟨p,u⟩, hm, h⟩
      change (if u = w then some p else none) = some (b,k) at h
      split at h
      · cases h
        subst u
        exact hm
      · contradiction
    · exact fun h => ⟨((b,k),w),h,by simp⟩
  · simp

def canonical (v : Bool) :=
  (inventory v).filter fun p => p.1.2 != .first .kin

set_option maxHeartbeats 1600000 in
theorem counts (v : Bool) :
    (vocabulary v).length = 33 ∧
    (inventory v).length = (if v then 46 else 29) ∧
    (canonical v).length = (if v then 39 else 29) ∧
    ((canonical v).map Prod.snd).Nodup := by cases v <;> decide +kernel


def merge (k : Suffix) : Suffix := if k = .first .kin then .first .ki else k

private theorem canonical_mem (c : Context) (v : Bool) (b : B047.Base) (k : Suffix)
    (w : String) (h : (b,k) ∈ search c v w) :
    ((b,merge k), w) ∈ canonical v := by
  obtain ⟨hv,hk⟩ := (search_iff _ _ _ _ _).mp h
  rw [scope] at hk
  split at hk
  · rw [canonical, List.mem_filter]
    by_cases he : k = .first .kin
    · subst k
      refine ⟨(inventory_iff _ _ _ _).mpr ⟨hv,?_⟩,rfl⟩
      cases v
      · exact False.elim ((ki_equivalence reference b w).2.2.2.2.2 hk)
      · exact (ki_equivalence reference b w).2.2.2.1.mpr hk
    · rw [merge, if_neg he]
      exact ⟨(inventory_iff _ _ _ _).mpr ⟨hv,hk⟩,by simp [he]⟩
  · contradiction

private theorem single_source (xs : List (Analysis × String)) (w : String)
    (p q : Analysis) (h : (xs.map Prod.snd).Nodup)
    (hp : (p,w) ∈ xs) (hq : (q,w) ∈ xs) : p = q := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hp with rfl | h₁
    · rcases List.mem_cons.mp hq with he | h₂
      · exact (Prod.mk.inj he).1.symm
      · exact False.elim (h.1 (List.mem_map.mpr ⟨_,h₂,rfl⟩))
    · rcases List.mem_cons.mp hq with rfl | h₂
      · exact False.elim (h.1 (List.mem_map.mpr ⟨_,h₁,rfl⟩))
      · exact ih h.2 h₁ h₂

/-- No other secondary stem, homonym or affix confounds an accepted
reading within the same register. -/
theorem recovery (c : Context) (v : Bool) (w : String)
    (b d : B047.Base) (k j : Suffix)
    (h : (b,k) ∈ search c v w) (g : (d,j) ∈ search c v w) :
    b = d ∧ (k = j ∨ (v = true ∧
      ((k = .first .ki ∧ j = .first .kin) ∨ (k = .first .kin ∧ j = .first .ki)))) := by
  obtain ⟨hb,hk⟩ := Prod.mk.inj (single_source (canonical v) w _ _ (counts v).2.2.2
    (canonical_mem _ _ _ _ _ h) (canonical_mem _ _ _ _ _ g))
  refine ⟨hb,?_⟩
  cases v with
  | false =>
    have h₁ : k ≠ .first .kin := by
      rintro rfl
      exact (ki_equivalence c b w).2.2.2.2.2 ((search_iff _ _ _ _ _).mp h).2
    have h₂ : j ≠ .first .kin := by
      rintro rfl
      exact (ki_equivalence c d w).2.2.2.2.2 ((search_iff _ _ _ _ _).mp g).2
    left
    simpa [merge,h₁,h₂] using hk
  | true =>
    by_cases h₁ : k = .first .kin <;> by_cases h₂ : j = .first .kin <;>
      simp_all [merge, eq_comm]

/-- Even a parser given the whole stem, register and input base
cannot select one correct suffix for both genuine jagmi analyses. -/
theorem no_unique_suffix :
    ¬ ∃ f : B047.Base → String → Suffix,
      ∀ b w k, (b,k) ∈ search reference true w → f b w = k := by
  have hm : B047.simple "gam" ∈ vocabulary true := by decide +kernel
  have both : ∀ k ∈ [B047.Krt.ki,.kin],
      (B047.simple "gam", Suffix.first k) ∈ search reference true "jagmi" := by
    intro k hk
    rw [search_iff, gam_contrast.2.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [hm]
  rintro ⟨f, hf⟩
  have h₁ := hf _ _ _ (both .ki (by decide))
  have h₂ := hf _ _ _ (both .kin (by decide))
  cases h₁.symm.trans h₂

end Panini.Derivation.Desiderative

