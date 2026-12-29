import Std

/-!
# Suffix selection and placement at the start of 3.1

Source text and inherited headings are from rows 621–640 of panini-3983.json.
The sense restrictions, examples and exclusions follow the Kāśikāvṛtti on the
individual rules in the Sanskrit Documents edition. The links below point to
the relevant sections. This models a local derivational step. Input supplies
the lexical sense, syntactic role and participant identities. There is no
parser, complete gaṇa lexicon, later accent adjustment or finite verb inflection.
-/

namespace Panini.Batch.B032

/-! ## 3.1.2–4. Placement and the accent on the initial vowel

See https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.2.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
and https://sanskritvidya.com/panini/3/1/4 .
Segment kind and the sup and pit features of the suffix are supplied. We
annotate only its first vowel. Unmarked positions have unspecified pitch.
-/

inductive Sound where
  | consonant (letter : Char)
  | vowel (letter : Char)
  deriving DecidableEq

inductive Pitch where
  | udatta | anudatta
  deriving DecidableEq

abbrev Marked := Sound × Option Pitch

def plain (s : Sound) : Marked := (s, none)

def markFirst (p : Pitch) : List Sound → List Marked
  | [] => []
  | .consonant c :: rest => plain (.consonant c) :: markFirst p rest
  | .vowel v :: rest => (.vowel v, some p) :: rest.map plain

def pitch (sup pit : Bool) : Pitch :=
  if sup || pit then .anudatta else .udatta

def attach (base : List Marked) (sounds : List Sound) (sup pit : Bool) : List Marked :=
  base ++ markFirst (pitch sup pit) sounds

theorem markFirst_erases (p : Pitch) (sounds : List Sound) :
    (markFirst p sounds).map Prod.fst = sounds := by
  induction sounds with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [markFirst, ih, plain, Function.comp_def]

-- coverage: 3.1.2 | suffix_position | Arbitrary annotated base is preserved and all suffix segments follow it in order.
theorem suffix_position (base : List Marked) (sounds : List Sound) (sup pit : Bool) :
    (attach base sounds sup pit).take base.length = base ∧
    ((attach base sounds sup pit).drop base.length).map Prod.fst = sounds := by
  simp [attach, markFirst_erases]

theorem after_onset (p : Pitch) (onset : List Char) (v : Char) (tail : List Sound) :
    markFirst p (onset.map Sound.consonant ++ .vowel v :: tail) =
      (onset.map Sound.consonant).map plain ++ (.vowel v, some p) :: tail.map plain := by
  induction onset with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.cons_append, markFirst, ih]

-- coverage: 3.1.3 | default_acute | A non-sup non-pit affix gets udātta at its first vowel across any consonant onset.
theorem default_acute (onset : List Char) (v : Char) (tail : List Sound) :
    markFirst (pitch false false) (onset.map Sound.consonant ++ .vowel v :: tail) =
      (onset.map Sound.consonant).map plain ++
        (.vowel v, some .udatta) :: tail.map plain :=
  after_onset .udatta onset v tail

-- coverage: 3.1.4 | exception_low | The first vowel is low exactly for sup or pit in this two-feature system.
theorem exception_low (sup pit : Bool) (onset : List Char) (v : Char) (tail : List Sound) :
    markFirst (pitch sup pit) (onset.map Sound.consonant ++ .vowel v :: tail) =
      (onset.map Sound.consonant).map plain ++
        (.vowel v, some .anudatta) :: tail.map plain ↔
      sup = true ∨ pit = true := by
  rw [after_onset]
  cases sup <;> cases pit <;> simp [pitch]

/-! ## 3.1.5–6. Lexical san

https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.5.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.6.htm .
The ordinary reduplicative vowel is taken as input from the lexicon. The
length change here concerns only the reduplicant, never the root. Failure
means absence of this lexical prescription, leaving other uses of san open.
-/

/-- Corresponding to san, kyac, kāmyac, kyaṅ, kyaṣ, ṇiṅ and ṇic. -/
inductive Affix where
  | san | kyac | kamyac | kyan | kyas | nin | nic
  deriving DecidableEq

/-- The last four named roots are mān, badh, dān and śān. -/
inductive Root where
  | gup | tij | kit | man | badh | dan | shan | other
  deriving DecidableEq

inductive Sense where
  | ninda | ksama | therapy | jijnasa | vairupya | arjava | nisana | other
  deriving DecidableEq

def sanSense : Root → Option Sense
  | .gup => some .ninda
  | .tij => some .ksama
  | .kit => some .therapy
  | .man => some .jijnasa
  | .badh => some .vairupya
  | .dan => some .arjava
  | .shan => some .nisana
  | .other => none

def abhyasaVowel (r : Root) : Char :=
  if r = .gup then 'u' else 'i'

def lexicalSan (r : Root) (s : Sense) : Option (Affix × Char) :=
  if sanSense r = some s then
    let v := abhyasaVowel r
    let long := r ∈ [Root.man, .badh, .dan, .shan]
    some (.san, if long ∧ v = 'i' then 'ī' else v)
  else none

-- coverage: 3.1.5 | short_san | Sense-matched gup, tij and kit take lexical san with ordinary reduplication.
theorem short_san (r : Root) (s : Sense) :
    lexicalSan r s = some (.san, abhyasaVowel r) ↔
      (r = .gup ∧ s = .ninda) ∨ (r = .tij ∧ s = .ksama) ∨
      (r = .kit ∧ s = .therapy) := by
  cases r <;> simp [lexicalSan, sanSense, abhyasaVowel, eq_comm]

-- coverage: 3.1.6 | long_san | Only the four specified root-sense pairs get san and a long reduplicative ī.
theorem long_san (r : Root) (s : Sense) :
    lexicalSan r s = some (.san, 'ī') ↔
      (r = .man ∧ s = .jijnasa) ∨ (r = .badh ∧ s = .vairupya) ∨
      (r = .dan ∧ s = .arjava) ∨ (r = .shan ∧ s = .nisana) := by
  cases r <;> simp [lexicalSan, sanSense, abhyasaVowel, eq_comm]

/-! ## 3.1.7–11. Desire and conduct

See the Kāśikā at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.8.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.9.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.10.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.11.htm .

For a root the second participant is the agent of the desired action.
For a nominal it is the person for whom the object is desired. We restrict
roots to simple non-desideratives and nominal inputs to ordinary eligible
subantas, excluding indeclinables and m-final stems. No Vedic extensions.
The no-affix branch represents declining this derivation, without inferring
grammaticality of a particular paraphrase.
-/

inductive Base where
  | root | subanta | phrase
  deriving DecidableEq

inductive Role where
  | object | agent | instrument | dative
  deriving DecidableEq

inductive Intent where
  | wish (wisher participant : Nat)
  | conduct (isStandard : Bool)
  | other

def optional {α : Type} (xs : List α) : List (Option α) :=
  none :: xs.map some

theorem can_decline {α : Type} (xs : List α) : none ∈ optional xs := by
  simp [optional]

theorem accepts {α : Type} (x : α) (xs : List α) :
    some x ∈ optional xs ↔ x ∈ xs := by
  simp [optional]

def choose (b : Base) (r : Role) (i : Intent) : List (Option Affix) :=
  optional <| match i with
    | .wish a p =>
      if r = .object ∧ a = p then
        match b with
        | .root => [.san]
        | .subanta => [.kyac, .kamyac]
        | .phrase => []
      else []
    | .conduct standard =>
      if b = .subanta ∧ standard = true then
        match r with
        | .object => [.kyac]
        | .agent => [.kyan]
        | _ => []
      else []
    | .other => []

-- coverage: 3.1.7 | wish_san | Optional desiderative san requires a root, an object relation and identity of agents.
theorem wish_san (b : Base) (r : Role) (a p : Nat) :
    some .san ∈ choose b r (.wish a p) ↔ b = .root ∧ r = .object ∧ a = p := by
  cases b <;> simp [choose, accepts] <;> split <;> simp_all

-- coverage: 3.1.8 | wish_kyac | Only a single subanta object desired for oneself licenses kyac in the wish frame.
theorem wish_kyac (b : Base) (r : Role) (a p : Nat) :
    some .kyac ∈ choose b r (.wish a p) ↔ b = .subanta ∧ r = .object ∧ a = p := by
  cases b <;> simp [choose, accepts] <;> split <;> simp_all

-- coverage: 3.1.9 | nominal_choices | Kāmyac joins kyac and the analytic branch in precisely the eligible nominal wishes.
theorem nominal_choices (r : Role) (a p : Nat) :
    choose .subanta r (.wish a p) = [none, some .kyac, some .kamyac] ↔
      r = .object ∧ a = p := by
  unfold choose
  dsimp
  split <;> simp_all [optional]

/-- Two synthetic options characterize exactly one class of input across
the entire desire and conduct classifier. The third option is declining. -/
theorem two_synthetic_options (b : Base) (r : Role) (i : Intent) :
    (choose b r i).length = 3 ↔
      b = .subanta ∧ r = .object ∧ ∃ a, i = .wish a a := by
  cases i with
  | wish a p =>
    by_cases h : a = p <;> cases b <;> cases r <;>
      simp [choose, optional, h]
    exact Ne.symm h
  | conduct std =>
    cases b <;> cases r <;> cases std <;> simp [choose, optional]
  | other => simp [choose, optional]

-- coverage: 3.1.10 | object_standard | An object standard takes kyac alone among the synthetic options, excluding kāmyac.
theorem object_standard (b : Base) (r : Role) (std : Bool) :
    choose b r (.conduct std) = [none, some .kyac] ↔
      b = .subanta ∧ r = .object ∧ std = true := by
  cases b <;> cases r <;> cases std <;> decide

def loseLast (s : String) := String.mk s.toList.dropLast

/-- Final s loss under agent comparison, limited to the Kāśikā examples.
The word supplied is the stem after removal of the sup ending. -/
def agentStems (s : String) : List String :=
  if s ∈ ["ojas", "apsaras"] then [loseLast s]
  else if s = "payas" then [loseLast s, s]
  else [s]

def conductVariants (s : String) (r : Role) (std : Bool) : List (String × Affix) :=
  (choose .subanta r (.conduct std)).flatMap fun
    | some .kyan => (agentStems s).map fun t => (t, .kyan)
    | some f => [(s, f)]
    | none => []

-- coverage: 3.1.11 | agent_standard | Kyaṅ for agent standards with obligatory, optional and inapplicable final s loss on selected stems.
theorem agent_standard (b : Base) (r : Role) (std : Bool) :
    (choose b r (.conduct std) = [none, some .kyan] ↔
      b = .subanta ∧ r = .agent ∧ std = true) ∧
    conductVariants "ojas" .agent true = [("oja", .kyan)] ∧
    conductVariants "apsaras" .agent true = [("apsara", .kyan)] ∧
    conductVariants "payas" .agent true = [("paya", .kyan), ("payas", .kyan)] ∧
    conductVariants "haṃsa" .agent true = [("haṃsa", .kyan)] ∧
    conductVariants "payas" .object true = [("payas", .kyac)] := by
  constructor
  · cases b <;> cases r <;> cases std <;> decide
  · decide

/-! ## 3.1.12–13. Coming into a new state

The Kāśikā on
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.12.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.13.htm
gives the change-of-state interpretation. For the second rule we use only
lohita and already formed ḍāc bases, avoiding disputed list expansions.
The stem boundary precedes the later lengthening and verbal endings.
-/

inductive StateBase where
  | plain (s : String)
  | dac (s : String)

def bhrsaSample := ["bhṛśa", "śīghra", "unmanas", "bṛhat"]

/-- Only s and t occur as final consonants in this sample. -/
def dropHal (s : String) : String :=
  if s.toList.getLast? ∈ [some 's', some 't'] then loseLast s else s

def become (b : StateBase) (prior now cvi : Bool) : List (Option (String × Affix)) :=
  optional <| if prior = false ∧ now = true ∧ cvi = false then
    match b with
    | .plain s =>
      if s ∈ bhrsaSample then [(dropHal s, .kyan)]
      else if s = "lohita" then [(s, .kyas)]
      else []
    | .dac s => [(s, .kyas)]
  else []

-- coverage: 3.1.12 | new_state | Non-cvi transition into a new property for four bhṛśādi stems with final consonant deletion.
theorem new_state (s : String) (h : s ∈ bhrsaSample) (prior now cvi : Bool) :
    (become (.plain s) prior now cvi = [none, some (dropHal s, .kyan)] ↔
      prior = false ∧ now = true ∧ cvi = false) ∧
    bhrsaSample.map dropHal = ["bhṛśa", "śīghra", "unmana", "bṛha"] := by
  constructor
  · by_cases e : prior = false ∧ now = true ∧ cvi = false <;>
      simp [become, h, e, optional]
  · decide

-- coverage: 3.1.13 | red_or_dac | Lohita and ḍāc-final bases license kyaṣ in the new-state frame without cvi.
theorem red_or_dac (s : String) (prior now cvi : Bool) :
    (become (.plain "lohita") prior now cvi = [none, some ("lohita", .kyas)] ↔
       prior = false ∧ now = true ∧ cvi = false) ∧
    (become (.dac s) prior now cvi = [none, some (s, .kyas)] ↔
       prior = false ∧ now = true ∧ cvi = false) := by
  have disjoint : "lohita" ∉ bhrsaSample := by decide
  by_cases e : prior = false ∧ now = true ∧ cvi = false <;>
    simp [become, disjoint, e, optional]

/-! ## 3.1.14–21. Restricted denominative formations

Sense assignments follow the Kāśikā on
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.14.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.15.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.16.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.17.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.18.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.19.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.20.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.21.htm .

We use IAST stems, writing citra without the indicatory ṅ. Dative denotes
the caturthī relation of kaṣṭāya. The turn sense records jaw motion and
experience compares the experiencer with the owner of the sensation.
Only the two opening examples of sukhādi and the first six stems of 3.1.21
are included. Ancillary expansions, preverbs and pada selection are outside
this step. Tests for absence refer only to these local prescriptions.
-/

inductive Action where
  | step (crooked : Bool)
  | turn (jawMotion : Bool)
  | practice | emit | make
  | experience (actor owner : Nat)
  | worship | serve | marvel
  | raiseTail | swingTail | collect | acquire | wear
  | eat | abstain | cover
  | other

def offer (ok : Prop) [Decidable ok] (a : Affix) : List Affix :=
  if ok then [a] else []

theorem offered (ok : Prop) [Decidable ok] (a b : Affix) :
    b ∈ offer ok a ↔ ok ∧ b = a := by
  by_cases h : ok <;> simp [offer, h]

def makeKyan := ["śabda", "vaira", "kalaha", "abhra", "kaṇva", "megha"]
def makeNic := ["muṇḍa", "miśra", "ślakṣṇa", "lavaṇa"]

def denom (s : String) (r : Role) (a : Action) : List (Option Affix) :=
  optional <| match a with
    | .step crooked => offer (r = .dative ∧ s = "kaṣṭa" ∧ crooked = true) .kyan
    | .turn jaw => offer (r = .object ∧ s = "romantha" ∧ jaw = true) .kyan
    | .practice => offer (r = .object ∧ s = "tapas") .kyan
    | .emit => offer (r = .object ∧ s ∈ ["bāṣpa", "ūṣma"]) .kyan
    | .make =>
      offer (r = .object ∧ s ∈ makeKyan) .kyan ++
      offer (r = .object ∧ s ∈ makeNic) .nic
    | .experience actor owner =>
      offer (r = .object ∧ s ∈ ["sukha", "duḥkha"] ∧ actor = owner) .kyan
    | .worship => offer (r = .object ∧ s = "namas") .kyac
    | .serve => offer (r = .object ∧ s = "varivas") .kyac
    | .marvel => offer (r = .object ∧ s = "citra") .kyac
    | .raiseTail | .swingTail => offer (r = .object ∧ s = "puccha") .nin
    | .collect => offer (r = .object ∧ s = "bhāṇḍa") .nin
    | .acquire | .wear => offer (r = .object ∧ s = "cīvara") .nin
    | .eat | .abstain => offer (r = .object ∧ s = "vrata") .nic
    | .cover => offer (r = .object ∧ s = "vastra") .nic
    | .other => []

-- coverage: 3.1.14 | difficult_step | Kyaṅ after kaṣṭa requires the dative relation and the crooked-intent sense of stepping.
theorem difficult_step (s : String) (r : Role) (crooked : Bool) :
    some .kyan ∈ denom s r (.step crooked) ↔
      r = .dative ∧ s = "kaṣṭa" ∧ crooked = true := by
  simp [denom, accepts, offered]

-- coverage: 3.1.15 | paired_actions | Romantha as object of turning with jaw motion and tapas as object of practice, without crossing the pairs.
theorem paired_actions (s : String) (r : Role) (jaw : Bool) :
    (some .kyan ∈ denom s r (.turn jaw) ↔ r = .object ∧ s = "romantha" ∧ jaw = true) ∧
    (some .kyan ∈ denom s r .practice ↔ r = .object ∧ s = "tapas") ∧
    denom "tapas" .object (.turn true) = [none] ∧
    denom "romantha" .object .practice = [none] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [denom, accepts, offered]
  · simp [denom, accepts, offered]
  · decide

-- coverage: 3.1.16 | emission | Kyaṅ for bāṣpa and ūṣma as objects in the emission sense.
theorem emission (s : String) (r : Role) :
    some .kyan ∈ denom s r .emit ↔
      r = .object ∧ (s = "bāṣpa" ∨ s = "ūṣma") := by
  simp [denom, accepts, offered]

-- coverage: 3.1.17 | making_kyan | Exact six-stem object class triggering kyaṅ in the making sense.
theorem making_kyan (s : String) (r : Role) :
    some .kyan ∈ denom s r .make ↔
      r = .object ∧ (s = "śabda" ∨ s = "vaira" ∨ s = "kalaha" ∨
          s = "abhra" ∨ s = "kaṇva" ∨ s = "megha") := by
  simp [denom, accepts, offered, makeKyan]

-- coverage: 3.1.18 | own_sensation | Experience of sukha or duḥkha requires the sensation to belong to its experiencer.
theorem own_sensation (s : String) (r : Role) (actor owner : Nat) :
    some .kyan ∈ denom s r (.experience actor owner) ↔
      r = .object ∧ (s = "sukha" ∨ s = "duḥkha") ∧ actor = owner := by
  simp [denom, accepts, offered]

-- coverage: 3.1.19 | denominative_kyac | Only the three matched pairs of object stem and specialized action license kyac in this classifier.
theorem denominative_kyac (s : String) (r : Role) (a : Action) :
    some .kyac ∈ denom s r a ↔ r = .object ∧
      ((a = .worship ∧ s = "namas") ∨ (a = .serve ∧ s = "varivas") ∨
       (a = .marvel ∧ s = "citra")) := by
  cases a <;> simp [denom, accepts, offered]

-- coverage: 3.1.20 | denominative_nin | Ṇiṅ matches raising or swinging puccha, collecting bhāṇḍa, or acquiring or wearing cīvara.
theorem denominative_nin (s : String) (r : Role) (a : Action) :
    some .nin ∈ denom s r a ↔ r = .object ∧
      (((a = .raiseTail ∨ a = .swingTail) ∧ s = "puccha") ∨
       (a = .collect ∧ s = "bhāṇḍa") ∨
       ((a = .acquire ∨ a = .wear) ∧ s = "cīvara")) := by
  cases a <;> simp [denom, accepts, offered]

-- coverage: 3.1.21 | denominative_nic | Ṇic for the first four stems in making, vrata in eating or abstaining, vastra in covering.
theorem denominative_nic (s : String) (r : Role) (a : Action) :
    some .nic ∈ denom s r a ↔ r = .object ∧
      ((a = .make ∧ (s = "muṇḍa" ∨ s = "miśra" ∨ s = "ślakṣṇa" ∨ s = "lavaṇa")) ∨
       ((a = .eat ∨ a = .abstain) ∧ s = "vrata") ∨
       (a = .cover ∧ s = "vastra")) := by
  cases a <;> simp [denom, accepts, offered, makeNic]

/-- Even in the common making frame the two prescriptions never compete. -/
theorem distinct_making_affixes (s : String) (r : Role) :
    ¬ (some .kyan ∈ denom s r .make ∧ some .nic ∈ denom s r .make) := by
  have disjoint : ∀ x ∈ makeKyan, x ∉ makeNic := by
    intro x hx
    simp [makeKyan] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [denom, accepts, List.mem_append, offered]
  rintro ⟨h, g⟩
  simp at h g
  exact disjoint s h.2 g.2

/-- Every modeled action in 3.1.14–21 allows declining and at most one
synthetic candidate. This also excludes repeated copies of a candidate. -/
theorem denom_options (s : String) (r : Role) (a : Action) :
    denom s r a = [none] ∨ ∃ f, denom s r a = [none, some f] := by
  have one (p : Prop) [Decidable p] (f : Affix) :
      optional (offer p f) = [none] ∨ ∃ g, optional (offer p f) = [none, some g] := by
    by_cases h : p <;> simp [optional, offer, h]
  cases a <;> try exact one _ _
  · have h := distinct_making_affixes s r
    simp only [denom, offer] at h ⊢
    split <;> split <;> simp_all [optional]
  · exact Or.inl rfl

/-- Negative controls across the three constructions, including a subanta
versus a phrase, an existing property versus a new one, and a mismatched
object versus the same object in its permitted sense. -/
theorem boundary_cases :
    choose .root .object (.wish 1 2) = [none] ∧
    choose .root .instrument (.wish 1 1) = [none] ∧
    choose .phrase .object (.wish 1 1) = [none] ∧
    choose .subanta .object (.wish 1 1) = [none, some .kyac, some .kamyac] ∧
    become (.plain "bhṛśa") true true false = [none] ∧
    become (.plain "bhṛśa") false true false = [none, some ("bhṛśa", .kyan)] ∧
    become (.plain "bhṛśa") false true true = [none] ∧
    denom "sukha" .object (.experience 1 2) = [none] ∧
    denom "cīvara" .object .collect = [none] ∧
    denom "cīvara" .object .wear = [none, some .nin] := by
  decide

end Panini.Batch.B032
