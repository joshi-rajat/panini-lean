import Panini.RuleExact

/-!
# The vikaraṇa slot from cli to the Vedic substitutes of śnā

See [Kāśikā III.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/) on the individual rules.
[Prathamā-vṛtti](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/meta/articles/prathamA-vRttiH/3/)
on 59–61 explicitly continues kartari through the first two ciṇ rules.

Each query concerns a dhātu, the current occupant (if any) of its
vikaraṇa slot, and what follows. The result is the whole marked string
in this window, with an exclusion when a substitute has been barred.
No iteration, accent, marker erasure, iṭ placement, aṭ, reduplication,
guṇa, ordinary morphophonemics or subsequent lopa is performed here.

A general prescription produces its candidate before special rules.
For optional substitution of cli both local decisions are represented.
Declining a substitute keeps cli for further resolution, excluding that
substitute at this locus. It does not force sic. For instance, śvi has
both the caṅ and aṅ options and may decline both. A prohibition has
only the negative branch. For stem alternations where the two affixes
are determined, both resulting strings are given directly.

The input contains lexical analyses, homonym distinctions, upadeśa
markers, lexical classes, senses and grammatical features as understood
at this step. No claim is made that these independent annotations can
be freely combined in Sanskrit. Karmakartṛ represents an agent already
analyzed as like the object, under 3.1.87 or an extension. Agent
prescriptions see its own status while object prescriptions also see
the transferred status. Priority and special withdrawals such as 3.1.89
are separate. Supplements are separate unless explicitly included.
-/

namespace Panini.Certified.PastStems

/-- Lexical keys distinguish homonyms by dictionary entry. For ṇyanta
the key describes what the outermost ṇi was added to. An arbitrary
other derived root has its own key. Lexical substitutes are identified
as such before this step. -/
inductive Base where
  | lex (id : String)
  | nic (id : String)
  | nin (id : String)
  | other (id : String)
  deriving DecidableEq

inductive Vowel where
  | a | longA | i | longI | u | longU | rv | longR | lv | longL | e | ai | o | au
  deriving DecidableEq

inductive Sound where
  | v (nucleus : Vowel)
  | c (id : String)
  deriving DecidableEq

/-- Store the last vowel separately. A coda contains only consonants,
one IAST key per segment. This covers arbitrary lengths and also the
case of no vowel. No vikaraṇa is included in this spelling. -/
inductive Spelling where
  | unvocalized (cs : List String)
  | vocalized (initial : List Sound) (last : Vowel) (coda : List String)
  deriving DecidableEq

def spell : Spelling → List Sound
  | .unvocalized cs => cs.map Sound.c
  | .vocalized p v cs => p ++ .v v :: cs.map Sound.c

inductive Class where
  | bhu | ad | hu | div | su | tud | rudh | tan | kri | cur | other (id : String)
  deriving DecidableEq

inductive Group where
  | pusadi | dyutadi
  deriving DecidableEq

inductive It where
  | vocalicL | ir | other (id : String)
  deriving DecidableEq

inductive Feature where
  | embracing | regret | makingThin
  deriving DecidableEq

inductive Use where
  | agent | action | object | objectAgent | other
  deriving DecidableEq

inductive Pada where
  | para | middle
  deriving DecidableEq

inductive Person where
  | first | second | third
  deriving DecidableEq

inductive Number where
  | sg | du | pl
  deriving DecidableEq

/-- English person numbering. The luṅ triple describes the ending
at the point of substitution. hi denotes the actual imperative ending. -/
inductive Following where
  | lung (voice : Pada) (person : Person) (num : Number)
  | hi
  | other (id : String)
  deriving DecidableEq

inductive Marker where
  | cli | sic | ksa | can | an | cin
  | yak | sap | syan | snu | sa | snam | u | sna | sanac | sayac
  | other (id : String)
  deriving DecidableEq

/-- Preverbs are in ordinary order. The class, subgroups and markers
belong to this verbal base itself. withIt refers to the iṭ branch of
the following cli in the kṣa test. -/
structure Input where
  root : Base
  form : Spelling := .unvocalized []
  preverbs : List String := []
  gana : Class := .bhu
  groups : List Group := []
  markers : List It := []
  senses : List Feature := []
  meaning : Use := .agent
  vedic : Bool := false
  withIt : Bool := false
  current : Option Marker := some .cli
  next : Following := .lung .para .third .sg
  sarva : Bool := false

/-- The two parts of the dhātu straddle the output affix. Only śnam
uses a nonempty right part. Blocked cli replacements leave cli in situ.
The lexical key is retained separately as provenance, so a lexical
query can leave spelling unfilled when no segment test or spelling
change depends on it. Phonological rules require the actual spelling. -/
structure Word where
  source : Base
  preverbs : List String
  left : List Sound
  slot : Marker
  right : List Sound
  next : Following
  blocked : Option Marker
  deriving DecidableEq

structure Query where
  x : Input
  out : Word

inductive Decision where
  | put (m : Marker)
  | exclude (m : Marker)

def shape (x : Input) (l r : List Sound) (m : Marker) (ban : Option Marker := none) : Word :=
  ⟨x.root, x.preverbs, l, m, r, x.next, ban⟩

def execute (x : Input) : Decision → Word
  | .put m => shape x (spell x.form) [] m
  | .exclude m => shape x (spell x.form) [] .cli (some m)

def emit (x : Input) (test : Bool) (options : List Decision) : List Word :=
  if test then options.map (execute x) else []

def choose (m : Marker) : List Decision := [.put m, .exclude m]

def run (f : Input → List Word) (q : Query) : Bool :=
  (f q.x).contains q.out

def StringAt (q : Query) (l r : List Sound) (m : Marker) (ban : Option Marker := none) : Prop :=
  q.out.source = q.x.root ∧ q.out.preverbs = q.x.preverbs ∧ q.out.next = q.x.next ∧ q.out.slot = m ∧
    q.out.left = l ∧ q.out.right = r ∧ q.out.blocked = ban

def Gives (q : Query) (m : Marker) : Prop := StringAt q (spell q.x.form) [] m

def Veto (q : Query) (m : Marker) : Prop := StringAt q (spell q.x.form) [] .cli (some m)

def Allows (q : Query) (m : Marker) : Prop := Gives q m ∨ Veto q m

theorem run_iff (f : Input → List Word) (q : Query) : run f q = true ↔ q.out ∈ f q.x := by
  simp [run]

theorem shape_iff (q : Query) (l r : List Sound) (m : Marker) (ban : Option Marker) :
    q.out = shape q.x l r m ban ↔ StringAt q l r m ban := by
  rcases q with ⟨x, ⟨_, _, _, _, _, _, _⟩⟩
  simp [StringAt, shape, and_assoc, and_left_comm, and_comm]

theorem put_iff (q : Query) (b : Bool) (m : Marker) :
    q.out ∈ emit q.x b [.put m] ↔ b = true ∧ Gives q m := by
  cases b <;> simp [emit, execute, Gives, shape_iff]

theorem veto_iff (q : Query) (b : Bool) (m : Marker) :
    q.out ∈ emit q.x b [.exclude m] ↔ b = true ∧ Veto q m := by
  cases b <;> simp [emit, execute, Veto, shape_iff]

theorem choose_iff (q : Query) (b : Bool) (m : Marker) :
    q.out ∈ emit q.x b (choose m) ↔ b = true ∧ Allows q m := by
  cases b <;> simp [emit, choose, execute, shape_iff, Allows, Gives, Veto]

theorem pair_iff (q : Query) (b : Bool) (m n : Marker) :
    q.out ∈ emit q.x b [.put m, .put n] ↔ b = true ∧ (Gives q m ∨ Gives q n) := by
  cases b <;> simp [emit, execute, shape_iff, Gives]

def trial (x : Input) (m : Marker) : Query := ⟨x, execute x (.put m)⟩

def denial (x : Input) (m : Marker) : Query := ⟨x, execute x (.exclude m)⟩

def isLung : Following → Bool
  | .lung .. => true
  | _ => false

def Lung (x : Input) : Prop := ∃ v p n, x.next = .lung v p n

theorem lung_iff (x : Input) : isLung x.next = true ↔ Lung x := by
  unfold Lung
  cases x.next <;> simp [isLung]

def replacing (x : Input) : Bool := isLung x.next && x.current == some .cli

def Replacing (x : Input) : Prop := Lung x ∧ x.current = some .cli

theorem replacing_iff (x : Input) : replacing x = true ↔ Replacing x := by
  simp [replacing, Replacing, lung_iff]

def cli (x : Input) : List Word :=
  emit x (isLung x.next && x.current.isNone) [.put .cli]

def Cli (q : Query) : Prop := Lung q.x ∧ q.x.current = none ∧ Gives q .cli

-- coverage: 3.1.43 | exactCli | Insert cli in the vacant vikaraṇa slot after a verbal base before luṅ.
-- reading: 3.1.43 | exactCli | Kāśikā, initial grant before any special cli replacement | Dhātu analysis, current slot and following formation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactCli : RuleExact "3.1.43" (run cli) Cli := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "kṛñ", current := none} .cli, by decide⟩,
    ⟨trial {root := .lex "kṛñ", current := none, next := .other "laṭ"} .cli, by decide⟩⟩
  simp [run_iff, cli, put_iff, Cli, lung_iff, and_assoc]

def sic (x : Input) : List Word := emit x (replacing x) [.put .sic]

def Sic (q : Query) : Prop := Replacing q.x ∧ Gives q .sic

-- coverage: 3.1.44 | exactSic | Substitute sic for an existing cli before luṅ.
-- reading: 3.1.44 | exactSic | Kāśikā, general provision prior to its exceptions and the separate spṛś supplement | Analyzed dhātu, following ending and slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSic : RuleExact "3.1.44" (run sic) Sic := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "kṛñ"} .sic, by decide⟩,
    ⟨trial {root := .lex "kṛñ", current := some .sap} .sic, by decide⟩⟩
  simp [run_iff, sic, put_iff, Sic, replacing_iff]


/-! The final is śal and the penultimate ik exactly when the coda
consists of a single śal and the last vowel is ik. This excludes both
clusters and the case in which the final sound is itself a vowel. -/

def ik : Vowel → Bool
  | .i | .longI | .u | .longU | .rv | .longR | .lv | .longL => true
  | _ => false

def Ik (v : Vowel) : Prop :=
  v = .i ∨ v = .longI ∨ v = .u ∨ v = .longU ∨ v = .rv ∨ v = .longR ∨ v = .lv ∨ v = .longL

def ksaEnd : Spelling → Bool
  | .vocalized _ v [s] => ik v && ["ś", "ṣ", "s", "h"].contains s
  | _ => false

def KsaEnd (s : Spelling) : Prop :=
  ∃ p v c, s = .vocalized p v [c] ∧ Ik v ∧ (c = "ś" ∨ c = "ṣ" ∨ c = "s" ∨ c = "h")

theorem ik_iff (v : Vowel) : ik v = true ↔ Ik v := by
  cases v <;> simp [ik, Ik]

theorem ksaEnd_iff (s : Spelling) : ksaEnd s = true ↔ KsaEnd s := by
  match s with
  | .unvocalized _ | .vocalized _ _ [] | .vocalized _ _ (_ :: _ :: _) =>
    simp [ksaEnd, KsaEnd]
  | .vocalized p v [c] =>
    simp [ksaEnd, KsaEnd, ik_iff]
    constructor
    · exact fun h => ⟨p, v, c, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩
      exact h

def ksaTest (x : Input) : Bool := replacing x && !x.withIt && ksaEnd x.form

def KsaContext (x : Input) : Prop := Replacing x ∧ x.withIt = false ∧ KsaEnd x.form

theorem ksaTest_iff (x : Input) : ksaTest x = true ↔ KsaContext x := by
  simp [ksaTest, KsaContext, replacing_iff, ksaEnd_iff, and_assoc]

def ksa (x : Input) : List Word := emit x (ksaTest x) [.put .ksa]

def Ksa (q : Query) : Prop := KsaContext q.x ∧ Gives q .ksa

def duh : Input := {root := .lex "duh.fill", form := .vocalized [.c "d"] .u ["h"]}

-- coverage: 3.1.45 | exactKsa | Substitute kṣa for aniṭ cli after any base with ik penultimate and śal final.
-- reading: 3.1.45 | exactKsa | Kāśikā, aniṭ qualifies cli on this branch, prior to special overrides | Segmented base, augment analysis, slot and luṅ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKsa : RuleExact "3.1.45" (run ksa) Ksa := by
  refine ⟨fun q => ?_, ⟨trial duh .ksa, by decide⟩,
    ⟨trial {duh with withIt := true} .ksa, by decide⟩⟩
  simp [run_iff, ksa, put_iff, Ksa, ksaTest_iff]

/-- The niyama constrains the kṣa proposal on the aniṭ śliṣ of
puṣādi. In the embrace reading this specific grant stands against
puṣādi aṅ. The seṭ homonym of burning is a distinct lexical entry.
See [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.46.htm). -/
def slis (x : Input) : List Word :=
  emit x (ksaTest x && x.root == .lex "śliṣ.join")
    (if x.senses.contains .embracing then [.put .ksa] else [.exclude .ksa])

def Slis (q : Query) : Prop :=
  KsaContext q.x ∧ q.x.root = .lex "śliṣ.join" ∧
  ((.embracing ∈ q.x.senses ∧ Gives q .ksa) ∨ (.embracing ∉ q.x.senses ∧ Veto q .ksa))

def joinRoot : Input :=
  {root := .lex "śliṣ.join", gana := .div, groups := [.pusadi],
   form := .vocalized [.c "ś", .c "l"] .i ["ṣ"]}

-- coverage: 3.1.46 | exactSlis | On aniṭ śliṣ condition kṣa positively on embracing and bar it otherwise.
-- reading: 3.1.46 | exactSlis | Kāśikā niyama on puṣādi śliṣ, before other aorist outcomes | Lexical entry, senses of the event and full kṣa context | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.46.htm
theorem exactSlis : RuleExact "3.1.46" (run slis) Slis := by
  refine ⟨fun q => ?_, ⟨trial {joinRoot with senses := [.embracing]} .ksa, by decide⟩,
    ⟨trial joinRoot .ksa, by decide⟩⟩
  by_cases h : .embracing ∈ q.x.senses <;>
    simp [run_iff, slis, h, put_iff, veto_iff, Slis, ksaTest_iff, and_assoc]

example : run slis (denial joinRoot .ksa) = true := by decide

def drs (x : Input) : List Word :=
  emit x (ksaTest x && x.root == .lex "dṛś.see") [.exclude .ksa]

def Drs (q : Query) : Prop := KsaContext q.x ∧ q.x.root = .lex "dṛś.see" ∧ Veto q .ksa

def seeRoot : Input :=
  {root := .lex "dṛś.see", markers := [.ir], form := .vocalized [.c "d"] .rv ["ś"]}

-- coverage: 3.1.47 | exactDrs | Block the kṣa replacement otherwise proposed for dṛś.
-- reading: 3.1.47 | exactDrs | Kāśikā, veto leaves cli available for aṅ or sic | Lexical identity and preceding kṣa context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactDrs : RuleExact "3.1.47" (run drs) Drs := by
  refine ⟨fun q => ?_, ⟨denial seeRoot .ksa, by decide⟩,
    ⟨denial duh .ksa, by decide⟩⟩
  simp [run_iff, drs, veto_iff, Drs, ksaTest_iff, and_assoc]

def asAgent (x : Input) : Bool := [.agent, .objectAgent].contains x.meaning

def Agent (x : Input) : Prop := x.meaning = .agent ∨ x.meaning = .objectAgent

theorem asAgent_iff (x : Input) : asAgent x = true ↔ Agent x := by
  simp [asAgent, Agent]

def activeCli (x : Input) : Bool := replacing x && asAgent x

def AgentCli (x : Input) : Prop := Replacing x ∧ Agent x

theorem activeCli_iff (x : Input) : activeCli x = true ↔ AgentCli x := by
  simp [activeCli, AgentCli, replacing_iff, asAgent_iff]

def niStem : Base → Option String
  | .nic r | .nin r => some r
  | _ => none

def NiStem (r : Base) : Prop := ∃ k, r = .nic k ∨ r = .nin k

theorem niStem_iff (r : Base) : (niStem r).isSome = true ↔ NiStem r := by
  cases r <;> simp [niStem, NiStem]

def can (x : Input) : List Word :=
  emit x (activeCli x && ((niStem x.root).isSome ||
    [.lex "śri", .lex "dru", .lex "sru"].contains x.root)) [.put .can]

def Can (q : Query) : Prop :=
  AgentCli q.x ∧ (NiStem q.x.root ∨ q.x.root = .lex "śri" ∨ q.x.root = .lex "dru" ∨
    q.x.root = .lex "sru") ∧ Gives q .can

-- coverage: 3.1.48 | exactCan | Kartṛ luṅ replaces cli by caṅ for ṇi-final bases, śri, dru and sru.
-- reading: 3.1.48 | exactCan | Kāśikā includes ṇic and ṇiṅ, bare kam belongs to a separate supplement | Current base and its derivational boundary, role and ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactCan : RuleExact "3.1.48" (run can) Can := by
  refine ⟨fun q => ?_, ⟨trial {root := .nin "kam"} .can, by decide⟩,
    ⟨trial {root := .nic "kṛñ", meaning := .object, next := .lung .middle .third .du} .can,
      by decide⟩⟩
  simp [run_iff, can, put_iff, Can, activeCli_iff, niStem_iff, and_assoc]


def drinkGrow (x : Input) : List Word :=
  emit x (activeCli x && [.lex "dheṭ.drink", .lex "śvi.moveGrow"].contains x.root) (choose .can)

def DrinkGrow (q : Query) : Prop :=
  AgentCli q.x ∧ (q.x.root = .lex "dheṭ.drink" ∨ q.x.root = .lex "śvi.moveGrow") ∧
    Allows q .can

-- coverage: 3.1.49 | exactDrinkGrow | Offer caṅ and its omission for dheṭ and śvi before agent luṅ.
-- reading: 3.1.49 | exactDrinkGrow | Kāśikā, declining caṅ leaves further aṅ on śvi and sic lopa on dheṭ to other rules | Lexical entry, agent analysis and luṅ with cli | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactDrinkGrow : RuleExact "3.1.49" (run drinkGrow) DrinkGrow := by
  refine ⟨fun q => ?_, ⟨denial {root := .lex "śvi.moveGrow"} .can, by decide⟩,
    ⟨trial {root := .lex "dheṭ.drink", meaning := .object, next := .lung .middle .third .du}
      .can, by decide⟩⟩
  simp [run_iff, drinkGrow, choose_iff, DrinkGrow, activeCli_iff, and_assoc]

def gup (x : Input) : List Word :=
  emit x (activeCli x && x.vedic && x.root == .lex "gupū.protect") (choose .can)

def Gup (q : Query) : Prop :=
  AgentCli q.x ∧ q.x.vedic = true ∧ q.x.root = .lex "gupū.protect" ∧ Allows q .can

-- coverage: 3.1.50 | exactGup | Make caṅ optional for Vedic gupū without āya before agent luṅ.
-- reading: 3.1.50 | exactGup | Kāśikā and Nyāsa, gupū in protection alone, derived gopāya is a different dhātu | Register, derivative identity, role, cli and ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.50.htm
theorem exactGup : RuleExact "3.1.50" (run gup) Gup := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "gupū.protect", vedic := true} .can, by decide⟩,
    ⟨trial {root := .other "gupū+āya", vedic := true} .can, by decide⟩⟩
  simp [run_iff, gup, choose_iff, Gup, activeCli_iff, and_assoc]

def noCan (x : Input) : List Word :=
  let barred := ["ūna.diminish", "dhvan.sound", "il.impel", "ard.goAsk"]
  emit x (activeCli x && x.vedic && (niStem x.root).any (barred.contains ·)) [.exclude .can]

def CanException (r : Base) : Prop :=
  ∃ k, (r = .nic k ∨ r = .nin k) ∧
    (k = "ūna.diminish" ∨ k = "dhvan.sound" ∨ k = "il.impel" ∨ k = "ard.goAsk")

def NoCan (q : Query) : Prop :=
  AgentCli q.x ∧ q.x.vedic = true ∧ CanException q.x.root ∧ Veto q .can

-- coverage: 3.1.51 | exactNoCan | Veto caṅ for four Vedic ṇyanta families before agent luṅ.
-- reading: 3.1.51 | exactNoCan | Kāśikā, ṇi derivatives of ūna, dhvan, il and ard, undoing the 3.1.48 grant | Register, identity beneath ṇi, role, cli and luṅ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactNoCan : RuleExact "3.1.51" (run noCan) NoCan := by
  refine ⟨fun q => ?_, ⟨denial {root := .nic "dhvan.sound", vedic := true} .can, by decide⟩,
    ⟨denial {root := .nic "dhvan.sound"} .can, by decide⟩⟩
  cases h : q.x.root <;>
    simp [run_iff, noCan, veto_iff, NoCan, activeCli_iff, h, niStem, CanException, and_assoc]

def throwSpeak (x : Input) : List Word :=
  let entries := [Base.lex "asu.throw", .lex "vac.speak", .lex "vac.fromBrūñ",
    .lex "khyā.tell", .lex "khyā.fromCakṣiṅ"]
  emit x (activeCli x && entries.contains x.root) [.put .an]

def ThrowSpeak (q : Query) : Prop :=
  AgentCli q.x ∧
    (q.x.root = .lex "asu.throw" ∨ q.x.root = .lex "vac.speak" ∨
     q.x.root = .lex "vac.fromBrūñ" ∨ q.x.root = .lex "khyā.tell" ∨
     q.x.root = .lex "khyā.fromCakṣiṅ") ∧ Gives q .an

-- coverage: 3.1.52 | exactThrowSpeak | Give aṅ after asu in throwing, vac and khyā including the two substitutes.
-- reading: 3.1.52 | exactThrowSpeak | Kāśikā, kartari continues in both padas, the Vedic restriction ends | Current lexical analysis after any brūñ or cakṣiṅ substitute, role and luṅ with cli | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactThrowSpeak : RuleExact "3.1.52" (run throwSpeak) ThrowSpeak := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "asu.throw", preverbs := ["pari"], next := .lung .middle .third .sg} .an, by decide⟩,
    ⟨trial {root := .lex "as.be"} .an, by decide⟩⟩
  simp [run_iff, throwSpeak, put_iff, ThrowSpeak, activeCli_iff, and_assoc]

def lipFamily (x : Input) : Bool :=
  [.lex "lip.smear", .lex "sic.flow", .lex "hveñ.challenge"].contains x.root

def LipFamily (x : Input) : Prop :=
  x.root = .lex "lip.smear" ∨ x.root = .lex "sic.flow" ∨ x.root = .lex "hveñ.challenge"

theorem lipFamily_iff (x : Input) : lipFamily x = true ↔ LipFamily x := by
  simp [lipFamily, LipFamily]

def lip (x : Input) : List Word := emit x (activeCli x && lipFamily x) [.put .an]

def Lip (q : Query) : Prop := AgentCli q.x ∧ LipFamily q.x ∧ Gives q .an

-- coverage: 3.1.53 | exactLip | Grant aṅ after lip, sic or hveñ before agent luṅ.
-- reading: 3.1.53 | exactLip | Kāśikā, grant in both padas before middle optionality | Lexical entry, agent analysis, cli and ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactLip : RuleExact "3.1.53" (run lip) Lip := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "lip.smear"} .an, by decide⟩,
    ⟨trial {root := .lex "lip.smear"} .can, by decide⟩⟩
  simp [run_iff, lip, put_iff, Lip, activeCli_iff, lipFamily_iff, and_assoc]

def withPada (x : Input) (v : Pada) : Bool :=
  activeCli x && match x.next with
    | .lung w _ _ => w == v
    | _ => false

def PadaCli (x : Input) (v : Pada) : Prop :=
  x.current = some .cli ∧ Agent x ∧ ∃ p n, x.next = .lung v p n

theorem withPada_iff (x : Input) (v : Pada) : withPada x v = true ↔ PadaCli x v := by
  unfold withPada activeCli replacing PadaCli
  cases x.next <;> simp [isLung, asAgent_iff, and_assoc]

def lipMiddle (x : Input) : List Word :=
  emit x (withPada x .middle && lipFamily x) (choose .an)

def LipMiddle (q : Query) : Prop := PadaCli q.x .middle ∧ LipFamily q.x ∧ Allows q .an

-- coverage: 3.1.54 | exactLipMiddle | Give both acceptance and withdrawal of aṅ on the middle branch of lip, sic and hveñ.
-- reading: 3.1.54 | exactLipMiddle | Kāśikā, optionality on the preceding grant specifically in ātmanepada | Lexeme, role, slot and fully classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactLipMiddle : RuleExact "3.1.54" (run lipMiddle) LipMiddle := by
  refine ⟨fun q => ?_, ⟨denial {root := .lex "lip.smear", next := .lung .middle .third .sg}
      .an, by decide⟩,
    ⟨denial {root := .lex "lip.smear"} .an, by decide⟩⟩
  simp [run_iff, lipMiddle, choose_iff, LipMiddle, withPada_iff, lipFamily_iff, and_assoc]

def pus (x : Input) : List Word :=
  emit x (withPada x .para && ((x.groups.contains .pusadi && x.gana == .div) ||
    x.groups.contains .dyutadi || x.markers.contains .vocalicL)) [.put .an]

def Pus (q : Query) : Prop :=
  PadaCli q.x .para ∧ ((.pusadi ∈ q.x.groups ∧ q.x.gana = .div) ∨
    .dyutadi ∈ q.x.groups ∨ .vocalicL ∈ q.x.markers) ∧ Gives q .an

-- coverage: 3.1.55 | exactPus | Give aṅ in parasmaipada for divādi puṣādi, dyutādi or ḷdit.
-- reading: 3.1.55 | exactPus | Kāśikā excludes the bhvādi and kryādi subgroups of the same name | Independent gaṇa and subgroup membership, it markers, role and luṅ context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactPus : RuleExact "3.1.55" (run pus) Pus := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "puṣ", gana := .div, groups := [.pusadi]}
      .an, by decide⟩,
    ⟨trial {root := .lex "puṣ", gana := .kri, groups := [.pusadi]} .an, by decide⟩⟩
  simp [run_iff, pus, put_iff, Pus, withPada_iff, and_assoc, or_assoc]


/-- Separate mention restores the middle. The sarti and arti entries
are the motion roots of the reduplicating class, distinct from the
homonyms in bhvādi. See also [Bālamanoramā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.56.htm). -/
def motion (x : Input) : List Word :=
  emit x (activeCli x && [.lex "sṛ.hu.move", .lex "śāsu.instruct", .lex "ṛ.hu.move"].contains x.root)
    [.put .an]

def Motion (q : Query) : Prop :=
  AgentCli q.x ∧ (q.x.root = .lex "sṛ.hu.move" ∨ q.x.root = .lex "śāsu.instruct" ∨
    q.x.root = .lex "ṛ.hu.move") ∧ Gives q .an

-- coverage: 3.1.56 | exactMotion | Grant aṅ on sarti, śāsti and arti also in the middle.
-- reading: 3.1.56 | exactMotion | Kāśikā and Nyāsa on sam aranta, parasmaipada is carried forward for the following rule | Resolved lexical entries, cli and agent luṅ | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.56.htm
theorem exactMotion : RuleExact "3.1.56" (run motion) Motion := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "ṛ.hu.move", gana := .hu, preverbs := ["sam"], vedic := true, next := .lung .middle .third .pl} .an, by decide⟩,
    ⟨trial {root := .lex "śāsu.desire", preverbs := ["ā"]} .an, by decide⟩⟩
  simp [run_iff, motion, put_iff, Motion, activeCli_iff, and_assoc]

def ir (x : Input) : List Word :=
  emit x (withPada x .para && x.markers.contains .ir) (choose .an)

def Ir (q : Query) : Prop := PadaCli q.x .para ∧ .ir ∈ q.x.markers ∧ Allows q .an

-- coverage: 3.1.57 | exactIr | Make aṅ optional in agent parasmaipada luṅ with ir as it.
-- reading: 3.1.57 | exactIr | Kāśikā explicitly resumes the pada restriction, sic remains independently available | Upadeśa markers, role, slot and ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactIr : RuleExact "3.1.57" (run ir) Ir := by
  refine ⟨fun q => ?_, ⟨trial seeRoot .an, by decide⟩,
    ⟨trial {root := .lex "bhid", markers := [.ir], next := .lung .middle .third .sg}
      .an, by decide⟩⟩
  simp [run_iff, ir, choose_iff, Ir, withPada_iff, and_assoc]

example : run ksa (trial seeRoot .ksa) = true ∧ run drs (denial seeRoot .ksa) = true ∧
    run ir (trial seeRoot .an) = true ∧ run ir (denial seeRoot .an) = true ∧
    run sic (trial seeRoot .sic) = true := by decide

def age (x : Input) : List Word :=
  let roots := [Base.lex "jṝ.age", .lex "stambhu.sūtra", .lex "mrucu.move", .lex "mlucu.move",
    .lex "grucu.steal", .lex "glucu.steal", .lex "gluñcu.move", .lex "śvi.moveGrow"]
  emit x (withPada x .para && roots.contains x.root) (choose .an)

def Age (q : Query) : Prop :=
  PadaCli q.x .para ∧
    (q.x.root = .lex "jṝ.age" ∨ q.x.root = .lex "stambhu.sūtra" ∨
     q.x.root = .lex "mrucu.move" ∨ q.x.root = .lex "mlucu.move" ∨
     q.x.root = .lex "grucu.steal" ∨ q.x.root = .lex "glucu.steal" ∨
     q.x.root = .lex "gluñcu.move" ∨ q.x.root = .lex "śvi.moveGrow") ∧ Allows q .an

-- coverage: 3.1.58 | exactAge | Extend optional aṅ to the eight named entries from jṝ through śvi.
-- reading: 3.1.58 | exactAge | Kāśikā distinguishes glucu and gluñcu, retaining parasmaipada as in the pinned anuvṛtti | Lexeme including sūtra stambhu, role, cli and ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactAge : RuleExact "3.1.58" (run age) Age := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "gluñcu.move"} .an, by decide⟩,
    ⟨trial {root := .lex "glucu.steal"} .can, by decide⟩⟩
  simp [run_iff, age, choose_iff, Age, withPada_iff, and_assoc]

example : let s : Input := {root := .lex "śvi.moveGrow"}
    run drinkGrow (trial s .can) = true ∧ run drinkGrow (denial s .can) = true ∧
    run age (trial s .an) = true ∧ run age (denial s .an) = true ∧
    run sic (trial s .sic) = true := by decide

def vedicAn (x : Input) : List Word :=
  emit x (activeCli x && x.vedic &&
    [.lex "kṛñ", .lex "mṛṅ.die", .lex "dṛ.tear", .lex "ruh.arise"].contains x.root) [.put .an]

def VedicAn (q : Query) : Prop :=
  AgentCli q.x ∧ q.x.vedic = true ∧ (q.x.root = .lex "kṛñ" ∨ q.x.root = .lex "mṛṅ.die" ∨
    q.x.root = .lex "dṛ.tear" ∨ q.x.root = .lex "ruh.arise") ∧ Gives q .an

-- coverage: 3.1.59 | exactVedicAn | In Vedic agent luṅ prescribe aṅ for kṛ, mṛ, dṛ and ruh.
-- reading: 3.1.59 | exactVedicAn | Kāśikā with Nyāsa lexical distinctions, no continued optionality or parasmaipada restriction | Lexeme, register, cli, role and following ending | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.59.htm
theorem exactVedicAn : RuleExact "3.1.59" (run vedicAn) VedicAn := by
  refine ⟨fun q => ?_, ⟨trial {root := .lex "ruh.arise", vedic := true} .an, by decide⟩,
    ⟨trial {root := .lex "ruh.arise"} .an, by decide⟩⟩
  simp [run_iff, vedicAn, put_iff, VedicAn, activeCli_iff, and_assoc]

/-! Before ta. The ending is the ātmanepada third singular, not
the homophonous parasmaipada second plural. See [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.60.htm). -/

def ta (x : Input) : Bool :=
  replacing x && x.next == .lung .middle .third .sg

def Ta (x : Input) : Prop := x.current = some .cli ∧ x.next = .lung .middle .third .sg

theorem ta_iff (x : Input) : ta x = true ↔ Ta x := by
  unfold ta replacing Ta
  by_cases h : x.next = .lung .middle .third .sg <;> simp [h, isLung]

def middleTa (r : String) : Input := {root := .lex r, next := .lung .middle .third .sg}

def pad (x : Input) : List Word :=
  emit x (ta x && asAgent x && x.root == .lex "pad.move") [.put .cin]

def Pad (q : Query) : Prop := Ta q.x ∧ Agent q.x ∧ q.x.root = .lex "pad.move" ∧ Gives q .cin

-- coverage: 3.1.60 | exactPad | Replace cli by ciṇ after pad in motion before agent luṅ ta.
-- reading: 3.1.60 | exactPad | Prathamā-vṛtti carries kartari, Kāśikā takes ta as middle third singular | Identity, cli, role, pada, person and number | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/meta/articles/prathamA-vRttiH/3/
theorem exactPad : RuleExact "3.1.60" (run pad) Pad := by
  refine ⟨fun q => ?_, ⟨trial (middleTa "pad.move") .cin, by decide⟩,
    ⟨trial {root := .lex "pad.move", next := .lung .middle .third .du} .cin, by decide⟩⟩
  simp [run_iff, pad, put_iff, Pad, ta_iff, asAgent_iff, and_assoc]

def shine (x : Input) : List Word :=
  let roots := [Base.lex "dīp.shine", .lex "jan.arise", .lex "budh.div.know",
    .lex "pūr.fill", .lex "tāy.extendProtect", .lex "pyāy.grow"]
  emit x (ta x && asAgent x && roots.contains x.root) (choose .cin)

def Shine (q : Query) : Prop :=
  Ta q.x ∧ Agent q.x ∧
    (q.x.root = .lex "dīp.shine" ∨ q.x.root = .lex "jan.arise" ∨
     q.x.root = .lex "budh.div.know" ∨ q.x.root = .lex "pūr.fill" ∨
     q.x.root = .lex "tāy.extendProtect" ∨ q.x.root = .lex "pyāy.grow") ∧ Allows q .cin

-- coverage: 3.1.61 | exactShine | Offer ciṇ or withdrawal on six roots from dīp to pyāy in agent luṅ before ta.
-- reading: 3.1.61 | exactShine | Prathamā-vṛtti retains kartari, with Kāśikā lexical distinctions including budh avagamane | Lexeme, cli, role and classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/meta/articles/prathamA-vRttiH/3/
theorem exactShine : RuleExact "3.1.61" (run shine) Shine := by
  refine ⟨fun q => ?_, ⟨denial (middleTa "budh.div.know") .cin, by decide⟩,
    ⟨trial {root := .lex "jan.arise", next := .lung .para .second .pl} .cin, by decide⟩⟩
  simp [run_iff, shine, choose_iff, Shine, ta_iff, asAgent_iff, and_assoc]


def vowelFinal : Spelling → Bool
  | .vocalized _ _ [] => true
  | _ => false

def VowelFinal (s : Spelling) : Prop := ∃ p v, s = .vocalized p v []

theorem vowelFinal_iff (s : Spelling) : vowelFinal s = true ↔ VowelFinal s := by
  match s with
  | .unvocalized _ | .vocalized _ _ (_ :: _) => simp [vowelFinal, VowelFinal]
  | .vocalized p v [] => exact iff_of_true rfl ⟨p, v, rfl⟩

def selfVowel (x : Input) : List Word :=
  emit x (ta x && x.meaning == .objectAgent && vowelFinal x.form) (choose .cin)

def SelfVowel (q : Query) : Prop :=
  Ta q.x ∧ q.x.meaning = .objectAgent ∧ VowelFinal q.x.form ∧ Allows q .cin

def mat : Input :=
  {middleTa "kṛñ" with form := .vocalized [.c "k"] .rv [], meaning := .objectAgent}

-- coverage: 3.1.62 | exactSelfVowel | Make ciṇ optional for vowel-final bases before karmakartṛ luṅ ta.
-- reading: 3.1.62 | exactSelfVowel | Kāśikā prāptavibhāṣā on the transferred object grant, excluding ordinary passives | Upstream karmakartṛ analysis, terminal segments, slot and classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSelfVowel : RuleExact "3.1.62" (run selfVowel) SelfVowel := by
  refine ⟨fun q => ?_, ⟨denial mat .cin, by decide⟩,
    ⟨denial {mat with meaning := .object} .cin, by decide⟩⟩
  simp [run_iff, selfVowel, choose_iff, SelfVowel, ta_iff, vowelFinal_iff, and_assoc]

def selfDuh (x : Input) : List Word :=
  emit x (ta x && x.meaning == .objectAgent && x.root == .lex "duh.fill") (choose .cin)

def SelfDuh (q : Query) : Prop :=
  Ta q.x ∧ q.x.meaning = .objectAgent ∧ q.x.root = .lex "duh.fill" ∧ Allows q .cin

def cow : Input := {duh with next := .lung .middle .third .sg, meaning := .objectAgent}

-- coverage: 3.1.63 | exactSelfDuh | Offer ciṇ and its withdrawal on karmakartṛ duh before luṅ ta.
-- reading: 3.1.63 | exactSelfDuh | Kāśikā, duh prapūraṇe has this specific option even under 3.1.89 | Lexeme, upstream karmakartṛ analysis, cli and classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSelfDuh : RuleExact "3.1.63" (run selfDuh) SelfDuh := by
  refine ⟨fun q => ?_, ⟨trial cow .cin, by decide⟩,
    ⟨denial {cow with meaning := .object} .cin, by decide⟩⟩
  simp [run_iff, selfDuh, choose_iff, SelfDuh, ta_iff, and_assoc]

def selfRudh (x : Input) : List Word :=
  emit x (ta x && x.meaning == .objectAgent && x.root == .lex "rudhir.obstruct") [.exclude .cin]

def SelfRudh (q : Query) : Prop :=
  Ta q.x ∧ q.x.meaning = .objectAgent ∧ q.x.root = .lex "rudhir.obstruct" ∧ Veto q .cin

-- coverage: 3.1.64 | exactSelfRudh | For karmakartṛ rudh veto ciṇ before luṅ ta.
-- reading: 3.1.64 | exactSelfRudh | Kāśikā, obstruction root, excluding the ordinary passive | Lexeme, upstream karmakartṛ analysis, slot and classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSelfRudh : RuleExact "3.1.64" (run selfRudh) SelfRudh := by
  refine ⟨fun q => ?_, ⟨denial {middleTa "rudhir.obstruct" with meaning := .objectAgent}
      .cin, by decide⟩,
    ⟨denial {middleTa "rudhir.obstruct" with meaning := .object} .cin, by decide⟩⟩
  simp [run_iff, selfRudh, veto_iff, SelfRudh, ta_iff, and_assoc]

def tap (x : Input) : List Word :=
  emit x (ta x && x.root == .lex "tap.heat" &&
    (x.meaning == .objectAgent || x.senses.contains .regret)) [.exclude .cin]

def Tap (q : Query) : Prop :=
  Ta q.x ∧ q.x.root = .lex "tap.heat" ∧
    (q.x.meaning = .objectAgent ∨ .regret ∈ q.x.senses) ∧ Veto q .cin

-- coverage: 3.1.65 | exactTap | Exclude ciṇ after tap before luṅ ta in karmakartṛ or in the regret sense.
-- reading: 3.1.65 | exactTap | Kāśikā takes anutāpa independently, including action and object, with no obligatory preverb test | Lexeme, role, sense, cli and classified ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactTap : RuleExact "3.1.65" (run tap) Tap := by
  refine ⟨fun q => ?_, ⟨denial {middleTa "tap.heat" with senses := [.regret], meaning := .action}
      .cin, by decide⟩,
    ⟨denial {middleTa "tap.heat" with meaning := .object} .cin, by decide⟩⟩
  simp [run_iff, tap, veto_iff, Tap, ta_iff, and_assoc]

example : run tap (denial {middleTa "tap.heat" with meaning := .objectAgent} .cin) = true :=
  by decide

def actionOrObject (x : Input) : Bool := [.action, .object, .objectAgent].contains x.meaning

def ActionOrObject (x : Input) : Prop :=
  x.meaning = .action ∨ x.meaning = .object ∨ x.meaning = .objectAgent

theorem actionOrObject_iff (x : Input) : actionOrObject x = true ↔ ActionOrObject x := by
  simp [actionOrObject, ActionOrObject]

def cin (x : Input) : List Word := emit x (ta x && actionOrObject x) [.put .cin]

def Cin (q : Query) : Prop := Ta q.x ∧ ActionOrObject q.x ∧ Gives q .cin

-- coverage: 3.1.66 | exactCin | Give ciṇ as the bhāva or karman substitute of cli before luṅ ta.
-- reading: 3.1.66 | exactCin | Kāśikā general grant including object treatment of karmakartṛ, prior to restrictions | Object treatment, role, slot, pada, person and number | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactCin : RuleExact "3.1.66" (run cin) Cin := by
  refine ⟨fun q => ?_, ⟨trial {middleTa "kṛñ" with meaning := .object} .cin, by decide⟩,
    ⟨trial {root := .lex "kṛñ", meaning := .object, next := .lung .middle .third .du}
      .cin, by decide⟩⟩
  simp [run_iff, cin, put_iff, Cin, ta_iff, actionOrObject_iff, and_assoc]

example : run cin (trial mat .cin) = true ∧ run selfVowel (denial mat .cin) = true ∧
    run cin (trial {mat with meaning := .object} .cin) = true ∧
    run selfVowel (denial {mat with meaning := .object} .cin) = false := by decide

/-! For the next family, sārvadhātuka status is a grammatical
classification of what follows, independent of its spelling and
available for nonfinite suffixes as well. -/

def vacant (x : Input) : Bool := x.sarva && x.current.isNone

def Vacant (x : Input) : Prop := x.sarva = true ∧ x.current = none

theorem vacant_iff (x : Input) : vacant x = true ↔ Vacant x := by simp [vacant, Vacant]

def finiteExample (root : String) (gana : Class := .bhu) : Input :=
  {root := .lex root, gana, current := none, next := .other "tip", sarva := true}

def yak (x : Input) : List Word := emit x (vacant x && actionOrObject x) [.put .yak]

def Yak (q : Query) : Prop := Vacant q.x ∧ ActionOrObject q.x ∧ Gives q .yak

-- coverage: 3.1.67 | exactYak | Insert yak in bhāva and karman before a sārvadhātuka suffix.
-- reading: 3.1.67 | exactYak | Kāśikā, including the explicit karmakartṛ supplement as a grant before 3.1.89 | Role, upstream object treatment, suffix classification and vacant slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactYak : RuleExact "3.1.67" (run yak) Yak := by
  refine ⟨fun q => ?_, ⟨trial {finiteExample "kṛñ" .tan with next := .other "ta", meaning := .object}
      .yak, by decide⟩,
    ⟨trial (finiteExample "kṛñ" .tan) .yak, by decide⟩⟩
  simp [run_iff, yak, put_iff, Yak, vacant_iff, actionOrObject_iff, and_assoc]

def stem (x : Input) : Bool := vacant x && asAgent x

def Stem (x : Input) : Prop := Vacant x ∧ Agent x

theorem stem_iff (x : Input) : stem x = true ↔ Stem x := by
  simp [stem, Stem, vacant_iff, asAgent_iff]

def sap (x : Input) : List Word := emit x (stem x) [.put .sap]

def Sap (q : Query) : Prop := Stem q.x ∧ Gives q .sap

-- coverage: 3.1.68 | exactSap | Give śap before an agent sārvadhātuka suffix.
-- reading: 3.1.68 | exactSap | Kāśikā, ordinary agent grant before class-specific exceptions and transferred object effects | Role, following classification and current slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSap : RuleExact "3.1.68" (run sap) Sap := by
  refine ⟨fun q => ?_, ⟨trial (finiteExample "pac") .sap, by decide⟩,
    ⟨trial {finiteExample "pac" with next := .other "ta", meaning := .object} .sap, by decide⟩⟩
  simp [run_iff, sap, put_iff, Sap, stem_iff]

def forClass (g : Class) (m : Marker) (x : Input) : List Word :=
  emit x (stem x && x.gana == g) [.put m]

theorem class_iff (g : Class) (m : Marker) (q : Query) :
    run (forClass g m) q = true ↔ Stem q.x ∧ q.x.gana = g ∧ Gives q m := by
  simp [run_iff, forClass, put_iff, stem_iff, and_assoc]

def Divadi (q : Query) : Prop := Stem q.x ∧ q.x.gana = .div ∧ Gives q .syan

-- coverage: 3.1.69 | exactDivadi | Give śyan after divādi before an agent sārvadhātuka suffix.
-- reading: 3.1.69 | exactDivadi | Kāśikā, class prescription overriding śap before particular options | Full gaṇa classification of the analyzed base, role, slot and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactDivadi : RuleExact "3.1.69" (run (forClass .div .syan)) Divadi := by
  exact ⟨class_iff .div .syan, ⟨trial (finiteExample "div" .div) .syan, by decide⟩,
    ⟨trial (finiteExample "pac") .syan, by decide⟩⟩


def shineGroup (x : Input) : List Word :=
  let roots := [Base.lex "bhrāś.shine", .lex "bhlāś.shine", .lex "bhramu.unsteady",
    .lex "bhramu.move", .lex "kramu.step", .lex "klamu.weary", .lex "trasī.fear",
    .lex "truṭī.cut", .lex "laṣ.desire"]
  emit x (stem x && roots.contains x.root) [.put .syan, .put .sap]

def ShineGroup (q : Query) : Prop :=
  Stem q.x ∧ (q.x.root = .lex "bhrāś.shine" ∨ q.x.root = .lex "bhlāś.shine" ∨
    q.x.root = .lex "bhramu.unsteady" ∨ q.x.root = .lex "bhramu.move" ∨
    q.x.root = .lex "kramu.step" ∨ q.x.root = .lex "klamu.weary" ∨
    q.x.root = .lex "trasī.fear" ∨ q.x.root = .lex "truṭī.cut" ∨
    q.x.root = .lex "laṣ.desire") ∧ (Gives q .syan ∨ Gives q .sap)

-- coverage: 3.1.70 | exactShineGroup | Allow both śyan and śap on all listed roots, including both entries for bhramu.
-- reading: 3.1.70 | exactShineGroup | Kāśikā ubhayatravibhāṣā before agent sārvadhātuka, covering both existing and new śyan | Resolved lexical entries including the two motion senses, role, slot and following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactShineGroup : RuleExact "3.1.70" (run shineGroup) ShineGroup := by
  refine ⟨fun q => ?_, ⟨trial (finiteExample "bhramu.move") .syan, by decide⟩,
    ⟨trial (finiteExample "bhramu.unsteady" .div) .snu, by decide⟩⟩
  simp [run_iff, shineGroup, pair_iff, ShineGroup, stem_iff, and_assoc]

def unprefixed (x : Input) : List Word :=
  emit x (stem x && x.root == .lex "yasu.effort" && x.preverbs.isEmpty) [.put .syan, .put .sap]

def Unprefixed (q : Query) : Prop :=
  Stem q.x ∧ q.x.root = .lex "yasu.effort" ∧ q.x.preverbs = [] ∧
    (Gives q .syan ∨ Gives q .sap)

def yas := finiteExample "yasu.effort" .div

-- coverage: 3.1.71 | exactUnprefixed | On unprefixed divādi yas in effort permit both śyan and śap.
-- reading: 3.1.71 | exactUnprefixed | Kāśikā option on the existing śyan grant before agent sārvadhātuka | Lexical entry, ordered preverbs, role, slot and following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactUnprefixed : RuleExact "3.1.71" (run unprefixed) Unprefixed := by
  refine ⟨fun q => ?_, ⟨trial yas .sap, by decide⟩,
    ⟨trial {yas with preverbs := ["pra"]} .sap, by decide⟩⟩
  simp [run_iff, unprefixed, pair_iff, Unprefixed, stem_iff, and_assoc]

def samYas (x : Input) : List Word :=
  emit x (stem x && x.root == .lex "yasu.effort" && x.preverbs.getLast? == some "sam")
    [.put .syan, .put .sap]

def SamYas (q : Query) : Prop :=
  Stem q.x ∧ q.x.root = .lex "yasu.effort" ∧ (∃ p, q.x.preverbs = p ++ ["sam"]) ∧
    (Gives q .syan ∨ Gives q .sap)

-- coverage: 3.1.72 | exactSamYas | Offer śyan and śap after yas immediately preceded by sam.
-- reading: 3.1.72 | exactSamYas | Kāśikā sampūrva, the adjacent preverb suffices regardless of earlier ones | Lexical entry, ordered preverbs, agent sārvadhātuka and current slot | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSamYas : RuleExact "3.1.72" (run samYas) SamYas := by
  refine ⟨fun q => ?_, ⟨trial {yas with preverbs := ["sam"]} .sap, by decide⟩,
    ⟨trial {yas with preverbs := ["sam", "pra"]} .sap, by decide⟩⟩
  simp [run_iff, samYas, pair_iff, SamYas, stem_iff, List.getLast?_eq_some_iff, and_assoc]

example : run samYas (trial {yas with preverbs := ["pra", "sam"]} .sap) = true := by decide

def Svadi (q : Query) : Prop := Stem q.x ∧ q.x.gana = .su ∧ Gives q .snu

-- coverage: 3.1.73 | exactSvadi | Give śnu to svādi before an agent sārvadhātuka suffix.
-- reading: 3.1.73 | exactSvadi | Kāśikā class-specific substitute for the ordinary śap prescription | Full lexical class, role, slot and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSvadi : RuleExact "3.1.73" (run (forClass .su .snu)) Svadi := by
  exact ⟨class_iff .su .snu, ⟨trial (finiteExample "ṣuñ" .su) .snu, by decide⟩,
    ⟨trial (finiteExample "div" .div) .snu, by decide⟩⟩

theorem conditional (q : Query) (b : Bool) (ws : List Word) :
    q.out ∈ (if b then ws else []) ↔ b = true ∧ q.out ∈ ws := by
  cases b <;> simp

def hear (x : Input) : List Word :=
  if stem x && x.root == .lex "śru.hear" then
    [shape x [.c "ś", .v .rv] [] .snu]
  else []

def Hear (q : Query) : Prop :=
  Stem q.x ∧ q.x.root = .lex "śru.hear" ∧ StringAt q [.c "ś", .v .rv] [] .snu

def ear : Input := {finiteExample "śru.hear" with form := .vocalized [.c "ś", .c "r"] .u []}

-- coverage: 3.1.74 | exactHear | Jointly replace śru by śṛ and give śnu before agent sārvadhātuka.
-- reading: 3.1.74 | exactHear | Kāśikā simultaneous prescription, excluding unchanged śru with the new suffix | Lexical identity, role, current slot and following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactHear : RuleExact "3.1.74" (run hear) Hear := by
  refine ⟨fun q => ?_, ⟨⟨ear, shape ear [.c "ś", .v .rv] [] .snu⟩, by decide⟩,
    ⟨trial ear .snu, by decide⟩⟩
  simp [run_iff, hear, conditional, Hear, shape_iff, stem_iff, and_assoc]

def aks (x : Input) : List Word :=
  emit x (stem x && x.root == .lex "akṣū.pervade") [.put .snu, .put .sap]

def Aks (q : Query) : Prop :=
  Stem q.x ∧ q.x.root = .lex "akṣū.pervade" ∧ (Gives q .snu ∨ Gives q .sap)

-- coverage: 3.1.75 | exactAks | Give śnu and śap as alternatives on akṣū before agent sārvadhātuka.
-- reading: 3.1.75 | exactAks | Kāśikā, specifically the bhvādi root of pervasion | Root identity, role, current slot and following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactAks : RuleExact "3.1.75" (run aks) Aks := by
  refine ⟨fun q => ?_, ⟨trial (finiteExample "akṣū.pervade") .snu, by decide⟩,
    ⟨trial (finiteExample "takṣū") .snu, by decide⟩⟩
  simp [run_iff, aks, pair_iff, Aks, stem_iff, and_assoc]

def taks (x : Input) : List Word :=
  emit x (stem x && x.root == .lex "takṣū" && x.senses.contains .makingThin)
    [.put .snu, .put .sap]

def Taks (q : Query) : Prop :=
  Stem q.x ∧ q.x.root = .lex "takṣū" ∧ .makingThin ∈ q.x.senses ∧ (Gives q .snu ∨ Gives q .sap)

-- coverage: 3.1.76 | exactTaks | For takṣū in thinning offer śnu and śap before agent sārvadhātuka.
-- reading: 3.1.76 | exactTaks | Kāśikā, actual sense required beyond the lexical entry, without extending to tvakṣū | Root identity, intended meaning, role, current slot and following suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactTaks : RuleExact "3.1.76" (run taks) Taks := by
  refine ⟨fun q => ?_, ⟨trial {finiteExample "takṣū" with senses := [.makingThin]} .snu, by decide⟩,
    ⟨trial (finiteExample "takṣū") .snu, by decide⟩⟩
  simp [run_iff, taks, pair_iff, Taks, stem_iff, and_assoc]

example : run taks (trial {finiteExample "tvakṣū" with senses := [.makingThin]} .snu) = false :=
  by decide

def Tudadi (q : Query) : Prop := Stem q.x ∧ q.x.gana = .tud ∧ Gives q .sa

-- coverage: 3.1.77 | exactTudadi | Give śa to tudādi before an agent sārvadhātuka suffix.
-- reading: 3.1.77 | exactTudadi | Kāśikā, śa distinguished from śap even before marker erasure | Full lexical class, role, slot and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactTudadi : RuleExact "3.1.77" (run (forClass .tud .sa)) Tudadi := by
  exact ⟨class_iff .tud .sa, ⟨trial (finiteExample "tud" .tud) .sa, by decide⟩,
    ⟨trial (finiteExample "tud" .tud) .sap, by decide⟩⟩


/-- śnam is m-it. Its position is after the last vowel under 1.1.47.
A coda of any length therefore follows it. A purported rudhādi spelling
without a vowel has no such insertion site. -/
def infixSnam (x : Input) : List Word :=
  if stem x && x.gana == .rudh then
    match x.form with
    | .vocalized p v cs => [shape x (p ++ [.v v]) (cs.map Sound.c) .snam]
    | .unvocalized _ => []
  else []

def Rudhadi (q : Query) : Prop :=
  Stem q.x ∧ q.x.gana = .rudh ∧
    ∃ p v cs, q.x.form = .vocalized p v cs ∧
      StringAt q (p ++ [.v v]) (cs.map Sound.c) .snam

def obstruct : Input :=
  {finiteExample "rudhir.obstruct" .rudh with form := .vocalized [.c "r"] .u ["dh"]}

-- coverage: 3.1.78 | exactRudhadi | Insert śnam after the final vowel of the rudhādi base before agent sārvadhātuka.
-- reading: 3.1.78 | exactRudhadi | Kāśikā and Tattvabodhinī on the m-it placement, before marker deletion | Full lexical class, segmented spelling, role, current slot and suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.78.htm
theorem exactRudhadi : RuleExact "3.1.78" (run infixSnam) Rudhadi := by
  refine ⟨fun q => ?_,
    ⟨⟨obstruct, shape obstruct [.c "r", .v .u] [.c "dh"] .snam⟩, by decide⟩,
    ⟨trial obstruct .snam, by decide⟩⟩
  cases h : q.x.form with
  | unvocalized cs => simp [run_iff, infixSnam, conditional, Rudhadi, h]
  | vocalized p v cs =>
    simp [run_iff, infixSnam, conditional, Rudhadi, h, stem_iff, shape_iff, and_assoc]

/-- We take the direct wording of the Siddhāntakaumudī here. The
additional Kāśikā inference about the reach of other tanādi operations,
such as sic deletion in 2.4.79, is a different interpretive question. -/
def tan (x : Input) : List Word :=
  emit x (stem x && (x.gana == .tan || x.root == .lex "kṛñ")) [.put .u]

def Tan (q : Query) : Prop :=
  Stem q.x ∧ (q.x.gana = .tan ∨ q.x.root = .lex "kṛñ") ∧ Gives q .u

-- coverage: 3.1.79 | exactTan | Supply u to tanādi and specifically kṛñ before agent sārvadhātuka.
-- reading: 3.1.79 | exactTan | Siddhāntakaumudī on the direct u prescription for the two named sources | Analyzed class and lexical entry, role, current slot and following suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
theorem exactTan : RuleExact "3.1.79" (run tan) Tan := by
  refine ⟨fun q => ?_, ⟨trial (finiteExample "tan" .tan) .u, by decide⟩,
    ⟨trial (finiteExample "tud" .tud) .u, by decide⟩⟩
  simp [run_iff, tan, put_iff, Tan, stem_iff, and_assoc]

example : run tan (trial {finiteExample "kṛñ" .tan with next := .other "śatṛ"} .u) = true :=
  by decide

/-- The roots dhivi and kṛvi have undergone num. Replace the final
v by short a and insert u in a single proposal. The a remains present
at this stage, before 6.4.48. -/
def replaceV (x : Input) : List Word :=
  let s := spell x.form
  if stem x && [.lex "dhivi.please", .lex "kṛvi.harmMake"].contains x.root &&
      s.getLast? == some (.c "v") then
    [shape x (s.dropLast ++ [.v .a]) [] .u]
  else []

def ReplaceV (q : Query) : Prop :=
  Stem q.x ∧ (q.x.root = .lex "dhivi.please" ∨ q.x.root = .lex "kṛvi.harmMake") ∧
    ∃ p, spell q.x.form = p ++ [.c "v"] ∧ StringAt q (p ++ [.v .a]) [] .u

def please : Input :=
  {finiteExample "dhivi.please" with form := .vocalized [.c "dh"] .i ["n", "v"]}

-- coverage: 3.1.80 | exactReplaceV | Replace the last v of dhinv and kṛṇv by a in conjunction with u.
-- reading: 3.1.80 | exactReplaceV | Kāśikā and Bālamanoramā, both changes required before agent sārvadhātuka | Resolved roots and spelling after num, role, slot and following suffix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.80.htm
theorem exactReplaceV : RuleExact "3.1.80" (run replaceV) ReplaceV := by
  refine ⟨fun q => ?_,
    ⟨⟨please, shape please [.c "dh", .v .i, .c "n", .v .a] [] .u⟩, by decide⟩,
    ⟨trial please .u, by decide⟩⟩
  simp [run_iff, replaceV, conditional, ReplaceV, stem_iff, shape_iff, and_assoc,
    List.getLast?_eq_some_iff]
  intro _ _
  constructor
  · rintro ⟨⟨p, hp⟩, ho⟩
    exact ⟨p, hp, by simpa [hp] using ho⟩
  · rintro ⟨p, hp, ho⟩
    exact ⟨⟨p, hp⟩, by simpa [hp] using ho⟩

def Kryadi (q : Query) : Prop := Stem q.x ∧ q.x.gana = .kri ∧ Gives q .sna

-- coverage: 3.1.81 | exactKryadi | Give śnā after kryādi before agent sārvadhātuka.
-- reading: 3.1.81 | exactKryadi | Kāśikā class prescription before separate śnā substitutes | Full lexical class, role, current slot and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKryadi : RuleExact "3.1.81" (run (forClass .kri .sna)) Kryadi := by
  exact ⟨class_iff .kri .sna, ⟨trial (finiteExample "krīñ" .kri) .sna, by decide⟩,
    ⟨trial (finiteExample "krīñ" .kri) .snu, by decide⟩⟩

def stambh (x : Input) : List Word :=
  let roots := [Base.lex "stambhu.sūtra", .lex "stumbhu.sūtra", .lex "skambhu.sūtra",
    .lex "skumbhu.sūtra", .lex "skuñ.āpravaṇa"]
  emit x (stem x && roots.contains x.root) [.put .snu, .put .sna]

def Stambh (q : Query) : Prop :=
  Stem q.x ∧ (q.x.root = .lex "stambhu.sūtra" ∨ q.x.root = .lex "stumbhu.sūtra" ∨
    q.x.root = .lex "skambhu.sūtra" ∨ q.x.root = .lex "skumbhu.sūtra" ∨
    q.x.root = .lex "skuñ.āpravaṇa") ∧ (Gives q .snu ∨ Gives q .sna)

-- coverage: 3.1.82 | exactStambh | Give both śnu and śnā on the four sūtra roots and skuñ.
-- reading: 3.1.82 | exactStambh | Kāśikā, ca retains śnā before agent sārvadhātuka, treating the first four as distinct sūtra entries | Lexical identity, role, current slot and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactStambh : RuleExact "3.1.82" (run stambh) Stambh := by
  refine ⟨fun q => ?_, ⟨trial (finiteExample "stambhu.sūtra") .snu, by decide⟩,
    ⟨trial (finiteExample "stambhu.sūtra") .sap, by decide⟩⟩
  simp [run_iff, stambh, pair_iff, Stambh, stem_iff, and_assoc]


/-! The next two rules act on an existing śnā, not on a vacant slot.
The imperative hi is supplied as the analyzed following ending. Its
sārvadhātuka status is already implicit in that identity. -/

def consonantFinal : Spelling → Bool
  | .vocalized _ _ cs | .unvocalized cs => !cs.isEmpty

def ConsonantFinal (s : Spelling) : Prop :=
  ∃ c cs, s = .unvocalized (c :: cs) ∨ ∃ p v, s = .vocalized p v (c :: cs)

theorem consonantFinal_iff (s : Spelling) : consonantFinal s = true ↔ ConsonantFinal s := by
  match s with
  | .unvocalized [] | .vocalized _ _ [] => simp [consonantFinal, ConsonantFinal]
  | .unvocalized (c :: cs) => exact iff_of_true rfl ⟨c, cs, .inl rfl⟩
  | .vocalized p v (c :: cs) => exact iff_of_true rfl ⟨c, cs, .inr ⟨p, v, rfl⟩⟩

def imperative (x : Input) : Bool :=
  asAgent x && x.current == some .sna && x.next == .hi

def Imperative (x : Input) : Prop :=
  Agent x ∧ x.current = some .sna ∧ x.next = .hi

theorem imperative_iff (x : Input) : imperative x = true ↔ Imperative x := by
  simp [imperative, Imperative, asAgent_iff, and_assoc]

def sanac (x : Input) : List Word :=
  emit x (imperative x && consonantFinal x.form) [.put .sanac]

def Sanac (q : Query) : Prop :=
  Imperative q.x ∧ ConsonantFinal q.x.form ∧ Gives q .sanac

def steal : Input :=
  {finiteExample "muṣ" .kri with form := .vocalized [.c "m"] .u ["ṣ"], current := some .sna, next := .hi}

def buy : Input :=
  {finiteExample "krīñ" .kri with form := .vocalized [.c "k", .c "r"] .longI [], current := some .sna, next := .hi}

-- coverage: 3.1.83 | exactSanac | Replace śnā after a consonant by śānac when hi follows.
-- reading: 3.1.83 | exactSanac | Kāśikā, substitution in an existing agent construction, preserving the marked substitute before phonology | Radical spelling, role, current slot and imperative ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSanac : RuleExact "3.1.83" (run sanac) Sanac := by
  refine ⟨fun q => ?_, ⟨trial steal .sanac, by decide⟩, ⟨trial buy .sanac, by decide⟩⟩
  simp [run_iff, sanac, put_iff, Sanac, imperative_iff, consonantFinal_iff, and_assoc]

/-- The Sanskrit explanation explicitly discontinues halaḥ. This is
also the dependency list of the pinned corpus. The narrower reading
retaining halaḥ, as in the English gloss, would differ on buy below. -/
def sayac (x : Input) : List Word :=
  emit x (imperative x && x.vedic) [.put .sayac, .put .sanac]

def Sayac (q : Query) : Prop :=
  Imperative q.x ∧ q.x.vedic = true ∧ (Gives q .sayac ∨ Gives q .sanac)

-- coverage: 3.1.84 | exactSayac | In Vedic usage replace agent śnā before hi by śāyac or śānac.
-- reading: 3.1.84 | exactSayac | Sanskrit Vidya Sanskrit explanation explicitly drops halaḥ, retaining śnā, hi and both alternatives | Register, role, existing slot and following imperative ending | https://sanskritvidya.com/panini/3/1/84
theorem exactSayac : RuleExact "3.1.84" (run sayac) Sayac := by
  refine ⟨fun q => ?_, ⟨trial {steal with vedic := true} .sayac, by decide⟩,
    ⟨trial steal .sayac, by decide⟩⟩
  simp [run_iff, sayac, pair_iff, Sayac, imperative_iff, and_assoc]

example : run sayac (trial {buy with vedic := true} .sanac) = true ∧
    run sayac (trial {buy with vedic := true} .sayac) = true ∧
    run sayac (trial {buy with vedic := true, next := .other "tip"} .sayac) = false :=
  by decide

end Panini.Certified.PastStems
