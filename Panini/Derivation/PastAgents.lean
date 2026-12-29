import Panini.Batch.B008
import Panini.Batch.B044
import Panini.Batch.B175
import Panini.Derivation.VerbalCompound
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction

/-!
# Retrospective compounds with a specified referent, 3.2.84–96

Evaluate an analysed event over a closed interval relative to speech.
We require the entire interval to be past. Keep the role of the referent
distinct from the role of the supporting expression. For ci, the agent
building a fire and an altar called after a bird share a final member.

Inputs are compound-ready first members, a root in its specified sense,
a reading and, where relevant, censure and a Vedic register. The
retrospective han vocabulary and the samples for bahulam are those of
VerbalCompound. We follow the Kāśikā's censure condition for han and
vi + krī. The two parent examples are modeled only in chandas. No
prediction is made here about other uses of those nouns, other past
suffixes, accent or the acceptability of an arbitrary supplied analysis.
The output includes stems and a citation nominative singular, using
masculine agreement and the voiceless spelling of final t at pause.

Kāśikā and Nyāsa, especially the restriction at 87, the two parent
alternatives at 88, the second karman at 92 and 93, and the understood
causative sense at 95
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.89.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.90.htm
* https://sanskritvidya.com/hi/panini/3/2/91
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.96.htm

The derivations use the operations illustrated at
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

namespace Panini.Derivation.PastAgents

open Batch Grammar
open B043 (Register Assessment)
open B044 (Window Role)

inductive Suffix where
  | kvip | kvanip | ini | nini | an
  deriving DecidableEq, Repr

/-- The citations have nasalized indicatory i where applicable. -/
def taught (a : Suffix) : List B008.Phone :=
  let k := B008.Phone.c (.stop .velar .voiceless)
  let p := B008.Phone.c (.stop .labial .voiceless)
  let n := B008.Phone.c (.stop .dental .nasal)
  let retro := B008.Phone.c (.stop .retroflex .nasal)
  let mark := B008.Phone.v .i .unspecified true
  match a with
  | .kvip => [k, .c .v, mark, p]
  | .kvanip => [k, .c .v, B008.oral .a, n, mark, p]
  | .ini => [B008.oral .i, n, mark]
  | .nini => [retro, B008.oral .i, n, mark]
  | .an => [B008.oral .a, retro]

def readSound : B008.Phone → Option Sound
  | .c .v => some .v
  | .c (.stop .velar .voiceless) => some .k
  | .c (.stop .labial .voiceless) => some .p
  | .c (.stop .dental .nasal) => some .n
  | .c (.stop .retroflex .nasal) => some .«ṇ»
  | .v .a _ _ => some .a
  | .v .i _ _ => some .i
  | _ => none

def affix (a : Suffix) : B126.Affix :=
  let pieces := B008.analyse (.affix false false) (taught a)
  let markers := (pieces.flatMap B008.Piece.lost).filterMap readSound
  let body := (pieces.flatMap B008.Piece.overt).filterMap readSound
  ⟨.krt, markers, body.map B126.Phone.p⟩

def letters (xs : B126.Form) := xs.map (B175.code ∘ B126.Phone.radical)
def residue (a : Suffix) := letters (B126.viResidue (affix a).body)

-- connects: Panini.Batch.B008 | Panini.Batch.B126 | markers | The lost p conditions tuk independently of the singleton v deletion.
-- coverage: 1.3.2 | markers | The taught nasalized i of these four kṛts is removed with the markers.
-- coverage: 6.1.67 | markers | Only kvip loses the entire audible residue among these five suffixes.
theorem markers (a : Suffix) :
    ((B008.analyse (.affix false false) (taught a)).flatMap B008.Piece.lost).mapM
      readSound = some (affix a).markers ∧
    (B008.surface (.affix false false) (taught a)).mapM readSound =
      some ((affix a).body.map B126.Phone.radical) ∧
    (Sound.i ∈ (affix a).markers ↔ a ≠ .an) ∧
    (Sound.p ∈ (affix a).markers ↔ a = .kvip ∨ a = .kvanip) ∧
    (residue a = [] ↔ a = .kvip) := by
  cases a <;> decide

/-- The strong and nominative operations below take SLP1. In this
inventory all phones entering letters are short or consonants. -/
def attach (pre : B126.Form) (x : Sound) (a : Suffix) : List Char :=
  letters (B126.beforeKrt pre (.p x) (affix a)) ++ residue a

-- coverage: 6.1.71 | two_tuk | Both p-marked suffixes supply t on short kṛ, but only one also supplies van.
-- connects: Panini.Batch.B008 | Panini.Batch.B043 | two_tuk | Taught kvip followed by tuk and loss agrees with the recorded sut and cit members.
theorem two_tuk :
    attach [.p .k] .«ṛ» .kvip = "kft".toList ∧
    attach [.p .k] .«ṛ» .kvanip = "kftvan".toList ∧
    attach [.p .y, .p .u] .dh .kvanip = "yuDvan".toList ∧
    String.mk (attach [.p .s] .u .kvip) = B043.kvipMember .su ∧
    String.mk (attach [.p .c] .i .kvip) = B043.kvipMember .ci := by decide

def yaj (a : Suffix) :=
  let base := if Sound.«ṇ» ∈ (affix a).markers then
    B170.strengthen (.ordinary .nit) "yaj".toList else "yaj".toList
  base ++ residue a

def buy (a : Suffix) : List (List Char) :=
  match residue a with
  | 'i' :: tail =>
    let grade := B175.regular "krI".toList .simple {kind := .ardha, first := 'i', rest := tail}
    match grade.reverse with
    | 'e' :: rest => (VowelJunction.primary .internal .e .i).map fun q =>
        (q.surface (String.mk rest.reverse) (String.mk tail)).toList
    | _ => []
  | _ => []

-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | two_in | Guṇa of krī before ini feeds internal e + i, yielding krayin.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | two_in | Of the two suffixes with residue in, only ṇini strengthens the penultimate a of yaj.
-- coverage: 7.2.116 | two_in | The marker of ṇini conditions yāj before in.
-- coverage: 7.3.84 | two_in | Final ī of krī takes guṇa before ordinary ārdhadhātuka ini.
-- coverage: 6.1.78 | two_in | The internal e of kre before ini expands to ay.
theorem two_in :
    residue .ini = residue .nini ∧
    yaj .nini = "yAjin".toList ∧ yaj .ini = "yajin".toList ∧
    B175.regular "krI".toList .simple {kind := .ardha, first := 'i', rest := ['n']} =
      "kre".toList ∧ buy .ini = ["krayin".toList] := by decide

/-! ## Spelling a selected member -/

/-- First members are already in IAST. Only the verbal side uses SLP1. -/
structure Entry where
  left : String
  right : List Char
  suffix : Suffix
  denotes : Role
  deriving DecidableEq

def spell (xs : List Char) := VerbalCompound.iast (xs.flatMap fun
  | 'D' => ['d','h'] | 'S' => ['ś'] | 'f' => ['ṛ'] | x => [x])

def Entry.stem (e : Entry) := e.left ++ spell e.right

def Entry.nom (e : Entry) (g : Register) : List String :=
  match e.right.getLast? with
  | some 'a' => Paradigm.forms (e.left ++ spell e.right.dropLast) .masc .nom .sg
  | some 'n' =>
    let reg : B151.Register := if g = .bhasa then .ordinary else .vedic
    let strong := B151.noun reg .su (String.mk e.right)
    (strong.filterMap VerbalCompound.finishN).map fun s => e.left ++ spell s.toList
  | some 't' =>
    let ending := B126.endingResidue (.p .t) .neither .su [.p .s]
    [e.stem ++ spell (letters ending)]
  | _ => []

/-- Every suffix path on han also checks its member against its own
overt residue after processing the taught form. -/
def onHan (x : VerbalCompound.Noun) (p : VerbalCompound.Path) : Option Entry := do
  let a ← match p with
    | .kvip => some Suffix.kvip
    | .nini => some .nini
    | .an => some .an
    | _ => none
  guard (residue a = p.body)
  return ⟨x.text, VerbalCompound.member p, a, .agent⟩

/-- At the earlier rules, the selected member must reconstruct the stem
independently offered by B043. A gap or failed reconstruction is empty. -/
def checkEarlier (offer : B043.Offer) (left : String) (a : Suffix)
    (right : List Char) : List Entry :=
  let e : Entry := ⟨left, right, a, .agent⟩
  match offer, a with
  | .selected .kvip s, .kvip | .selected .nini s, .nini =>
    if s = e.stem then [e] else []
  | _, _ => []

inductive Maker where
  | su | karma | papa | mantra | punya
  deriving DecidableEq, Repr

def Maker.text : Maker → String
  | .su => "su" | .karma => "karma" | .papa => "pāpa"
  | .mantra => "mantra" | .punya => "puṇya"

inductive Pile where
  | fire | hawk | heron
  deriving DecidableEq, Repr

def Pile.text : Pile → String
  | .fire => "agni" | .hawk => "śyena" | .heron => "kaṅka"

def Pile.noun : Pile → B044.Noun
  | .fire => .other | .hawk => .hawk | .heron => .heron

inductive Goods where
  | soma | rasa | grain
  deriving DecidableEq, Repr

def Goods.text : Goods → String
  | .soma => "soma" | .rasa => "rasa" | .grain => "dhānya"

def Goods.noun : Goods → B044.Noun
  | .soma => .soma | .rasa => .rasa | .grain => .grain

inductive Action where
  | make | fight
  deriving DecidableEq, Repr

def Action.root : Action → B044.Root
  | .make => .kr | .fight => .yudh

def Action.member : Action → List Char
  | .make => attach [.p .k] .«ṛ» .kvanip
  | .fight => attach [.p .y, .p .u] .dh .kvanip

/-- The preverb su is distinguished from a nominal homophone. The two
senses of yudh are supplied, with no overt causative suffix. For dṛś the
caller supplies a suitable compound-ready nominal as in meru or paraloka. -/
inductive Frame where
  | rite (k : B043.Role)
  | kill (x : VerbalCompound.Noun)
  | make (x : Maker) (preverb : Bool)
  | press (x : Goods) (k : B043.Role)
  | pile (x : Pile) (altar : Bool)
  | trade (x : Goods) (vi : Bool)
  | see (x : String) (k : B043.Role)
  | king (v : Action) (caused : Bool)
  | together (v : Action)
  deriving DecidableEq, Repr

/-- Where a list is returned by the junction, retain every result. -/
private def later (t : Window) (r : B044.Root) (p : Option B044.Preverb)
    (u : B044.Support) (d : B044.Reading) (left : String)
    (rights : List (List Char)) : List Entry :=
  match B044.compound t r p u d with
  | some (.kvip, role) => rights.map fun x => ⟨left, x, .kvip, role⟩
  | some (.kvanip, role) => rights.map fun x => ⟨left, x, .kvanip, role⟩
  | some (.ini, role) => rights.map fun x => ⟨left, x, .ini, role⟩
  | _ => []

private def select (t : Window) (g : Register) (a : Assessment) (f : Frame) : List Entry :=
  let offer := B043.pastOffer .past g a
  match f with
  | .rite k =>
    let x := "agniṣṭoma"
    checkEarlier (offer .yaj (.nominal x k .particular)) x .nini (yaj .nini)
  | .kill x => (VerbalCompound.past x .past g a).filterMap (onHan x)
  | .make x pr =>
    let u := if pr then B043.Companion.preverb x.text else .nominal x.text .object .particular
    checkEarlier (offer .kr u) x.text .kvip (attach [.p .k] .«ṛ» .kvip)
  | .press x k =>
    checkEarlier (offer .su (.nominal x.text k .particular)) x.text .kvip
      (attach [.p .s] .u .kvip)
  | .pile x false =>
    checkEarlier (offer .ci (.nominal x.text .object .particular)) x.text .kvip
      (attach [.p .c] .i .kvip)
  | .pile x true =>
    later t .ci none (.object x.noun) .altar x.text [attach [.p .c] .i .kvip]
  | .trade x vi =>
    if a = .censured then
      later t .kriBuy (if vi then some .vi else none) (.object x.noun) .ordinary
        (x.text ++ if vi then "vi" else "") (buy .ini)
    else []
  | .see x k =>
    later t .drs none (if k = .object then .object .other else .bare)
      .ordinary x [attach [.p .d, .p .«ṛ»] .«ś» .kvanip]
  | .king v caused =>
    if caused = decide (v = .fight) then
      later t v.root none (.object .king) .ordinary "rāja" [v.member]
    else []
  | .together v => later t v.root none .saha .ordinary "saha" [v.member]

/-- The public time-sensitive generator. -/
def derive (t : Window) (g : Register) (a : Assessment) (f : Frame) : List Entry :=
  if t.last < 0 then select t g a f else []

def forms (t : Window) (g : Register) (a : Assessment) (f : Frame) : List String :=
  (derive t g a f).flatMap (·.nom g)

def past : Window := ⟨-1, -1, -2, by decide, by decide⟩

theorem compound_past {t : Window} (ht : t.last < 0) (r : B044.Root)
    (p : Option B044.Preverb) (u : B044.Support) (d : B044.Reading) :
    B044.compound t r p u d = B044.compound past r p u d := by
  change (if t.last < 0 then B044.compound past r p u d else none) = _
  exact if_pos ht

-- coverage: 3.2.84 | past_exact | Every interval ending at or after speech is excluded, including intervals which start in the past.
-- connects: Panini.Batch.B044 | Panini.Derivation.VerbalCompound | past_exact | The same interval criterion gates han, the early stem tests and the later compound rules.
theorem past_exact (t : Window) (g : Register) (a : Assessment) (f : Frame) :
    derive t g a f = if t.last < 0 then derive past g a f else [] := by
  by_cases ht : t.last < 0
  · have hp : past.last < 0 := by decide
    simp only [derive, if_pos ht, if_pos hp]
    cases f <;> simp only [select, later, compound_past ht]
  · simp [derive, ht]

theorem forms_exact (t : Window) (g : Register) (a : Assessment) (f : Frame) :
    forms t g a f = if t.last < 0 then forms past g a f else [] := by
  unfold forms
  rw [past_exact t]
  split <;> rfl

-- connects: Panini.Batch.B043 | Panini.Batch.B151 | rite_exact | Selecting the instrument of yaj and lengthening the last i yield the nominative yājī.
-- coverage: 3.2.85 | rite_exact | Agniṣṭoma licenses ṇini exactly as the instrument of a past sacrifice in these frames.
theorem rite_exact (t : Window) (g : Register) (a : Assessment) (k : B043.Role) :
    forms t g a (.rite k) =
      if t.last < 0 ∧ k = .instrument then ["agniṣṭomayājī"] else [] := by
  rw [forms_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases k <;> cases g <;> rfl
  · simp [h]

/-- The restored aṇ reading also reaches an inflected word. -/
theorem a_ending (left : String) :
    Paradigm.forms left .masc .nom .sg = [left ++ "aḥ"] := by
  unfold Paradigm.forms
  generalize (Integration.Retroflex.nasalAfter left == 'R') = b
  cases b <;> rfl

-- coverage: 3.2.86 | han_exact | In the general sample only censure gives ghātī.
-- coverage: 3.2.87 | han_exact | The three restricted objects select hā alone even under censure.
-- coverage: 3.2.88 | han_exact | Only the two parent objects in the supplied chandas sample receive both hā and ghātaḥ.
-- coverage: 6.4.13 | han_exact | Masculine su lengthens the restricted han and in members before n deletion.
-- connects: Panini.Derivation.VerbalCompound | Panini.Grammar.Paradigm | han_exact | The optional Vedic aṇ branch takes masculine a-stem inflection beside the n-final kvip path.
theorem han_exact (t : Window) (g : Register) (a : Assessment) (x : VerbalCompound.Noun) :
    forms t g a (.kill x) =
      if t.last < 0 then
        if x ∈ VerbalCompound.restricted then [x.text ++ "hā"]
        else if x ∈ VerbalCompound.parents ∧ g ≠ .bhasa then
          [x.text ++ "hā", x.text ++ "ghātaḥ"]
        else if x ∈ VerbalCompound.censureSample ∧ a = .censured then [x.text ++ "ghātī"]
        else []
      else [] := by
  unfold forms derive
  split
  · change ((VerbalCompound.past x .past g a).filterMap (onHan x)).flatMap _ = _
    rw [VerbalCompound.past_eq, if_neg (fun h => h rfl)]
    split
    · cases g <;> rfl
    · split
      · have ha := a_ending (x.text ++ "ghāt")
        rw [String.append_assoc] at ha
        cases g <;>
          change (x.text ++ "hā") :: (Paradigm.forms (x.text ++ "ghāt") .masc .nom .sg ++ []) = _ <;>
          rw [ha] <;> rfl
      · split
        · cases g <;> rfl
        · rfl
  · rfl

-- coverage: 3.2.89 | maker_exact | Su is a preverb, the other four bases are objects. All five have nominative -kṛt.
-- connects: Panini.Batch.B043 | Panini.Batch.B126 | maker_exact | Role-dependent selection followed by tuk, singleton v loss and su loss.
theorem maker_exact (t : Window) (g : Register) (a : Assessment) (x : Maker) (pr : Bool) :
    forms t g a (.make x pr) =
      if t.last < 0 ∧ pr = decide (x = .su) then [x.text ++ "kṛt"] else [] := by
  rw [forms_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases x <;> cases pr <;> rfl
  · simp [h]

-- coverage: 3.2.90 | press_exact | Pressing su with soma as object yields somasut. The other two goods and other roles fail.
theorem press_exact (t : Window) (g : Register) (a : Assessment)
    (x : Goods) (k : B043.Role) :
    forms t g a (.press x k) =
      if t.last < 0 ∧ x = .soma ∧ k = .object then ["somasut"] else [] := by
  rw [forms_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases x <;> cases k <;> rfl
  · simp [h]

-- coverage: 3.2.91 | pile_exact | Only agni in the sample licenses an agent with ci.
-- coverage: 3.2.92 | pile_exact | Bird names require the altar interpretation, yielding a patient with the same cit.
-- connects: Panini.Batch.B043 | Panini.Batch.B044 | pile_exact | Exact matching of object and referent selects between the ordinary agent and named altar.
theorem pile_exact (t : Window) (g : Register) (a : Assessment) (x : Pile) (altar : Bool) :
    derive t g a (.pile x altar) =
      if t.last < 0 ∧ altar = decide (x ≠ .fire) then
        [⟨x.text, "cit".toList, .kvip, if altar then .patient else .agent⟩]
      else [] := by
  rw [past_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases x <;> cases altar <;> rfl
  · simp [h]

/-- Even the suffix and complete second member together cannot
identify the referent in the past inventory. -/
theorem role_not_recoverable (g : Register) (a : Assessment) :
    ¬ ∃ read : Suffix → List Char → Role, ∀ (f : Frame) (e : Entry),
      e ∈ derive past g a f → read e.suffix e.right = e.denotes := by
  rintro ⟨read, h⟩
  have one : read .kvip "cit".toList = .agent :=
    h (.pile .fire false) ⟨"agni", "cit".toList, .kvip, .agent⟩ (List.mem_cons_self)
  have two : read .kvip "cit".toList = .patient :=
    h (.pile .hawk true) ⟨"śyena", "cit".toList, .kvip, .patient⟩ (List.mem_cons_self)
  cases one.symm.trans two

-- coverage: 3.2.93 | trade_exact | Given the two censured sales and a grain control, the nominative in vikrayī requires vi and the censured seller reading.
-- connects: Panini.Batch.B044 | Panini.Grammar.VowelJunction | trade_exact | The accepted ini supports feed the internal e + i junction and subsequent n-stem inflection.
theorem trade_exact (t : Window) (g : Register) (a : Assessment) (x : Goods) (vi : Bool) :
    forms t g a (.trade x vi) =
      if t.last < 0 ∧ a = .censured ∧ vi = true ∧ x ≠ .grain then
        [x.text ++ "vikrayī"] else [] := by
  rw [forms_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases a <;> cases x <;> cases vi <;> cases g <;> rfl
  · simp [h]

-- coverage: 3.2.94 | see_exact | In an unprefixed dṛś frame only the object reading yields the nominative in dṛśvā.
-- coverage: 6.4.8 | see_exact | The final -van of dṛśvan is strong before nominative singular su.
-- coverage: 6.1.68 | see_exact | Consonantal su does not surface after this n-stem.
-- coverage: 8.2.7 | see_exact | Final n disappears from strong dṛśvān at the nominal word edge.
-- connects: Panini.Batch.B044 | Panini.Batch.B151 | see_exact | The kvanip candidate selected with a supplied object enters ordinary strong n-stem inflection.
-- connects: Panini.Batch.B151 | Panini.Batch.B185 | see_exact | Lengthening precedes the final n deletion in this masculine nominative.
theorem see_exact (t : Window) (g : Register) (a : Assessment) (x : String)
    (k : B043.Role) :
    forms t g a (.see x k) =
      if t.last < 0 ∧ k = .object then [x ++ "dṛśvā"] else [] := by
  rw [forms_exact]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases k <;> cases g <;> rfl
  · simp [h]

/-- The two supplied king-object senses are 'made a king' and
'caused a king to fight'. Saha is the indeclinable companion. -/
def Action.nom : Action → String
  | .make => "kṛtvā" | .fight => "yudhvā"

-- coverage: 3.2.95 | paired_exact | Rājan as object permits the supplied ordinary kṛ and implied causative yudh, with no overt ṇic.
-- coverage: 3.2.96 | paired_exact | Indeclinable saha yields sahakṛtvā and sahayudhvā without an object test.
-- connects: Panini.Batch.B044 | Panini.Batch.B126 | paired_exact | Both supports take kvanip, with t inserted only after the short final ṛ of kṛ.
theorem paired_exact (t : Window) (g : Register) (a : Assessment) (v : Action) (c : Bool) :
    forms t g a (.king v c) =
      (if t.last < 0 ∧ c = decide (v = .fight) then ["rāja" ++ v.nom] else []) ∧
    forms t g a (.together v) = (if t.last < 0 then ["saha" ++ v.nom] else []) := by
  rw [forms_exact, forms_exact t g a (.together v)]
  by_cases h : t.last < 0
  · simp only [h, true_and, if_true]
    cases v <;> cases c <;> cases g <;> exact ⟨rfl, rfl⟩
  · simp [h]

/-! ## Inverse lookup in a supplied vocabulary

A witness retains both the original frame and the entry. For example,
one can look up the citation, project its stem, and query the stem
index for the same analysis. The vocabulary may contain competing
readings of one supporting noun.
-/

inductive View where
  | stem | nom
  deriving DecidableEq, Repr

def observe (g : Register) (e : Entry) : View → List String
  | .stem => [e.stem]
  | .nom => e.nom g

def analyse (t : Window) (g : Register) (a : Assessment) (fs : List Frame)
    (v : View) (s : String) : List (Frame × Entry) :=
  fs.flatMap fun f =>
    ((derive t g a f).filter fun e => s ∈ observe g e v).map (f, ·)

theorem analyse_iff (t : Window) (g : Register) (a : Assessment) (fs : List Frame)
    (v : View) (s : String) (f : Frame) (e : Entry) :
    (f, e) ∈ analyse t g a fs v s ↔
      f ∈ fs ∧ e ∈ derive t g a f ∧ s ∈ observe g e v := by
  simp only [analyse, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, hf, _, h, rfl, rfl⟩
    exact ⟨hf, h⟩
  · rintro ⟨hf, h⟩
    exact ⟨f, hf, e, h, rfl, rfl⟩

theorem recover_stem (t : Window) (g : Register) (a : Assessment) (fs : List Frame)
    (s : String) (f : Frame) (e : Entry) :
    (f, e) ∈ analyse t g a fs .nom s ↔
      (f, e) ∈ analyse t g a fs .stem e.stem ∧ s ∈ e.nom g := by
  simp [analyse_iff, observe, and_assoc]

theorem inverse_exact (t : Window) (g : Register) (a : Assessment) (fs : List Frame)
    (s : String) (f : Frame) :
    (∃ e, (f, e) ∈ analyse t g a fs .nom s) ↔
      f ∈ fs ∧ B044.before t 0 ∧ s ∈ forms past g a f := by
  simp only [analyse_iff, observe, B044.before_iff, forms, List.mem_flatMap]
  by_cases h : t.last < 0
  · simp only [past_exact t, h, if_true, true_and]
    constructor
    · rintro ⟨e, hf, he⟩
      exact ⟨hf, e, he⟩
    · rintro ⟨hf, e, he⟩
      exact ⟨e, hf, he⟩
  · simp [past_exact t, h]

/-- Inverse lookup recovers the conditions for the trade reading
regardless of other analyses submitted for the same word. -/
theorem seller_inverse (t : Window) (g : Register) (a : Assessment) (fs : List Frame)
    (s : String) (x : Goods) (vi : Bool) :
    (∃ e, (Frame.trade x vi, e) ∈ analyse t g a fs .nom s) ↔
      .trade x vi ∈ fs ∧ B044.before t 0 ∧ a = .censured ∧ vi = true ∧
      x ≠ .grain ∧ s = x.text ++ "vikrayī" := by
  have hp : past.last < 0 := by decide
  rw [inverse_exact, trade_exact]
  by_cases h : a = .censured ∧ vi = true ∧ x ≠ .grain
  · simp [hp, h, h.1, h.2.1, h.2.2]
  · simp only [hp, true_and, if_neg h, List.not_mem_nil, and_false]
    exact iff_of_false id (fun h' => h ⟨h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1⟩)

/-- With all inputs held fixed, the pair of cited parent nouns
is the only source of more than one citation in this fragment. -/
theorem variation_iff (t : Window) (g : Register) (a : Assessment) (f : Frame) :
    1 < (forms t g a f).length ↔ B044.before t 0 ∧ g ≠ .bhasa ∧
      (f = .kill .matr ∨ f = .kill .pitr) := by
  rw [B044.before_iff]
  cases f with
  | rite k => rw [rite_exact]; split <;> simp
  | make x pr => rw [maker_exact]; split <;> simp
  | press x k => rw [press_exact]; split <;> simp
  | see x k => rw [see_exact]; split <;> simp
  | trade x vi => rw [trade_exact]; split <;> simp
  | king v c => rw [(paired_exact t g a v c).1]; split <;> simp
  | together v => rw [(paired_exact t g a v false).2]; split <;> simp
  | pile x b =>
    unfold forms
    rw [pile_exact]
    split
    · exact iff_of_false (by change ¬ 1 < 1; decide) (by simp)
    · simp
  | kill x =>
    rw [han_exact]
    have hp : x ∈ VerbalCompound.parents ↔ x = .matr ∨ x = .pitr := by
      simp [VerbalCompound.parents]
    have hd : x ∈ VerbalCompound.restricted → x ∉ VerbalCompound.parents := by
      simp [VerbalCompound.restricted, VerbalCompound.parents]
      rintro (rfl | rfl | rfl) <;> simp
    simp only [Frame.kill.injEq, ← hp]
    split
    · next ht =>
      split
      · next hr => simp [hd hr]
      · split
        · next h => simp [ht, h.1, h.2]
        · next h =>
          have hn : ¬(g ≠ .bhasa ∧ x ∈ VerbalCompound.parents) := fun k => h k.symm
          split <;> simp [hn]
    · next ht => simp [ht]

def readings : List Frame :=
  [.pile .fire false, .pile .fire true, .pile .hawk false, .pile .hawk true,
   .pile .heron true, .press .soma .object, .trade .soma false, .trade .soma true,
   .trade .grain true, .kill .matr, .kill .caura, .king .fight false, .king .fight true,
   .together .fight]

/-- Keep the derivational stem and role when comparing citations. -/
def lookup (g : Register) (a : Assessment) (s : String) :=
  (analyse past g a readings .nom s).map fun (_, e) => (e.stem, e.suffix, e.denotes)

example : lookup .bhasa .neutral "agnicit" = [("agnicit", .kvip, .agent)] ∧
    lookup .bhasa .neutral "śyenacit" = [("śyenacit", .kvip, .patient)] ∧
    lookup .bhasa .neutral "kaṅkacit" = [("kaṅkacit", .kvip, .patient)] := by
  exact ⟨rfl, rfl, rfl⟩

example : lookup .bhasa .censured "somavikrayī" = [("somavikrayin", .ini, .agent)] ∧
    lookup .bhasa .censured "somasut" = [("somasut", .kvip, .agent)] ∧
    lookup .bhasa .neutral "somavikrayī" = [] ∧
    lookup .bhasa .censured "dhānyavikrayī" = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : lookup .mantra .neutral "mātṛghātaḥ" = [("mātṛghāta", .an, .agent)] ∧
    lookup .mantra .neutral "mātṛhā" = [("mātṛhan", .kvip, .agent)] ∧
    lookup .bhasa .neutral "cauraghātī" = [] ∧
    lookup .bhasa .neutral "rājayudhvā" = [("rājayudhvan", .kvanip, .agent)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : forms ⟨-2, 0, -1, by decide, by decide⟩ .bhasa .neutral (.see "meru" .object) = [] ∧
    forms past .bhasa .neutral (.see "meru" .object) = ["merudṛśvā"] ∧
    forms past .bhasa .neutral (.together .make) = ["sahakṛtvā"] ∧
    forms past .bhasa .neutral (.make .su false) = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Panini.Derivation.PastAgents
