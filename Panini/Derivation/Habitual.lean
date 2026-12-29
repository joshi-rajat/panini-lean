import Panini.Batch.B008
import Panini.Batch.B035
import Panini.Batch.B043
import Panini.Batch.B127
import Panini.Batch.B138
import Panini.Batch.B147
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Derivation.Possessor

/-!
# Ṇini and khaś in 3.2.78–83

A compound in saṃhitā in ordinary usage with a masculine agent, presented
in the nominative at pause. We assume a semantically related nominal
upapada and its ordinary suP deletion. Only the named readings of the
commentaries are considered, before free stylistic variation or
competition with other kṛts. The accent calculation below identifies
a site in the first member without attempting full recitation.

The cakes control uses B043's bhuj paraphrase for the object comparison
(the commentary itself uses bhakṣ). The spelling paṇḍitaṃmanyaḥ and
its homorganic variant assume the usual first-member pada boundary.
The Kāśikā and Nyāsa illustrate the contrasts, in particular how a repeated
action can have an external motive without being a disposition. For 78
we follow the exclusion of bare preverbs and omit the vārttikas.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.83.htm
For the comparison of uṣṭrakrośī and vṛkaprekṣī and the Nyāsa's
two analyses of puṣpahārī
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.80.htm
For the addition of māṣa + vap to the repeated-action sample and the
optional retroflex in the second member, see the Nyāsa on 8.4.11
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.11.htm
-/

namespace Panini.Derivation.Habitual

open Batch Grammar
open B043 (Role Denotation Reading Authority)
open B063 (Count)

inductive Quality where
  | learned | handsome | fine
  deriving Repr, DecidableEq

inductive Item where
  | decoction | milk | sour | beans | gruel
  deriving Repr, DecidableEq

inductive Homonym where
  | divadi | tanadi
  deriving Repr, DecidableEq

inductive Description where
  | literal | habit | comparison
  deriving Repr, DecidableEq

inductive Scene where
  | eat (hot habitual : Bool)
  | camel (use : Description)
  | cakes | wolf
  | flowers (byVow : Bool)
  | vow (sleep : Bool) (authority : Authority)
  | practice (item : Item) (habit : Bool)
  | judgment (q : Quality) (h : Homonym) (thinker target : Nat)
  deriving Repr, DecidableEq

/-- Forms inside the derivation use SLP1. Only the statement of a B043
lexical condition and the final output use IAST. -/
def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'O' => "au" | 'T' => "th"
    | 'S' => "ś" | 'z' => "ṣ" | 'R' => "ṇ" | 'D' => "dh"
    | 'w' => "ṭ" | 'q' => "ḍ" | 'B' => "bh" | 'K' => "kh"
    | 'M' => "ṃ" | 'f' => "ṛ" | c => String.singleton c)

def Quality.word : Quality → String
  | .learned => "paRqita" | .handsome => "darSanIya" | .fine => "SoBana"

def Item.word : Item → String
  | .decoction => "kazAya" | .milk => "kzIra" | .sour => "sOvIra"
  | .beans => "mAza" | .gruel => "kulmAza"

inductive Verb where
  | eat | cry | lie | drink | sow | chew | look | carry | judge (h : Homonym)
  deriving Repr, DecidableEq

def Verb.code : Verb → String
  | .eat => "Buj" | .cry => "kruS" | .lie => "SI" | .drink => "pA"
  | .look => "Ikz" | .carry => "hf"
  | .sow => "vap" | .chew => "KAd" | .judge _ => "man"

def Verb.known : Verb → Option B043.Root
  | .eat => some .bhuj | .cry => some .krush | .lie => some .shii
  | .drink => some .paa | .sow | .look | .carry => none | .chew => some .khaad
  | .judge .divadi => some .man4 | .judge .tanadi => some .man8

theorem spelling (v : Verb) (r : B043.Root) (hv : v.known = some r) :
    iast v.code = r.form := by
  cases v with
  | judge h => cases h <;> cases hv <;> rfl
  | _ => cases hv <;> rfl

structure Analysis where
  verb : Verb
  left : String
  role : Role
  denotation : Denotation
  sense : Reading
  deriving Repr, DecidableEq

def Description.sense : Description → Reading
  | .literal => .singleAct | .habit => .disposition | .comparison => .comparison

def Item.verb : Item → Verb
  | .beans => .sow | .gruel => .chew | _ => .drink

def Scene.parse : Scene → Analysis
  | .eat hot habit =>
    ⟨.eat, if hot then "uzRa" else "SIta", .object, .particular,
      if habit then .disposition else .singleAct⟩
  | .camel use => ⟨.cry, "uzwra", .agent, .kind, use.sense⟩
  | .wolf => ⟨.look, "vfka", .agent, .kind, .comparison⟩
  | .flowers b => ⟨.carry, "puzpa", .object, .kind,
      if b then .restriction .scripture else .repetition⟩
  | .cakes => ⟨.eat, "apUpa", .object, .kind, .comparison⟩
  | .vow sleep auth =>
    if sleep then ⟨.lie, "sTaRqila", .other, .kind, .restriction auth⟩
    else ⟨.eat, "aSrAdDa", .object, .particular, .restriction auth⟩
  | .practice x habit =>
    ⟨x.verb, x.word, .object, .kind, if habit then .disposition else .repetition⟩
  | .judgment q h i j => ⟨.judge h, q.word, .object, .particular, .judgment i j⟩

inductive Suffix where
  | nini | khash
  deriving DecidableEq, Repr

def asSuffix : B043.Affix → Option Suffix
  | .nini => some .nini | .khash => some .khash | _ => none

def Analysis.companion (a : Analysis) : B043.Companion :=
  .nominal (iast a.left) a.role a.denotation

/-- Extend B043 on three missing roots only for the additional examples
cited above. The look verb here has a fixed pra. -/
def select (a : Analysis) : List Suffix :=
  match a.verb.known with
  | some r => (B043.semantic r a.companion a.sense).filterMap asSuffix
  | none =>
    match a.verb with
    | .sow =>
      if a.sense = .repetition ∧ a.role = .object ∧ a.left = "mAza" then [.nini] else []
    | .look =>
      if a.sense = .comparison ∧ a.role = .agent ∧ a.left = "vfka" then [.nini] else []
    | .carry =>
      if a.role = .object ∧ a.left = "puzpa" ∧
        (a.sense = .repetition ∨ a.sense = .restriction .scripture) then [.nini] else []
    | _ => []

def menu (s : Scene) := select s.parse

def admits : Scene → Bool
  | .eat _ habitual => habitual
  | .camel use => use == .comparison
  | .cakes => false
  | .wolf | .flowers _ => true
  | .vow _ a => a == .scripture
  | .practice x habit => !habit && x != .gruel
  | .judgment _ h _ _ => h == .divadi

def self : Scene → Bool
  | .judgment _ .divadi i j => i == j
  | _ => false

-- coverage: 3.2.78 | exact_menu | An eating disposition with a quality word contrasts with a single act and the kind terms of the practice and camel samples.
-- coverage: 3.2.79 | exact_menu | A camel as comparison agent licenses ṇini. An actual camel crying and object comparison with cakes fail.
-- coverage: 3.2.80 | exact_menu | The two restrictions on sleeping and eating require scriptural authority over the whole construction.
-- coverage: 3.2.81 | exact_menu | Repeated drinking of the three liquids and sowing of māṣa qualify, while the kulmāṣa control is excluded.
theorem exact_menu (s : Scene) :
    menu s = (if admits s then [.nini] else []) ++ (if self s then [.khash] else []) := by
  cases s with
  | eat hot h => cases hot <;> cases h <;> decide
  | camel u => cases u <;> decide
  | cakes | wolf => decide
  | flowers b => cases b <;> decide
  | vow sl a => cases sl <;> cases a <;> decide
  | practice x h => cases x <;> cases h <;> decide
  | judgment q h i j =>
    cases h <;> by_cases he : i = j <;>
      simp [self, admits, menu, select, Scene.parse, Verb.known, Analysis.companion,
        B043.semantic, he, asSuffix]

theorem self_implies (s : Scene) (h : self s = true) : admits s = true := by
  cases s with
  | judgment _ x => cases x <;> first | rfl | contradiction
  | _ => contradiction

theorem choices (s : Scene) :
    (.nini ∈ menu s ↔ admits s = true) ∧
    (.khash ∈ menu s ↔ self s = true) ∧
    (menu s = [] ↔ admits s = false) := by
  rw [exact_menu]
  cases h : self s with
  | false => cases admits s <;> decide
  | true => rw [self_implies s h]; decide

/-! ## The marker survives erasure as a condition

The last i of ṇini is nasal in the teaching form. The initial ṇ is
available for vṛddhi. Khaś has separate markers for the left member
and the class sign. Compare the Nyāsa on 3.2.82–83 and
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
-/

def taught : Suffix → List B008.Phone
  | .nini => [.c (.stop .retroflex .nasal), B008.oral .i,
      .c (.stop .dental .nasal), .v .i .unspecified true]
  | .khash => [.c (.stop .velar .voicelessAsp), B008.oral .a, .c .sh]

def marks (a : Suffix) : List B008.Phone :=
  (B008.analyse (.affix false false) (taught a)).flatMap B008.Piece.lost

def overt (a : Suffix) : List B008.Phone := B008.surface (.affix false false) (taught a)

def classes (a : Suffix) : List B063.Class :=
  B063.classes .ordinary (.otherVerbal (if a = .nini then "ṇini" else "khaś")
    ((marks a).filterMap fun
      | .c .sh => some 'ś' | .c (.stop .retroflex .nasal) => some 'ṇ'
      | .c (.stop .velar .voicelessAsp) => some 'K' | .v .i _ true => some 'i'
      | _ => none))

def khit (a : Suffix) : Bool := (marks a).contains (.c (.stop .velar .voicelessAsp))
def nit (a : Suffix) : Bool := (marks a).contains (.c (.stop .retroflex .nasal))

-- coverage: 1.3.2 | marker_effects | Final nasal i drops from ṇini without exposing the internal n to a new marker analysis.
-- coverage: 3.4.113 | marker_effects | Khaś remains śit and sārvadhātuka even when only a is visible.
-- coverage: 3.4.114 | marker_effects | Ordinary verbal ṇini lacks ś and is ārdhadhātuka.
-- connects: Panini.Batch.B008 | Panini.Batch.B063 | marker_effects | The erased sounds of each affix supply the marker test for verbal classification.
theorem marker_effects (a : Suffix) :
    overt a = (if a = .nini then [B008.oral .i, .c (.stop .dental .nasal)]
      else [B008.oral .a]) ∧
    classes a = [if a = .khash then .sarvadhatuka else .ardhadhatuka] ∧
    (nit a = true ↔ a = .nini) ∧ (khit a = true ↔ a = .khash) := by
  cases a <;> decide

/-- The 7.3.33 inventory in B172 omits ṇini. Apply its edit operation
under the same marked-kṛt and final ā test. The only ai contact here is
śī + ṇini. The function returns the part preceding the visible in. -/
def beforeIn (xs : List Char) : List Char :=
  let strong := if nit .nini then B170.strengthen (.ordinary .nit) xs else xs
  if nit .nini && xs.getLast? == some 'A' then B172.perform strong (.augment 'y')
  else if strong.getLast? == some 'E' then
    strong.dropLast ++ (B126.beforeVowel (.p .ai)).map fun
      | .aa => 'A' | p => B175.code p.radical
  else if strong != xs then strong
  else B175.regular xs .simple
    {kind := if classes .nini = [.ardhadhatuka] then .ardha else .other,
     first := 'i', rest := ['n']}

def before (v : Verb) : String :=
  let r := String.mk (beforeIn v.code.toList)
  if v = .look ∧ r.toList.head? = some 'I' then
    (B127.realize "pr" (.upasarga .short) (.plain .ii) (r.drop 1)).headD r
  else r

-- coverage: 7.3.33 | final_a | The marked kṛt after final ā inserts y before the in residue for arbitrary initial material.
-- connects: Panini.Batch.B170 | Panini.Batch.B172 | final_a | The grade of final ā leaves it in place and the following y edit agrees with every marked-kṛt operation in B172.
theorem final_a (xs : List Char) (a : B172.Affix) (h : a.cinOrMarkedKrt = true) :
    beforeIn (xs ++ ['A']) = xs ++ ['A','y'] ∧
    B172.edits (String.mk (xs ++ ['A'])) a .ordinary = [.augment 'y'] := by
  have hs := B170.marked_final xs 'A' .nit (.inr rfl) (by decide)
  simp [beforeIn, show nit .nini = true by decide, List.getLast?_concat, hs,
    B170.grade, B172.perform, B172.edits, h]

-- coverage: 7.3.86 | vowel_grades | Bhuj and kruś grade their short penultimate u and retain their final consonant.
-- coverage: 7.2.116 | vowel_grades | Before ṇini the penultimate a of vap and both man citations gives ā.
-- coverage: 6.1.78 | vowel_grades | Before vowel-initial in, ai from śī is expanded to āy.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | vowel_grades | Distinguish marked a-lengthening and the regular internal guṇa on five consonant-final spellings.
-- connects: Panini.Batch.B170 | Panini.Batch.B126 | vowel_grades | The vṛddhi of śī creates the ai used by the vowel junction.
theorem vowel_grades (v : Verb) :
    before v = match v with
      | .eat => "Boj" | .cry => "kroS" | .lie => "SAy" | .drink => "pAy"
      | .look => "prekz" | .carry => "hAr"
      | .chew => "KAd" | .sow => "vAp" | .judge _ => "mAn" := by
  cases v <;> rfl

def signs (h : Homonym) (a : Suffix) : List B035.Stage :=
  let g := if h = .divadi then B035.Gana.divadi else .tanadi
  let f := if classes a = [.sarvadhatuka] then B035.Following.sarva .kartari else .outside
  B035.vikarana g (Verb.judge h).code none .ordinary f

/-- Only the licensed śyan branch is realized. The tanādi counterfactual
stops with its class sign. The remaining a of khaś follows internal a. -/
def manya (h : Homonym) : List String :=
  (signs h .khash).flatMap fun st =>
    if st.sign = .shyan ∧ overt .khash = [B008.oral .a] then
      B127.realize (st.join.dropRight 1) (.internal .short) (.plain .a) ""
    else []

-- coverage: 3.1.69 | hidden_class | Khaś supplies the sārvadhātuka environment in which divādi man acquires śyan.
-- coverage: 6.1.97 | hidden_class | The a of śyan before the overt a of khaś yields the single final a of manya.
-- connects: Panini.Batch.B035 | Panini.Batch.B063 | hidden_class | The same citation is distinguished by class only in the śit environment.
-- connects: Panini.Batch.B035 | Panini.Batch.B127 | hidden_class | Join the class stem with the affix residue before attaching the left member.
theorem hidden_class (h : Homonym) :
    signs h .nini = [] ∧
    (signs h .khash).map B035.Stage.sign = [if h = .divadi then .shyan else .u] ∧
    manya h = (if h = .divadi then ["manya"] else []) ∧
    before (.judge h) = "mAn" := by
  cases h <;> decide

/-! ## Number exposes or conceals the compound boundary

Use Possessor.inTails for the ordinary masculine -in nominatives.
The verbal suffix ṇini and possessive ini share this number-sensitive
inflection. At the surviving final
stem nasal we also test the compound boundary. No yuvādi or 8.4.12–13
exceptions occur in this sample. Compare 8.4.11 cited above.
-/

def nasalChoices (x pre : String) : List Char :=
  if B197.inPada (pre ++ "i").toList = 'R' then ['R']
  else B197.compound x (.nominal (pre ++ "i") (.stem ""))

def inWords (x pre : String) (n : Count) : List String :=
  (Possessor.inTails n).flatMap fun tail =>
    match tail.toList with
    | 'i' :: 'n' :: rest =>
      B197.fill (iast (x ++ pre) ++ "i") (String.mk rest)
        ((nasalChoices x pre).map fun c => if c = 'R' then 'ṇ' else c)
    | _ => [iast (x ++ pre) ++ tail]

-- coverage: 8.4.11 | number_contact | Without a local trigger a surviving stem-final n permits retroflexion exactly with a first-member trigger.
-- connects: Panini.Batch.B197 | Panini.Derivation.Possessor | number_contact | Su removes the nasal site before the cross-member test. The two other nominatives preserve it with ordinary -in quantity.
theorem number_contact (x pre : String) (n : Count)
    (h : B197.inPada (pre ++ "i").toList ≠ 'R') :
    inWords x pre n =
      let w := iast (x ++ pre)
      (Possessor.Stem.ini w).nominatives n ++
        (if B197.link x (pre ++ "i") then
          match n with
          | .sg => [] | .du => [w ++ "iṇau"] | .pl => [w ++ "iṇaḥ"]
        else []) := by
  cases n with
  | sg =>
    cases B197.link x (pre ++ "i") <;> rfl
  | du | pl =>
    have hu : nasalChoices x pre = (if B197.link x (pre ++ "i") then ['n','R'] else ['n']) :=
      by rw [nasalChoices, if_neg h]; rfl
    rw [inWords, hu]
    cases B197.link x (pre ++ "i") <;> simp [B197.fill, String.append_assoc] <;> rfl

/-- Before m, the final m of the nominal member first yields anusvāra.
Use both the retention and the homorganic spelling at this pada edge.
The following right member always begins with m here. -/
def labials : List String :=
  (B192.nasals B192.ordinary [] .labial (.nasal .labial) []).flatMap fun
    | .anusvara => (B200.parasavarna .anusvara .m true).filterMap fun
        | .anusvara => some "ṃ" | .bare .m => some "m" | _ => none
    | _ => []

def leftWords (x right : String) : List String :=
  (B147.nasalForms x right (if khit .khash then .khit else .otherKrt)).flatMap fun z =>
    if z.toList.getLast? = some 'm' then labials.map (iast (String.mk z.toList.dropLast) ++ ·)
    else [iast z]

-- coverage: 6.3.67 | mum_contact | A nonindeclinable polysyllabic vowel-final first member receives mum before khaś after shortening.
-- coverage: 8.3.23 | mum_contact | At the boundary of that first member the new m supplies anusvāra before m.
-- coverage: 8.4.59 | mum_contact | At this pada edge both anusvāra and the homorganic m are retained as options.
-- connects: Panini.Batch.B147 | Panini.Batch.B192 | mum_contact | Test the final segment of the khit operation before nasal substitution.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | mum_contact | Feed the derived anusvāra before m into optional parasavarṇa.
theorem mum_contact (x : String) (hv : B147.vowel (B147.lastSound x) = true)
    (hm : 1 < B147.vowelCount x) :
    labials = ["ṃ","m"] ∧
    leftWords x "manya" =
      [iast (B147.shorten x) ++ "ṃ", iast (B147.shorten x) ++ "m"] := by
  have he : B147.nasalForms x "manya" (if khit .khash then .khit else .otherKrt) =
      [B147.shorten x ++ "m"] := (B147.khit_order x "manya" hv hm).1
  refine ⟨rfl, ?_⟩
  rw [leftWords, he]
  have hlast : (B147.shorten x ++ "m").toList.getLast? = some 'm' :=
    List.getLast?_concat
  have hdrop : String.mk (B147.shorten x ++ "m").toList.dropLast = B147.shorten x := by
    change String.mk ((B147.shorten x).toList ++ ['m']).dropLast = _
    rw [List.dropLast_concat]
    rfl
  simp only [List.flatMap_cons, hlast, if_true, hdrop, List.flatMap_nil, List.append_nil]
  rfl

def realize (a : Analysis) (n : Count) : Suffix → List String
  | .nini =>
    if overt .nini = [B008.oral .i, .c (.stop .dental .nasal)] then
      inWords a.left (before a.verb) n
    else []
  | .khash =>
    match a.verb with
    | .judge h => (manya h).flatMap fun y =>
      (leftWords a.left y).flatMap fun x =>
        (Paradigm.forms (y.dropRight 1) .masc .nom n).map (x ++ ·)
    | _ => []

def derive (s : Scene) (n : Count) : List (Suffix × String) :=
  (menu s).flatMap fun a => (realize s.parse n a).map (a, ·)

def words (s : Scene) (n : Count) : List String := (derive s n).map Prod.snd

theorem derive_iff (s : Scene) (n : Count) (a : Suffix) (w : String) :
    (a, w) ∈ derive s n ↔ a ∈ menu s ∧ w ∈ realize s.parse n a := by
  simp [derive]

theorem words_eq (s : Scene) (n : Count) :
    words s n = (menu s).flatMap (realize s.parse n) := by
  simp [words, derive, List.map_flatMap, Function.comp_def]

/-! ## Derived contrasts -/

-- coverage: 8.4.2 | local_priority | A trigger within the second member before i makes ṇ compulsory in hāriṇau and prekṣiṇau.
-- connects: Panini.Batch.B197 | Panini.Derivation.Possessor | local_priority | Number determines whether the local obligatory nasal and the cross-boundary variants can surface at all.
theorem local_priority (x pre : String) (h : B197.inPada (pre ++ "i").toList = 'R') :
    inWords x pre .sg = [iast (x ++ pre) ++ "ī"] ∧
    inWords x pre .du = [iast (x ++ pre) ++ "iṇau"] ∧
    inWords x pre .pl = [iast (x ++ pre) ++ "iṇaḥ"] := by
  have he : nasalChoices x pre = ['R'] := by rw [nasalChoices, if_pos h]
  refine ⟨rfl, ?_, ?_⟩ <;> rw [inWords, he] <;> simp [B197.fill, String.append_assoc] <;> rfl

def accent (s : Scene) : Option Nat :=
  let a := s.parse
  if .nini ∈ menu s then
    let ps := if a.verb = .look then ["pra"] else []
    B138.accent a.left (.nini a.verb.code ps)
      (if a.sense = .comparison then .comparison else .ordinary)
  else none

-- coverage: 6.2.79 | initial_iff | Return the first vowel of the nominal for every licensed noncomparative ṇini scene in this vocabulary.
-- coverage: 6.2.80 | initial_iff | Among comparisons the root of uṣṭrakrośī denotes sound. That of vṛkaprekṣī does not.
-- connects: Panini.Batch.B043 | Panini.Batch.B138 | initial_iff | Feed actual ṇini eligibility and the lexical root with preverbs separated to the local first-member accent test.
theorem initial_iff (s : Scene) :
    accent s = if admits s && s != .wolf then some 0 else none := by
  simp only [accent, (choices s).1]
  cases s with
  | eat hot h => cases hot <;> cases h <;> decide
  | camel u => cases u <;> decide
  | cakes | wolf => decide
  | flowers b => cases b <;> decide
  | vow sl a => cases sl <;> cases a <;> decide
  | practice x h => cases x <;> cases h <;> decide
  | judgment q h i j => cases q <;> cases h <;> rfl

-- connects: Panini.Batch.B043 | Panini.Batch.B127 | animal_comparison | Agent comparison survives for both animals. The fixed preverb on īkṣ contributes e and does not supply a sound root.
theorem animal_comparison :
    words (.camel .comparison) .sg = ["uṣṭrakrośī"] ∧
    words (.camel .literal) .sg = [] ∧ words (.camel .habit) .sg = [] ∧
    words .cakes .sg = [] ∧ words .wolf .sg = ["vṛkaprekṣī"] ∧
    words .wolf .du = ["vṛkaprekṣiṇau"] ∧
    accent (.camel .comparison) = some 0 ∧ accent .wolf = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- connects: Panini.Batch.B043 | Panini.Batch.B175 | motive_contrast | Reuse the bhuj grade for habitual eating and for an externally imposed dietary restriction.
theorem motive_contrast :
    words (.eat true true) .sg = ["uṣṇabhojī"] ∧
    words (.eat false true) .sg = ["śītabhojī"] ∧
    words (.eat true false) .sg = [] ∧
    words (.vow false .scripture) .sg = ["aśrāddhabhojī"] ∧
    words (.vow true .scripture) .sg = ["sthaṇḍilaśāyī"] ∧
    words (.vow true .personal) .sg = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- connects: Panini.Batch.B043 | Panini.Batch.B197 | repeated_actions | The three drinking examples and the extended sowing example have two nasal realizations outside the singular.
theorem repeated_actions :
    words (.practice .decoction false) .pl = ["kaṣāyapāyinaḥ","kaṣāyapāyiṇaḥ"] ∧
    words (.practice .milk false) .pl = ["kṣīrapāyinaḥ","kṣīrapāyiṇaḥ"] ∧
    words (.practice .sour false) .pl = ["sauvīrapāyinaḥ","sauvīrapāyiṇaḥ"] ∧
    words (.practice .beans false) .du = ["māṣavāpinau","māṣavāpiṇau"] ∧
    words (.practice .beans true) .du = [] ∧
    words (.practice .gruel false) .pl = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Which participant is the target of man? -/

def opinion (q : Quality) (n : Count) : String :=
  iast q.word ++ (match n with | .sg => "mānī" | .du => "māninau" | .pl => "māninaḥ")

def reflexive (q : Quality) (n : Count) : List String :=
  let word := match n with | .sg => "manyaḥ" | .du => "manyau" | .pl => "manyāḥ"
  [iast q.word ++ "ṃ" ++ word, iast q.word ++ "m" ++ word]

-- coverage: 3.2.82 | judgment | All three qualities with manyate yield the ṇini opinion form for every target, unlike manute.
-- coverage: 3.2.83 | judgment | Add the two spellings of the khaś branch exactly when the thinker is the target, without losing ṇini.
-- connects: Panini.Batch.B043 | Panini.Batch.B035 | judgment | The identities and the homonymous root choice govern whether the class-sign path can reach the surface.
-- connects: Panini.Batch.B043 | Panini.Batch.B147 | judgment | Precisely the self-directed manyate path introduces mum before manya.
theorem judgment (q : Quality) (h : Homonym) (i j : Nat) (n : Count) :
    words (.judgment q h i j) n =
      if h = .divadi then [opinion q n] ++ (if i = j then reflexive q n else []) else [] := by
  rw [words_eq, exact_menu]
  cases h with
  | tanadi => rfl
  | divadi =>
    by_cases e : i = j <;> simp only [admits, self, beq_iff_eq, e, if_true, if_false] <;>
      cases q <;> cases n <;> rfl

theorem reflexive_iff (q : Quality) (h : Homonym) (i j : Nat) (n : Count) (w : String)
    (hw : w ∈ reflexive q n) :
    w ∈ words (.judgment q h i j) n ↔ h = .divadi ∧ i = j := by
  have hd : opinion q n ∉ reflexive q n := by cases q <;> cases n <;> decide
  have he : w ≠ opinion q n := by rintro rfl; exact hd hw
  rw [judgment]
  cases h <;> by_cases e : i = j <;> simp [e, he, hw]

theorem ordinary_ambiguous (q : Quality) (i j : Nat) (n : Count) :
    opinion q n ∈ words (.judgment q .divadi i i) n ∧
    opinion q n ∈ words (.judgment q .divadi i j) n := by
  simp [judgment]

/-! ## Executable inverse, modulo renaming the participants

The two indices in the input can be arbitrarily large. Collapse them
to the two possible equality patterns. A reading remains an answer if
it generates the queried form by *any* of its suffix and spelling choices.
-/

def canonical : Scene → Scene
  | .judgment q h i j => .judgment q h 0 (if i = j then 0 else 1)
  | s => s

def catalog : List Scene :=
  [.eat true true, .eat false true, .camel .comparison, .wolf,
   .vow false .scripture, .vow true .scripture, .flowers false, .flowers true,
   .practice .decoction false, .practice .milk false, .practice .sour false,
   .practice .beans false] ++
  [Quality.learned, .handsome, .fine].flatMap fun q =>
    [.judgment q .divadi 0 0, .judgment q .divadi 0 1]

theorem represented (s : Scene) : canonical s ∈ catalog ↔ admits s = true := by
  cases s with
  | eat hot h => cases hot <;> cases h <;> decide
  | camel u => cases u <;> decide
  | cakes | wolf => decide
  | flowers b => cases b <;> decide
  | vow sl a => cases sl <;> cases a <;> decide
  | practice x h => cases x <;> cases h <;> decide
  | judgment q h i j =>
    rw [canonical, admits]
    split <;> cases q <;> cases h <;> decide

theorem same_words (s : Scene) (n : Count) : words (canonical s) n = words s n := by
  cases s with
  | judgment q h i j =>
    rw [canonical, judgment, judgment]
    by_cases e : i = j <;> simp [e]
  | _ => rfl

def infer (n : Count) (w : String) : List Scene :=
  catalog.filter fun s => (words s n).contains w

theorem infer_iff (n : Count) (w : String) (s : Scene) :
    canonical s ∈ infer n w ↔ w ∈ words s n := by
  simp only [infer, List.mem_filter, List.contains_iff_mem, represented, same_words]
  refine and_iff_right_of_imp ?_
  intro hw
  cases he : admits s with
  | true => rfl
  | false => simp [words_eq, (choices s).2.2.mpr he] at hw

theorem inverse_examples :
    infer .sg "puṣpahārī" = [.flowers false, .flowers true] ∧
    infer .sg "paṇḍitamānī" = [.judgment .learned .divadi 0 0, .judgment .learned .divadi 0 1] ∧
    infer .sg "paṇḍitaṃmanyaḥ" = [.judgment .learned .divadi 0 0] ∧
    infer .du "māṣavāpiṇau" = [.practice .beans false] ∧
    infer .sg "māṣavāpiṇau" = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Panini.Derivation.Habitual
