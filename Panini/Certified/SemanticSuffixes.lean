import Panini.RuleExact
import Panini.Batch.B084
import Panini.Batch.B090
import Panini.Batch.B091
import Panini.Batch.B092
import Panini.Batch.B112

/-!
# Taddhita choices across 4.4.42–84

Each query asks for the marked affix or operation licensed by a local
rule on the derivational branch of 4.1.82. The base supplied is the
semantically connected first term of the paraphrase. The alternative
of keeping the analytic expression is external to affix selection.
Case refers to the source paraphrase. A second case is supplied where
the construction also specifies a possessor or a recipient. Lexemes
use canonical IAST and the stated contextual denotation. Different
words with the same reference are interchangeable only where the
rule uses a class of meanings. A compound can have internally complex
members. Inputs reflect lexical identity before external sound changes.

The requested results preserve the markers, even for two endings
that would produce the same segmental form. A tagged result belongs
to a particular rule and leaves any independent derivation untouched.
Accent, grade, subsequent stem operations and inflection are separate.
-/

namespace Panini.Certified.SemanticSuffixes

open Batch
open B084 (Case)
open B090 (Support Affix)

structure Query (X Y : Type) where
  input : X
  proposed : Y

variable {X Y : Type}

def test [DecidableEq Y] (f : X → List Y) (q : Query X Y) : Bool :=
  decide (q.proposed ∈ f q.input)

@[simp] theorem test_iff [DecidableEq Y] (f : X → List Y) (q : Query X Y) :
    test f q = true ↔ q.proposed ∈ f q.input := by simp [test]

def gate (b : Bool) (ys : List Y) : List Y := if b then ys else []

@[simp] theorem mem_gate {y : Y} {b : Bool} {ys : List Y} :
    y ∈ gate b ys ↔ b = true ∧ y ∈ ys := by cases b <;> simp [gate]

/-! A support outside nominative, accusative and genitive uses
Support.other in this first section. -/

inductive Motion where
  | distributive | facing | other
  deriving DecidableEq

structure Journey where
  base : String
  source : Support
  going : Bool
  adverbial : Motion

def path (s : Journey) : List Affix :=
  gate s.going (B090.affixes s.base s.source (.goes (s.adverbial != .other)))

def pathReading (q : Query Journey Affix) : Prop :=
  q.input.source = .acc ∧ q.input.base = "pratipatha" ∧ q.input.going = true ∧
    (q.input.adverbial = .facing ∨ q.input.adverbial = .distributive) ∧
    (q.proposed = .special .«ṭhan» ∨ q.proposed = .«ṭhak»)

-- coverage: 4.4.42 | exactPath | Accusative pratipatha in the two adverbial constructions of going permits ṭhan or ṭhak
-- reading: 4.4.42 | exactPath | Kāśikā with Nyāsa on distributive and directional avyayībhāva readings, ca retains ṭhak | Analysed base, case, predicate and compound reading | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.42.htm
theorem exactPath : RuleExact "4.4.42" (test path) pathReading := by
  refine ⟨?_, ⟨⟨⟨"pratipatha", .acc, true, .facing⟩, .special .«ṭhan»⟩, rfl⟩,
    ⟨⟨⟨"pratipatha", .acc, true, .other⟩, .«ṭhak»⟩, rfl⟩⟩
  rintro ⟨⟨w,c,g,m⟩,a⟩
  cases m <;> simp [path, pathReading, B090.affixes, B090.eligible, B090.support,
    B090.choices, B090.policy, List.mem_ite_nil_right, and_assoc, and_left_comm, and_comm]

/-- The collective class is open. The word samavāya itself in the
meaning of deliberation does not denote a group. Arrival without
becoming one of the members is insufficient. -/
inductive Denotation where
  | group | deliberation | other
  deriving DecidableEq

structure Assembly where
  base : String
  source : Support
  meaning : Denotation
  arrives : Bool
  becomesMember : Bool

inductive Membership where
  | general | council | army
  deriving DecidableEq

def assemblyRule (w : String) : Membership :=
  if w = "pariṣad" then .council else if w = "senā" then .army else .general

def participate (k : Membership) (s : Assembly) : List Affix :=
  gate (s.source == .acc && s.meaning == .group && s.arrives && s.becomesMember &&
      assemblyRule s.base == k)
    (B090.choices (B090.policy s.base (.joins true)))

def joins (s : Assembly) : Prop :=
  s.source = .acc ∧ s.meaning = .group ∧ s.arrives = true ∧ s.becomesMember = true

def membershipReading (k : Membership) (q : Query Assembly Affix) : Prop :=
  joins q.input ∧
  match k with
  | .general => q.input.base ≠ "pariṣad" ∧ q.input.base ≠ "senā" ∧ q.proposed = .«ṭhak»
  | .council => q.input.base = "pariṣad" ∧ q.proposed = .special .«ṇya»
  | .army => q.input.base = "senā" ∧
      (q.proposed = .special .«ṇya» ∨ q.proposed = .«ṭhak»)

theorem membership_iff (k : Membership) (q : Query Assembly Affix) :
    test (participate k) q = true ↔ membershipReading k q := by
  by_cases h : q.input.base = "pariṣad"
  · cases k <;> simp [participate, assemblyRule, membershipReading, joins, h,
      B090.policy, B090.choices, and_assoc]
  · by_cases h' : q.input.base = "senā" <;> cases k <;>
      simp [participate, assemblyRule, membershipReading, joins, h, h', B090.policy,
        B090.choices, and_assoc]

-- coverage: 4.4.43 | exactMembership | Every accusative group term on the regular branch gives ṭhak for arriving and becoming a member
-- reading: 4.4.43 | exactMembership | Kāśikā, Samavāya denotes a group rather than deliberation, pariṣad and senā have separate routes in 4.4.44–45 | Arbitrary lexeme and denotation, case, arrival and incorporation into the group | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMembership : RuleExact "4.4.43" (test (participate .general))
    (membershipReading .general) := by
  exact ⟨membership_iff .general,
    ⟨⟨⟨"samūha", .acc, .group, true, true⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"samūha", .acc, .group, true, false⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.44 | exactCouncil | Pariṣad displaces ṭhak with ṇya when someone joins the assembly
-- reading: 4.4.44 | exactCouncil | Kāśikā, The accusative collective and incorporation requirements continue from 4.4.43 | Word identity, meaning, case and relation of arrival to membership | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCouncil : RuleExact "4.4.44" (test (participate .council))
    (membershipReading .council) := by
  exact ⟨membership_iff .council,
    ⟨⟨⟨"pariṣad", .acc, .group, true, true⟩, .special .«ṇya»⟩, rfl⟩,
    ⟨⟨⟨"pariṣad", .acc, .group, true, true⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.45 | exactArmy | Senā offers ṇya or the earlier ṭhak when someone joins the army
-- reading: 4.4.45 | exactArmy | Kāśikā, The replacement of ṭhak is optional within the accusative membership construction | Word identity, meaning, case and relation of arrival to membership | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactArmy : RuleExact "4.4.45" (test (participate .army))
    (membershipReading .army) := by
  exact ⟨membership_iff .army,
    ⟨⟨⟨"senā", .acc, .group, true, true⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"senā", .nom, .group, true, true⟩, .special .«ṇya»⟩, rfl⟩⟩

/-- A servant who keeps an unhelpful distance from the master
and a mendicant confining his gaze to the step ahead are the two
specified referents. Unrestricted literal seeing is a separate case. -/
structure Vision where
  base : String
  source : Support
  sees : Bool
  referent : B090.Referent

def vision (s : Vision) : List Affix :=
  gate s.sees (B090.affixes s.base s.source (.sees s.referent))

def visualReading (q : Query Vision Affix) : Prop :=
  q.input.sees = true ∧ q.input.source = .acc ∧
    ((q.input.referent = .inattentiveServant ∧ q.input.base = "lalāṭa") ∨
     (q.input.referent = .downcastMendicant ∧ q.input.base = "kukkuṭī")) ∧
    q.proposed = .«ṭhak»

-- coverage: 4.4.46 | exactVision | The two accusative seeing designations pair lalāṭa with the inattentive servant and kukkuṭī with the downcast mendicant
-- reading: 4.4.46 | exactVision | Kāśikā, Saṃjñā restricts the referent, neither ordinary literal seeing nor naming alone suffices | Analysed word, case, seeing predicate and contextual referent including the two specified behaviors | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactVision : RuleExact "4.4.46" (test vision) visualReading := by
  refine ⟨?_, ⟨⟨⟨"lalāṭa", .acc, true, .inattentiveServant⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"kukkuṭī", .acc, true, .literal⟩, .«ṭhak»⟩, rfl⟩⟩
  rintro ⟨⟨w,c,g,r⟩,a⟩
  cases r <;> simp [vision, visualReading, B090.affixes, B090.eligible, B090.support,
    B090.policy, B090.choices, List.mem_ite_nil_right, and_assoc]


/-! The lexical enumeration in the Puṣpā Kāśikā includes hotṛ.
For its overlap with the ṛ-final rule we use the explicitly reported
ritual-office interpretation. Hotṛ as an officiating priest belongs
to this list, its other senses fall under 4.4.49. See
https://sanskritvidya.com/panini/4/4/49 . The nara addition and the
special subsequent losses on two ṛ stems are separate vārttikas.
-/
structure Charge where
  base : String
  source : Support
  office : Bool
  customary : Bool
  leasePayment : Bool

def inMahi (s : Charge) : Bool :=
  B090.mahisyadi.contains s.base || (s.base == "hotṛ" && s.office)

def royalList (s : Charge) : Prop :=
  s.base = "mahiṣī" ∨ s.base = "prajāvatī" ∨ s.base = "pralepikā" ∨
  s.base = "vilepikā" ∨ s.base = "anulepikā" ∨ s.base = "purohita" ∨
  s.base = "maṇipālī" ∨ s.base = "anucāraka" ∨ s.base = "yajamāna" ∨
  (s.base = "hotṛ" ∧ s.office = true)

theorem mahi_iff (s : Charge) : inMahi s = true ↔ royalList s := by
  simp [inMahi, royalList, B090.mahisyadi, or_assoc]

def finalR (s : Charge) : Prop := ∃ l, s.base.toList = l ++ ['ṛ']

inductive Due where
  | regular | list | vowel
  deriving DecidableEq

def dues (d : Due) (s : Charge) : List Affix :=
  let slot := if inMahi s then Due.list else
    if s.base.toList.getLast? == some 'ṛ' then .vowel else .regular
  let suffix := match slot with
    | .regular => B090.Policy.inherited
    | .vowel => .instead .«añ»
    | .list => .instead .«aṇ»
  gate (s.source == .gen && s.customary && slot == d) (B090.choices suffix)

def dueReading (d : Due) (q : Query Charge Affix) : Prop :=
  q.input.source = .gen ∧ q.input.customary = true ∧
  match d with
  | .regular => ¬royalList q.input ∧ ¬finalR q.input ∧ q.proposed = .«ṭhak»
  | .list => royalList q.input ∧ q.proposed = .special .«aṇ»
  | .vowel => ¬royalList q.input ∧ finalR q.input ∧ q.proposed = .special .«añ»

theorem dues_iff (d : Due) (q : Query Charge Affix) : test (dues d) q = true ↔ dueReading d q := by
  have e (s : Charge) : s.base.data.getLast? = some 'ṛ' ↔ finalR s :=
    List.getLast?_eq_some_iff
  by_cases l : royalList q.input <;> by_cases v : finalR q.input <;> cases d <;>
    simp [dues, dueReading, B090.choices, mahi_iff, e, l, v, and_assoc]

-- coverage: 4.4.47 | exactCustom | Genitive customary due takes ṭhak outside the mahiṣī list and the ṛ-final rule
-- reading: 4.4.47 | exactCustom | Kāśikā, Dharmya denotes what custom sanctions, with 4.4.48 and 4.4.49 given priority | Analysed nominal, case, office sense and characterization of what is due | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCustom : RuleExact "4.4.47" (test (dues .regular)) (dueReading .regular) := by
  exact ⟨dues_iff .regular,
    ⟨⟨⟨"āpaṇa", .gen, false, true, false⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"mahiṣī", .gen, false, true, false⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.48 | exactMahi | All ten mahiṣī-series terms in the genitive due construction take aṇ
-- reading: 4.4.48 | exactMahi | Kāśikā, Puṣpā list with the ritual sense of hotṛ as reported in the commentary on 4.4.49 | Canonical lexeme, case, customary entitlement and ritual office sense of hotṛ | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactMahi : RuleExact "4.4.48" (test (dues .list)) (dueReading .list) := by
  exact ⟨dues_iff .list,
    ⟨⟨⟨"hotṛ", .gen, true, true, false⟩, .special .«aṇ»⟩, rfl⟩,
    ⟨⟨⟨"hotṛ", .gen, false, true, false⟩, .special .«aṇ»⟩, rfl⟩⟩

-- coverage: 4.4.49 | exactFinalR | Ṛ-final stems in the customary due construction take añ outside the ritual hotṛ exception
-- reading: 4.4.49 | exactFinalR | Kāśikā, The sense distinction for hotṛ reported at Sanskrit Vidya, before separate vārttika additions and stem adjustments | IAST stem, case, custom and office sense | https://sanskritvidya.com/panini/4/4/49
theorem exactFinalR : RuleExact "4.4.49" (test (dues .vowel)) (dueReading .vowel) := by
  exact ⟨dues_iff .vowel,
    ⟨⟨⟨"potṛ", .gen, true, true, false⟩, .special .«añ»⟩, rfl⟩,
    ⟨⟨⟨"hotṛ", .gen, true, true, false⟩, .special .«añ»⟩, rfl⟩⟩

def rent (s : Charge) : List Affix :=
  gate s.leasePayment (B090.affixes s.base s.source (.levy s.customary))

-- coverage: 4.4.50 | exactRent | A genitive base for the payment called avakraya takes ṭhak whether or not sanctioned by custom
-- reading: 4.4.50 | exactRent | Kāśikā, Tasya persists but dharmya need not hold, and the prior lexical exceptions do not carry over | Analysed stem, source case and interpretation as the sum paid for the lease | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactRent : RuleExact "4.4.50" (test rent)
    (fun q => q.input.leasePayment = true ∧ q.input.source = .gen ∧ q.proposed = .«ṭhak») := by
  refine ⟨?_, ⟨⟨⟨"āpaṇa", .gen, false, false, true⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"āpaṇa", .nom, false, true, true⟩, .«ṭhak»⟩, rfl⟩⟩
  intro q
  simp [rent, B090.affixes, B090.support, B090.eligible, B090.policy,
    B090.choices, List.mem_ite_nil_right]


/-! One source analysis for sale, skill and weapon. The craft use
includes all arts, with an instrument word understood as its playing
when it occurs in the specialized examples. The role of mere possession
is distinct from these three uses. For aromatic merchandise the sense
of the word as a particular perfume is supplied separately. -/
inductive Employment where
  | merchandise | craft | weapon | mereObject
  deriving DecidableEq

structure Trade where
  base : String
  source : Support
  possessor : Support
  use : Employment
  fragrance : Bool

inductive Route where
  | ordinary | salt | scents | shalalu | craft | drums | weapon | axe | spear
  deriving DecidableEq

def sector (s : Trade) : Option Route :=
  match s.use with
  | .merchandise =>
    if s.base = "lavaṇa" then some .salt
    else if s.fragrance && s.base == "śalālu" then some .shalalu
    else if s.fragrance && B090.kisaradi.contains s.base then some .scents
    else some .ordinary
  | .craft =>
    if s.base ∈ ["maḍḍuka","jharjhara"] then some .drums else some .craft
  | .weapon =>
    if s.base = "paraśvadha" then some .axe
    else if s.base ∈ ["śakti","yaṣṭi"] then some .spear
    else some .weapon
  | .mereObject => none

def allocation : Route → B090.Policy
  | .ordinary | .craft | .weapon => .inherited
  | .salt => .instead .«ṭhañ»
  | .scents => .instead .«ṣṭhan»
  | .shalalu => .alongside .«ṣṭhan»
  | .drums => .alongside .«aṇ»
  | .axe => .alongside .«ṭhañ»
  | .spear => .instead .«īkak»

def trade (k : Route) (s : Trade) : List Affix :=
  gate (s.source == .nom && s.possessor == .gen && sector s == some k)
    (B090.choices (allocation k))

def perfume (w : String) : Prop :=
  w = "kiśara" ∨ w = "narada" ∨ w = "nalada" ∨ w = "sumaṅgala" ∨ w = "tagara" ∨
  w = "guggulu" ∨ w = "uśīra" ∨ w = "haridrā" ∨ w = "haridrāyaṇī"

def situation (k : Route) (s : Trade) : Prop :=
  match k with
  | .ordinary => s.use = .merchandise ∧ s.base ≠ "lavaṇa" ∧
      ¬(s.fragrance = true ∧ (perfume s.base ∨ s.base = "śalālu"))
  | .salt => s.use = .merchandise ∧ s.base = "lavaṇa"
  | .scents => s.use = .merchandise ∧ s.fragrance = true ∧ perfume s.base
  | .shalalu => s.use = .merchandise ∧ s.fragrance = true ∧ s.base = "śalālu"
  | .craft => s.use = .craft ∧ s.base ≠ "maḍḍuka" ∧ s.base ≠ "jharjhara"
  | .drums => s.use = .craft ∧ (s.base = "maḍḍuka" ∨ s.base = "jharjhara")
  | .weapon => s.use = .weapon ∧ s.base ≠ "paraśvadha" ∧ s.base ≠ "śakti" ∧ s.base ≠ "yaṣṭi"
  | .axe => s.use = .weapon ∧ s.base = "paraśvadha"
  | .spear => s.use = .weapon ∧ (s.base = "śakti" ∨ s.base = "yaṣṭi")

theorem perfume_iff (w : String) : w ∈ B090.kisaradi ↔ perfume w := by
  simp [B090.kisaradi, perfume]

theorem sector_iff (k : Route) (s : Trade) : sector s = some k ↔ situation k s := by
  rcases s with ⟨w,c,p,u,f⟩
  cases u with
  | merchandise =>
    by_cases a : w = "lavaṇa"
    · subst w
      cases k <;> simp [sector, situation, perfume]
    by_cases b : w = "śalālu"
    · subst w
      cases f <;> cases k <;> simp [sector, situation, B090.kisaradi, perfume]
    cases f <;> cases k <;> by_cases e : perfume w <;>
      simp only [sector, situation, Bool.and_eq_true, beq_iff_eq, perfume_iff] <;>
      simp [a,b,e,perfume_iff]
  | craft => by_cases x : w = "maḍḍuka" <;> by_cases y : w = "jharjhara" <;>
      cases k <;> simp [sector, situation, x,y]
  | weapon =>
    by_cases a : w = "paraśvadha"
    · subst w
      cases k <;> simp [sector, situation]
    by_cases x : w = "śakti" <;> by_cases y : w = "yaṣṭi" <;>
      cases k <;> simp [sector, situation, a,x,y]
  | mereObject => cases k <;> simp [sector, situation]

def selected (k : Route) (a : Affix) : Prop :=
  match k with
  | .ordinary | .craft | .weapon => a = .«ṭhak»
  | .salt => a = .special .«ṭhañ»
  | .scents => a = .special .«ṣṭhan»
  | .shalalu => a = .special .«ṣṭhan» ∨ a = .«ṭhak»
  | .drums => a = .special .«aṇ» ∨ a = .«ṭhak»
  | .axe => a = .special .«ṭhañ» ∨ a = .«ṭhak»
  | .spear => a = .special .«īkak»

def tradeReading (k : Route) (q : Query Trade Affix) : Prop :=
  q.input.source = .nom ∧ q.input.possessor = .gen ∧
    situation k q.input ∧ selected k q.proposed

theorem trades_iff (k : Route) (q : Query Trade Affix) :
    test (trade k) q = true ↔ tradeReading k q := by
  have menu (a : Affix) : a ∈ B090.choices (allocation k) ↔ selected k a := by
    cases k <;> simp [allocation, B090.choices, selected]
  simp [trade, tradeReading, sector_iff, menu, and_assoc]

-- coverage: 4.4.51 | exactWare | Merchandise in the nominative with the seller in the genitive takes ṭhak by the general route
-- reading: 4.4.51 | exactWare | Kāśikā, Panya is incorporated into the derivative, with 4.4.52–54 handled separately | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactWare : RuleExact "4.4.51" (test (trade .ordinary)) (tradeReading .ordinary) := by
  exact ⟨trades_iff .ordinary,
    ⟨⟨⟨"apūpa", .nom, .gen, .merchandise, false⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"apūpa", .nom, .other, .merchandise, false⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.52 | exactSalt | Lavaṇa as merchandise replaces ṭhak by ṭhañ
-- reading: 4.4.52 | exactSalt | Kāśikā, The marker distinction is retained even where the two endings would look alike | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactSalt : RuleExact "4.4.52" (test (trade .salt)) (tradeReading .salt) := by
  exact ⟨trades_iff .salt,
    ⟨⟨⟨"lavaṇa", .nom, .gen, .merchandise, false⟩, .special .«ṭhañ»⟩, rfl⟩,
    ⟨⟨⟨"lavaṇa", .nom, .gen, .mereObject, false⟩, .special .«ṭhañ»⟩, rfl⟩⟩

-- coverage: 4.4.53 | exactFragrances | All nine recited kiśara-series fragrances take ṣṭhan as merchandise
-- reading: 4.4.53 | exactFragrances | Kāśikā, The Puṣpā gaṇa applies in the specific fragrance readings and supersedes ṭhak | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactFragrances : RuleExact "4.4.53" (test (trade .scents)) (tradeReading .scents) := by
  exact ⟨trades_iff .scents,
    ⟨⟨⟨"haridrāyaṇī", .nom, .gen, .merchandise, true⟩, .special .«ṣṭhan»⟩, rfl⟩,
    ⟨⟨⟨"haridrāyaṇī", .nom, .other, .merchandise, true⟩, .special .«ṣṭhan»⟩, rfl⟩⟩

-- coverage: 4.4.54 | exactShalalu | Śalālu as a fragrance for sale permits ṣṭhan or ṭhak
-- reading: 4.4.54 | exactShalalu | Kāśikā, The same fragrance interpretation is required, with retention of ṭhak explicitly allowed | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactShalalu : RuleExact "4.4.54" (test (trade .shalalu)) (tradeReading .shalalu) := by
  exact ⟨trades_iff .shalalu,
    ⟨⟨⟨"śalālu", .nom, .gen, .merchandise, true⟩, .special .«ṣṭhan»⟩, rfl⟩,
    ⟨⟨⟨"śalālu", .nom, .gen, .mereObject, true⟩, .special .«ṣṭhan»⟩, rfl⟩⟩

-- coverage: 4.4.55 | exactCraft | An art or skill in the nominative takes ṭhak in relation to the person possessing it, on the regular route
-- reading: 4.4.55 | exactCraft | Kāśikā, Śilpa is skill, including an instrument word used for its playing, before the two special instruments are routed to 4.4.56 | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCraft : RuleExact "4.4.55" (test (trade .craft)) (tradeReading .craft) := by
  exact ⟨trades_iff .craft,
    ⟨⟨⟨"vīṇā", .nom, .gen, .craft, false⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"vīṇā", .nom, .other, .craft, false⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.56 | exactDrums | In the skill construction maḍḍuka and jharjhara offer aṇ or ṭhak
-- reading: 4.4.56 | exactDrums | Kāśikā, The two instrument words denote the skilled performance, retaining ṭhak beside aṇ | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactDrums : RuleExact "4.4.56" (test (trade .drums)) (tradeReading .drums) := by
  exact ⟨trades_iff .drums,
    ⟨⟨⟨"maḍḍuka", .nom, .gen, .craft, false⟩, .special .«aṇ»⟩, rfl⟩,
    ⟨⟨⟨"maḍḍuka", .nom, .gen, .mereObject, false⟩, .special .«aṇ»⟩, rfl⟩⟩

-- coverage: 4.4.57 | exactWeapon | A weapon in the nominative takes ṭhak in relation to its user on the regular route
-- reading: 4.4.57 | exactWeapon | Kāśikā, The praharaṇa meaning entails use as a weapon, with 4.4.58–59 routed separately | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactWeapon : RuleExact "4.4.57" (test (trade .weapon)) (tradeReading .weapon) := by
  exact ⟨trades_iff .weapon,
    ⟨⟨⟨"asi", .nom, .gen, .weapon, false⟩, .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"asi", .nom, .other, .weapon, false⟩, .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.58 | exactAxe | Paraśvadha as weapon has both ṭhañ and ṭhak with distinct markers
-- reading: 4.4.58 | exactAxe | Kāśikā, Ca retains the general ṭhak beside ṭhañ, preserving the distinction relevant to accent | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAxe : RuleExact "4.4.58" (test (trade .axe)) (tradeReading .axe) := by
  exact ⟨trades_iff .axe,
    ⟨⟨⟨"paraśvadha", .nom, .gen, .weapon, false⟩, .special .«ṭhañ»⟩, rfl⟩,
    ⟨⟨⟨"paraśvadha", .nom, .gen, .mereObject, false⟩, .special .«ṭhañ»⟩, rfl⟩⟩

-- coverage: 4.4.59 | exactSpearStaff | The two weapon terms śakti and yaṣṭi displace ṭhak with īkak
-- reading: 4.4.59 | exactSpearStaff | Kāśikā, Both named bases require a weapon sense with nominative source and genitive possessor | Canonical word, source and possessor cases, role of the designated item and any contextual fragrance sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactSpearStaff : RuleExact "4.4.59" (test (trade .spear)) (tradeReading .spear) := by
  exact ⟨trades_iff .spear,
    ⟨⟨⟨"yaṣṭi", .nom, .gen, .weapon, false⟩, .special .«īkak»⟩, rfl⟩,
    ⟨⟨⟨"yaṣṭi", .nom, .other, .weapon, false⟩, .special .«īkak»⟩, rfl⟩⟩


/-! The remaining results use the B091 affix type, which also
distinguishes an overt affix from luk of that affix. The two
arguments of tad asya and tad asmai have independent cases. -/

open B091 (Outcome)

structure Pair where
  subject : Case
  related : Case
  deriving DecidableEq

def possessive (p : Pair) : Bool := p.subject == .nom && p.related == .gen
def beneficiary (p : Pair) : Bool := p.subject == .nom && p.related == .dat

theorem poss_iff (p : Pair) : possessive p = true ↔ p = ⟨.nom,.gen⟩ := by
  cases p
  simp [possessive]

theorem ben_iff (p : Pair) : beneficiary p = true ↔ p = ⟨.nom,.dat⟩ := by
  cases p
  simp [beneficiary]

inductive Opinion where
  | afterlife (affirmed : Bool)
  | followsEvidence
  | other
  deriving DecidableEq

structure Belief where
  base : String
  source : Pair
  claim : Opinion

def opinionMenu (s : Belief) : List Outcome :=
  let topic := match s.claim with
    | .afterlife yes =>
      if (s.base == "asti") == yes then B091.Topic.hereafter else .other
    | .followsEvidence => .evidence
    | .other => .other
  gate (possessive s.source)
    (B091.realize (B091.select (.simple s.base) (.opinion topic)))

def opinionReading (q : Query Belief Outcome) : Prop :=
  q.input.source = ⟨.nom,.gen⟩ ∧
    ((q.input.base = "asti" ∧ q.input.claim = .afterlife true) ∨
     (q.input.base = "nāsti" ∧ q.input.claim = .afterlife false) ∨
     (q.input.base = "diṣṭa" ∧ q.input.claim = .followsEvidence)) ∧
    q.proposed = .overt .«ṭhak»

-- coverage: 4.4.60 | exactBelief | Only the specified affirmation and denial of a world beyond and the evidence-following diṣṭa reading take ṭhak
-- reading: 4.4.60 | exactBelief | Kāśikā, The conveyed opinion is decisive, the bare fact of having an opinion is insufficient | Cited lexical expression, source and possessor cases and content of the belief | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactBelief : RuleExact "4.4.60" (test opinionMenu) opinionReading := by
  refine ⟨?_, ⟨⟨⟨"nāsti", ⟨.nom,.gen⟩, .afterlife false⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨"nāsti", ⟨.nom,.gen⟩, .afterlife true⟩, .overt .«ṭhak»⟩, rfl⟩⟩
  rintro ⟨⟨w,c,t⟩,a⟩
  simp only [test_iff, opinionMenu, mem_gate, poss_iff, opinionReading]
  apply and_congr_right
  intro _
  have casesOf : ∀ t : Opinion, t = .afterlife true ∨ t = .afterlife false ∨
      t = .followsEvidence ∨ t = .other := by
    intro p
    cases p with
    | afterlife b => cases b <;> simp
    | _ => simp
  rcases casesOf t with rfl | rfl | rfl | rfl <;>
    by_cases x : w = "asti" <;> by_cases y : w = "nāsti" <;> by_cases z : w = "diṣṭa" <;>
    simp_all [B091.select, B091.realize, B091.inherited]

/-- Thirteen fixed members and the productive prefixed sthā entry
of the Puṣpā chatrādi list. For a sthā derivative the prior analysis
supplies the underlying root and any preverbs. Other names, including
upasthāna, are cited as lexical units. -/
inductive HabitBase where
  | named (w : String)
  | stha (preverbs : List String)
  deriving DecidableEq

def fixedHabit : List String :=
  ["chatra", "bubhukṣā", "śikṣā", "puroha", "curā", "upasthāna", "ṛṣi",
   "karman", "viśvadhā", "tapas", "satya", "anṛta", "śibikā"]

def exceptional : HabitBase → Bool
  | .named w => fixedHabit.contains w
  | .stha ps => !ps.isEmpty

def habitClass (b : HabitBase) : Prop :=
  b = .named "chatra" ∨ b = .named "bubhukṣā" ∨ b = .named "śikṣā" ∨
  b = .named "puroha" ∨ b = .named "curā" ∨ b = .named "upasthāna" ∨
  b = .named "ṛṣi" ∨ b = .named "karman" ∨ b = .named "viśvadhā" ∨
  b = .named "tapas" ∨ b = .named "satya" ∨ b = .named "anṛta" ∨
  b = .named "śibikā" ∨ ∃ u ps, b = .stha (u::ps)

theorem exceptional_iff (b : HabitBase) : exceptional b = true ↔ habitClass b := by
  cases b with
  | named w => simp [exceptional, habitClass, fixedHabit]
  | stha ps => cases ps <;> simp [exceptional, habitClass]

inductive Conduct where
  | habitual | isolated | other
  deriving DecidableEq

structure Habit where
  base : HabitBase
  source : Pair
  behavior : Conduct

def conduct (special : Bool) (h : Habit) : List Outcome :=
  let e := exceptional h.base
  gate (possessive h.source && h.behavior == .habitual && e == special)
    (B091.realize (if e then .replace .«ṇa» else .regular 61))

def conductReading (special : Bool) (q : Query Habit Outcome) : Prop :=
  q.input.source = ⟨.nom,.gen⟩ ∧ q.input.behavior = .habitual ∧
  if special then habitClass q.input.base ∧ q.proposed = .overt .«ṇa»
  else ¬habitClass q.input.base ∧ q.proposed = .overt .«ṭhak»

theorem conduct_iff (s : Bool) (q : Query Habit Outcome) :
    test (conduct s) q = true ↔ conductReading s q := by
  simp only [test_iff, conduct, mem_gate, Bool.and_eq_true, poss_iff,
    conductReading, ← exceptional_iff]
  cases s <;> cases exceptional q.input.base <;>
    simp [B091.realize, B091.inherited, and_assoc]

-- coverage: 4.4.61 | exactConduct | A characteristic practice in a nominative-genitive construction takes ṭhak outside the chatra series
-- reading: 4.4.61 | exactConduct | Kāśikā, Śīla is habitual disposition including an activity expressed through its object, after separating 4.4.62 | Word identity, argument cases and habitual as opposed to isolated behavior | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactConduct : RuleExact "4.4.61" (test (conduct false)) (conductReading false) := by
  exact ⟨conduct_iff false,
    ⟨⟨⟨.named "apūpa", ⟨.nom,.gen⟩, .habitual⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.named "apūpa", ⟨.nom,.gen⟩, .isolated⟩, .overt .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.62 | exactChatra | All fourteen Puṣpā chatrādi entries replace ṭhak by ṇa in the habit construction, with sthā restricted to prefixed uses
-- reading: 4.4.62 | exactChatra | Kāśikā, Sthā requires a preverb, while lexical upasthāna has its own entry, chatra includes the habit of shielding a teacher | Canonical lexeme or segmented sthā analysis, preverbs, argument cases and characteristic conduct | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactChatra : RuleExact "4.4.62" (test (conduct true)) (conductReading true) := by
  exact ⟨conduct_iff true,
    ⟨⟨⟨.stha ["ava"], ⟨.nom,.gen⟩, .habitual⟩, .overt .«ṇa»⟩, rfl⟩,
    ⟨⟨⟨.stha [], ⟨.nom,.gen⟩, .habitual⟩, .overt .«ṇa»⟩, rfl⟩⟩


/-! In 63–64 the source records a recitation departure, e.g. an
incorrect accent. The first member, when present, is given in SLP1
before junction. The rest of the compound has no separate test. -/
structure Lapse where
  source : Pair
  occurred : Bool
  inStudy : Bool
  misreading : Bool
  first : Option B112.Tape

def longFirst : Option B112.Tape → Bool
  | none => false
  | some xs => decide (2 < B112.vowelCount xs)

def manyVowels (first : Option B112.Tape) : Prop :=
  ∃ xs a b c rest, first = some xs ∧ xs.filter B112.isVowel = a :: b :: c :: rest

theorem long_iff (first : Option B112.Tape) : longFirst first = true ↔ manyVowels first := by
  cases first with
  | none => simp [longFirst, manyVowels]
  | some xs =>
    simp [longFirst, B112.vowelCount, manyVowels]
    generalize xs.filter B112.isVowel = ys
    cases ys with
    | nil => simp
    | cons a ys =>
      cases ys with
      | nil => simp
      | cons b ys => cases ys <;> simp

def lapse (special : Bool) (h : Lapse) : List Outcome :=
  let e := longFirst h.first
  gate (possessive h.source && h.occurred && h.inStudy && h.misreading && e == special)
    (B091.realize (if e then .replace .«ṭhac» else .regular 63))

def lapseReading (special : Bool) (q : Query Lapse Outcome) : Prop :=
  q.input.source = ⟨.nom,.gen⟩ ∧ q.input.occurred ∧ q.input.inStudy ∧ q.input.misreading ∧
  if special then manyVowels q.input.first ∧ q.proposed = .overt .«ṭhac»
  else ¬manyVowels q.input.first ∧ q.proposed = .overt .«ṭhak»

theorem lapse_iff (s : Bool) (q : Query Lapse Outcome) :
    test (lapse s) q = true ↔ lapseReading s q := by
  simp only [test_iff, lapse, mem_gate, Bool.and_eq_true, poss_iff,
    lapseReading, ← long_iff]
  cases s <;> cases longFirst q.input.first <;>
    simp [B091.realize, B091.inherited, and_assoc]

-- coverage: 4.4.63 | exactLapse | A completed recitation lapse in study takes ṭhak except after a compound with a polysyllabic first member of three or more vowels
-- reading: 4.4.63 | exactLapse | Kāśikā, Apapāṭha in a nominative-genitive construction with 4.4.64 taking priority | Case pair, occurrence, study context, error analysis and optional first member in SLP1 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
-- connects: Panini.Batch.B112 | Panini.Batch.B091 | exactLapse | Filtering the first member by vowel count controls inheritance of ṭhak
theorem exactLapse : RuleExact "4.4.63" (test (lapse false)) (lapseReading false) := by
  exact ⟨lapse_iff false,
    ⟨⟨⟨⟨.nom,.gen⟩, true, true, true, some "eka".toList⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨⟨.nom,.gen⟩, false, true, true, some "eka".toList⟩, .overt .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.64 | exactLongFirst | A study lapse expressed with at least three vowels in the first member requires ṭhac in place of ṭhak
-- reading: 4.4.64 | exactLongFirst | Kāśikā, Bahvac qualifies the first member alone, including the numeral in dvādaśānya | Case pair, occurrence, study context, error analysis and optional first member in SLP1 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
-- connects: Panini.Batch.B112 | Panini.Batch.B091 | exactLongFirst | The first member vowel count selects ṭhac before suffix realization
theorem exactLongFirst : RuleExact "4.4.64" (test (lapse true)) (lapseReading true) := by
  exact ⟨lapse_iff true,
    ⟨⟨⟨⟨.nom,.gen⟩, true, true, true, some "dvAdaSa".toList⟩, .overt .«ṭhac»⟩, rfl⟩,
    ⟨⟨⟨⟨.nom,.gen⟩, true, true, true, some "dvAdaSa".toList⟩, .overt .«ṭhak»⟩, rfl⟩⟩

inductive FoodKind where
  | bhaksa | otherFood | nonfood
  deriving DecidableEq

inductive Benefit where
  | consumption | otherUse | none
  deriving DecidableEq

structure Beneficial where
  source : Pair
  food : FoodKind
  benefit : Benefit

def beneficial (x : Beneficial) : List Outcome :=
  gate (beneficiary x.source && x.food == .bhaksa && x.benefit == .consumption)
    (B091.realize (.regular 65))

-- coverage: 4.4.65 | exactConsumption | Ṭhak denotes the dative beneficiary of consuming a nominative bhakṣa
-- reading: 4.4.65 | exactConsumption | Kāśikā, Vibhaktivipariṇāma changes the carried genitive to a dative with hita and incorporates the eating action | Independent bhakṣa classification, case pair and mode of benefit | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactConsumption : RuleExact "4.4.65" (test beneficial)
    (fun q => q.input.source = ⟨.nom,.dat⟩ ∧ q.input.food = .bhaksa ∧
      q.input.benefit = .consumption ∧ q.proposed = .overt .«ṭhak») := by
  refine ⟨?_, ⟨⟨⟨⟨.nom,.dat⟩, .bhaksa, .consumption⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨⟨.nom,.gen⟩, .bhaksa, .consumption⟩, .overt .«ṭhak»⟩, rfl⟩⟩
  intro q
  simp [beneficial, ben_iff, B091.realize, B091.inherited, and_assoc]


/-! The rule for a fixed grant follows niyogena, distinguishing the
alternative interpretation as mere frequency. Māṃsaudana is represented
as a single compound with the two members māṃsa and odana. -/
open B091 (Base)

inductive Provision where
  | fixed | frequent | occasional
  deriving DecidableEq

structure Grant where
  base : Base
  source : Pair
  given : Bool
  mode : Provision

inductive GrantKind where
  | regular | special | choice
  deriving DecidableEq

def grantKind : B091.Plan → GrantKind
  | .replace _ => .special
  | .optional .. => .choice
  | _ => .regular

def grant (k : GrantKind) (g : Grant) : List Outcome :=
  let p := B091.giftPlan g.base
  gate (beneficiary g.source && g.given && g.mode == .fixed && grantKind p == k)
    (B091.realize p)

def grantReading (k : GrantKind) (q : Query Grant Outcome) : Prop :=
  let b := q.input.base
  q.input.source = ⟨.nom,.dat⟩ ∧ q.input.given ∧ q.input.mode = .fixed ∧
  match k with
  | .regular => b ≠ .simple "śrāṇā" ∧ b ≠ .compound "māṃsa" "odana" ∧
      b ≠ .simple "bhakta" ∧ q.proposed = .overt .«ṭhak»
  | .special => (b = .simple "śrāṇā" ∨ b = .compound "māṃsa" "odana") ∧
      q.proposed = .overt .«ṭiṭhan»
  | .choice => b = .simple "bhakta" ∧
      (q.proposed = .overt .«aṇ» ∨ q.proposed = .overt .«ṭhak»)

theorem grant_iff (k : GrantKind) (q : Query Grant Outcome) :
    test (grant k) q = true ↔ grantReading k q := by
  simp only [test_iff, grant, mem_gate, Bool.and_eq_true, ben_iff,
    grantReading, B091.giftPlan]
  by_cases h : q.input.base = .simple "śrāṇā" ∨ q.input.base = .compound "māṃsa" "odana"
  · rcases h with h|h <;> cases k <;> simp [h, grantKind, B091.realize, and_assoc]
  · by_cases f : q.input.base = .simple "bhakta" <;> cases k <;>
      simp [h, (not_or.mp h).1, (not_or.mp h).2, f, grantKind,
        B091.realize, B091.inherited, and_assoc]

-- coverage: 4.4.66 | exactGrant | A fixed grant in the nominative licenses ṭhak for its dative recipient outside the two special provisions
-- reading: 4.4.66 | exactGrant | Kāśikā, Niyoga is a fixed assignment, distinguishing the alternative reading as mere regularity, with 4.4.67–68 separate | Segmented nominal, cases, transfer and prescription status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactGrant : RuleExact "4.4.66" (test (grant .regular)) (grantReading .regular) := by
  exact ⟨grant_iff _,
    ⟨⟨⟨.simple "apūpa", ⟨.nom,.dat⟩, true, .fixed⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "apūpa", ⟨.nom,.dat⟩, true, .frequent⟩, .overt .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.67 | exactGruel | Śrāṇā or māṃsaudana given by fixed assignment requires ṭiṭhan
-- reading: 4.4.67 | exactGruel | Kāśikā, Two-base reading excluding separate māṃsa and odana under the alternative division | Segmented nominal, cases, transfer and prescription status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactGruel : RuleExact "4.4.67" (test (grant .special)) (grantReading .special) := by
  exact ⟨grant_iff _,
    ⟨⟨⟨.compound "māṃsa" "odana", ⟨.nom,.dat⟩, true, .fixed⟩, .overt .«ṭiṭhan»⟩, rfl⟩,
    ⟨⟨⟨.simple "odana", ⟨.nom,.dat⟩, true, .fixed⟩, .overt .«ṭiṭhan»⟩, rfl⟩⟩

-- coverage: 4.4.68 | exactBhakta | For a fixed grant of bhakta both aṇ and inherited ṭhak are available
-- reading: 4.4.68 | exactBhakta | Kāśikā, Anyatarasyām leaves ṭhak alongside aṇ, with the same dative recipient construction | Segmented nominal, cases, transfer and prescription status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactBhakta : RuleExact "4.4.68" (test (grant .choice)) (grantReading .choice) := by
  exact ⟨grant_iff _,
    ⟨⟨⟨.simple "bhakta", ⟨.nom,.dat⟩, true, .fixed⟩, .overt .«aṇ»⟩, rfl⟩,
    ⟨⟨⟨.simple "bhakta", ⟨.nom,.dat⟩, true, .fixed⟩, .overt .«ṭiṭhan»⟩, rfl⟩⟩


/-! For the -anta conditions we test a final compound member in
the lexical parse, before vowel sandhi. Thus a spelling ending in
similar letters is insufficient. -/
def finalMember (x : Base) (s : String) : Prop := ∃ first, x = .compound first s

theorem ends_iff (b : Base) (s : String) : B091.endsIn s b = true ↔ finalMember b s := by
  cases b <;> simp [B091.endsIn, finalMember]

inductive Station where
  | entrusted | assignedWork | present
  deriving DecidableEq

structure Duty where
  base : Base
  source : Case
  station : Station

def duty (special : Bool) (d : Duty) : List Outcome :=
  gate (d.source == .loc && d.station != .present && B091.endsIn "agāra" d.base == special)
    (B091.realize (B091.select d.base .appointed))

def dutyReading (special : Bool) (q : Query Duty Outcome) : Prop :=
  q.input.source = .loc ∧ (q.input.station = .entrusted ∨ q.input.station = .assignedWork) ∧
  if special then finalMember q.input.base "agāra" ∧ q.proposed = .overt .«ṭhan»
  else ¬finalMember q.input.base "agāra" ∧ q.proposed = .overt .«ṭhak»

theorem duty_iff (s : Bool) (q : Query Duty Outcome) :
    test (duty s) q = true ↔ dutyReading s q := by
  simp only [test_iff, duty, mem_gate, B091.select, dutyReading, ← ends_iff]
  cases s <;> cases B091.endsIn "agāra" q.input.base <;> cases q.input.station <;>
    simp [B091.realize, B091.inherited, and_assoc]

-- coverage: 4.4.69 | exactAppointment | Locative for an appointment takes ṭhak outside the agāra-final exception
-- reading: 4.4.69 | exactAppointment | Kāśikā, Niyukta includes being entrusted with authority or assigned work at the locus | Segmented lexeme, case and station of the person | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAppointment : RuleExact "4.4.69" (test (duty false)) (dutyReading false) := by
  exact ⟨duty_iff _,
    ⟨⟨⟨.simple "āpaṇa", .loc, .entrusted⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "āpaṇa", .loc, .present⟩, .overt .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.70 | exactAgara | Appointment at a locus named by an agāra-final compound requires ṭhan
-- reading: 4.4.70 | exactAgara | Kāśikā, Agārānta as a final member in the lexical parse, replacing ṭhak under tatra niyuktaḥ | Pre-sandhi members, case and station of the person | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactAgara : RuleExact "4.4.70" (test (duty true)) (dutyReading true) := by
  exact ⟨duty_iff _,
    ⟨⟨⟨.compound "deva" "agāra", .loc, .assignedWork⟩, .overt .«ṭhan»⟩, rfl⟩,
    ⟨⟨⟨.compound "deva" "agāra", .loc, .assignedWork⟩, .overt .«ṭhak»⟩, rfl⟩⟩

/-- The same place or time can be designated by different words.
Identity here concerns the referent, with explicit place/time tags. -/
inductive Circumstance where
  | place (id : String)
  | time (id : String)
  | other (id : String)
  deriving DecidableEq

structure Study where
  source : Case
  studying : Bool
  locus : Circumstance
  forbiddenPlaces : List String
  forbiddenTimes : List String

def studies (s : Study) : List Outcome :=
  let prohibited := match s.locus with
    | .place p => s.forbiddenPlaces.contains p
    | .time t => s.forbiddenTimes.contains t
    | .other _ => false
  gate (s.source == .loc && s.studying && prohibited) (B091.realize (.regular 71))

-- coverage: 4.4.71 | exactForbidden | Ṭhak characterizes study at a scripturally prohibited place or time in the locative
-- reading: 4.4.71 | exactForbidden | Kāśikā, Adeśa and akāla are positive prohibitions on study and extend beyond the cited examples | Case, studying, locus denotation and applicable śāstric prohibitions by place and time | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactForbidden : RuleExact "4.4.71" (test studies)
    (fun q => q.input.source = .loc ∧ q.input.studying ∧
      ((∃ p ∈ q.input.forbiddenPlaces, q.input.locus = .place p) ∨
       (∃ t ∈ q.input.forbiddenTimes, q.input.locus = .time t)) ∧
      q.proposed = .overt .«ṭhak») := by
  refine ⟨?_, ⟨⟨⟨.loc, true, .time "caturdaśī", [], ["caturdaśī"]⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.loc, true, .time "pūrvāhṇa", [], ["caturdaśī"]⟩, .overt .«ṭhak»⟩, rfl⟩⟩
  intro q
  cases h : q.input.locus <;> simp [studies, h, B091.realize, B091.inherited, and_assoc]

inductive Vyavahara where
  | customaryAction | trade | litigation | scattering | other
  deriving DecidableEq

structure Practice where
  base : Base
  source : Case
  sense : Vyavahara

def practice (s : Practice) : List Outcome :=
  gate (s.source == .loc && s.sense == .customaryAction)
    (B091.realize (B091.select s.base .transacts))

-- coverage: 4.4.72 | exactPractice | Locative kaṭhina-final compounds, prastāra and saṃsthāna take ṭhak in the sense of customary conduct
-- reading: 4.4.72 | exactPractice | Kāśikā, Vyavahāra as proper performance of an action, distinguished from commerce, dispute and scattering by the Nyāsa | Segmented nominal, case and contextual sense of the verb | https://sanskritvidya.com/panini/4/4/72
theorem exactPractice : RuleExact "4.4.72" (test practice)
    (fun q => q.input.source = .loc ∧ q.input.sense = .customaryAction ∧
      (finalMember q.input.base "kaṭhina" ∨ q.input.base = .simple "prastāra" ∨
        q.input.base = .simple "saṃsthāna") ∧ q.proposed = .overt .«ṭhak») := by
  refine ⟨?_, ⟨⟨⟨.compound "vaṃśa" "kaṭhina", .loc, .customaryAction⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "saṃsthāna", .loc, .litigation⟩, .overt .«ṭhak»⟩, rfl⟩⟩
  intro q
  simp only [test_iff, practice, mem_gate, B091.select, ← ends_iff]
  split <;> rename_i h <;> simp [h, B091.realize, B091.inherited, and_assoc]


structure Abode where
  base : Base
  source : Case
  resides : Bool
  proximityMandated : Bool

def dwell (hostel : Bool) (s : Abode) : List Outcome :=
  gate (s.source == .loc && s.resides && (s.base == .simple "āvasatha") == hostel)
    (B091.realize (B091.select s.base (.dwells s.proximityMandated)))

def dwellReading (hostel : Bool) (q : Query Abode Outcome) : Prop :=
  q.input.source = .loc ∧ q.input.resides ∧
  if hostel then q.input.base = .simple "āvasatha" ∧ q.proposed = .overt .«ṣṭhal»
  else q.input.base = .simple "nikaṭa" ∧ q.input.proximityMandated ∧ q.proposed = .overt .«ṭhak»

theorem dwell_iff (s : Bool) (q : Query Abode Outcome) :
    test (dwell s) q = true ↔ dwellReading s q := by
  simp only [test_iff, dwell, mem_gate, B091.select, dwellReading]
  by_cases h : q.input.base = .simple "āvasatha"
  · cases s <;> simp [h, B091.realize, and_assoc]
  · by_cases k : q.input.base = .simple "nikaṭa" <;> cases s <;>
      cases q.input.proximityMandated <;> simp [h, k, B091.realize, B091.inherited, and_assoc]

-- coverage: 4.4.73 | exactNear | Locative nikaṭa licenses ṭhak for a resident whose proximity is prescribed
-- reading: 4.4.73 | exactNear | Kāśikā, The residence requirement originates in śāstra, exemplified by a forest mendicant | Nominal, case, actual residence and any prescribed proximity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactNear : RuleExact "4.4.73" (test (dwell false)) (dwellReading false) := by
  exact ⟨dwell_iff _,
    ⟨⟨⟨.simple "nikaṭa", .loc, true, true⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "nikaṭa", .loc, true, false⟩, .overt .«ṭhak»⟩, rfl⟩⟩

-- coverage: 4.4.74 | exactHostel | Locative āvasatha licenses ṣṭhal for the resident regardless of prescribed proximity
-- reading: 4.4.74 | exactHostel | Kāśikā, Tatra vasati continues, with the markers for feminine formation and accent retained | Nominal, case and actual residence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactHostel : RuleExact "4.4.74" (test (dwell true)) (dwellReading true) := by
  exact ⟨dwell_iff _,
    ⟨⟨⟨.simple "āvasatha", .loc, true, false⟩, .overt .«ṣṭhal»⟩, rfl⟩,
    ⟨⟨⟨.simple "āvasatha", .loc, true, false⟩, .overt .«ṭhak»⟩, rfl⟩⟩

/-! The scope operation supplies an inherited default for the following
instructions. It makes no independent derivative and leaves local
overrides to the rules that specify them. In particular, a heading
like 5.1.1 does not use the inherited affix as a final output. -/
structure Address where
  chapter : Nat
  quarter : Nat
  number : Nat

def yatScope (a : Address) : List Outcome :=
  let span := match a.chapter, a.quarter with
    | 4, 4 => (List.range 69).map (· + 76)
    | 5, 1 => [1, 2, 3, 4]
    | _, _ => []
  gate (span.contains a.number) [.overt .yat]

-- coverage: 4.4.75 | exactYatScope | Supply yat as the governing default after 4.4.75 through the instruction preceding tasmai hitam
-- reading: 4.4.75 | exactYatScope | Kāśikā, Cross-chapter scope ending before 5.1.5, before individual exceptions and explicit suffixes are resolved | Chapter, quarter and rule number in the pinned text, 4.4 ending at 144 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactYatScope : RuleExact "4.4.75" (test yatScope)
    (fun q => ((q.input.chapter = 4 ∧ q.input.quarter = 4 ∧
               75 < q.input.number ∧ q.input.number ≤ 144) ∨
              (q.input.chapter = 5 ∧ q.input.quarter = 1 ∧
               0 < q.input.number ∧ q.input.number < 5)) ∧ q.proposed = .overt .yat) := by
  refine ⟨?_, ⟨⟨⟨5,1,4⟩, .overt .yat⟩, rfl⟩, ⟨⟨⟨5,1,5⟩, .overt .yat⟩, rfl⟩⟩
  rintro ⟨⟨c,p,n⟩, a⟩
  simp only [test_iff, yatScope, mem_gate, List.contains_iff_mem, List.mem_singleton]
  split
  · simp only [List.mem_map, List.mem_range]
    apply and_congr_left
    intro _
    constructor
    · rintro ⟨k, hk, e⟩
      exact Or.inl ⟨trivial, trivial, by omega, by omega⟩
    · intro h
      exact ⟨n-76, by omega, by omega⟩
  · simp only [List.mem_cons, List.not_mem_nil]
    apply and_congr_left
    intro _
    simp
    omega
  · rename_i _ _ h4 h5
    simp only [List.not_mem_nil, false_and, false_iff]
    rintro ⟨(⟨cc, pp, _⟩|⟨cc, pp, _⟩), _⟩
    · exact h4 cc pp
    · exact h5 cc pp


/-! For the equipment terms the parse distinguishes ratha as final
member from a phonetic sequence. The yuga is the yoke. For sarvadhurā
and ekadhurā we record the first member and the feminine dhurā segment
after the compound-final operation. -/
inductive Bearing where
  | convey | figurative | other
  deriving DecidableEq

structure Transport where
  base : Base
  source : Case
  action : Bearing

def haul (f : Base → List Outcome) (s : Transport) : List Outcome :=
  gate (s.source == .acc && s.action == .convey) (f s.base)

theorem haul_iff (f : Base → List Outcome) (q : Query Transport Outcome) :
    test (haul f) q = true ↔ q.input.source = .acc ∧ q.input.action = .convey ∧
      q.proposed ∈ f q.input.base := by
  simp [haul, and_assoc]

def apparatus (b : Base) : List Outcome :=
  gate (B091.equipment.contains b || B091.endsIn "ratha" b) (yatScope ⟨4,4,76⟩)

-- coverage: 4.4.76 | exactApparatus | Accusative ratha, yuga or prāsaṅga and ratha-final compounds license yat for a bearer
-- reading: 4.4.76 | exactApparatus | Kāśikā, The cited vārttika extends ratha to final members in the yat provision, as in paramarathya | Lexical identity with segmented compounds, case and literal conveying | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactApparatus : RuleExact "4.4.76" (test (haul apparatus))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      (q.input.base = .simple "ratha" ∨ q.input.base = .simple "yuga" ∨
       q.input.base = .simple "prāsaṅga" ∨ finalMember q.input.base "ratha") ∧
      q.proposed = .overt .yat) := by
  refine ⟨?_, ⟨⟨⟨.compound "parama" "ratha", .acc, .convey⟩, .overt .yat⟩, rfl⟩,
    ⟨⟨⟨.compound "parama" "yuga", .acc, .convey⟩, .overt .yat⟩, rfl⟩⟩
  intro q
  rw [haul_iff]
  have h : yatScope ⟨4,4,76⟩ = [.overt .yat] := rfl
  simp [apparatus, h, B091.equipment, ends_iff, or_assoc]

def shaft (b x : Base) : List Outcome :=
  gate (x == b) (B091.realize (B091.carryPlan x))

theorem shaft_iff (b : Base) (q : Query Transport Outcome) :
    test (haul (shaft b)) q = true ↔ q.input.source = .acc ∧
      q.input.action = .convey ∧ q.input.base = b ∧
      q.proposed ∈ B091.realize (B091.carryPlan b) := by
  rw [haul_iff]
  by_cases e : q.input.base = b <;> simp [shaft, e]

-- coverage: 4.4.77 | exactDhur | The bearer of accusative dhur has both yat and ḍhak
-- reading: 4.4.77 | exactDhur | Kāśikā, Both affixes are named, continuing tad vahati without an additional affix | Lexical identity, case and literal conveying | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactDhur : RuleExact "4.4.77" (test (haul (shaft (.simple "dhur"))))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      q.input.base = .simple "dhur" ∧
      (q.proposed = .overt .yat ∨ q.proposed = .overt .«ḍhak»)) := by
  refine ⟨?_, ⟨⟨⟨.simple "dhur", .acc, .convey⟩, .overt .«ḍhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "dhur", .acc, .convey⟩, .overt .kha⟩, rfl⟩⟩
  intro q
  rw [shaft_iff]
  have h : B091.carryPlan (.simple "dhur") = .both .yat .«ḍhak» := rfl
  simp [h, B091.realize]

-- coverage: 4.4.78 | exactAllShafts | The bearer of accusative sarvadhurā takes kha
-- reading: 4.4.78 | exactAllShafts | Bālamanoramā 1630, The simple rule names sarvadhurā as a lexical form, separate from the supplementary yogavibhāga | Compound segments including the feminine ending, case and literal conveying | https://sa.wikisource.org/wiki/सिद्धान्तकौमुदी_(बालमनोरमा_पूर्व_३-१)
theorem exactAllShafts : RuleExact "4.4.78" (test (haul (shaft (.compound "sarva" "dhurā"))))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      q.input.base = .compound "sarva" "dhurā" ∧ q.proposed = .overt .kha) := by
  refine ⟨?_, ⟨⟨⟨.compound "sarva" "dhurā", .acc, .convey⟩, .overt .kha⟩, rfl⟩,
    ⟨⟨⟨.compound "sarva" "dhurā", .acc, .convey⟩, .luk .kha⟩, rfl⟩⟩
  intro q
  rw [shaft_iff]
  have h : B091.carryPlan (.compound "sarva" "dhurā") = .replace .kha := rfl
  simp [h, B091.realize]

-- coverage: 4.4.79 | exactOneShaft | For accusative ekadhurā carried, kha is overt or suppressed by luk
-- reading: 4.4.79 | exactOneShaft | Kāśikā, Ca permits optional luk of exactly the kha affix, preserving which affix disappears | Compound segments including the feminine ending, case and literal conveying | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactOneShaft : RuleExact "4.4.79" (test (haul (shaft (.compound "eka" "dhurā"))))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      q.input.base = .compound "eka" "dhurā" ∧
      (q.proposed = .overt .kha ∨ q.proposed = .luk .kha)) := by
  refine ⟨?_, ⟨⟨⟨.compound "eka" "dhurā", .acc, .convey⟩, .luk .kha⟩, rfl⟩,
    ⟨⟨⟨.compound "eka" "dhurā", .acc, .convey⟩, .luk .yat⟩, rfl⟩⟩
  intro q
  rw [shaft_iff]
  have h : B091.carryPlan (.compound "eka" "dhurā") = .optionalLuk .kha := rfl
  simp [h, B091.realize]


inductive Implement where
  | cart | plough
  deriving DecidableEq

def implementKind : Base → Option Implement
  | .simple "śakaṭa" => some .cart
  | .simple "hala" | .simple "sīra" => some .plough
  | _ => none

def implementMenu (k : Implement) (b : Base) : List Outcome :=
  gate (implementKind b == some k)
    (B091.realize (.replace (if k = .cart then .«aṇ» else .«ṭhak»)))

theorem implement_iff (k : Implement) (b : Base) : implementKind b = some k ↔
    (if k = .cart then b = .simple "śakaṭa"
     else b = .simple "hala" ∨ b = .simple "sīra") := by
  unfold implementKind
  split
  · cases k <;> decide
  · cases k <;> decide
  · cases k <;> decide
  · rename_i _ h j l
    cases k <;> simp
    · exact h
    · exact ⟨j,l⟩

-- coverage: 4.4.80 | exactCart | The one conveying accusative śakaṭa takes aṇ
-- reading: 4.4.80 | exactCart | Kāśikā, Tad vahati continues and aṇ overrides yat, with an ox as an example of the bearer | Lexical identity, case and literal conveying | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactCart : RuleExact "4.4.80" (test (haul (implementMenu .cart)))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      q.input.base = .simple "śakaṭa" ∧ q.proposed = .overt .«aṇ») := by
  refine ⟨?_, ⟨⟨⟨.simple "śakaṭa", .acc, .convey⟩, .overt .«aṇ»⟩, rfl⟩,
    ⟨⟨⟨.simple "śakaṭa", .acc, .convey⟩, .overt .yat⟩, rfl⟩⟩
  intro q
  rw [haul_iff]
  simp [implementMenu, implement_iff, B091.realize]

-- coverage: 4.4.81 | exactPlough | The bearer of accusative hala or sīra takes ṭhak
-- reading: 4.4.81 | exactPlough | Kāśikā, Both plough names are explicit, the ratha extension for yat does not extend this ṭhak | Lexical identity, case and literal conveying | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPlough : RuleExact "4.4.81" (test (haul (implementMenu .plough)))
    (fun q => q.input.source = .acc ∧ q.input.action = .convey ∧
      (q.input.base = .simple "hala" ∨ q.input.base = .simple "sīra") ∧
        q.proposed = .overt .«ṭhak») := by
  refine ⟨?_, ⟨⟨⟨.simple "sīra", .acc, .convey⟩, .overt .«ṭhak»⟩, rfl⟩,
    ⟨⟨⟨.simple "hala", .acc, .convey⟩, .overt .yat⟩, rfl⟩⟩
  intro q
  rw [haul_iff]
  simp [implementMenu, implement_iff, B091.realize]

/-- The companion is the female friend of the groom in the gloss.
Janī here has the sense bride. The naming condition concerns the
resulting whole. Feminine inflection is subsequent to this choice. -/
structure Wedding where
  journey : Transport
  bride : Bool
  agent : B092.Carrier
  designation : Bool

def wedding (s : Wedding) : List Outcome :=
  match s.agent with
  | .groomFriend =>
    gate (s.bride && s.designation)
      (haul (fun b => gate (b == .simple "janī") (yatScope ⟨4,4,82⟩)) s.journey)
  | _ => []

-- coverage: 4.4.82 | exactBride | Yat on accusative janī designates the groom’s female friend who conveys the bride
-- reading: 4.4.82 | exactBride | Kāśikā, Janī denotes the bride and the whole derivative is a conventional designation for the companion | Lexeme, case, act of conveyance, bride interpretation, agent role and naming intention | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactBride : RuleExact "4.4.82" (test wedding)
    (fun q => q.input.agent = .groomFriend ∧ q.input.bride ∧ q.input.designation ∧
      q.input.journey.source = .acc ∧ q.input.journey.action = .convey ∧
      q.input.journey.base = .simple "janī" ∧ q.proposed = .overt .yat) := by
  refine ⟨?_,
    ⟨⟨⟨⟨.simple "janī", .acc, .convey⟩, true, .groomFriend, true⟩, .overt .yat⟩, rfl⟩,
    ⟨⟨⟨⟨.simple "janī", .acc, .convey⟩, true, .groomFriend, false⟩, .overt .yat⟩, rfl⟩⟩
  intro q
  have h : yatScope ⟨4,4,82⟩ = [.overt .yat] := rfl
  cases e : q.input.agent <;> simp [wedding, e, haul, h, and_assoc]

/-- The input gives the actual means together with any alternative
means possible for this kind of piercing. Include the actual means
when computing whether a bow could play a role at all. -/
inductive Instrument where
  | bow | other (name : String) | none
  deriving DecidableEq

structure Pierce where
  source : Case
  piercing : Bool
  actual : Instrument
  alternatives : List Instrument

def pierces (s : Pierce) : List Outcome :=
  gate (s.source == .acc && s.piercing && !(s.actual :: s.alternatives).contains .bow)
    (yatScope ⟨4,4,83⟩)

-- coverage: 4.4.83 | exactPierce | Any accusative object licenses agentive yat for a piercing that precludes a bow
-- reading: 4.4.83 | exactPierce | Kāśikā, Adhanuṣā qualifies the kind of action, excluding even an unarmed attack in which a bow could be used | Case, action, actual means and possible alternatives for that kind of piercing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactPierce : RuleExact "4.4.83" (test pierces)
    (fun q => q.input.source = .acc ∧ q.input.piercing ∧ q.input.actual ≠ .bow ∧
      .bow ∉ q.input.alternatives ∧ q.proposed = .overt .yat) := by
  refine ⟨?_, ⟨⟨⟨.acc, true, .none, []⟩, .overt .yat⟩, rfl⟩,
    ⟨⟨⟨.acc, true, .other "spear", [.bow]⟩, .overt .yat⟩, rfl⟩⟩
  intro q
  have h : yatScope ⟨4,4,83⟩ = [.overt .yat] := rfl
  simp [pierces, h, and_assoc, ne_comm]

structure Gain where
  word : String
  source : B092.Case
  obtaining : Bool

/-- The tṛn agentive labdhā in the gloss explains the accusative
object. The continuation on anna has a separate suffix. -/
def obtains (s : Gain) : List B092.Suffix :=
  gate (s.obtaining && s.word != "anna") (B092.suffixes s.word s.source .obtains)

-- coverage: 4.4.84 | exactGain | Accusative dhana or gaṇa licenses yat for the one who obtains it
-- reading: 4.4.84 | exactGain | Kāśikā, Labdhā in the interpretation is a tṛn agentive, hence the accusative, with anna separate under 4.4.85 | Canonical nominal, case and act of obtaining | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
theorem exactGain : RuleExact "4.4.84" (test obtains)
    (fun q => q.input.obtaining ∧ q.input.source = .acc ∧
      (q.input.word = "dhana" ∨ q.input.word = "gaṇa") ∧ q.proposed = .yat) := by
  refine ⟨?_, ⟨⟨⟨"gaṇa", .acc, true⟩, .yat⟩, rfl⟩,
    ⟨⟨⟨"anna", .acc, true⟩, .Na⟩, rfl⟩⟩
  intro q
  by_cases h : q.input.word = "anna" <;> by_cases k : q.input.source = .acc <;>
    simp [obtains, B092.suffixes, B092.source, B092.select, B092.yatIf,
      h, k, and_assoc]

end Panini.Certified.SemanticSuffixes
