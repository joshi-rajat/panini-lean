import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.PossessiveClasses
import Panini.Certified.TemporalScope

/-!
# From a segmented possessor paraphrase to a marked or elided suffix

Scope on the derivative branch of 4.1.82: take 5.2.94 as the starting
grant and combine 5.2.101–105, 109 and 115–119. We retain the identity
of the underlying suffix even when lup makes it inaudible. This is a
selection interface before phonology, case or gender. No claim about
unrepresented competitors, in particular 95–100, 106–108, 110–114, or
120 onwards. Inputs presuppose ordinary lexical senses outside those
competitors. Neither alternative readings of the gaṇas nor separate
supplements such as the one for jyotsnā are combined here.

Kāśikā on retaining matup, the ordered pair, regional lup, the second
anyatarasyām of keśa, the vrīhi and tunda groups, and both compulsory
compounds, using the project's three-base wording for 101
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.101.htm
Kāśikā and Nyāsa on blocking even the short-a ṭhan from sahasra
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.102.htm
The qualifications by usage and the distinct ikan group of the Kāśikā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.116.htm
The enlarged body-part extension, the Nyāsa's restriction of eka to
apposition, and the extra-member counterexample to the coin rule
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.118.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.119.htm

Supply analyzed outer members after compound-final operations in the
unaccented SLP1 subset of Grammar.Phonemes. The junction form for
5.2.115 and its citations concatenates those members without sandhi.
A sole prior a is the negative in this fragment. The analyst supplies
the kṛt analysis, kind denotation, contextual senses, and independently
attested stems in the same sense. Absence of evidence is relative to
that finite lexicon. The lexical tests below use the same members in
IAST. Restrict them to analyses unambiguous in that transliteration.
-/

namespace Panini.Whole.TraitName

open Certified
open Possession (Appropriate Support offer scope owner place)
open Grammar.Phonemes (slp slpToIAST? readSLP? readSLP_iff)

inductive Sense where
  | plain | riceKind | limb | enlargedLimb
  deriving DecidableEq

structure Site where
  last : String
  prior : List String := []
  apposition : Bool := false
  support : Support := owner
  krt : Option String := none
  kind : Bool := false
  sense : Sense := .plain
  region : Bool := false
  citations : List PossessiveClasses.Citation := []

def words (x : Site) := x.prior ++ [x.last]
def base (x : Site) := String.join (words x)
def roman (w : String) := (slpToIAST? w).getD ""
def parts (x : Site) := (words x).map roman

/-- A lexical prescription for a simple base cannot fire just because
that word occurs at the right edge of a larger construction. -/
def single (x : Site) := if x.prior.isEmpty then roman x.last else ""

def groupKey (x : Site) : TemporalScope.Source :=
  match x.prior with
  | [] => .simple (roman x.last)
  | ["a"] => .negative (roman x.last)
  | _ => .otherCompound

def Open (x : Site) : Prop :=
  Appropriate x.support ∧ ∀ w ∈ words x, w ≠ "" ∧ ∃ phones, slp phones = w

def start (x : Site) :=
  Possession.test Possession.ordinary ⟨x.support,.matup⟩ &&
    (words x).all (fun w => w != "" && (readSLP? w).isSome)

-- connects: Panini.Grammar.Phonemes | Panini.Certified.Possession | start_iff | A default grant opens the derivation only for a nonempty encoding of every analyzed member.
theorem start_iff (x : Site) : start x = true ↔ Open x := by
  simp only [start, Bool.and_eq_true, Possession.exactMatup.iff_spec, and_true,
    List.all_eq_true, bne_iff_ne, Option.isSome_iff_exists, readSLP_iff, Open]

inductive Mark where
  | matup | ini | than | ikan | ilac | vini | an | nna | va | thanj
  deriving DecidableEq, Repr

inductive Result where
  | overt (a : Mark)
  | lup
  deriving DecidableEq, Repr

/-! ## Evidence for compulsory selection, for alternatives, and for loss

These predicates mention the members, contextual evidence and lexical
classes directly. A grant for a single final member cannot count for
the whole base. A short-a proposal must survive both independent vetoes.
-/

def Mandatory (x : Site) :=
  (∃ w z p, parts x = [w,z] ∧ ((w = "eka" ∧ x.apposition) ∨ w = "go") ∧
    z.toList = p ++ ['a']) ∨
    parts x = ["niṣka","śata"] ∨ parts x = ["niṣka","sahasra"]

def General (x : Site) (ending : String) :=
  single x ≠ "sahasra" ∧ ¬TemporalScope.Boat (groupKey x) ∧
  (∃ p, (base x).toList = p ++ ['a']) ∧
  ((PossessiveClasses.syllables (base x) ≠ 1 ∧ x.krt = none ∧ x.kind = false ∧
    x.support.target ≠ .loc) ∨
   PossessiveClasses.Evidence (PossessiveClasses.usageExamples ++ x.citations) (base x)
     (if x.support.target == .loc then .location else .ownership)
     (base x).toList.dropLast ending.toList)

def Tunda (x : Site) :=
  single x = "tunda" ∨ single x = "udara" ∨ single x = "picaṇḍa" ∨
  single x = "ghaṭa" ∨ single x = "yava" ∨ single x = "vrīhi" ∨
  (x.prior = [] ∧ (x.sense = .riceKind ∨ x.sense = .enlargedLimb))

def Material (x : Site) := single x = "sikatā" ∨ single x = "śarkarā"

def Alternative (x : Site) : Mark → Prop
  | .matup => True
  | .ini => General x "in" ∨ single x = "sahasra" ∨
      (TemporalScope.Head (groupKey x) ∨ TemporalScope.Crest (groupKey x)) ∨
      Tunda x ∨ single x = "keśa"
  | .than => General x "ika" ∨ TemporalScope.Head (groupKey x) ∨
      Tunda x ∨ single x = "keśa"
  | .ikan => TemporalScope.Boat (groupKey x)
  | .ilac => Tunda x ∨ (x.region ∧ Material x)
  | .vini => single x = "tapas"
  | .an => (single x = "tapas" ∨ single x = "sahasra") ∨ Material x
  | .nna => single x = "prajñā" ∨ single x = "śraddhā" ∨ single x = "arcā"
  | .va => single x = "keśa"
  | .thanj => False

def Selected (x : Site) (a : Mark) :=
  Open x ∧ ((Mandatory x ∧ a = .thanj) ∨ (¬Mandatory x ∧ Alternative x a))

def Losable (x : Site) (a : Mark) :=
  x.region = true ∧ Material x ∧ (a = .an ∨ a = .ilac ∨ a = .matup)

def Derives (x : Site) (a : Mark) (r : Result) :=
  Selected x a ∧ (r = .overt a ∨ (Losable x a ∧ r = .lup))

/-! ## Executable proposals on the same input -/

private theorem issued {A B : Type} [DecidableEq B] {ref : String}
    {f : A → List B} {R : A → B → Prop}
    (cert : RuleExact ref (offer f) (scope R)) {x : Site}
    (h : Appropriate x.support) (a : A) (b : B) :
    offer f ⟨x.support,a,b⟩ = true ↔ R a b :=
  (cert.iff_spec ⟨x.support,a,b⟩).trans (and_iff_right h)

def obligatory (x : Site) :=
  ((x.apposition || (parts x).head? != some "eka") &&
    offer Possession.initial ⟨x.support,parts x,.thanj⟩) ||
    offer Possession.coins ⟨x.support,parts x,.thanj⟩

theorem obligatory_iff {x : Site} (h : Appropriate x.support) :
    obligatory x = true ↔ Mandatory x := by
  simp only [obligatory, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
    issued Possession.exactInitial h, issued Possession.exactCoins h, and_true, Mandatory]
  apply or_congr_left
  constructor
  · rintro ⟨ha, w, z, p, e, hw, endA⟩
    refine ⟨w,z,p,e,?_,endA⟩
    rcases hw with rfl | rfl
    · exact .inl ⟨rfl, ha.resolve_right (by simp [e])⟩
    · exact .inr rfl
  · rintro ⟨w,z,p,e,hw,endA⟩
    rcases hw with ⟨rfl,hx⟩ | rfl
    · exact ⟨.inl hx,_,_,_,e,.inl rfl,endA⟩
    · exact ⟨.inr (by simp [e]),_,_,_,e,.inr rfl,endA⟩

def pair (x : Site) (a : Batch.B107.Operation) :=
  offer (Possession.pairMenu false) ⟨x.support,single x,a⟩

def grain (x : Site) (a : String) :=
  offer TemporalScope.rice ⟨x.support,groupKey x,a⟩

def general (x : Site) (a : PossessiveClasses.Suffix) :=
  !pair x .ini && !grain x "ikan" &&
  PossessiveClasses.possess ⟨x.support,base x,x.krt,x.kind,x.citations,a⟩

theorem blocker_iff {x : Site} (h : Appropriate x.support) :
    pair x .ini = true ↔ single x = "sahasra" := by
  simp [pair, issued Possession.exactOrdered h, Possession.pairSpec]

theorem boat_iff {x : Site} (h : Appropriate x.support) :
    grain x "ikan" = true ↔ TemporalScope.Boat (groupKey x) := by
  simp [grain, issued TemporalScope.exactRice h, TemporalScope.Rice]

-- connects: Panini.Certified.PossessiveClasses | Panini.Certified.TemporalScope | general_iff | A matched citation licenses a short-a proposal only outside the special ikan class and the ordered sahasra assignment.
-- connects: Panini.Certified.Possession | Panini.Certified.PossessiveClasses | general_iff | The paired ini assignment vetoes the ordinary short-a menu before the lexical ini grant is restored.
theorem general_iff {x : Site} (h : Appropriate x.support) :
    (general x .ini = true ↔ General x "in") ∧
    (general x .than = true ↔ General x "ika") := by
  simp only [general, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    blocker_iff h, boat_iff h, PossessiveClasses.exactPossess.iff_spec,
    PossessiveClasses.PossessSpec, PossessiveClasses.Licensed, PossessiveClasses.Ordinary,
    PossessiveClasses.relation, h, General]
  simp [and_assoc]

def bellySite (x : Site) : Possession.Belly :=
  ⟨single x,x.prior.isEmpty && x.sense == .riceKind,
   x.prior.isEmpty && (x.sense == .limb || x.sense == .enlargedLimb),
   x.sense == .enlargedLimb⟩

def expanded (x : Site) (a : Batch.B107.Operation) :=
  offer Possession.belly ⟨x.support,bellySite x,a⟩

theorem expanded_iff {x : Site} (h : Appropriate x.support) (a : Batch.B107.Operation) :
    expanded x a = true ↔
      Tunda x ∧ (a = .ilac ∨ a = .ini ∨ a = .than ∨ a = .matup) := by
  rw [expanded, issued Possession.exactBelly h]
  cases e : x.sense <;> simp [bellySite,e,Tunda]

def sand (x : Site) (p : Possession.MineralPlan) :=
  offer (Possession.minerals true) ⟨x.support,⟨single x,x.region⟩,p⟩

theorem sand_iff {x : Site} (h : Appropriate x.support) (p : Possession.MineralPlan) :
    sand x p = true ↔ x.region = true ∧ Material x ∧
      ∃ a, (a = Batch.B107.Operation.an ∨ a = .ilac ∨ a = .matup) ∧
        (p = .overt a ∨ p = .suppressed a) := by
  rw [sand, issued Possession.exactRegion h]
  rfl

def sandAn (x : Site) :=
  offer (Possession.minerals false) ⟨x.support,⟨single x,x.region⟩,.overt .an⟩ ||
    sand x (.overt .an)

theorem sandAn_iff {x : Site} (h : Appropriate x.support) :
    sandAn x = true ↔ Material x := by
  cases e : x.region <;>
    simp [sandAn,issued Possession.exactMineral h,Possession.mineralSpec,
      sand_iff h,e,Material]

def hair (x : Site) (a : Batch.B107.Operation) :=
  offer Possession.hair ⟨x.support,single x,a⟩

def allowed (x : Site) : Mark → Bool
  | .matup => true
  | .ini => general x .ini || pair x .ini || grain x "ini" || expanded x .ini || hair x .ini
  | .than => general x .than || grain x "ṭhan" || expanded x .than || hair x .than
  | .ikan => grain x "ikan"
  | .ilac => expanded x .ilac || sand x (.overt .ilac)
  | .vini => pair x .vini
  | .an => offer (Possession.pairMenu true) ⟨x.support,single x,.an⟩ || sandAn x
  | .nna => offer Possession.three ⟨x.support,single x,.nna⟩
  | .va => hair x .va
  | .thanj => false

-- connects: Panini.Certified.PossessiveClasses | Panini.Certified.Possession | allowed_iff | The same base supplies the usage-sensitive defaults and the lexical restorations of ini and ṭhan.
-- connects: Panini.Certified.TemporalScope | Panini.Certified.Possession | allowed_iff | The vrīhi subdivisions compete with the ordered pair and combine with the semantic extension to tunda.
theorem allowed_iff {x : Site} (h : Appropriate x.support) (a : Mark) :
    allowed x a = true ↔ Alternative x a := by
  cases a <;>
    simp only [allowed, Alternative, Bool.or_eq_true, (general_iff h).1, (general_iff h).2,
      expanded_iff h, sandAn_iff h, sand_iff h, pair, grain, hair,
      issued Possession.exactThree h, issued Possession.exactHair h,
      issued Possession.exactOrdered h, issued Possession.exactBoth h,
      issued TemporalScope.exactRice h] <;>
    simp [Possession.pairSpec,TemporalScope.Rice,or_assoc]

/-- A fixed candidate inventory merges duplicate grants at source.
For example vrīhi and the rice extension can both provide ini. -/
def candidates : List Mark := [.matup,.ini,.than,.ikan,.ilac,.vini,.an,.nna,.va]

def select (x : Site) : List Mark :=
  if start x then
    if obligatory x then [.thanj] else candidates.filter (allowed x)
  else []

theorem select_iff (x : Site) (a : Mark) : a ∈ select x ↔ Selected x a := by
  by_cases ho : Open x
  · have hc : a ∈ candidates ↔ a ≠ .thanj := by cases a <;> decide
    have ok : Alternative x a → a ≠ .thanj := by
      rintro ha rfl
      exact ha
    by_cases hm : Mandatory x
    · simp [select, start_iff, ho, obligatory_iff ho.1, hm, Selected]
    · simp [select, start_iff, ho, obligatory_iff ho.1, hm, Selected, hc, allowed_iff ho.1,
        and_iff_right_of_imp ok]
  · simp [select,start_iff,ho,Selected]

def loses (x : Site) : Mark → Bool
  | .an => sand x (.suppressed .an)
  | .ilac => sand x (.suppressed .ilac)
  | .matup => sand x (.suppressed .matup)
  | _ => false

theorem loses_iff {x : Site} (h : Appropriate x.support) (a : Mark) :
    loses x a = true ↔ Losable x a := by
  cases a <;> simp [loses, sand_iff h, Losable]

def expose (x : Site) (a : Mark) : List (Mark × Result) :=
  (a,.overt a) :: Possession.gate (loses x a) [(a,.lup)]

def derive (x : Site) : List (Mark × Result) := (select x).flatMap (expose x)

-- connects: Panini.Certified.Possession | Panini.Certified.PossessiveClasses | derive_iff | The possession grant and lexical and compound restrictions determine which suffixes can proceed to overt realization or regional lup.
theorem derive_iff (x : Site) (a : Mark) (r : Result) :
    (a,r) ∈ derive x ↔ Derives x a r := by
  simp only [derive,List.mem_flatMap,select_iff,expose,List.mem_cons,Prod.mk.injEq,
    Possession.gate_iff,List.not_mem_nil,or_false,Derives]
  constructor
  · rintro ⟨b,h,⟨rfl,hr⟩ | ⟨hl,rfl,hr⟩⟩
    · exact ⟨h,.inl hr⟩
    · exact ⟨h,.inr ⟨(loses_iff h.1.1 _).mp hl,hr⟩⟩
  · rintro ⟨h,hr | ⟨hl,hr⟩⟩
    · exact ⟨a,h,.inl ⟨rfl,hr⟩⟩
    · exact ⟨a,h,.inr ⟨(loses_iff h.1.1 _).mpr hl,rfl,hr⟩⟩

theorem progress (x : Site) : Open x ↔ ∃ a r, Derives x a r := by
  constructor
  · intro h
    by_cases hm : Mandatory x
    · exact ⟨.thanj,.overt .thanj,⟨h,.inl ⟨hm,rfl⟩⟩,.inl rfl⟩
    · exact ⟨.matup,.overt .matup,⟨h,.inr ⟨hm,trivial⟩⟩,.inl rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h.1

def pass : Pass Site Mark Result :=
  ⟨Open,Derives,derive,derive_iff,progress⟩

theorem productive (x : Site) : derive x ≠ [] ↔ Open x := (pass.productive x).symm

theorem matup_survives (x : Site) :
    (.matup,.overt .matup) ∈ derive x ↔ Open x ∧ ¬Mandatory x := by
  simp [derive_iff,Derives,Selected,Alternative]

theorem compulsory {x : Site} (hx : Open x) (hm : Mandatory x) :
    derive x = [(.thanj,.overt .thanj)] := by
  simp [derive,select,start_iff,hx,obligatory_iff hx.1,hm,expose,loses,Possession.gate]

theorem lup_preserves (x : Site) (a : Mark) :
    (a,.lup) ∈ derive x ↔ (a,.overt a) ∈ derive x ∧ Losable x a := by
  simp [derive_iff,Derives]

/-- All searches recurse structurally on the supplied words and citations.
At most nine suffix trials survive, and each has at most two exposures. -/
theorem bounded (x : Site) : (derive x).length ≤ 18 := by
  have small : (select x).length ≤ 9 := by
    unfold select
    split
    · split
      · decide
      · exact List.length_filter_le _ _
    · decide
  have each (xs : List Mark) : (xs.flatMap (expose x)).length ≤ 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have two : (expose x a).length ≤ 2 := by
        cases e : loses x a <;> simp [expose, Possession.gate, e]
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact Nat.le_trans (each (select x)) (Nat.mul_le_mul_left 2 small)

/-! ## Executable contrasts -/

example : select {last := "sahasra"} = [.matup,.ini,.an] := by decide
example : select {last := "sahasra",prior := ["nizka"]} = [.thanj] := by decide
example : select {last := "sahasra",prior := ["suvarRa","nizka"]} =
    [.matup,.ini,.than] := by decide
example : select {last := "Sata",prior := ["eka"],apposition := true} = [.thanj] := by decide
example : select {last := "Sata",prior := ["eka"]} = [.matup,.ini,.than] := by decide
example : select {last := "Sakawa",prior := ["go"]} = [.thanj] := by decide
example : select {last := "SakawI",prior := ["go"]} = [.matup] := by decide
example : select {last := "Sata",prior := ["nizka"],support := {owner with instances := 0}} =
    [] := by decide

example : select {last := "hArya",krt := some "Ryat"} = [.matup,.ini] := by decide
example : select {last := "hArya",krt := some "Ryat",support := place} = [.matup] := by decide
-- Synthetic records test the evidence interface. Neither supplies an
-- attestation claim. Even matching evidence cannot restore blocked ṭhan.
example : select {
    last := "hArya",krt := some "Ryat",support := place,
    citations := [⟨"hArya",.location,"hAryin"⟩]} = [.matup,.ini] := by decide
example : select {
    last := "sahasra",kind := true,
    citations := [⟨"sahasra",.ownership,"sAhasrika"⟩,⟨"sahasra",.ownership,"sahasrika"⟩]} =
    [.matup,.ini,.an] := by decide
example : select {last := "yavaKada"} = [.matup,.ikan] := by decide
example : select {last := "vrIhi",kind := true} = [.matup,.ini,.than,.ilac] := by decide
example : select {last := "SAli",sense := .riceKind} = [.matup,.ini,.than,.ilac] := by decide
example : select {last := "SAli"} = [.matup] := by decide
example : select {last := "keSa"} = [.matup,.ini,.than,.va] := by decide
example : select {last := "SradDA"} = [.matup,.nna] := by decide

example : derive {last := "sikatA",support := place,region := true} =
    [(.matup,.overt .matup),(.matup,.lup),(.ilac,.overt .ilac),(.ilac,.lup),
     (.an,.overt .an),(.an,.lup)] := by decide
example : derive {last := "sikatA",support := place} =
    [(.matup,.overt .matup),(.an,.overt .an)] := by decide
example : derive {last := "sikatA",support := place,region := true,prior := [""]} =
    [] := by decide

end Panini.Whole.TraitName
