import Panini.Whole.Pass
import Panini.Certified.SecondaryQualities

/-!
# Counts, rewards and journeys (5.1.59–77)

Input is a connected paraphrase, already chosen for derivation. The support
has one case and a finite list of possible semantic analyses. Readings
compete for suffixes *separately*. A grant for one reading never removes a
reading for a different sense. The output remembers the interpreted stem
and sense even where two histories would have identical suffixes.

The Kāśikā on 5.1.19–24, 59–77 is the basis for the connections below.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
In particular, 20 extends named bases to numeral-first compounds without
earlier luk. At 63 the ordinary support still has ṭhak. The commentary
gives both forms from śata and treats 68 as displacing either ṭhak or
ṭhañ. The two suffixes on *each* of the bases in 69 contrast with the
ordered pair in 71. After 71 the ārhīya prescriptions stop. At 77 the
instrumental is required for both meanings. On 64 and 66 we follow the
readings of Certified.Measure, including the recorded virāga variant.
https://sanskritvidya.com/panini/5/1/64
https://sanskritvidya.com/panini/5/1/66

Scope. The genitive correlate in a measure reading is given. A count may
itself come from the nominative/genitive collective analysis of n tens,
with the internal analysis distinct from the outer case. We omit the
metre use of 59. The only additional first members admitted here are
dvi and tri, on an independently analysed compound. The inherited reward
vocabulary below is for whole bases. It includes the nine collective
tens, three small numbers, and the two readings of pātra. A recipient
of a hundred is distinct from that hundred. Restrict the Vedic reward
override to yūpa and garta to avoid inferring an order between overlapping
exceptions. Chedādi and śiraścheda are treated only in the habitual sense.
We stop at a marked operation on the lexical member, before any further
luk, junction, accent and inflection. No vārttika extensions at 71, 74
or 77. Rejection means outside this fragment.
-/

namespace Panini.Whole.DistanceFee

open Panini.Batch
open Panini.Certified
open Panini.Certified.Measure (Origin Sense Step Suffix)
open B099 (Vibhakti)
open Panini.Certified.SecondaryQualities

inductive Head where
  | word (stem : String)
  | tens (count : Nat)

structure Request where
  head : Head
  source : Vibhakti
  readings : List Sense
  origin : Origin := .direct
  vedic : Bool := false
  naming : Bool := false
  vesselUnit : Bool := false

structure Reading where
  word : String
  sense : Sense
  deriving DecidableEq

/-- A lexical operation records any obligatory substitution or fixed stem.
An inherited choice names the affix accepted at the reward boundary. -/
inductive Decision where
  | lexical (step : Step)
  | inherited (marked : String)
  deriving DecidableEq

/-! ## Resolve an inner collective and test the actual first member. -/

def collect (n : Nat) : Option String := do
  let f ← Tens.byTen n
  if Tens.formation ⟨.nom,.gen,.tens n,.association,f⟩ then some f.stem else none

def Collective (n : Nat) (w : String) :=
  ∃ f, Tens.Decades n f ∧ f.stem = w

theorem collect_iff (n : Nat) (w : String) :
    collect n = some w ↔ Collective n w := by
  have valid (f : Tens.Form) :
      Tens.formation ⟨.nom,.gen,.tens n,.association,f⟩ = true ↔ Tens.Decades n f := by
    simp [Tens.exactTens.iff_spec]
  unfold Collective
  simp only [← Tens.byTen_iff]
  cases e : Tens.byTen n with
  | none => simp [collect,e]
  | some f =>
    have ok := (valid f).mpr ((Tens.byTen_iff _ _).mp e)
    simp [collect,e,ok]

def restore : Head → Option String
  | .word w => some w
  | .tens n => collect n

def Citation : Head → String → Prop
  | .word u, w => u = w
  | .tens n, w => Collective n w

theorem restore_iff (h : Head) (w : String) :
    restore h = some w ↔ Citation h w := by
  cases h <;> simp [restore,Citation,collect_iff]

def firstOK : Origin → Bool
  | .direct => true
  | .numeral n | .dvigu n => ["dvi","tri"].contains n
  | _ => false

def First (o : Origin) :=
  o = .direct ∨ ∃ n, (n = "dvi" ∨ n = "tri") ∧ (o = .numeral n ∨ o = .dvigu n)

theorem first_iff (o : Origin) : firstOK o = true ↔ First o := by
  cases o <;> simp [firstOK,First]

/-! ## The inherited stratum at 5.1.63

The earlier grants are computed from the *resolved* stem. No list
of candidate affixes is supplied by the caller. -/

def numbers := ["pañcan","saptan","daśan","viṃśati","triṃśat","catvāriṃśat",
  "pañcāśat","ṣaṣṭi","saptati","aśīti","navati","śata"]

def rewardWords := numbers ++ ["śvetacchatra","vastrayugma","prastha","gopuccha",
  "pātra","dakṣiṇā","kaḍaṅkara","sthālībila","yajña","ṛtvij","daṇḍa","yūpa","garta"]

def classOf (x : Request) (w : String) : B096.Class :=
  if numbers.contains w then .numeral
  else if w == "gopuccha" then .gopuccha
  else if w == "prastha" || (w == "pātra" && x.vesselUnit) then .measure
  else .ordinary

def numeralEnding (w : String) : Option B096.Ending :=
  if ["pañcan","saptan","daśan","śata"].contains w then some .other
  else if ["triṃśat","catvāriṃśat","pañcāśat"].contains w then some .sat
  else if numbers.contains w then some .ti
  else none

def earlier (x : Request) (w : String) (a : B096.Affix) : Exchange.Lexical :=
  {base := w, use := .deserves, proposal := a, naming := x.naming, number := numeralEnding w}

/-- The hundred grant preempts regular kan. Sixty is a niṣkādi entry.
Only the listed direct supports can reach this computation. -/
def prior (x : Request) (w : String) : List String :=
  let q := earlier x w
  if Exchange.licenses Exchange.hundred (q .than) then ["ṭhan","yat"]
  else if Exchange.licenses Exchange.coins (q .thak) then ["ṭhak"]
  else if Exchange.licenses Exchange.decades (q .dvun) then ["ḍvun"]
  else if Exchange.licenses Exchange.decades (q (.kan false)) ||
          Exchange.licenses Exchange.numberMenu (q (.kan false)) then ["kan"]
  else []

def Hundreds (w : String) := w = "śata"
def DecadePair (w : String) := w = "viṃśati" ∨ w = "triṃśat"
def RegularKan (w : String) :=
  ∃ e, numeralEnding w = some e ∧ e ≠ .ti ∧ e ≠ .sat

def Inherited (x : Request) (w a : String) :=
  (Hundreds w ∧ (a = "ṭhan" ∨ a = "yat")) ∨
  (¬ Hundreds w ∧
    ((Exchange.Niska w ∧ a = "ṭhak") ∨
    (¬ Exchange.Niska w ∧
      (((DecadePair w ∧ x.naming = false) ∧ a = "ḍvun") ∨
      (¬ (DecadePair w ∧ x.naming = false) ∧
        ((DecadePair w ∧ x.naming = true) ∨ RegularKan w) ∧ a = "kan")))))

theorem prior_iff (x : Request) (w a : String) :
    a ∈ prior x w ↔ Inherited x w a := by
  have hundred : Exchange.licenses Exchange.hundred (earlier x w .than) = true ↔
      Hundreds w := by
    simp [Exchange.exactHundred.iff_spec, Exchange.Local, earlier, Exchange.Arhiya,Hundreds]
  have coins : Exchange.licenses Exchange.coins (earlier x w .thak) = true ↔
      Exchange.Niska w := by
    simp [Exchange.exactCoins.iff_spec, Exchange.Local, earlier, Exchange.Arhiya]
  have decades : Exchange.licenses Exchange.decades (earlier x w .dvun) = true ↔
      DecadePair w ∧ x.naming = false := by
    simp [Exchange.exactDecades.iff_spec, Exchange.Local, earlier, Exchange.Arhiya,
      Exchange.Named,DecadePair]
  have names : Exchange.licenses Exchange.decades (earlier x w (.kan false)) = true ↔
      DecadePair w ∧ x.naming = true := by
    simp [Exchange.exactDecades.iff_spec, Exchange.Local, earlier, Exchange.Arhiya,
      Exchange.Named,DecadePair]
  have numeral : Exchange.licenses Exchange.numberMenu (earlier x w (.kan false)) = true ↔
      RegularKan w := by
    simp [Exchange.exactNumber.iff_spec, Exchange.Local, earlier, Exchange.Arhiya,RegularKan]
  simp only [prior,Inherited,← hundred,← coins,← decades,← names,← numeral,← Bool.or_eq_true]
  split
  · rename_i h
    simp [h]
  · rename_i h
    split
    · rename_i c
      simp [h,c]
    · rename_i c
      split
      · rename_i d
        simp [h,c,d]
      · rename_i d
        split <;> rename_i k <;> simp [h,c,d,k]

def caseOf : Vibhakti → B097.Vibhakti
  | .acc => .acc
  | .instr => .ins
  | .nom => .nom
  | .gen => .gen
  | .other => .loc

theorem case_iff (k : Vibhakti) : caseOf k = .acc ↔ k = .acc := by
  cases k <;> simp [caseOf]

def defaultAffix (c : B096.Class) : String :=
  if c == .ordinary then "ṭhak" else "ṭhañ"

def payable (x : Request) (r : Reading) (choices : List String) (a : String) : Bool :=
  Defaults.rewarding ⟨caseOf x.source,r.sense,classOf x r.word,
    if choices.isEmpty then none else some choices,a⟩

def Granted (x : Request) (r : Reading) (a : String) :=
  Inherited x r.word a ∨
    ((¬ ∃ b, Inherited x r.word b) ∧ a = defaultAffix (classOf x r.word))

theorem payable_iff (x : Request) (r : Reading) (a : String) :
    payable x r (prior x r.word) a = true ↔
      x.source = .acc ∧ Measure.Worth r.sense ∧ Granted x r a := by
  simp only [payable,Defaults.exactReward.iff_spec,Defaults.Payable,case_iff,
    Measure.Worth,Granted,← prior_iff]
  cases prior x r.word with
  | nil => cases classOf x r.word <;> simp [defaultAffix]
  | cons b bs =>
    have h : ∃ z, z ∈ b :: bs := ⟨b, by simp⟩
    simp only [h,not_true_eq_false,false_and,or_false]
    simp

def inScope (x : Request) (w : String) :=
  x.origin == .direct && rewardWords.contains w &&
    (!x.vedic || ["yūpa","garta"].contains w)

def Ordinary (x : Request) (r : Reading) :=
  x.origin = .direct ∧ r.word ∈ rewardWords ∧
    (x.vedic = false ∨ r.word = "yūpa" ∨ r.word = "garta") ∧
    x.source = .acc ∧ Measure.Worth r.sense

def inherited (x : Request) (r : Reading) : List String :=
  if inScope x r.word then
    let xs := prior x r.word
    (if xs.isEmpty then [defaultAffix (classOf x r.word)] else xs).filter (payable x r xs)
  else []

theorem inherited_iff (x : Request) (r : Reading) (a : String) :
    a ∈ inherited x r ↔ Ordinary x r ∧ Granted x r a := by
  have holds : Granted x r a →
      a ∈ (if (prior x r.word).isEmpty then [defaultAffix (classOf x r.word)]
           else prior x r.word) := by
    simp only [Granted,← prior_iff]
    cases prior x r.word with
    | nil => simp
    | cons b bs =>
      have h : ∃ z, z ∈ b :: bs := ⟨b, by simp⟩
      simp [h]
  simp only [inherited]
  split
  · rename_i k
    simp [inScope,and_assoc] at k
    rw [List.mem_filter,payable_iff]
    simp only [Ordinary,k.1,k.2.1,k.2.2,true_and]
    exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩,
      fun h => ⟨holds h.2,h.1.1,h.1.2,h.2⟩⟩
  · rename_i k
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨⟨d,w,v,_⟩,_⟩
    apply k
    simp [inScope,d,w,v]

theorem has_grant (x : Request) (r : Reading) : ∃ a, Granted x r a := by
  by_cases h : ∃ b, Inherited x r.word b
  · obtain ⟨b,hb⟩ := h
    exact ⟨b,.inl hb⟩
  · exact ⟨_,.inr ⟨h,rfl⟩⟩

/-! ## Specific grants on the same reading

The processor probes a finite alphabet of operations. The independent
criteria below concern the case, meaning, register and lexical member.
Completeness of the alphabet is proved, including changed bases.
-/

open Panini.Certified.Measure

def query (x : Request) (r : Reading) (s : Step) : Query :=
  ⟨r.word,x.source,r.sense,s,x.origin,x.vedic,x.naming⟩

def supports (x : Request) (k : Vibhakti) (p : Prop) :=
  x.source = k ∧ p ∧ Named x.origin

def countTest (q : Query) :=
  test .nom (· == .measures .classGroup) classMenu q ||
  test .nom (· == .measures .classGroup) sevenMenu q ||
  test .nom (· == .measures .brahmana) textMenu q

def Count (x : Request) (r : Reading) (s : Step) :=
  (x.source = .nom ∧ r.sense = .measures .classGroup ∧ x.origin = .direct ∧
    ((r.word = "pañcan" ∧ (s = .fixed "pañcat" .dati ∨ s = .attach .kan)) ∨
     (r.word = "daśan" ∧ (s = .fixed "daśat" .dati ∨ s = .attach .kan)))) ∨
  (supports x .nom (r.sense = .measures .classGroup) ∧
    r.word = "saptan" ∧ x.vedic = true ∧ s = .attach .anj) ∨
  (supports x .nom (r.sense = .measures .brahmana) ∧
    (r.word = "triṃśat" ∨ r.word = "catvāriṃśat") ∧ x.naming = true ∧ s = .attach .dan)

def Countable (x : Request) (r : Reading) :=
  (x.source = .nom ∧ r.sense = .measures .classGroup ∧ x.origin = .direct ∧
    (r.word = "pañcan" ∨ r.word = "daśan")) ∨
  (supports x .nom (r.sense = .measures .classGroup) ∧
    r.word = "saptan" ∧ x.vedic = true) ∨
  (supports x .nom (r.sense = .measures .brahmana) ∧
    (r.word = "triṃśat" ∨ r.word = "catvāriṃśat") ∧ x.naming = true)

theorem count_iff (x : Request) (r : Reading) (s : Step) :
    countTest (query x r s) = true ↔ Count x r s := by
  simp only [countTest, Bool.or_eq_true,exactClasses.iff_spec,exactSeven.iff_spec,
    exactBrahmana.iff_spec,Scope,GroupResults,query,Count,supports,or_assoc,and_assoc]

theorem count_exists (x : Request) (r : Reading) :
    (∃ s, Count x r s) ↔ Countable x r := by
  simp [Count,Countable,exists_and_left,exists_or]

def exceptionTest (q : Query) :=
  (!q.vedic && (test .acc (· == .deserves true) chedaMenu q ||
    test .acc (· == .deserves true) headMenu q ||
    test .acc deserves dandaMenu q ||
    test .acc deserves (alternatives ["pātra"] .ghan) q ||
    test .acc deserves (alternatives ["kaḍaṅkara","dakṣiṇā"] .cha) q ||
    test .acc deserves (alternatives ["sthālībila"] .cha) q ||
    test .acc deserves paired q)) ||
  (q.origin == .direct && (q.base == "yūpa" || q.base == "garta") && vedicYat q)

def ExceptionGrant (x : Request) (r : Reading) (s : Step) :=
  (x.vedic = false ∧ (
    (supports x .acc (r.sense = .deserves true) ∧ Cheda r.word ∧
      (s = .attach .thak ∨ r.word = "virāga" ∧ s = .substitute "viraṅga" .thak)) ∨
    (supports x .acc (r.sense = .deserves true) ∧ r.word = "śiraścheda" ∧
      (s = .substitute "śīrṣaccheda" .yat ∨ s = .substitute "śīrṣaccheda" .thak)) ∨
    (supports x .acc (Worth r.sense) ∧ Danda r.word ∧ s = .attach .yat) ∨
    (supports x .acc (Worth r.sense) ∧ r.word = "pātra" ∧
      (s = .attach .ghan ∨ s = .attach .yat)) ∨
    (supports x .acc (Worth r.sense) ∧ (r.word = "kaḍaṅkara" ∨ r.word = "dakṣiṇā") ∧
      (s = .attach .cha ∨ s = .attach .yat)) ∨
    (supports x .acc (Worth r.sense) ∧ r.word = "sthālībila" ∧
      (s = .attach .cha ∨ s = .attach .yat)) ∨
    (supports x .acc (Worth r.sense) ∧
      ((r.word = "yajña" ∧ s = .attach .gha) ∨
       (r.word = "ṛtvij" ∧ s = .attach .khanj))))) ∨
  (x.origin = .direct ∧ (r.word = "yūpa" ∨ r.word = "garta") ∧
    x.vedic = true ∧ x.source = .acc ∧ Worth r.sense ∧ s = .attach .yat)

def Exceptional (x : Request) (r : Reading) :=
  (x.vedic = false ∧ (
    (supports x .acc (r.sense = .deserves true) ∧ Cheda r.word) ∨
    (supports x .acc (r.sense = .deserves true) ∧ r.word = "śiraścheda") ∨
    (supports x .acc (Worth r.sense) ∧ Danda r.word) ∨
    (supports x .acc (Worth r.sense) ∧ r.word = "pātra") ∨
    (supports x .acc (Worth r.sense) ∧ (r.word = "kaḍaṅkara" ∨ r.word = "dakṣiṇā")) ∨
    (supports x .acc (Worth r.sense) ∧ r.word = "sthālībila") ∨
    (supports x .acc (Worth r.sense) ∧ (r.word = "yajña" ∨ r.word = "ṛtvij")))) ∨
  (x.origin = .direct ∧ (r.word = "yūpa" ∨ r.word = "garta") ∧
    x.vedic = true ∧ x.source = .acc ∧ Worth r.sense)

theorem exception_iff (x : Request) (r : Reading) (s : Step) :
    exceptionTest (query x r s) = true ↔ ExceptionGrant x r s := by
  simp only [exceptionTest,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    exactCheda.iff_spec,exactHead.iff_spec,exactDanda.iff_spec,exactVessel.iff_spec,
    exactFee.iff_spec,exactPot.iff_spec,exactPriest.iff_spec,exactVedic.iff_spec,
    ExceptionGrant,supports,query,Scope,or_assoc,and_assoc]

theorem exception_exists (x : Request) (r : Reading) :
    (∃ s, ExceptionGrant x r s) ↔ Exceptional x r := by
  simp [ExceptionGrant,Exceptional,exists_and_left,exists_or]

def journeyTest (q : Query) :=
  test .acc (· == .conducts) (regular ["pārāyaṇa","turāyaṇa","cāndrāyaṇa"]) q ||
  test .acc (· == .entered) (regular ["saṃśaya"]) q ||
  test .acc goes (regular ["yojana"]) q ||
  travel false q || travel true q ||
  test .instr (fun s => goes s || s == .brought) (regular ["uttarapatha"]) q

def Journey (x : Request) (r : Reading) (s : Step) :=
  (supports x .acc (r.sense = .conducts) ∧
    (r.word = "pārāyaṇa" ∨ r.word = "turāyaṇa" ∨ r.word = "cāndrāyaṇa") ∧
    s = .attach .thanj) ∨
  (supports x .acc (r.sense = .entered) ∧ r.word = "saṃśaya" ∧ s = .attach .thanj) ∨
  (supports x .acc (Going r.sense) ∧ r.word = "yojana" ∧ s = .attach .thanj) ∨
  (supports x .acc (r.sense = .goes false) ∧ r.word = "pathin" ∧ s = .attach .skan) ∨
  (supports x .acc (r.sense = .goes true) ∧ r.word = "pathin" ∧
    s = .substitute "pantha" .na) ∨
  (supports x .instr (r.sense = .brought ∨ Going r.sense) ∧ r.word = "uttarapatha" ∧
    s = .attach .thanj)

def InCourse (x : Request) (r : Reading) :=
  (supports x .acc (r.sense = .conducts) ∧
    (r.word = "pārāyaṇa" ∨ r.word = "turāyaṇa" ∨ r.word = "cāndrāyaṇa")) ∨
  (supports x .acc (r.sense = .entered) ∧ r.word = "saṃśaya") ∨
  (supports x .acc (Going r.sense) ∧ r.word = "yojana") ∨
  (supports x .acc (r.sense = .goes false) ∧ r.word = "pathin") ∨
  (supports x .acc (r.sense = .goes true) ∧ r.word = "pathin") ∨
  (supports x .instr (r.sense = .brought ∨ Going r.sense) ∧ r.word = "uttarapatha")

theorem journey_iff (x : Request) (r : Reading) (s : Step) :
    journeyTest (query x r s) = true ↔ Journey x r s := by
  simp only [journeyTest,Bool.or_eq_true,exactUndertaking.iff_spec,exactDoubt.iff_spec,
    exactDistance.iff_spec,exactPath.iff_spec,exactHabit.iff_spec,exactNorth.iff_spec,
    Journey,supports,query,Scope,or_assoc,and_assoc]

theorem journey_exists (x : Request) (r : Reading) :
    (∃ s, Journey x r s) ↔ InCourse x r := by
  simp [Journey,InCourse,exists_and_left,exists_or]

def alphabet : List Step :=
  [.fixed "pañcat" .dati, .fixed "daśat" .dati, .attach .kan, .attach .anj, .attach .dan,
   .attach .thak, .substitute "viraṅga" .thak, .substitute "śīrṣaccheda" .yat,
   .substitute "śīrṣaccheda" .thak, .attach .cha, .attach .ghan, .attach .yat,
   .attach .gha, .attach .khanj, .attach .thanj, .attach .skan, .substitute "pantha" .na]

def Specific (x : Request) (r : Reading) (s : Step) :=
  Count x r s ∨ ExceptionGrant x r s ∨ Journey x r s

def Special (x : Request) (r : Reading) :=
  Countable x r ∨ Exceptional x r ∨ InCourse x r

theorem has_special (x : Request) (r : Reading) :
    (∃ s, Specific x r s) ↔ Special x r := by
  simp only [Specific,Special,exists_or,count_exists,exception_exists,journey_exists]

theorem alphabet_complete {x : Request} {r : Reading} {s : Step}
    (h : Specific x r s) : s ∈ alphabet := by
  rcases h with counted | exception | journey
  · rcases counted with ⟨_,_,_,(⟨_,h|h⟩|⟨_,h|h⟩)⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ <;>
      simp [h,alphabet]
  · rcases exception with ⟨_,other⟩ | ⟨_,_,_,_,_,h⟩
    · rcases other with ⟨_,_,h|⟨_,h⟩⟩ | ⟨_,_,h|h⟩ | ⟨_,_,h⟩ | ⟨_,_,h|h⟩ |
        ⟨_,_,h|h⟩ | ⟨_,_,h|h⟩ | ⟨_,(⟨_,h⟩|⟨_,h⟩)⟩ <;> simp [h,alphabet]
    · simp [h,alphabet]
  · rcases journey with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;>
      simp [h,alphabet]

def specials (x : Request) (r : Reading) :=
  alphabet.filter fun s =>
    let q := query x r s
    countTest q || exceptionTest q || journeyTest q

theorem specials_iff (x : Request) (r : Reading) (s : Step) :
    s ∈ specials x r ↔ Specific x r s := by
  simp only [specials,List.mem_filter,Bool.or_eq_true,count_iff,exception_iff,journey_iff,
    or_assoc]
  exact ⟨And.right,fun h => ⟨alphabet_complete h,h⟩⟩

/-! ## Resolve before combining readings -/

def choose (x : Request) (r : Reading) : List Decision :=
  let xs := specials x r
  if xs.isEmpty then (inherited x r).map Decision.inherited
  else xs.map Decision.lexical

def Survives (x : Request) (r : Reading) : Decision → Prop
  | .lexical s => Specific x r s
  | .inherited a => ¬ Special x r ∧ Ordinary x r ∧ Granted x r a

def Eligible (x : Request) (r : Reading) := Special x r ∨ Ordinary x r

theorem empty_iff (x : Request) (r : Reading) :
    (specials x r).isEmpty = true ↔ ¬ Special x r := by
  simp only [← has_special,← specials_iff]
  cases specials x r <;> simp

theorem choose_iff (x : Request) (r : Reading) (d : Decision) :
    d ∈ choose x r ↔ Survives x r d := by
  simp only [choose]
  split
  · rename_i k
    have h := (empty_iff x r).mp k
    have no (s : Step) : ¬ Specific x r s := fun t => h ((has_special x r).mp ⟨s,t⟩)
    cases d <;> simp [Survives,h,no,inherited_iff]
  · rename_i k
    have h : Special x r := Classical.byContradiction (fun n => k ((empty_iff x r).mpr n))
    cases d <;> simp [Survives,h,specials_iff]

theorem extends_iff (x : Request) (r : Reading) :
    Eligible x r ↔ ∃ d, Survives x r d := by
  constructor
  · intro he
    by_cases h : Special x r
    · obtain ⟨s,hs⟩ := (has_special x r).mpr h
      exact ⟨.lexical s,hs⟩
    · obtain ⟨a,ha⟩ := has_grant x r
      exact ⟨.inherited a,h,he.resolve_left h,ha⟩
  · rintro ⟨s|a,h⟩
    · exact .inl ((has_special x r).mp ⟨s,h⟩)
    · exact .inr h.2.1

def candidates (x : Request) : List Reading :=
  if firstOK x.origin then
    (restore x.head).toList.flatMap (fun w => x.readings.map (fun s => ⟨w,s⟩))
  else []

def Context (x : Request) (r : Reading) :=
  First x.origin ∧ Citation x.head r.word ∧ r.sense ∈ x.readings

theorem candidates_iff (x : Request) (r : Reading) :
    r ∈ candidates x ↔ Context x r := by
  rcases r with ⟨w,s⟩
  simp only [candidates,Context,← first_iff,← restore_iff]
  split
  · rename_i h
    simp [List.mem_flatMap,List.mem_map,h]
  · rename_i h
    simp [h]

def emit (x : Request) (r : Reading) := (choose x r).map fun d => (r,d)

def run (x : Request) := (candidates x).flatMap (emit x)

def Derives (x : Request) (r : Reading) (d : Decision) :=
  Context x r ∧ Survives x r d

def Admissible (x : Request) := ∃ r, Context x r ∧ Eligible x r

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Measure | complete | A collective count can feed the named text or reward reading. Specific operations suppress the inherited reward on their own reading only.
-- connects: Panini.Certified.Exchange | Panini.Certified.SecondaryQualities | complete | Resolve the earlier lexical grants on the recovered numeral before checking the accusative reward and its exceptions.
theorem complete (x : Request) (r : Reading) (d : Decision) :
    (r,d) ∈ run x ↔ Derives x r d := by
  simp only [run,List.mem_flatMap,emit,List.mem_map,candidates_iff,choose_iff,
    Prod.mk.injEq,Derives]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨r,h,d,k,rfl,rfl⟩

def grammar : Pass Request Reading Decision where
  accepts := Admissible
  allows := Derives
  run := run
  checked := complete
  progress := by
    intro x
    simp only [Admissible,Derives,extends_iff,exists_and_left]

/-- Every eligible analysis reaches an output even if a different
reading of the same citation triggers a stronger instruction. -/
theorem per_reading (x : Request) (r : Reading) :
    (∃ d, (r,d) ∈ run x) ↔ Context x r ∧ Eligible x r := by
  simp only [complete,Derives,extends_iff,exists_and_left]

theorem productive (x : Request) : Admissible x ↔ run x ≠ [] :=
  grammar.productive x

theorem outputs_iff (x : Request) (d : Decision) :
    d ∈ grammar.outputs x ↔ ∃ r, Context x r ∧ Survives x r d :=
  grammar.realizes x d

theorem prior_bound (x : Request) (w : String) : (prior x w).length ≤ 2 := by
  simp only [prior]
  split <;> first | decide | skip
  split <;> first | decide | skip
  split <;> first | decide | skip
  split <;> decide

theorem inherited_bound (x : Request) (r : Reading) : (inherited x r).length ≤ 2 := by
  simp only [inherited]
  split
  · apply Nat.le_trans (List.length_filter_le ..)
    split
    · simp
    · exact prior_bound _ _
  · decide

theorem emit_bound (x : Request) (r : Reading) : (emit x r).length ≤ 17 := by
  simp only [emit,List.length_map,choose]
  split
  · rw [List.length_map]
    exact Nat.le_trans (inherited_bound _ _) (by decide)
  · rw [List.length_map]
    exact List.length_filter_le _ alphabet

/-- One terminating count lookup and at most one finite scan per
reading. This bounds the number of histories, including duplicates in
the caller's list. There is no cut-off on that list or the input count. -/
theorem bound (x : Request) : (run x).length ≤ 17 * x.readings.length := by
  have many (rs : List Reading) : (rs.flatMap (emit x)).length ≤ 17 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := emit_bound x r
      omega
  apply Nat.le_trans (many _)
  apply Nat.mul_le_mul_left
  rw [candidates]
  split
  · cases restore x.head <;> simp
  · simp

/-- Scope of the number condition. A prior luk or another kind of
compound cannot be rescued by the general reward prescription. -/
theorem outside (x : Request) (h : ¬ First x.origin) : run x = [] := by
  have no := mt (first_iff x.origin).mp h
  simp [run,candidates,no]

theorem suppressed {x : Request} {r : Reading} (h : Special x r) (a : String) :
    (r,.inherited a) ∉ run x := by
  simp [complete,Derives,Survives,h]

/-! ## Consequences and controls -/

/-- Both fee words get both operations. The ordinary grant is excluded
even if it is independently licensed in the inherited stratum. -/
theorem fee_iff (x : Request) (r : Reading) (d : Decision)
    (c : x.source = .acc) (v : x.vedic = false) (o : Named x.origin)
    (m : Worth r.sense) (w : r.word = "kaḍaṅkara" ∨ r.word = "dakṣiṇā") :
    (r,d) ∈ run x ↔ Context x r ∧
      (d = .lexical (.attach .cha) ∨ d = .lexical (.attach .yat)) := by
  have absent : ¬ Cheda r.word ∧ ¬ Danda r.word := by
    rcases w with h|h <;> rw [h] <;> unfold Cheda Danda <;> decide
  have steps (s : Step) :
      Specific x r s ↔ (s = .attach .cha ∨ s = .attach .yat) := by
    rcases m with ⟨b,h⟩
    rcases w with hw|hw <;>
      simp +decide [Specific,Count,ExceptionGrant,Journey,supports,c,v,o,
        absent.1,absent.2,hw,h,Worth,Going,Cheda,Danda]
  have strong : Special x r := (has_special x r).mp
    ⟨.attach .cha,(steps _).mpr (.inl rfl)⟩
  cases d <;> simp [complete,Derives,Survives,strong,steps]

def textRequest (n : Nat) (name : Bool) : Request :=
  {head := .tens n, source := .nom, readings := [.measures .brahmana], naming := name}

/-- Characterize the *input count* that can reach ḍaṇ, without asking
the caller for the intermediate lexical key. -/
theorem text_iff (n : Nat) (name : Bool) :
    .lexical (.attach .dan) ∈ grammar.outputs (textRequest n name) ↔
      (n = 3 ∨ n = 4) ∧ name = true := by
  have numeral (w : String) (hw : Collective n w)
      (h : w = "triṃśat" ∨ w = "catvāriṃśat") : n = 3 ∨ n = 4 := by
    obtain ⟨f,hf,hs⟩ := hw
    unfold Tens.Decades at hf
    rcases hf with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ |
      ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩ <;>
      subst w <;> simp +decide [b] at h ⊢
  rw [outputs_iff]
  constructor
  · rintro ⟨r,⟨_,hw,hr⟩,hs⟩
    simp [Survives,Specific,Count,Journey,ExceptionGrant,supports,Named,textRequest] at hs
    exact ⟨numeral _ hw hs.2.1,hs.2.2⟩
  · rintro ⟨h,rfl⟩
    rcases h with rfl|rfl <;> rw [← outputs_iff] <;> decide

def reward (w : String) (unit : Bool := false) : Request :=
  {head := .word w, source := .acc, readings := [.deserves false], vesselUnit := unit}

/-- Pātra changes the applicable default when interpreted as a measure.
Both defaults lose to the very same two lexical grants. -/
theorem vessel (unit : Bool) :
    inherited (reward "pātra" unit) ⟨"pātra",.deserves false⟩ =
      [if unit then "ṭhañ" else "ṭhak"] ∧
    grammar.outputs (reward "pātra" unit) =
      [.lexical (.attach .ghan),.lexical (.attach .yat)] := by
  cases unit <;> exact ⟨rfl,rfl⟩

def claim (n : Nat) (name : Bool := false) : Request :=
  {head := .tens n,source := .acc,readings := [.deserves false],naming := name}

theorem collective_controls :
    grammar.outputs (claim 10) = [.inherited "ṭhan",.inherited "yat"] ∧
    grammar.outputs (claim 3) = [.inherited "ḍvun"] ∧
    grammar.outputs (claim 3 true) = [.inherited "kan"] ∧
    grammar.outputs (claim 4) = [.inherited "ṭhañ"] ∧
    grammar.outputs (claim 6) = [.inherited "ṭhak"] ∧
    grammar.outputs (claim 11) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def travelRequest (w : String) (k : Vibhakti) : Request :=
  {head := .word w,source := k,readings := [.goes false,.goes true,.brought]}

/-- Two distinct meanings and two values of habituality survive on
the northern route, with the same marked suffix on all three. -/
theorem journey_controls :
    run (travelRequest "uttarapatha" .instr) =
      [(⟨"uttarapatha",.goes false⟩,.lexical (.attach .thanj)),
       (⟨"uttarapatha",.goes true⟩,.lexical (.attach .thanj)),
       (⟨"uttarapatha",.brought⟩,.lexical (.attach .thanj))] ∧
    run (travelRequest "uttarapatha" .acc) = [] ∧
    run (travelRequest "pathin" .acc) =
      [(⟨"pathin",.goes false⟩,.lexical (.attach .skan)),
       (⟨"pathin",.goes true⟩,.lexical (.substitute "pantha" .na))] ∧
    run (travelRequest "yojana" .acc) =
      [(⟨"yojana",.goes false⟩,.lexical (.attach .thanj)),
       (⟨"yojana",.goes true⟩,.lexical (.attach .thanj))] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def course (o : Origin) : Request :=
  {head := .word "pārāyaṇa",source := .acc,readings := [.conducts],origin := o}

theorem number_controls :
    grammar.outputs (course .direct) = [.lexical (.attach .thanj)] ∧
    grammar.outputs (course (.numeral "dvi")) = [.lexical (.attach .thanj)] ∧
    run (course (.numeral "mahā")) = [] ∧
    run (course .priorLuk) = [] ∧ run (course .otherCompound) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DistanceFee
