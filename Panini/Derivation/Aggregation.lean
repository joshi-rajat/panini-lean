import Panini.Derivation.Agreement
import Panini.Grammar.Scheduler
import Panini.Batch.B044
import Panini.Batch.B119
import Panini.Batch.B129

/-!
# What the spelling of a collective can tell us

Assume licensed compounds, a known case, and the specific lexical readings
below. As in Agreement we use the ordinary short-a masculine and neuter
paradigms on the completed compounds. The noun is at pause. All spelling
alternatives are retained. Bases omit final a. Internal changes are supplied
except for the boat ending and the junction after go, which are computed.

The lexical choices follow the Kāśikā and Nyāsa examples. A group reading
supplies a population of each kind where that matters. One of each means
two particulars. Exact and approximate ten are the supplied numeral
readings of B028 on concrete populations. We inflect the compound, not the
numeral. The examples involving historical vocabulary are tests on words
in the commentary alone.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
-/

namespace Panini.Derivation.Aggregation

open Batch Grammar
open B063 (Case Count)

def words (base : String) (c : Case) (plans : List B028.Agreement) : List String :=
  Agreement.spellings base c (plans.filterMap Agreement.Dvandva.toFeatures?)

def unitWords (base : String) (c : Case) := Paradigm.forms base .neuter c .sg
def twoWords (base : String) (c : Case) := Paradigm.forms base .masc c .du
def manyWords (base : String) (c : Case) := Paradigm.forms base .masc c .pl

private theorem single (b : String) (c : Case) (x : B028.Agreement) (g : Paradigm.Gender)
    (n : Count) (h : Agreement.Dvandva.toFeatures? x = some ⟨g,n⟩) :
    words b c [x] = Paradigm.forms b g c n := by
  simp [words, Agreement.spellings, Agreement.inflect, h]

private theorem both (b : String) (c : Case) (x : B028.Agreement) (n : Count)
    (h : Agreement.Dvandva.toFeatures? x = some ⟨.masc,n⟩) :
    words b c [B028.collective,x] =
      unitWords b c ++ Paradigm.forms b .masc c n := by
  have hu : Agreement.Dvandva.toFeatures? B028.collective = some ⟨.neuter,.sg⟩ := rfl
  simp [words, Agreement.spellings, Agreement.inflect, h, hu, unitWords]

/-! ## Two and three boats

Only collective dvi and tri with nau. Both are neuter as in the examples
of 5.4.99. The total counts individual boats. The stem is for one group.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.99.htm
-/

inductive Fleet where
  | two | three
  deriving DecidableEq, Repr

def Fleet.size : Fleet → Nat
  | .two => 2
  | .three => 3

def Fleet.first : Fleet → String
  | .two => "dvi"
  | .three => "tri"

def Fleet.base? (f : Fleet) : Option String := do
  let (.tac,head) ← B119.derive {first := f.first, construction := .collectiveDvigu} .nau
    | none
  return f.first ++ head.dropRight 1

def fleet (f : Fleet) (total : Nat) (c : Case) : List String :=
  let a := B027.agreement {} (.dvigu f.size) total
  match f.base?, a with
  | some b, some n => Paradigm.forms b .neuter c (Agreement.Dvandva.groupNumber n)
  | _, _ => []

-- connects: Panini.Batch.B119 | Panini.Batch.B027 | fleet_eq | The numeral used for the ṭac-bearing stem gives the divisor for the agreement count.
-- coverage: 2.4.1 | fleet_eq | In these dvigus, count complete groups of two or three boats, rejecting remainders and zero.
-- coverage: 5.4.99 | fleet_eq | Apply ṭac to nau in both collective stems before number inflection.
theorem fleet_eq (f : Fleet) (total : Nat) (c : Case) :
    fleet f total c = if total % f.size = 0 then
      match B027.numberOf (total / f.size) with
      | none => []
      | some n => Paradigm.forms (f.first ++ "nāv") .neuter c (Agreement.Dvandva.groupNumber n)
    else [] := by
  have base : f.base? = some (f.first ++ "nāv") := by cases f <;> rfl
  have hi : 2 ≤ f.size := by cases f <;> decide
  by_cases h : total % f.size = 0
  · rw [if_pos h]
    simp [fleet, base, B027.agreement, B027.groupSize, hi, h]
    cases B027.numberOf (total / f.size) <;> rfl
  · simp [fleet, B027.agreement, B027.groupSize, hi, h, base]

-- connects: Panini.Derivation.Agreement | Panini.Batch.B027 | fleet_inverse | At a fixed case a word for a known numeral group recovers the number column of whole groups.
theorem fleet_inverse (f : Fleet) (total : Nat) (c : Case) {word : String} (n : B027.Number)
    (hw : word ∈ Paradigm.forms (f.first ++ "nāv") .neuter c
      (Agreement.Dvandva.groupNumber n)) :
    word ∈ fleet f total c ↔ total % f.size = 0 ∧ B027.numberOf (total / f.size) = some n := by
  rw [fleet_eq]
  split
  · rename_i h
    cases ht : B027.numberOf (total / f.size) with
    | none => simp
    | some m =>
      simp only [h,true_and,Option.some.injEq]
      constructor
      · intro h'
        have he := Agreement.fixed_case_number h' hw
        cases m <;> cases n <;> first | rfl | contradiction
      · rintro rfl
        exact hw
  · rename_i h
    simp [h]


/-! ## Earlier collective grants and their limits

Use the ordinary coordinate number as the fallback only on these
contrasts. The groups-only restriction of the vārttika under 2.4.12
applies here to army terms and fruits. It can block a grant that
B027 would make when considering the earlier rules in isolation.
-/

structure Pair where
  left : String
  right : String
  base : String
  lastGender : B028.Gender := .masc
  populations : Bool := false
  deriving Repr

def Pair.policy (p : Pair) (t : B027.Context) (q : B028.Quantity) : B028.Policy :=
  let one := B027.agreement t (B027.pair p.left p.right) 2
  let allowed := one == some .singular && !(p.populations && q == .oneEach)
  B028.quantify q (if allowed then .required else .forbidden)

def Pair.forms (p : Pair) (t : B027.Context) (q : B028.Quantity) (c : Case) : List String :=
  words p.base c ((p.policy t q).readings.map (B028.agreement q p.lastGender))

def drummers : Pair :=
  {left := "mārdaṅgika", right := "pāṇavika", base := "mārdaṅgikapāṇavik"}

def cavalry : Pair :=
  {left := "rathika", right := "aśvāroha", base := "rathikāśvāroh", populations := true}

def fruit : Pair :=
  {left := "badara", right := "āmalaka", base := "badarāmalak",
   lastGender := .neuter, populations := true}

-- connects: Panini.Batch.B027 | Panini.Batch.B028 | band_forms | The band receives the unit grant first, but an accompanying numeral can exclude or relax it.
-- coverage: 2.4.2 | band_forms | The mārdaṅgika and pāṇavika pair denotes one ensemble absent a numerical override.
-- coverage: 2.4.15 | band_forms | An exact ten musicians licenses only plural agreement.
-- coverage: 2.4.16 | band_forms | Approximately ten musicians gives a neuter singular and a masculine plural branch.
theorem band_forms (c : Case) :
    drummers.forms {} .groups c = unitWords drummers.base c ∧
    drummers.forms {} .exactlyTen c = manyWords drummers.base c ∧
    drummers.forms {} .aboutTen c = unitWords drummers.base c ++ manyWords drummers.base c := by
  exact ⟨single _ _ B028.collective .neuter .sg rfl,
    single _ _ ⟨.plural,.masc⟩ .masc .pl rfl, both _ _ ⟨.plural,.masc⟩ .pl rfl⟩

-- coverage: 2.4.2 | army_limit | In the sampled army pair populations receive singular agreement, one of each retains the dual.
-- coverage: 2.4.12 | army_limit | Apply the commentary's bahuprakṛti restriction to rathika and aśvāroha before rendering the words.
theorem army_limit (c : Case) :
    cavalry.forms {} .groups c = unitWords cavalry.base c ∧
    cavalry.forms {} .oneEach c = twoWords cavalry.base c := by
  exact ⟨single _ _ B028.collective .neuter .sg rfl, single _ _ ⟨.dual,.masc⟩ .masc .du rfl⟩

def yajur : Pair :=
  {left := "arka", right := "aśvamedha", base := "arkāśvamedh"}

def neuterRites : Pair :=
  {left := "rājasūya", right := "vājapeya", base := "rājasūyavājapey", lastGender := .neuter}

def study : Pair :=
  {left := "padaka", right := "kramaka", base := "padakakramak"}

def distant : Pair :=
  {left := "yājñika", right := "vaiyākaraṇa", base := "yājñikavaiyākaraṇ"}

-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | paired_names | The rite and student tests choose different coordinates even with the same two-term input size.
-- coverage: 2.4.4 | paired_names | Arka and aśvamedha take one agreement unit, the neuter rājasūya and vājapeya retain a dual.
-- coverage: 2.4.5 | paired_names | Apply the study-adjacency test to padaka and kramaka, contrasting a ritualist and a grammarian.
theorem paired_names (c : Case) :
    yajur.forms {} .oneEach c = unitWords yajur.base c ∧
    neuterRites.forms {} .oneEach c = Paradigm.forms neuterRites.base .neuter c .du ∧
    study.forms {} .groups c = unitWords study.base c ∧
    distant.forms {} .oneEach c = twoWords distant.base c := by
  exact ⟨single _ _ B028.collective .neuter .sg rfl,
    single _ _ ⟨.dual,.neuter⟩ .neuter .du rfl,
    single _ _ B028.collective .neuter .sg rfl, single _ _ ⟨.dual,.masc⟩ .masc .du rfl⟩

-- coverage: 2.4.6 | fruit_forms | Distinguish inanimate fruit kinds from specified objects, also restricting the collective to populations.
theorem fruit_forms (c : Case) (kinds : Bool) :
    fruit.forms {kinds} .groups c =
      Paradigm.forms fruit.base .neuter c (if kinds then .sg else .pl) ∧
    fruit.forms {kinds} .oneEach c = Paradigm.forms fruit.base .neuter c .du := by
  constructor
  · cases kinds
    · exact single _ _ ⟨.plural,.neuter⟩ .neuter .pl rfl
    · exact single _ _ B028.collective .neuter .sg rfl
  · cases kinds <;> exact single _ _ ⟨.dual,.neuter⟩ .neuter .du rfl

/-! ## When the tense matters to a noun

A report about the Kaṭha and Kālāpa school populations. The truth of
known is independent of the event interval. Use B044's two-tense past
fragment, without perfect, narrative or Vedic alternatives. A proposed
time extending to or beyond speech is outside this report fragment.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.111.htm
-/

def schools : Pair :=
  {left := "kaṭha", right := "kālāpa", base := "kaṭhakālāp"}

def report (t : B044.Window) (known : Bool) (verb : String) (c : Case) : List String :=
  match B044.ordinary t with
  | none => []
  | some l => schools.forms
    {alreadyKnown := known, aorist := l == .lung, predicate := verb} .groups c

def Restated (t : B044.Window) (known : Bool) (verb : String) : Prop :=
  known = true ∧ t.today ≤ t.last ∧ (verb = "sthā" ∨ verb = "iṇ")

instance (t : B044.Window) (known : Bool) (verb : String) :
    Decidable (Restated t known verb) := by unfold Restated; infer_instance

-- connects: Panini.Batch.B044 | Panini.Batch.B027 | report_eq | Compute the aorist condition of school agreement on the same possible times as the predicate.
-- coverage: 2.4.3 | report_eq | Restating a fact about the two schools requires the aorist of sthā or iṇ to induce one unit here.
-- coverage: 3.2.110 | report_eq | The aorist default survives for an entirely past interval including some event time today.
-- coverage: 3.2.111 | report_eq | The wholly pre-today imperfect prevents the school collective of this sample.
theorem report_eq (t : B044.Window) (known : Bool) (verb : String) (c : Case) :
    report t known verb c = if t.last < 0 then
      if Restated t known verb then unitWords schools.base c else manyWords schools.base c
    else [] := by
  have eq (l : B044.Lakara) :
      schools.forms {alreadyKnown := known, aorist := l == .lung, predicate := verb} .groups c =
        if known = true ∧ l = .lung ∧ (verb = "sthā" ∨ verb = "iṇ")
        then unitWords schools.base c else manyWords schools.base c := by
    let ctx : B027.Context := {alreadyKnown := known, aorist := l == .lung, predicate := verb}
    have h := B027.school_restatement ctx
    simp only [ctx,beq_iff_eq] at h
    unfold Pair.forms Pair.policy
    rw [show schools.left = "kaṭha" from rfl, show schools.right = "kālāpa" from rfl]
    split
    · rename_i hp
      dsimp only
      rw [show _ = true from beq_iff_eq.mpr (h.mpr hp)]
      exact single _ _ B028.collective .neuter .sg rfl
    · rename_i hn
      dsimp only
      rw [show _ = false from beq_eq_false_iff_ne.mpr (mt h.mp hn)]
      exact single _ _ ⟨.plural,.masc⟩ .masc .pl rfl
  by_cases hp : t.last < 0
  · rw [report,if_pos hp]
    by_cases he : t.last < t.today
    · simp only [(B044.imperfect_iff t).mpr ((B044.before_iff ..).mpr he), eq]
      simp [Restated, Int.not_le_of_gt he]
    · have hl := (B044.aorist_iff t).mpr
        ⟨(B044.before_iff ..).mpr hp,mt (B044.before_iff ..).mp he⟩
      simp only [hl,eq]
      simp [Restated,Int.le_of_not_gt he]
  · have h : B044.ordinary t = none := by
      change (if t.last < 0 then some (if t.last < t.today then B044.Lakara.lang else .lung)
        else none) = none
      exact if_neg hp
    simp [report, h, hp]


-- connects: Panini.Derivation.Agreement | Panini.Batch.B044 | report_inverse | A singular observation alone supplies the recency condition even across the two agreement genders.
theorem report_inverse (t : B044.Window) (known : Bool) (verb : String) (c : Case)
    {w : String} (hw : w ∈ unitWords schools.base c) :
    w ∈ report t known verb c ↔ t.last < 0 ∧ Restated t known verb := by
  have exclude : w ∉ manyWords schools.base c := fun h =>
    nomatch Agreement.fixed_case_number hw h
  rw [report_eq]
  by_cases hp : t.last < 0 <;> by_cases hs : Restated t known verb <;>
    simp [hp,hs,hw,exclude]

/-! ## Paired names and small creatures -/

def named (a b : B028.Member) (c : Case) : List String :=
  words (a.stem ++ b.stem.dropRight 1) c (B028.dvandva a b .oneEach)

def river (c : Case) :=
  named ⟨"gaṅgā",.river,.fem⟩ ⟨"śoṇa",.river,.masc⟩ c

def crafts (c : Case) :=
  words "rajakatantuvāy" c (B028.dvandva ⟨"rajaka",.historicalName,.masc⟩
    ⟨"tantuvāya",.historicalName,.masc⟩ .groups)

def insects (q : B028.Quantity) (c : Case) :=
  words "daṃśamaśak" c (B028.dvandva ⟨"daṃśa",.smallCreature,.masc⟩
    ⟨"maśaka",.smallCreature,.masc⟩ q)

-- coverage: 2.4.7 | river_and_lexicon | Gaṅgā and Śoṇa as river names of different genders are one unit here.
-- coverage: 2.4.10 | river_and_lexicon | Only the specific rajaka and tantuvāya word uses of the historical list are queried.
-- coverage: 2.4.17 | river_and_lexicon | Both collective readings inflect as neuter singular despite a masculine final member.
theorem river_and_lexicon (c : Case) :
    river c = unitWords "gaṅgāśoṇ" c ∧ crafts c = unitWords "rajakatantuvāy" c := by
  exact ⟨single _ _ B028.collective .neuter .sg rfl, single _ _ B028.collective .neuter .sg rfl⟩

-- connects: Panini.Batch.B028 | Panini.Grammar.Paradigm | insect_forms | Two individual creatures, populations and explicitly quantified readings lead to three different columns.
-- coverage: 2.4.8 | insect_forms | The collective of daṃśa and maśaka requires populations in this reading of the vārttika.
theorem insect_forms (c : Case) :
    insects .oneEach c = twoWords "daṃśamaśak" c ∧
    insects .groups c = unitWords "daṃśamaśak" c ∧
    insects .exactlyTen c = manyWords "daṃśamaśak" c ∧
    insects .aboutTen c = unitWords "daṃśamaśak" c ++ manyWords "daṃśamaśak" c := by
  exact ⟨single _ _ ⟨.dual,.masc⟩ .masc .du rfl,
    single _ _ B028.collective .neuter .sg rfl, single _ _ ⟨.plural,.masc⟩ .masc .pl rfl,
    both _ _ ⟨.plural,.masc⟩ .pl rfl⟩

/-! ## Which ordering errors survive inflection?

As in Scheduler, the population procedure assumes two compatible lexical
uses from one domain. Here the final member is masculine, and the supplied
full compound has an ordinary short-a paradigm. The comparison procedure
uses rule number alone. The reference calculation respects lexical priority
and then explicit numerical qualification.
-/

def population (policy : Scheduler.Policy) (k : Scheduler.Population)
    (x y base : String) (q : Scheduler.Count) (avang : Bool) (c : Case) : List String :=
  words base c (Scheduler.groupAgreement policy k x y .masc q avang)

private theorem scheduled (e l : Bool) :
    (Scheduler.resolve .later (Scheduler.groupOffers e l .groups)).map
      (B028.agreement .groups .masc) = [B028.collective,⟨.plural,.masc⟩] ∧
    (Scheduler.resolve .strengthThenLater (Scheduler.groupOffers e l .groups)).map
      (B028.agreement .groups .masc) = if e || l then [B028.collective]
        else [B028.collective,⟨.plural,.masc⟩] := by
  cases e <;> cases l <;> decide

-- connects: Panini.Grammar.Scheduler | Panini.Derivation.Agreement | excess_iff | An error in choosing the winning proposal contributes a genuinely different word at every case, including the two ablative spellings.
-- coverage: 2.4.9 | excess_iff | The enemy pairs require a collective even though the general animal or bird proposal permits a plural.
-- coverage: 2.4.11 | excess_iff | The recited livestock pairs exclude the competing plural before any numerical override.
-- coverage: 2.4.12 | excess_iff | In these populations the two proposals of the optional rule both survive when no lexical or numerical restriction intervenes.
theorem excess_iff (k : Scheduler.Population) (x y base : String)
    (q : Scheduler.Count) (avang : Bool) (c : Case) :
    (∃ w ∈ population .later k x y base q avang c,
      w ∉ population .strengthThenLater k x y base q avang c) ↔
      q = .groups ∧ (B028.enemies x y || k.listed x y avang) = true := by
  constructor
  · rintro ⟨w,hw,no⟩
    apply (Scheduler.later_failure_iff k x y .masc .masc q avang).mp
    rw [← Scheduler.group_agreement]
    intro eq
    unfold population at hw no
    rw [eq] at hw
    exact no hw
  · rintro ⟨rfl,h⟩
    have hp := scheduled (B028.enemies x y) (k.listed x y avang)
    unfold population Scheduler.groupAgreement
    simp only [Scheduler.Count.quantity]
    rw [hp.1, hp.2, if_pos h, both _ _ _ .pl rfl, single _ _ _ .neuter .sg rfl]
    have hw := Paradigm.form_mem base .masc c .pl
    exact ⟨_, List.mem_append_right _ hw, fun bad => nomatch Agreement.fixed_case_number bad hw⟩

theorem hostility (c : Case) :
    population .strengthThenLater .livestock "aśva" "mahiṣa" "aśvamahiṣ" .groups false c =
      unitWords "aśvamahiṣ" c ∧
    population .strengthThenLater .birds "kāka" "ulūka" "kākolūk" .groups false c =
      unitWords "kākolūk" c ∧
    population .strengthThenLater .livestock "go" "mahiṣa" "gomahiṣ" .groups false c =
      unitWords "gomahiṣ" c ++ manyWords "gomahiṣ" c := by
  exact ⟨single _ _ B028.collective .neuter .sg rfl, single _ _ B028.collective .neuter .sg rfl,
    both _ _ ⟨.plural,.masc⟩ .pl rfl⟩


/-! ## Go and aśva

The lexical test is on the junction actually generated. In these unspaced
spellings go 'śva is written gośva. Both non-avaṅ junctions follow the
general livestock option. Applying it also to hiatus and extending the
numeral contrast to all three junctions are predictions of this fragment,
without claiming attestation of every combination.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.123.htm
-/

private def onJunction (q : B028.Quantity) (c : Case) (stem : B129.Form) : List String :=
  words ((String.mk stem).dropRight 1) c
    (B028.dvandva ⟨"go",.domesticAnimal,.fem⟩ ⟨"aśva",.domesticAnimal,.masc⟩ q
      (stem == B129.withAvang .a ['ś','v','a']))

def horses (q : B028.Quantity) (c : Case) : List String :=
  (B129.goForms .speech .a ['ś','v','a']).flatMap (onJunction q c)

def ordinaryHorse (b : String) (q : B028.Quantity) (c : Case) :=
  match q with
  | .oneEach => unitWords b c ++ twoWords b c
  | .exactlyTen => manyWords b c
  | _ => unitWords b c ++ manyWords b c

def listedHorse (q : B028.Quantity) (c : Case) :=
  match q with
  | .oneEach | .groups => unitWords "gavāśv" c
  | _ => ordinaryHorse "gavāśv" q c

-- connects: Panini.Batch.B129 | Panini.Batch.B028 | horses_eq | Only the avaṅ branch of the same go and aśva junction activates the fixed livestock pair.
-- coverage: 2.4.11 | horses_eq | The recited gavāśva form excludes the unquantified coordinate reading allowed for go 'śva.
-- coverage: 2.4.12 | horses_eq | The unlisted domestic animal pair permits either a collective or coordinate inflection.
-- coverage: 6.1.122 | horses_eq | The hiatus alternative for go before a is retained through agreement and inflection.
-- coverage: 6.1.123 | horses_eq | The avaṅ outcome coexists with the ordinary go junction before aśva, feeding a different lexical test.
theorem horses_eq (q : B028.Quantity) (c : Case) :
    horses q c = ordinaryHorse "goaśv" q c ++ ordinaryHorse "gośv" q c ++ listedHorse q c := by
  have ordinary (b : String) (sp : B129.Form)
      (hb : (String.mk sp).dropRight 1 = b) (ha : (sp == B129.withAvang .a ['ś','v','a']) = false) :
      onJunction q c sp = ordinaryHorse b q c := by
    rw [onJunction,hb,ha]
    cases q
    · exact both _ _ ⟨.dual,.masc⟩ .du rfl
    · exact both _ _ ⟨.plural,.masc⟩ .pl rfl
    · exact single _ _ ⟨.plural,.masc⟩ .masc .pl rfl
    · exact both _ _ ⟨.plural,.masc⟩ .pl rfl
  have fixed : onJunction q c ['g','a','v','ā','ś','v','a'] = listedHorse q c := by
    cases q
    · exact single _ _ B028.collective .neuter .sg rfl
    · exact single _ _ B028.collective .neuter .sg rfl
    · exact single _ _ ⟨.plural,.masc⟩ .masc .pl rfl
    · exact both _ _ ⟨.plural,.masc⟩ .pl rfl
  rw [horses,B129.go_before_a]
  change onJunction q c ['g','o','a','ś','v','a'] ++ (onJunction q c ['g','o','ś','v','a'] ++
    (onJunction q c ['g','a','v','ā','ś','v','a'] ++ [])) = _
  rw [ordinary "goaśv" _ rfl rfl, ordinary "gośv" _ rfl rfl, fixed,
    List.append_nil, List.append_assoc]


private theorem second {base w : String} {a b : Char} {xs : List Char}
    {g : Paradigm.Gender} {c : Case} {n : Count} (hb : base.data = a :: b :: xs)
    (hw : w ∈ Paradigm.forms base g c n) : w.data[1]? = some b := by
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
  rw [String.data_append, hb]
  rfl

private theorem startsGo {base w : String} {xs : List Char}
    {q : B028.Quantity} {c : Case} (hb : base.data = 'g' :: 'o' :: xs)
    (hw : w ∈ ordinaryHorse base q c) : w.data[1]? = some 'o' := by
  cases q <;> simp only [ordinaryHorse,List.mem_append] at hw <;>
    first | exact second hb hw | exact hw.elim (second hb) (second hb)

-- connects: Panini.Grammar.Paradigm | Panini.Derivation.Agreement | avang_inverse | A gavāśva spelling determines just which quantity readings survive the lexical and numerical tests.
theorem avang_inverse {w : String} (q : B028.Quantity) (c : Case) (n : Count)
    (hw : w ∈ Paradigm.forms "gavāśv" (if n = .sg then .neuter else .masc) c n) :
    w ∈ horses q c ↔
      (n = .sg ∧ q ≠ .exactlyTen) ∨ (n = .pl ∧ (q = .exactlyTen ∨ q = .aboutTen)) := by
  have ha : w.data[1]? = some 'a' := second (a := 'g') (xs := ['v','ā','ś','v']) rfl hw
  have ho : w.data[1]? ≠ some 'o' := by rw [ha]; decide
  have h₁ : w ∉ ordinaryHorse "goaśv" q c :=
    fun h => ho (startsGo (xs := ['a','ś','v']) rfl h)
  have h₂ : w ∉ ordinaryHorse "gośv" q c :=
    fun h => ho (startsGo (xs := ['ś','v']) rfl h)
  have hs : w ∈ unitWords "gavāśv" c ↔ n = .sg := by
    exact ⟨fun h => Agreement.fixed_case_number hw h, by rintro rfl; exact hw⟩
  have hp : w ∈ manyWords "gavāśv" c ↔ n = .pl := by
    exact ⟨fun h => Agreement.fixed_case_number hw h, by rintro rfl; exact hw⟩
  simp only [horses_eq, List.mem_append, h₁, h₂, false_or]
  cases q <;> simp [listedHorse,ordinaryHorse,hs,hp]


/-! ## Surface checks -/

example : fleet .two 6 .nom = ["dvināvāni"] ∧ fleet .three 6 .nom = ["trināve"] ∧
    fleet .three 5 .nom = [] ∧ fleet .two 0 .nom = [] := by decide

example : drummers.forms {} .aboutTen .nom =
    ["mārdaṅgikapāṇavikam","mārdaṅgikapāṇavikāḥ"] ∧
    cavalry.forms {} .oneEach .nom = ["rathikāśvārohau"] := by decide

example : fruit.forms {kinds := false} .groups .nom = ["badarāmalakāni"] ∧
    fruit.forms {kinds := true} .groups .nom = ["badarāmalakam"] ∧
    neuterRites.forms {} .oneEach .nom = ["rājasūyavājapeye"] := by decide

example : report ⟨-7,-1,-4,by decide,by decide⟩ true "iṇ" .nom = ["kaṭhakālāpam"] ∧
    report ⟨-7,-1,-4,by decide,by decide⟩ false "iṇ" .nom = ["kaṭhakālāpāḥ"] ∧
    report ⟨-7,-5,-4,by decide,by decide⟩ true "iṇ" .nom = ["kaṭhakālāpāḥ"] ∧
    report ⟨-7,0,-4,by decide,by decide⟩ true "iṇ" .nom = [] := by decide

example : river .nom = ["gaṅgāśoṇam"] ∧ crafts .nom = ["rajakatantuvāyam"] ∧
    insects .groups .nom = ["daṃśamaśakam"] ∧
    insects .oneEach .nom = ["daṃśamaśakau"] := by decide

example : population .strengthThenLater .birds "kāka" "ulūka" "kākolūk" .groups false .nom =
    ["kākolūkam"] ∧
    population .later .birds "kāka" "ulūka" "kākolūk" .groups false .nom =
      ["kākolūkam","kākolūkāḥ"] := by decide

example : horses .oneEach .nom = ["goaśvam","goaśvau","gośvam","gośvau","gavāśvam"] ∧
    horses .exactlyTen .nom = ["goaśvāḥ","gośvāḥ","gavāśvāḥ"] := by decide

end Panini.Derivation.Aggregation
