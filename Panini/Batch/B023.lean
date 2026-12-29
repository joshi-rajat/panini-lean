import Std

/-!
# Compound licensing and pair order, Aṣṭādhyāyī 2.2.18–37

The inputs are analyses of a vigraha. Lexical senses, semantic dependencies,
nominal status and morphological derivations are supplied. The outputs are
licenses **by these rules** and orders of underlying members before sound
changes, case deletion or inflection. No license here says nothing about
other derivations. An optional license permits leaving the phrase separate.

* Text and numbering follow ashtadhyayi-com/data, commit
  1ad4bfdf66bf73763e4be689d37382e46288bfe4, sutraani/data.txt.
* For the scope of tṛtīyāprabhṛtīni and the two kinds of optionality see
  Kāśikā and Bālamanoramā at https://sanskritdictionary.com/panini/2-2-21 .
* For examples and the division into subrules see
  [Aṣṭādhyāyī, chapter two](https://www.sarvamangala.ch/data/A%E1%B9%A3%E1%B9%AD%C4%81dhy%C4%81y%C4%AB%20Chapter%20Two%20-%20Complete.pdf)
  under 2.2.18–37. Further references accompany the relevant definitions.
-/

namespace Panini.Batch.B023

inductive Kind where
  | tatpurusa | bahuvrihi | dvandva
  deriving DecidableEq, Repr

inductive Force where
  | required | optional
  deriving DecidableEq, Repr

inductive ParticleUse where
  | connected | karmapravacaniya | unconnected
  deriving DecidableEq

/-- Pejorative ku, ūrī as gati and a small selection from the pra group.
The connected reading presupposes an appropriate following member. -/
def particles : List String := ["ku", "ūrī", "pra", "upa", "anu", "prati"]

inductive Ending where
  | namul | ktva | tumun
  deriving DecidableEq

/-- The indeclinable analysis records the number n in 3.4.n, the distinct
endings jointly prescribed there for this upapada, and the selected ending.
E.g. 3.4.47 has only ṇamul, while 3.4.59 permits both ktvā and ṇamul.
The range test does not itself grant an ending. -/
inductive Head where
  | finite
  | declinableKrt
  | indecl (n : Nat) (available : List Ending) (chosen : Ending)

def upapadaForce : Head → Option Force
  | .finite => none
  | .declinableKrt => some .required
  | .indecl n xs e =>
    if e ∉ xs then none
    else if 47 ≤ n ∧ n ≤ 64 ∧ (e = .namul ∨ e = .ktva) then some .optional
    else if xs = [.namul] then some .required
    else none

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq

inductive Vacana where
  | one | two | many
  deriving DecidableEq

/-- Restricted to ordinary paradigms with identity of form tested by
identity of stem, case and number. Syncretism is outside this test. -/
structure Nominal where
  stem : String
  form : Vibhakti
  number : Vacana
  deriving DecidableEq

inductive Role where
  | agent | patient | recipient
  deriving DecidableEq

structure Link where
  event : Nat
  role : Role
  deriving DecidableEq

inductive Cardinal where
  | north | east | south | west
  deriving DecidableEq

/-- Coordinates are eastward and northward respectively. -/
def unit : Cardinal → Int × Int
  | .north => (0, 1)
  | .east => (1, 0)
  | .south => (0, -1)
  | .west => (-1, 0)

def bisector (a b : Cardinal) : Int × Int :=
  ((unit a).1 + (unit b).1, (unit a).2 + (unit b).2)

/-- Finite numeral vocabulary for 2.2.25, including the indeclinable upa.
Compare [Vasu on 2.2.25](https://brijs.github.io/ashtadhyayi-explorer/sutra/2.2.25/). -/
def numerals : List String := ["dvi", "tri", "catur", "daśa", "viṃśati"]
def quantifiers : List String := ["upa", "āsanna", "adūra", "adhika"] ++ numerals

/-- Four senses of ca, following [Vasu on 2.2.29](https://brijs.github.io/ashtadhyayi-explorer/sutra/2.2.29/).
Merely sharing a predicate and adding a subsidiary instruction are separate
from conjoining the referents as individuals or as a group. -/
inductive Ca where
  | samuccaya | anvacaya | itaretara | samahara
  deriving DecidableEq

inductive Request where
  | particle (p : String) (usage : ParticleUse)
  | upapada (head : Head)
  | description (referents : List Nat) (target : Nat) (relation : Vibhakti)
  | estimate (modifier numeral : String) (denotesObjects : Bool)
  | between (a b : Cardinal) (target : Int × Int)
  | reciprocal (a b : Nominal)
  | companion (particle : String) (form : Vibhakti) (principal other : Link)
  | coordination (xs : List String) (sense : Ca)

def license : Request → Option Force
  | .particle p u =>
    if u = .connected ∧ p ∈ particles then some .required else none
  | .upapada h => upapadaForce h
  | .description xs t r =>
    if 2 ≤ xs.length ∧ t ∉ xs ∧ r ≠ .nom then some .optional else none
  | .estimate x y objects =>
    if objects ∧ x ∈ quantifiers ∧ y ∈ numerals then some .optional else none
  | .between a b t =>
    let v := bisector a b
    if v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ t = v then some .optional else none
  | .reciprocal x y =>
    if x = y ∧ (x.form = .loc ∨ x.form = .ins) then some .optional else none
  | .companion p v l r =>
    if p = "saha" ∧ v = .ins ∧ l = r then some .optional else none
  | .coordination xs c =>
    if 2 ≤ xs.length ∧ (c = .itaretara ∨ c = .samahara) then some .optional else none

/-- In this fragment the earlier avyayībhāva section is already excluded.
The tatpuruṣa section and the explicit dvandva designation have their own
names. The remaining *licensed* cases receive the residual name. -/
def separatelyNamed : Request → Option Kind
  | .particle .. | .upapada .. => some .tatpurusa
  | .coordination .. => some .dvandva
  | _ => none

def analyze (r : Request) : Option (Kind × Force) :=
  (license r).map fun f => ((separatelyNamed r).getD .bahuvrihi, f)

-- coverage: 2.2.18 | particle_condition | Connected ku, gati ūrī and four pra-group particles require a tatpuruṣa in the sampled vocabulary.
theorem particle_condition (p : String) (u : ParticleUse) :
    analyze (.particle p u) = some (.tatpurusa, .required) ↔
      u = .connected ∧ p ∈ particles := by
  simp [analyze, license, separatelyNamed, apply_ite Option.map]

example : analyze (.particle "ku" .connected) = some (.tatpurusa, .required) ∧
    analyze (.particle "ūrī" .connected) = some (.tatpurusa, .required) ∧
    analyze (.particle "prati" .karmapravacaniya) = none := by decide

theorem upapada_boundary :
    analyze (.upapada .declinableKrt) = some (.tatpurusa, .required) ∧
    analyze (.upapada .finite) = none := by decide

-- coverage: 2.2.20 | exclusive_namul | Outside the 3.4.47–64 range only an exclusively prescribed ṇamul forces this indeclinable compound.
theorem exclusive_namul (n : Nat) (xs : List Ending) (e : Ending)
    (outside : n < 47 ∨ 64 < n) :
    analyze (.upapada (.indecl n xs e)) = some (.tatpurusa, .required) ↔
      xs = [.namul] ∧ e = .namul := by
  have no : ¬(47 ≤ n ∧ n ≤ 64 ∧ (e = .namul ∨ e = .ktva)) := by omega
  by_cases hs : xs = [.namul]
  · subst xs
    cases e <;> simp_all [analyze, license, upapadaForce, separatelyNamed]
  · by_cases he : e ∈ xs <;>
      simp [analyze, license, upapadaForce, separatelyNamed, no, he, hs]

-- coverage: 2.2.19 | compulsory_upapada | Characterizes all compulsory upapada compounds among finite, declinable kṛt and sampled indeclinable heads after the restrictions of 2.2.20–22.
theorem compulsory_upapada (h : Head) :
    analyze (.upapada h) = some (.tatpurusa, .required) ↔
      h = .declinableKrt ∨
      ∃ n, h = .indecl n [.namul] .namul ∧ (n < 47 ∨ 64 < n) := by
  cases h with
  | finite => simp [upapada_boundary.2]
  | declinableKrt => simp [upapada_boundary.1]
  | indecl n xs e =>
    by_cases outside : n < 47 ∨ 64 < n
    · rw [exclusive_namul n xs e outside]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact Or.inr ⟨n, rfl, outside⟩
      · rintro (impossible | ⟨m, eq, _⟩)
        · cases impossible
        · cases eq
          exact ⟨rfl, rfl⟩
    · have lo : 47 ≤ n := by omega
      have hi : n ≤ 64 := by omega
      constructor
      · intro licensed
        by_cases used : e ∈ xs
        · by_cases sole : xs = [.namul]
          · subst xs
            simp at used
            subst e
            simp [analyze, license, upapadaForce, lo, hi] at licensed
          · cases e <;> simp [analyze, license, upapadaForce, used, sole, lo, hi] at licensed
        · simp [analyze, license, upapadaForce, used] at licensed
      · rintro (impossible | ⟨m, eq, out⟩)
        · cases impossible
        · cases eq
          exact (outside out).elim

-- coverage: 2.2.21 | optional_namul | A licensed ṇamul in 3.4.47–64 is optional even if prescribed jointly with another suffix.
theorem optional_namul (n : Nat) (xs : List Ending) (lo : 47 ≤ n) (hi : n ≤ 64)
    (ok : Ending.namul ∈ xs) :
    analyze (.upapada (.indecl n xs .namul)) = some (.tatpurusa, .optional) := by
  simp [analyze, license, upapadaForce, separatelyNamed, ok, lo, hi]

-- coverage: 2.2.22 | optional_ktva | For ktvā both the tṛtīyāprabhṛti range and the actual prescription are necessary and sufficient here.
theorem optional_ktva (n : Nat) (xs : List Ending) :
    analyze (.upapada (.indecl n xs .ktva)) = some (.tatpurusa, .optional) ↔
      Ending.ktva ∈ xs ∧ 47 ≤ n ∧ n ≤ 64 := by
  by_cases he : Ending.ktva ∈ xs
  · have hs : xs ≠ [.namul] := by
      intro h
      simp [h] at he
    by_cases h : 47 ≤ n ∧ n ≤ 64 <;>
      simp [analyze, license, upapadaForce, separatelyNamed, he, hs, h]
  · simp [analyze, license, upapadaForce, he]

/-- svādu, mūlaka and uccais illustrate three different prescriptions.
The earlier ktvā of 3.4.18 and the tumun of 3.4.66 do not participate. -/
example :
    analyze (.upapada (.indecl 26 [.namul] .namul)) = some (.tatpurusa, .required) ∧
    analyze (.upapada (.indecl 47 [.namul] .namul)) = some (.tatpurusa, .optional) ∧
    analyze (.upapada (.indecl 47 [.namul] .ktva)) = none ∧
    analyze (.upapada (.indecl 59 [.ktva, .namul] .ktva)) = some (.tatpurusa, .optional) ∧
    analyze (.upapada (.indecl 59 [.ktva, .namul] .namul)) = some (.tatpurusa, .optional) ∧
    analyze (.upapada (.indecl 18 [.ktva] .ktva)) = none ∧
    analyze (.upapada (.indecl 66 [.tumun] .tumun)) = none := by decide

/-!
### Residual designation and coordination

Compare [Learn Sanskrit on bahuvrīhi](https://www.learnsanskrit.org/vyakarana/samasa/bahuvrihi/)
and [Kāśikā on 2.2.24](https://sanskritdictionary.com/panini/2-2-24).
The general description reading uses identifiers for the members' denotations
and the external referent. The relation is the external case relation in
the paraphrase. It is independent of the case a member bears internally.
The special readings below have their own input shapes and tests.
-/

-- coverage: 2.2.23 | residual_designation | Over all eight frames only licensed compounds outside the two separately named sections get bahuvrīhi.
theorem residual_designation (r : Request) (f : Force) :
    analyze r = some (.bahuvrihi, f) ↔
      license r = some f ∧ separatelyNamed r = none := by
  cases h : license r <;> cases r <;> simp [analyze, separatelyNamed, h]

-- coverage: 2.2.24 | external_description | At least two nominal members, a distinct referent and a non-nominative paraphrase relation in the general reading.
theorem external_description (xs : List Nat) (t : Nat) (v : Vibhakti) :
    analyze (.description xs t v) = some (.bahuvrihi, .optional) ↔
      2 ≤ xs.length ∧ t ∉ xs ∧ v ≠ .nom := by
  rw [residual_designation]
  simp [license, separatelyNamed]

example :
    analyze (.description [1, 2] 3 .gen) = some (.bahuvrihi, .optional) ∧
    analyze (.description [1, 2] 2 .gen) = none ∧
    analyze (.description [1] 3 .gen) = none ∧
    analyze (.description [1, 2] 3 .nom) = none := by decide

-- coverage: 2.2.25 | counted_objects | The object reading and a second numeral are mandatory with upa, three adjectives or a first numeral in the lexicon.
theorem counted_objects (x y : String) (objects : Bool) :
    analyze (.estimate x y objects) = some (.bahuvrihi, .optional) ↔
      objects = true ∧ (x ∈ ["upa", "āsanna", "adūra", "adhika"] ∨ x ∈ numerals) ∧
        y ∈ numerals := by
  rw [residual_designation]
  simp [license, separatelyNamed, quantifiers, or_assoc]

example :
    analyze (.estimate "upa" "daśa" true) = some (.bahuvrihi, .optional) ∧
    analyze (.estimate "dvi" "tri" true) = some (.bahuvrihi, .optional) ∧
    analyze (.estimate "adhika" "viṃśati" false) = none ∧
    analyze (.estimate "dvi" "brāhmaṇa" true) = none := by decide

def vertical : Cardinal → Bool
  | .north | .south => true
  | .east | .west => false

-- coverage: 2.2.26 | intermediate_direction | Among cardinal pairs the vector test accepts exactly perpendicular directions with their correct intercardinal target.
theorem intermediate_direction (a b : Cardinal) (t : Int × Int) :
    analyze (.between a b t) = some (.bahuvrihi, .optional) ↔
      vertical a ≠ vertical b ∧ t = bisector a b := by
  rw [residual_designation]
  cases a <;> cases b <;> simp [license, separatelyNamed, vertical, bisector, unit]

example :
    analyze (.between .south .east (1, -1)) = some (.bahuvrihi, .optional) ∧
    analyze (.between .south .east (1, 1)) = none ∧
    analyze (.between .south .north (0, 0)) = none := by decide

-- coverage: 2.2.27 | reciprocal_forms | A reciprocal action uses matching stems and numbers with two locatives or two instrumentals.
theorem reciprocal_forms (x y : String) (v w : Vibhakti) (m n : Vacana) :
    analyze (.reciprocal ⟨x,v,m⟩ ⟨y,w,n⟩) = some (.bahuvrihi, .optional) ↔
      (x = y ∧ v = w ∧ m = n) ∧ (v = .loc ∨ v = .ins) := by
  rw [residual_designation]
  cases v <;> simp [license, separatelyNamed, and_assoc]

example :
    analyze (.reciprocal ⟨"keśa",.loc,.many⟩ ⟨"keśa",.loc,.many⟩) =
      some (.bahuvrihi, .optional) ∧
    analyze (.reciprocal ⟨"daṇḍa",.ins,.one⟩ ⟨"daṇḍa",.ins,.one⟩) =
      some (.bahuvrihi, .optional) ∧
    analyze (.reciprocal ⟨"keśa",.loc,.many⟩ ⟨"keśa",.ins,.many⟩) = none ∧
    analyze (.reciprocal ⟨"keśa",.loc,.many⟩ ⟨"keśa",.loc,.one⟩) = none := by decide

-- coverage: 2.2.28 | same_participation | Saha requires an instrumental companion with the same role in the same event.
theorem same_participation (p : String) (v : Vibhakti) (a b : Nat) (x y : Role) :
    analyze (.companion p v ⟨a,x⟩ ⟨b,y⟩) = some (.bahuvrihi, .optional) ↔
      p = "saha" ∧ v = .ins ∧ a = b ∧ x = y := by
  rw [residual_designation]
  simp [license, separatelyNamed]

example :
    analyze (.companion "saha" .ins ⟨1,.agent⟩ ⟨1,.agent⟩) = some (.bahuvrihi, .optional) ∧
    analyze (.companion "saha" .ins ⟨1,.agent⟩ ⟨2,.agent⟩) = none ∧
    analyze (.companion "saha" .ins ⟨1,.agent⟩ ⟨1,.patient⟩) = none := by decide

-- coverage: 2.2.29 | conjunctive_readings | Two or more subantas can form a dvandva on the mutual or aggregate reading of ca.
theorem conjunctive_readings (xs : List String) (c : Ca) :
    analyze (.coordination xs c) = some (.dvandva, .optional) ↔
      2 ≤ xs.length ∧ (c = .itaretara ∨ c = .samahara) := by
  cases c <;> simp [analyze, license, separatelyNamed, apply_ite Option.map]

example :
    analyze (.coordination ["dhava", "khadira", "palāśa"] .itaretara) =
      some (.dvandva, .optional) ∧
    analyze (.coordination ["pāṇi", "pāda"] .samahara) = some (.dvandva, .optional) ∧
    analyze (.coordination ["īśvara", "guru"] .samuccaya) = none ∧
    analyze (.coordination ["dhava"] .itaretara) = none := by decide

/-!
### Member order before sandhi

See [Siddhāntakaumudī 902–905](https://www.premabase.com/siddhanta-kaumudi/p20/textbook/index.html).
Only the dantānāṃ rājā entry of the open rājadantādi group is in the
dependent-pair vocabulary. An input pair may be presented in either order.
We take the upasarjana analysis from earlier rules as input.
-/

abbrev Pair := String × String

inductive Side where
  | left | right

def dependentOrder (x y : String) (sub : Side) : Pair :=
  let p := match sub with
    | .left => (x, y)
    | .right => (y, x)
  if p = ("danta", "rājan") then (p.2, p.1) else p

-- coverage: 2.2.30 | subordinate_first | A unique subordinate precedes its head from either input order outside the sampled exception.
theorem subordinate_first (sub head : String) (ordinary : (sub, head) ≠ ("danta", "rājan")) :
    dependentOrder sub head .left = (sub, head) ∧
    dependentOrder head sub .right = (sub, head) := by
  simp only [dependentOrder, if_neg ordinary, and_self]

-- coverage: 2.2.31 | rajadanta_reversal | Exactly the danta subordinate of rājan reverses under this single-entry exception table.
theorem rajadanta_reversal (s h : String) (distinct : s ≠ h) :
    dependentOrder s h .left = (h, s) ↔ s = "danta" ∧ h = "rājan" := by
  by_cases e : (s,h) = ("danta", "rājan")
  · simp only [Prod.mk.injEq] at e
    simp [dependentOrder, e]
  · simp only [dependentOrder, if_neg e, Prod.mk.injEq] at *
    simp [distinct, e]

example :
    dependentOrder "śrita" "kṛṣṇa" .right = ("kṛṣṇa", "śrita") ∧
    dependentOrder "rājan" "danta" .right = ("rājan", "danta") ∧
    dependentOrder "danta" "puruṣa" .left = ("danta", "puruṣa") := by decide

/-!
For binary dvandvas the input is a normalized IAST stem. The vowels ai and
au occupy two characters but count once. The ghi test is for ordinary stems
in the domain of 1.4.7, excluding nadī readings and special lexical cases
such as sakhi and pati. The fragment applies the later test first in a
conflict (2.2.34, 33, 32). It excludes fixed pairs and competing vārttikas
on precedence by chronology, honor, lightness and the like. Both orders
in the output mean that these tests leave the two stems tied.
-/

def vowel (c : Char) : Bool := "aāiīuūṛṝḷḹeo".toList.contains c

def countAc : List Char → Nat
  | [] => 0
  | 'a' :: 'i' :: cs | 'a' :: 'u' :: cs => countAc cs + 1
  | c :: cs => countAc cs + if vowel c then 1 else 0

def ac (s : String) := countAc s.toList

def ghi (s : String) : Bool :=
  match s.toList.getLast? with
  | some 'i' | some 'u' => true
  | _ => false

def ajadiAdanta (s : String) : Bool :=
  match s.toList.head?, s.toList.getLast? with
  | some first, some 'a' => vowel first
  | _, _ => false

def precedence (s : String) : Nat :=
  if ajadiAdanta s then 2 else if ghi s then 1 else 0

def canLead (x y : String) : Bool :=
  decide (ac x < ac y ∨ (ac x = ac y ∧ precedence y ≤ precedence x))

def alternatives (x y : String) : List Pair :=
  (if canLead x y then [(x,y)] else []) ++
  (if canLead y x then [(y,x)] else [])

def dvandvaOrders (c : Ca) (x y : String) : List Pair :=
  match analyze (.coordination [x,y] c) with
  | some (.dvandva, _) => alternatives x y
  | _ => []

theorem orders_of_coordination (c : Ca) (x y : String) (ok : c = .itaretara ∨ c = .samahara) :
    dvandvaOrders c x y = alternatives x y := by
  rcases ok with rfl | rfl <;> rfl

/-- All licensed pairs have at least one permissible order. A tie also
retains both orderings when the input is read from the other end. -/
theorem binary_orders_exist (c : Ca) (x y : String) :
    dvandvaOrders c x y ≠ [] ↔ c = .itaretara ∨ c = .samahara := by
  have h : alternatives x y ≠ [] := by
    unfold alternatives canLead
    split
    · simp
    · split
      · simp
      · simp only [decide_eq_true_eq] at *
        omega
  cases c
  · exact iff_of_false (fun h' => h' rfl) (by decide)
  · exact iff_of_false (fun h' => h' rfl) (by decide)
  · exact iff_of_true h (by decide)
  · exact iff_of_true h (by decide)

-- coverage: 2.2.32 | ghi_first | At equal vowel count a regular short i or u stem precedes a non-ghi stem with no 2.2.33 claim.
theorem ghi_first (c : Ca) (x y : String) (ok : c = .itaretara ∨ c = .samahara)
    (same : ac x = ac y) (gx : ghi x = true) (gy : ghi y = false)
    (ay : ajadiAdanta y = false) :
    dvandvaOrders c x y = [(x,y)] ∧ dvandvaOrders c y x = [(x,y)] := by
  rw [orders_of_coordination c x y ok, orders_of_coordination c y x ok]
  cases ax : ajadiAdanta x <;>
    simp [alternatives, canLead, precedence, same, gx, gy, ax, ay]

-- coverage: 2.2.33 | vowel_initial_a_final | Equal-count stems prefer the sole vowel-initial short-a-final member even against a ghi competitor.
theorem vowel_initial_a_final (c : Ca) (x y : String) (ok : c = .itaretara ∨ c = .samahara)
    (same : ac x = ac y) (ax : ajadiAdanta x = true) (ay : ajadiAdanta y = false) :
    dvandvaOrders c x y = [(x,y)] ∧ dvandvaOrders c y x = [(x,y)] := by
  rw [orders_of_coordination c x y ok, orders_of_coordination c y x ok]
  cases gy : ghi y <;> simp [alternatives, canLead, precedence, same, gy, ax, ay]

-- coverage: 2.2.34 | fewer_vowels_first | A strict difference in phonemic vowel count determines both presentations of an ordinary binary dvandva.
theorem fewer_vowels_first (c : Ca) (x y : String) (ok : c = .itaretara ∨ c = .samahara)
    (shorter : ac x < ac y) :
    dvandvaOrders c x y = [(x,y)] ∧ dvandvaOrders c y x = [(x,y)] := by
  rw [orders_of_coordination c x y ok, orders_of_coordination c y x ok]
  simp [alternatives, canLead, shorter]
  omega

theorem tied_orders (x y : String) (same : ac x = ac y) (tie : precedence x = precedence y) :
    alternatives x y = [(x,y), (y,x)] := by
  simp [alternatives, canLead, same, tie]

example :
    ac "gaura" = 2 ∧ ac "śaila" = 2 ∧ ac "kṛṣṇa" = 2 ∧
    ghi "nadī" = false ∧ ajadiAdanta "umā" = false ∧
    dvandvaOrders .itaretara "hara" "hari" = [("hari","hara")] ∧
    dvandvaOrders .itaretara "agni" "indra" = [("indra","agni")] ∧
    dvandvaOrders .itaretara "nyagrodha" "plakṣa" = [("plakṣa","nyagrodha")] ∧
    dvandvaOrders .samuccaya "agni" "indra" = [] := by decide

/-!
### Order within an externally referring compound

The niṣṭhā category is recognized from its derivational suffixes (1.1.26).
We handle ordinary pairs in which just one member bears a first-position
feature, plus the āhitāgni example of the optional group. No order is
reported for unresolved competing claims or an unmarked pair. The input
domain excludes other gaṇa entries and supplementary exceptions such as
temporal words with kta. Locative case is an internal property of one
member, independent of the external relation in 2.2.24.
-/

inductive Krt where
  | kta | ktavatu | other
  deriving DecidableEq

structure Part where
  stem : String
  form : Vibhakti := .nom
  qualifier : Bool := false
  suffix : Krt := .other

def nistha : Krt → Bool
  | .kta | .ktavatu => true
  | .other => false

def firstFeature (x : Part) : Bool :=
  decide (x.form = .loc) || x.qualifier || nistha x.suffix

def firePair (x y : Part) : Bool :=
  x.suffix == .kta && x.stem == "āhita" && y.stem == "agni" && y.suffix == .other

def bahuvrihiOrders (x y : Part) : List Pair :=
  if firePair x y || firePair y x then [(x.stem,y.stem), (y.stem,x.stem)]
  else match firstFeature x, firstFeature y with
    | true, false => [(x.stem,y.stem)]
    | false, true => [(y.stem,x.stem)]
    | _, _ => []

-- coverage: 2.2.35 | locative_or_qualifier | Against an unmarked member, either locative case or qualification alone suffices for first place in the non-participial pair.
theorem locative_or_qualifier (x y : String) (v : Vibhakti) (q : Bool) :
    let m : Part := { stem := x, form := v, qualifier := q }
    let n : Part := { stem := y }
    (bahuvrihiOrders m n = [(x,y)] ∧ bahuvrihiOrders n m = [(x,y)]) ↔
      v = .loc ∨ q = true := by
  cases v <;> cases q <;> simp [bahuvrihiOrders, firstFeature, firePair, nistha]

-- coverage: 2.2.36 | nistha_precedes | Either niṣṭhā suffix forces first place against a plain member outside the sampled optional pair.
theorem nistha_precedes (x y : String) (k : Krt) (hk : k = .kta ∨ k = .ktavatu)
    (ordinary : (x,y) ≠ ("āhita", "agni")) :
    let m : Part := { stem := x, suffix := k }
    let n : Part := { stem := y }
    bahuvrihiOrders m n = [(x,y)] ∧ bahuvrihiOrders n m = [(x,y)] := by
  have h : ¬ (x = "āhita" ∧ y = "agni") := by
    simpa only [Ne, Prod.mk.injEq] using ordinary
  rcases hk with rfl | rfl <;>
    simp [bahuvrihiOrders, firstFeature, firePair, nistha, h]

-- coverage: 2.2.37 | ahitagni_both_orders | In the kta and plain-member subdomain exactly āhita with agni yields two orders.
theorem ahitagni_both_orders (x y : String) :
    let m : Part := { stem := x, suffix := .kta }
    let n : Part := { stem := y }
    bahuvrihiOrders m n = [(x,y), (y,x)] ↔ x = "āhita" ∧ y = "agni" := by
  by_cases e : x = "āhita" <;> by_cases f : y = "agni" <;>
    simp [bahuvrihiOrders, firstFeature, firePair, nistha, e, f]

example :
    bahuvrihiOrders {stem := "agni"} {stem := "āhita", suffix := .kta} =
      [("agni","āhita"), ("āhita","agni")] ∧
    bahuvrihiOrders {stem := "ratha"} {stem := "ūḍha", suffix := .kta} =
      [("ūḍha","ratha")] ∧
    bahuvrihiOrders {stem := "ambara"} {stem := "pīta", qualifier := true} =
      [("pīta","ambara")] ∧
    bahuvrihiOrders {stem := "kāla"} {stem := "kaṇṭha", form := .loc} =
      [("kaṇṭha","kāla")] := by decide

/-- Compose the external-reference test with internal order. The underlying
members are paired with their referent identifiers. -/
def descriptionOrders (x y : Nat × Part) (t : Nat) (v : Vibhakti) : List Pair :=
  if analyze (.description [x.1,y.1] t v) = some (.bahuvrihi, .optional)
  then bahuvrihiOrders x.2 y.2 else []

theorem locative_external_boundary (i j t : Nat) (x y : String) (v : Vibhakti) :
    descriptionOrders (i, {stem := x}) (j, {stem := y, form := .loc}) t v = [(y,x)] ↔
      t ≠ i ∧ t ≠ j ∧ v ≠ .nom := by
  simp [descriptionOrders, external_description, bahuvrihiOrders, firstFeature,
    firePair, nistha, and_assoc]

end Panini.Batch.B023
