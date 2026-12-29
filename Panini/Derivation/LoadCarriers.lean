import Panini.Derivation.Relation
import Panini.Grammar.Paradigm
import Panini.Batch.B065
import Panini.Batch.B146

/-!
# From an analysed paraphrase to a nominative in 4.4.74–86

The support case belongs to the *base* in the paraphrase. A requested
masculine nominative describes the other participant. Thus the number
of oxen is independent of the number of ploughs. We assume a connected
paraphrase and a request for the derivative. No accent, free phrase,
external sandhi, or competition outside these readings is decided here.

Kāśikā and Nyāsa, with the alternative descriptions of janī at 82
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.77.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.78.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.84.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.86.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.87.htm

The extended reading adds precisely paramaratha (vārttika) and the
two directional compounds (yogavibhāga). Neither addition is treated
as a general license for arbitrary final members. The ordinary carrying
reading includes a non-technical escort. The name reading is specifically
the groom's friend escorting the bride. For piercing we classify an event
as incidental, actual bow use, or a human attack admitting a bow even
though one need not have been used. Incidental piercing is sampled by
the gravel and thorn examples. We include the immediately following
footprint reading as a test of whether a surface form identifies its
support. Other sources and senses are out of scope.
-/

namespace Panini.Derivation.LoadCarriers

open Batch

inductive Base where
  | stock (x : Relation.Item)
  | parama | uttara | daksina | avasatha | jani | pada | uru
  | dhana | gana | anna | vasa | footprint
  deriving DecidableEq, Repr

def slp : Base → String
  | .stock x => Relation.slp x
  | .parama => "paramaraTa"
  | .uttara => "uttaraDurA"
  | .daksina => "dakziRaDurA"
  | .avasatha => "AvasaTa"
  | .jani => "janI"
  | .pada => "pAda"
  | .uru => "Uru"
  | .dhana => "Dana"
  | .gana => "gaRa"
  | .anna => "anna"
  | .vasa => "vaSa"
  | .footprint => "pada"

/-- Add the two further SLP1 characters needed by this inventory. -/
def display (xs : List Char) : String :=
  Relation.iast (xs.map fun c => if c = 'U' then 'ū' else if c = 'z' then 'ṣ' else c)

def word (b : Base) : String := display (slp b).toList

inductive Reading where
  | resides | carries | figurative | weddingName | incidental
  | bow | attack | obtains | submits
  | yielding | runny | dry
  deriving DecidableEq, Repr

abbrev Case := B092.Case

def support : Reading → Case
  | .resides => .loc
  | .yielding | .runny | .dry => .nom
  | _ => .acc

inductive Suffix where
  | previous (k : Relation.Choice)
  | shthal | na
  deriving DecidableEq

def continueYat (b : Base) (c : Case) (s : B092.Sense) : List Suffix :=
  (B092.suffixes (word b) c s).filterMap fun
    | .yat => some (.previous .yat)
    | .Na => some .na
    | _ => none

def draw (extend : Bool) (c : Case) (literal : Bool) : Base → List Suffix
  | .stock x => (Relation.choose x c (.carry literal)).map .previous
  | .parama =>
    if extend then (Relation.choose (.gear .ratha) c (.carry literal)).map .previous else []
  | .uttara | .daksina =>
    if extend then (Relation.choose .sarva c (.carry literal)).map .previous else []
  | .jani => if literal then continueYat .jani c (.carries .other) else []
  | _ => []

def choose (extend : Bool) (b : Base) (c : Case) : Reading → List Suffix
  | .resides =>
    (B091.derive (if c = .loc then .loc else .other)
      (.simple (word b)) (.dwells false)).filterMap fun
        | .overt .«ṣṭhal» => some .shthal
        | _ => none
  | .carries => draw extend c true b
  | .figurative => draw extend c false b
  | .weddingName =>
    if b = .jani then continueYat b c (.carries .groomFriend) else []
  | .incidental =>
    continueYat b c (.pierces (if b = .uru then .thorn else .gravel))
  | .bow => continueYat b c (.pierces .bow)
  | .attack => continueYat b c (.pierces .humanAttack)
  | .obtains => continueYat b c .obtains
  | .submits => continueYat b c .goneTo
  | .yielding => continueYat b c (.leavesPrint .yielding)
  | .runny => continueYat b c (.leavesPrint .runny)
  | .dry => continueYat b c (.leavesPrint .dry)

/-- An independent partition of the lexicon by the positive reading.
An instrument of transport does not by that fact count as a load. -/
def reading : Base → Reading
  | .avasatha => .resides
  | .jani => .weddingName
  | .pada | .uru => .incidental
  | .dhana | .gana | .anna => .obtains
  | .vasa => .submits
  | .footprint => .yielding
  | _ => .carries

def inventory (extend : Bool) : Base → List Suffix
  | .stock x => (Relation.loads x).map .previous
  | .parama => if extend then [.previous .yat] else []
  | .uttara | .daksina => if extend then [.previous .kha] else []
  | .avasatha => [.shthal]
  | .anna => [.na]
  | _ => [.previous .yat]

-- coverage: 4.4.75 | choose_exact | The local yat group is separated from the prior locative ṣṭhal, explicit alternatives and obligatory exceptions through 86.
-- coverage: 4.4.76 | choose_exact | Ordinary physical loads use the equipment selector, with paramaratha licensed only in the extended reading.
-- coverage: 4.4.78 | choose_exact | The two added directional dhurā compounds share the overt-only sarvadhurā choice under yogavibhāga.
-- coverage: 4.4.82 | choose_exact | Accusative janī is licensed for the wedding name alone within this inventory.
-- coverage: 4.4.83 | choose_exact | Only incidental piercing of the two body parts licenses yat, excluding bow use and attacks allowing it.
-- coverage: 4.4.84 | choose_exact | Acquisition selects yat on dhana and gaṇa only.
-- coverage: 4.4.85 | choose_exact | The same acquisition reading on anna admits ṇa alone.
-- coverage: 4.4.86 | choose_exact | Submission requires vaśa as accusative and restores yat.
-- coverage: 4.4.87 | choose_exact | Nominative pada requires ground that retains an impression, excluding the runny and dry readings.
-- connects: Panini.Batch.B091 | Panini.Batch.B092 | choose_exact | In the common lexicon the locative residence reading, carrying and three subsequent accusative relations admit exactly the partitioned choices.
theorem choose_exact (e : Bool) (b : Base) (c : Case) (r : Reading) :
    choose e b c r =
      if c = support r ∧ r = reading b then inventory e b else [] := by
  by_cases h : c = support r
  · subst c
    cases r <;> cases b with
    | stock x =>
      first
      | simp [choose, draw, Relation.choose_eq, Relation.required, Relation.allowed,
          reading, support, inventory]
      | skip
      all_goals
        cases x with
        | gear g => cases g <;> decide
        | vivadha v => cases v <;> decide
        | _ => decide
    | _ => first | decide | cases e <;> decide
  · rw [if_neg (fun a => h a.1)]
    cases r <;> simp only [support] at h <;>
      simp [choose, h, B091.derive, B091.sourceCase, continueYat,
        B092.suffixes, B092.source]
    all_goals
      cases b <;> simp [draw, Relation.choose_eq, Relation.required, h,
        continueYat, B092.suffixes, B092.source]

/-!
## Stem formation

The earlier load stems use Relation's marker analysis, including the
lexically supplied masculine counterpart for ekadhurā with luk.
The new paths have marker-stripped residues ya, kha, ṭha and a.
Only the ṇa branch requires initial vṛddhi. The n of the expanded kha
follows the r of the final member across ī inside the same pada.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
-/

def beforeYa (xs : List Char) : List Char :=
  let grade := B158.uEdit (.tad .other) xs
  if grade.getLast? = some 'o' then
    grade.dropLast ++ (B126.beforeY ⟨.internal, .nominal, some 1⟩ (.p .o)).map
      (fun p => B175.code p.radical)
  else B158.aiEdit (.tad .other) grade

def kha (xs : List Char) : List Char :=
  let left := B158.aiEdit (.tad .kha) xs
  match B159.expandInitial ['K','a'] with
  | 'I' :: 'n' :: tail =>
    let pre := left ++ ['I']
    pre ++ B197.inPada pre :: tail
  | rest => left ++ rest

/-- Only used after selection. An empty string denotes an unsupported
base and suffix pair and is proved absent on every selected path. -/
def stem (b : Base) (s : Suffix) : String :=
  let xs := (slp b).toList
  match b, s with
  | .stock x, .previous k => Relation.stem x k
  | .pada, .previous .yat =>
    ((B146.padaStems .foot (.yat .pierces)).headD "") ++ "ya"
  | _, .previous .yat => display (beforeYa xs ++ ['y','a'])
  | _, .previous .kha => display (kha xs)
  | _, .shthal =>
    display (B158.aiEdit (.tad .other) xs ++ B173.thaSuffix (slp b) "" ['W','a'])
  | _, .na =>
    display (B158.aiEdit (.tad .other) (B170.strengthen (.taddhita .nit false) xs) ++ ['a'])
  | _, _ => ""

def stems (e : Bool) (b : Base) (c : Case) (r : Reading) : List String :=
  (choose e b c r).map (stem b)

-- connects: Panini.Derivation.Relation | Panini.Batch.B092 | stock_agreement | Retaining the old equipment analysis preserves all its outputs in either reading, including rejected and figurative cases.
theorem stock_agreement (e : Bool) (x : Relation.Item) (c : Case) (literal : Bool) :
    stems e (.stock x) c (if literal then .carries else .figurative) =
      (Relation.derive x c (.carry literal)).map Prod.snd := by
  cases literal <;> simp [stems, choose, draw, Relation.derive, Function.comp_def, stem]

-- coverage: 6.4.146 | thigh | Final u of ūru becomes o before yat.
-- coverage: 6.1.79 | thigh | The resulting o gives av before suffixal y in the nominal junction with yat.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | thigh | The final-vowel guṇa operation supplies the o that licenses av before y.
-- connects: Panini.Batch.B126 | Panini.Batch.B092 | thigh | The affix-sensitive av route recovers the lexical ūravya of the thorn example.
theorem thigh :
    B158.uEdit (.tad .other) (slp .uru).toList = "Uro".toList ∧
    B126.beforeY ⟨.internal, .nominal, none⟩ (.p .o) = [.p .o] ∧
    beforeYa (slp .uru).toList = "Urav".toList ∧
    stems true .uru .acc .incidental = ["ūravya"] ∧
    stems true .uru .acc .incidental = B092.forms "ūru" .acc (.pierces .thorn) := by
  decide +kernel

-- coverage: 6.3.53 | two_pads | Pāda in the piercing reading becomes pad. For the intended-for comparison the substitution is absent.
-- connects: Panini.Batch.B146 | Panini.Batch.B092 | two_pads | Distinct base operations in the piercing and footprint readings converge on padya.
theorem two_pads :
    B146.padaStems .foot (.yat .intendedFor) = ["pāda"] ∧
    stems true .pada .acc .incidental = ["padya"] ∧
    stems true .pada .acc .incidental = B092.forms "pāda" .acc (.pierces .gravel) ∧
    stems true .footprint .nom .yielding = ["padya"] ∧
    stems true .footprint .nom .yielding = B092.forms "pada" .nom (.leavesPrint .yielding) := by
  decide +kernel

/-!
## Agreement

Use ordinary masculine a-stem nominatives at pause. This includes the
Nyāsa's plural escort name and, for padya, masculine thorns (see 6.3.53)
and mud (4.4.87). Number variants illustrate the paradigm. In addition
we show just the two feminine stems cited under 74 and 82. These use
B065 for spelling after the base's final a has been removed.
-/

abbrev Count := B063.Count

def front (b : Base) (s : Suffix) : String := (stem b s).dropRight 1

def nom (b : Base) (s : Suffix) (n : Count) : String :=
  Grammar.Paradigm.form (front b s) .masc .nom n

def forms (e : Bool) (b : Base) (c : Case) (r : Reading) (n : Count) : List String :=
  (choose e b c r).map fun s => nom b s n

def feminine (b : Base) (s : Suffix) : List B065.Form :=
  match b, s with
  | .avasatha, .shthal => B065.markedOrGaura (front b s) (some 'ṣ')
  | .jani, .previous .yat =>
    (B063.proposals .feminine (.regular (stem b s) [])).filterMap fun
      | .extended t .tap => some (B065.tap (t.dropRight 1))
      | _ => none
  | _, _ => []

def feminines (b : Base) (c : Case) (r : Reading) : List String :=
  B065.stems ((choose true b c r).flatMap (feminine b))

-- coverage: 4.4.74 | resident | Locative residence at āvasatha gives ṣṭhal, masculine āvasathikaḥ and feminine āvasathikī.
-- coverage: 4.1.41 | resident | The derivational ṣ marker licenses ṅīṣ even though ṣ is absent from the overt ika.
-- connects: Panini.Batch.B091 | Panini.Batch.B065 | resident | The selected residence suffix determines the marker passed to the feminine selector.
-- connects: Panini.Batch.B173 | Panini.Batch.B065 | resident | After the ik operation the overt base alone would fail the marked-or-gaura test.
theorem resident :
    choose true .avasatha .loc .resides = [.shthal] ∧
    forms true .avasatha .loc .resides .sg = ["āvasathikaḥ"] ∧
    feminines .avasatha .loc .resides = ["āvasathikī"] ∧
    B065.markedOrGaura (front .avasatha .shthal) none = [] ∧
    feminines .avasatha .acc .resides = [] := by decide +kernel

-- coverage: 4.1.4 | escort | In the unmarked short-a escort example ṭāp gives the cited feminine janyā.
-- connects: Panini.Batch.B092 | Panini.Batch.B063 | escort | The wedding name produces a short-a stem that can take ṭāp, while an ordinary escort supplies no input.
theorem escort :
    stems true .jani .acc .weddingName = ["janya"] ∧
    forms true .jani .acc .weddingName .pl = ["janyāḥ"] ∧
    feminines .jani .acc .weddingName = ["janyā"] ∧
    feminines .jani .acc .carries = [] ∧
    forms true .jani .acc .carries .pl = [] := by decide +kernel

-- coverage: 4.4.77 | draws | Both the yat and ḍhak branches on bare dhur survive nominative formation.
-- coverage: 4.4.79 | draws | Optional luk for ekadhurā appears as the second distinct nominative.
-- coverage: 4.4.80 | draws | The aṇ exception for śakaṭa gives śākaṭaḥ at pause.
-- coverage: 4.4.81 | draws | The two ploughs receive ṭhak with different initial grades in hālikaḥ and sairikaḥ.
-- connects: Panini.Derivation.Relation | Panini.Grammar.Paradigm | draws | The selected load stems retain the two alternatives for each of dhur and ekadhurā at pause.
theorem draws :
    forms true (.stock .dhur) .acc .carries .sg = ["dhuryaḥ","dhaureyaḥ"] ∧
    forms true (.stock .eka) .acc .carries .sg = ["ekadhurīṇaḥ","ekadhuraḥ"] ∧
    forms true (.stock (.gear .sakata)) .acc .carries .sg = ["śākaṭaḥ"] ∧
    forms true (.stock (.gear .hala)) .acc .carries .sg = ["hālikaḥ"] ∧
    forms true (.stock (.gear .sira)) .acc .carries .sg = ["sairikaḥ"] := by decide +kernel

-- connects: Panini.Batch.B159 | Panini.Batch.B197 | extensions | The directional extension reuses kha expansion and its n undergoes ṇatva after the final member's r.
theorem extensions :
    forms true .parama .acc .carries .sg = ["paramarathyaḥ"] ∧
    forms true .uttara .acc .carries .sg = ["uttaradhurīṇaḥ"] ∧
    forms true .daksina .acc .carries .sg = ["dakṣiṇadhurīṇaḥ"] ∧
    forms false .parama .acc .carries .sg = [] ∧
    forms false .uttara .acc .carries .sg = [] ∧
    forms true .daksina .acc .figurative .sg = [] := by decide +kernel

-- coverage: 7.2.117 | acquisition | In the acquisition frame only anna receives ṇa and shows initial vṛddhi.
-- connects: Panini.Batch.B092 | Panini.Batch.B170 | acquisition | The marked alternative and the two unmarked ones are kept apart through grading and nominative formation.
theorem acquisition :
    forms true .dhana .acc .obtains .sg = ["dhanyaḥ"] ∧
    forms true .gana .acc .obtains .sg = ["gaṇyaḥ"] ∧
    forms true .anna .acc .obtains .sg = ["ānnaḥ"] ∧
    forms true .vasa .acc .obtains .sg = [] ∧
    forms true .vasa .acc .submits .sg = ["vaśyaḥ"] := by decide +kernel

/-!
## Inverse analysis

All the results below apply to arbitrary input strings. The search
retains the source and suppression status, with case and reading
reconstructed from the partition proved above.
-/

def sources : List Base :=
  Relation.items.map Base.stock ++
    [.parama,.uttara,.daksina,.avasatha,.jani,.pada,.uru,.dhana,.gana,.anna,.vasa,.footprint]

theorem exhaustive (b : Base) : b ∈ sources := by
  cases b with
  | stock x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x, Relation.items_cover x, rfl⟩)
  | _ => decide

def paths (e : Bool) : List (Base × Suffix) :=
  sources.flatMap fun b => (inventory e b).map (b, ·)

theorem paths_iff (e : Bool) (b : Base) (k : Suffix) :
    (b,k) ∈ paths e ↔ k ∈ inventory e b := by
  simp [paths, exhaustive]

theorem included {b : Base} {k : Suffix} {e : Bool}
    (h : k ∈ inventory e b) : (b,k) ∈ paths true := by
  rw [paths_iff]
  cases b <;> cases e <;> first | exact h | contradiction

private theorem parsed :
    ∀ p ∈ paths true, Integration.Retroflex.base? (stem p.1 p.2) = some (front p.1 p.2) := by
  decide +kernel

-- connects: Panini.Integration.Retroflex | Panini.Grammar.Paradigm | paradigm_input | Every selected path has a nonempty accepted short-a stem and the generated nominative is in its ordinary paradigm.
theorem paradigm_input {e : Bool} {b : Base} {c : Case} {r : Reading} {k : Suffix}
    (h : k ∈ choose e b c r) (n : Count) :
    Integration.Retroflex.base? (stem b k) = some (front b k) ∧
    nom b k n ∈ Grammar.Paradigm.forms (front b k) .masc .nom n := by
  rw [choose_exact] at h
  split at h
  · exact ⟨parsed _ (included h), Grammar.Paradigm.form_mem _ _ _ _⟩
  · contradiction

def numbers : List Count := [.sg,.du,.pl]

def recover (e : Bool) (w : String) : List (Base × Suffix × Count) :=
  (paths e).flatMap fun p =>
    (numbers.filter fun n => nom p.1 p.2 n == w).map fun n => (p.1,p.2,n)

theorem recover_iff (e : Bool) (w : String) (b : Base) (k : Suffix) (n : Count) :
    (b,k,n) ∈ recover e w ↔ k ∈ inventory e b ∧ nom b k n = w := by
  have hn : n ∈ numbers := by cases n <;> decide
  simp only [recover, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x,s⟩,h,i,⟨_,hw⟩,eq⟩
    cases eq
    exact ⟨(paths_iff _ _ _).mp h, hw⟩
  · exact fun ⟨h,hw⟩ => ⟨(b,k), (paths_iff _ _ _).mpr h, n, ⟨hn,hw⟩, rfl⟩

theorem inverse (e : Bool) (b : Base) (c : Case) (r : Reading) (n : Count) (w : String) :
    w ∈ forms e b c r n ↔
      c = support r ∧ r = reading b ∧ ∃ k, (b,k,n) ∈ recover e w := by
  rw [forms, choose_exact]
  split
  · next h => simp [recover_iff, h.1, h.2]
  · next h => simp [and_assoc] at *; exact fun a d => (h a d).elim

private def reversedEnding : Count → List Char
  | .sg => ['ḥ','a']
  | .du => ['u','a']
  | .pl => ['ḥ','ā']

private theorem reverse_nom (b : Base) (k : Suffix) (n : Count) :
    (nom b k n).data.reverse =
      reversedEnding n ++ (front b k).data.reverse := by
  have h : nom b k n ∈ Grammar.Paradigm.forms (front b k) .masc .nom n :=
    Grammar.Paradigm.form_mem _ _ _ _
  have eq : Grammar.Paradigm.forms (front b k) .masc .nom n =
      [String.mk ((front b k).data ++ (reversedEnding n).reverse)] := by
    unfold Grammar.Paradigm.forms
    cases n <;> cases (Integration.Retroflex.nasalAfter (front b k) == 'R') <;> rfl
  rw [eq, List.mem_singleton] at h
  simp [h]

private theorem nom_iff (x y : Base) (p q : Suffix) (m n : Count) :
    nom x p m = nom y q n ↔ front x p = front y q ∧ m = n := by
  constructor
  · intro h
    have rev := congrArg (fun w => w.data.reverse) h
    change (nom x p m).data.reverse = (nom y q n).data.reverse at rev
    rw [reverse_nom, reverse_nom] at rev
    cases m <;> cases n <;> simp [reversedEnding] at rev
    all_goals exact ⟨congrArg String.mk rev, rfl⟩
  · rintro ⟨h,rfl⟩
    simp [nom, h]

/-- The key identifies just the two distinct sources of padya. -/
def key : Base → Base
  | .footprint => .pada
  | b => b

private theorem separation :
    (paths true).Pairwise (fun a b =>
      front a.1 a.2 = front b.1 b.2 ↔ key a.1 = key b.1 ∧ a.2 = b.2) := by
  decide +kernel

theorem collision {x y : Base} {p q : Suffix} {e f : Bool}
    (hp : p ∈ inventory e x) (hq : q ∈ inventory f y) (m n : Count) :
    nom x p m = nom y q n ↔ key x = key y ∧ p = q ∧ m = n := by
  rw [nom_iff, ← and_assoc]
  suffices h : front x p = front y q ↔ key x = key y ∧ p = q from by rw [h]
  refine List.Pairwise.forall_of_forall_of_flip (fun _ _ => by simp)
    separation ?_ (included hp) (included hq)
  apply separation.imp
  intro a b h
  exact ⟨fun he => ⟨(h.mp he.symm).1.symm, (h.mp he.symm).2.symm⟩,
    fun he => (h.mpr ⟨he.1.symm, he.2.symm⟩).symm⟩

def resolve (c : Case) (b : Base) : Base :=
  if c = .nom ∧ b = .pada then .footprint else b

theorem resolve_key (b : Base) :
    resolve (support (reading b)) (key b) = b := by
  cases b <;> rfl

/-- With the supporting case known, the word recovers the source,
suffix and number even across the two commentary profiles. -/
theorem unique_with_case {e f : Bool} {w : String} {x y : Base}
    {p q : Suffix} {m n : Count}
    (hx : (x,p,m) ∈ recover e w) (hy : (y,q,n) ∈ recover f w)
    (hc : support (reading x) = support (reading y)) :
    x = y ∧ p = q ∧ m = n := by
  obtain ⟨hp,hs⟩ := (recover_iff _ _ _ _ _).mp hx
  obtain ⟨hq,ht⟩ := (recover_iff _ _ _ _ _).mp hy
  obtain ⟨hk,rest⟩ := (collision hp hq m n).mp (hs.trans ht.symm)
  refine ⟨(resolve_key x).symm.trans ?_,rest⟩
  rw [hc, hk, resolve_key]

/-- Without that support, the two sources remain possible even when
number is known. The reversed case assignments give no form. -/
theorem ambiguous (e : Bool) (n : Count) :
    let w := nom .pada (.previous .yat) n
    (.pada,.previous .yat,n) ∈ recover e w ∧
    (.footprint,.previous .yat,n) ∈ recover e w ∧
    forms e .pada .nom .incidental n = [] ∧
    forms e .footprint .acc .yielding n = [] := by
  dsimp only
  rw [recover_iff, recover_iff, forms, forms, choose_exact, choose_exact]
  have hp : Suffix.previous .yat ∈ inventory e .pada := List.mem_singleton_self _
  have hf : Suffix.previous .yat ∈ inventory e .footprint := List.mem_singleton_self _
  exact ⟨⟨hp,rfl⟩,⟨hf,(collision hf hp n n).mpr ⟨rfl,rfl,rfl⟩⟩,rfl,rfl⟩

example :
    forms true .pada .acc .incidental .pl = ["padyāḥ"] ∧
    forms true .footprint .nom .yielding .pl = ["padyāḥ"] ∧
    forms true .uru .acc .incidental .pl = ["ūravyāḥ"] ∧
    forms true .pada .acc .attack .pl = [] ∧
    forms true .uru .acc .bow .pl = [] ∧
    forms true .footprint .nom .dry .pl = [] := by decide +kernel

end Panini.Derivation.LoadCarriers
