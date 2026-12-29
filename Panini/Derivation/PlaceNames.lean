import Panini.Batch.B054
import Panini.Batch.B055
import Panini.Batch.B061
import Panini.Batch.B127
import Panini.Batch.B128
import Panini.Batch.B193
import Panini.Batch.B159
import Panini.Batch.B174
import Panini.Derivation.HanCompounds
import Panini.Derivation.NegativeCompounds
import Panini.Grammar.Paradigm

/-!
# What survives in a name of a place, an implement or a property?

Follow the Kāśikā on 3.3.118–130, including the exception to naming
for a river ford, the traditional seven and six lexicalized sets, and
both gha and ghañ at 125. These are role-tagged dictionary readings,
not proposed etymologies of every homonymous word. The named series
has a masculine domain. We project onto that domain, leaving other
uses of lyuṭ outside the calculation except for the water contrast.
The Nyāsa explains why simply switching from ghañ to gha for water
would not give the required distinction. We model the two dipper
examples as means of lifting, with oil or water as the dependent.
The fishing-net meaning and digging senses specialize the earlier
choice on the same input. Other vārttika stems at 125 are omitted.

* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.123.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm
-/

namespace Panini.Derivation.PlaceNames

open Panini.Batch Panini.Grammar Panini.Integration
open B054 (Affix Gender Topic Site)

inductive Sense where
  | mine | pasture | passage | convey | vraja | vyaja | market | town
  | ford | spread | writing | knowledge
  | chapter | method | udyava | samhara | support | avaya
  | oil | water | net | tool | pit
  deriving DecidableEq, Repr

def site : Sense → Site
  | .mine => ⟨"ā","kṛ",.locus⟩
  | .pasture => ⟨"go","car",.locus⟩
  | .passage => ⟨"sam","car",.instrument⟩
  | .convey => ⟨"","vah",.instrument⟩
  | .vraja => ⟨"","vraj",.instrument⟩
  | .vyaja => ⟨"vi","aj",.instrument⟩
  | .market => ⟨"ā","paṇ",.locus⟩
  | .town => ⟨"ni","gam",.locus⟩
  | .ford => ⟨"ava","tṝ",.locus⟩
  | .spread => ⟨"ava","stṝ",.instrument⟩
  | .writing => ⟨"","likh",.instrument⟩
  | .knowledge => ⟨"","vid",.instrument⟩
  | .chapter => ⟨"adhi","i",.locus⟩
  | .method => ⟨"","nī",.instrument⟩
  | .udyava => ⟨"ud","yu",.locus⟩
  | .samhara => ⟨"sam","hṛ",.instrument⟩
  | .support => ⟨"ā","dhṛ",.locus⟩
  | .avaya => ⟨"ā","vi",.locus⟩
  | .water | .oil => ⟨"ud","añc",.instrument⟩
  | .net => ⟨"ā","nī",.instrument⟩
  | .tool => ⟨"ā","khan",.instrument⟩
  | .pit => ⟨"ā","khan",.locus⟩

def topic : Sense → Topic
  | .water => .water | .oil => .oil | .ford => .riverFord | _ => .other

abbrev Stem := Affix × String

/-- Preserve the affix even in a nipātana. For a compound use the
specified ordinary spelling of the left member, with final a and
initial u supplied as separate inputs to the boundary operation. -/
def early : Sense → Affix → List String
  | .mine,.gha => ["āk" ++ B174.guna 'ṛ' ++ "a"]
  | .pasture,.gha => ["gocara"]
  | .passage,.gha => ["sañcara"]
  | .convey,.gha => ["vaha"]
  | .vraja,.gha => ["vraja"]
  | .vyaja,.gha => ["vyaja"]
  | .market,.gha => ["āpaṇa"]
  | .town,.gha => ["nigama"]
  | .ford,.ghan => ["avat" ++ B127.V.vrddhi .rr ++ "a"]
  | .spread,.ghan => ["avast" ++ B127.V.vrddhi .rr ++ "a"]
  | .writing,.ghan => ["l" ++ B174.guna 'i' ++ "kha"]
  | .knowledge,.ghan => ["v" ++ B174.guna 'i' ++ "da"]
  | .chapter,.ghan => ["adhyāya"]
  | .method,.ghan => ["nyāya"]
  | .udyava,.ghan => ["udyāva"]
  | .samhara,.ghan => ["saṃhāra"]
  | .support,.ghan => ["ādhāra"]
  | .avaya,.ghan => ["āvāya"]
  | .oil,.ghan => B127.realize "tail" (.pada .short) (.plain .u) "daṅka"
  | .water,.lyut =>
      let ana := String.mk (B159.glideAffix true "yu".toList)
      B127.realize "udak" (.pada .short) (.plain .u) ("dañc" ++ ana)
  | _,_ => []

def original (s : Sense) (g : Gender) (name : Bool) : List Affix :=
  B054.resolve (site s) g name (topic s) true

def later (s : Sense) : List Stem :=
  let r := match (site s).role with
    | .instrument => B055.Relation.instrument
    | .locus => .locus
    | _ => .event
  (B055.masculine (site s).left (site s).root r (s == .net)).filterMap fun
    | (.gha,w) => some (.gha,w)
    | (.ghan,w) => some (.ghan,w)
    | _ => none

def names (s : Sense) (g : Gender) (name : Bool) : List Stem :=
  if B054.inScope (site s) g name (topic s) then
    if (later s).isEmpty then
      (original s g name).flatMap fun a => (early s a).map (a, ·)
    else later s
  else []

def dictionary : Sense → List Stem
  | .mine => [(.gha,"ākara")]
  | .pasture => [(.gha,"gocara")]
  | .passage => [(.gha,"sañcara")]
  | .convey => [(.gha,"vaha")]
  | .vraja => [(.gha,"vraja")]
  | .vyaja => [(.gha,"vyaja")]
  | .market => [(.gha,"āpaṇa")]
  | .town => [(.gha,"nigama")]
  | .ford => [(.ghan,"avatāra")]
  | .spread => [(.ghan,"avastāra")]
  | .writing => [(.ghan,"lekha")]
  | .knowledge => [(.ghan,"veda")]
  | .chapter => [(.ghan,"adhyāya")]
  | .method => [(.ghan,"nyāya")]
  | .udyava => [(.ghan,"udyāva")]
  | .samhara => [(.ghan,"saṃhāra")]
  | .support => [(.ghan,"ādhāra")]
  | .avaya => [(.ghan,"āvāya")]
  | .oil => [(.ghan,"tailodaṅka")]
  | .water => [(.lyut,"udakodañcana")]
  | .net => [(.ghan,"ānāya")]
  | .tool | .pit => [(.gha,"ākhana"),(.ghan,"ākhāna")]

def Licensed (s : Sense) (g : Gender) (n : Bool) : Prop :=
  g = .masculine ∧ (n = true ∨ s = .ford)

instance (s : Sense) (g : Gender) (n : Bool) : Decidable (Licensed s g n) := by
  unfold Licensed
  infer_instance

-- coverage: 3.3.118 | names_eq | Masculine naming gate and ā-kṛ locus with gha, allowing the cited non-name ford reading.
-- coverage: 3.3.119 | names_eq | All seven specified role and base combinations realize the gha stem despite final consonants.
-- coverage: 3.3.120 | names_eq | Ava with tṝ and stṝ gives the two vṛddhi stems, with the ford alone exempted from naming.
-- coverage: 3.3.121 | names_eq | The two ordinary instrumental examples likh and vid take ghañ in contrast with the lexical overrides.
-- coverage: 3.3.122 | names_eq | Six vowel-final lexical entries including adhyāya surface with ghañ.
-- coverage: 3.3.123 | names_eq | The oil dipper has ghañ, the water counterpart the attested lyuṭ, both with the a-u junction.
-- connects: Panini.Batch.B054 | Panini.Batch.B127 | names_eq | The liquid selects a suffix and dependent before the two instances of guṇa at the compound boundary.
-- connects: Panini.Batch.B054 | Panini.Batch.B159 | names_eq | The water restriction selects the nasal yu replacement in udakodañcana.
theorem names_eq (s : Sense) (g : Gender) (n : Bool) :
    names s g n = if Licensed s g n then dictionary s else [] := by
  cases s <;> cases g <;> cases n <;> rfl

-- coverage: 3.3.124 | priority | The instrumental net reading replaces the prior gha analysis of ā-nī by a ghañ stem.
-- coverage: 3.3.125 | priority | In either supplied ā-khan role the new short stem coexists with the old ghañ choice.
-- connects: Panini.Batch.B054 | Panini.Batch.B055 | priority | Compare both rule groups on a shared site with the same left member, root and denotation.
theorem priority (s : Sense) :
    ((names s .masculine true).map Prod.fst =
      if s = .net then [.ghan]
      else if s = .pit ∨ s = .tool then .gha :: original s .masculine true
      else original s .masculine true) ∧
    (original .net .masculine true = [.gha]) := by
  cases s <;> exact ⟨rfl,rfl⟩

/-! ## Inversion of the whole masculine paradigm

We recover the lexical suffix from an isolated word even when case or
the instrument/locus distinction cannot be recovered. The finite check
below concerns the stem prefixes only. The proof lifting it through all
inflections uses the independent declension and inversion theorems.
-/

open B063 (Case Count)

def senses : List Sense :=
  [.mine,.pasture,.passage,.convey,.vraja,.vyaja,.market,.town,.ford,.spread,
   .writing,.knowledge,.chapter,.method,.udyava,.samhara,.support,.avaya,
   .oil,.water,.net,.tool,.pit]

def catalog := senses.flatMap fun s => (dictionary s).map (s, ·)

def strip (x : Stem) : String := x.2.dropRight 1

/-- Forget only the role inside the pair of digging senses. -/
def key : Sense → Sense
  | .pit => .tool
  | other => other

private theorem catalog_iff (s : Sense) (x : Stem) :
    (s,x) ∈ catalog ↔ x ∈ dictionary s := by
  have h : s ∈ senses := by cases s <;> decide
  simp [catalog, h]

private theorem parsed : ∀ z ∈ catalog, Retroflex.base? z.2.2 = some (strip z.2) := by
  decide +kernel

private theorem separated :
    ∀ u ∈ catalog, ∀ v ∈ catalog,
      (strip u.2).data <+: (strip v.2).data → u.2 = v.2 ∧ key u.1 = key v.1 := by
  decide +kernel

def forms (s : Sense) (g : Gender) (name : Bool) (c : Case) (n : Count) :
    List (Stem × String) :=
  (names s g name).flatMap fun x =>
    (Paradigm.forms (strip x) .masc c n).map (x, ·)

def analyze (g : Gender) (name : Bool) (w : String) :
    List (Sense × Stem × Paradigm.Cell) :=
  senses.flatMap fun s =>
    (names s g name).flatMap fun x =>
      (Paradigm.analyze x.2 .masc w).map (s, x, ·)

theorem forms_iff (s : Sense) (g : Gender) (name : Bool) (c : Case) (n : Count)
    (x : Stem) (w : String) :
    (x,w) ∈ forms s g name c n ↔ Licensed s g name ∧ x ∈ dictionary s ∧
      w ∈ Paradigm.forms (strip x) .masc c n := by
  simp [forms, names_eq, List.mem_ite_nil_right, and_assoc]

-- connects: Panini.Batch.B055 | Panini.Grammar.Paradigm | analyze_iff | Every inflected digging alternative in the merged selector is accepted by independent stem parsing and inversion.
theorem analyze_iff (s : Sense) (g : Gender) (name : Bool) (c : Case) (n : Count)
    (x : Stem) (w : String) :
    (s,x,c,n) ∈ analyze g name w ↔ (x,w) ∈ forms s g name c n := by
  have h : s ∈ senses := by cases s <;> decide
  rw [forms_iff]
  simp only [analyze, List.mem_flatMap, List.mem_map, names_eq, List.mem_ite_nil_right]
  constructor
  · rintro ⟨_,_,_,⟨hl,hx⟩,_,hw,he⟩
    cases he
    refine ⟨hl,hx,?_⟩
    have hb := parsed (s,x) ((catalog_iff ..).mpr hx)
    change Retroflex.base? x.2 = some (strip x) at hb
    simpa [Paradigm.analyze,hb,Paradigm.mem_search_iff] using hw
  · rintro ⟨hl,hx,hw⟩
    have hb := parsed (s,x) ((catalog_iff ..).mpr hx)
    change Retroflex.base? x.2 = some (strip x) at hb
    exact ⟨s,h,x,⟨hl,hx⟩,(c,n),by simpa [Paradigm.analyze,hb,Paradigm.mem_search_iff] using hw,rfl⟩

private theorem same_head {s t : Sense} {x y : Stem} {w : String}
    {c d : Case} {n m : Count}
    (hs : x ∈ dictionary s) (ht : y ∈ dictionary t)
    (h : w ∈ Paradigm.forms (strip x) .masc c n)
    (h' : w ∈ Paradigm.forms (strip y) .masc d m) : x = y ∧ key s = key t := by
  have pref {z : Stem} {i : Case} {j : Count}
      (hw : w ∈ Paradigm.forms (strip z) .masc i j) : (strip z).data <+: w.data := by
    obtain ⟨tail,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨tail.data,rfl⟩
  have hx := (catalog_iff ..).mpr hs
  have hy := (catalog_iff ..).mpr ht
  rcases List.prefix_or_prefix_of_prefix (pref h) (pref h') with hxy | hyx
  · exact separated _ hx _ hy hxy
  · have e := separated _ hy _ hx hyx
    exact ⟨e.1.symm,e.2.symm⟩

private theorem same_dictionary {s t : Sense} (h : key t = key s) :
    dictionary t = dictionary s := by
  have eq (u : Sense) : dictionary (key u) = dictionary u := by cases u <;> rfl
  rw [← eq t, ← eq s, h]

/-- Invert every generated word, even if a second analyst proposes
different naming status, a different sense and a different case. -/
theorem recover {s : Sense} {g : Gender} {b : Bool} {c : Case} {n : Count}
    {x : Stem} {w : String} (h : (x,w) ∈ forms s g b c n)
    (t : Sense) (g' : Gender) (b' : Bool) (y : Stem) (d : Case) (m : Count) :
    (t,y,d,m) ∈ analyze g' b' w ↔
      Licensed t g' b' ∧ key t = key s ∧ y = x ∧
      (d,m) ∈ Paradigm.readings .masc c n := by
  obtain ⟨_,hx,hw⟩ := (forms_iff ..).mp h
  rw [analyze_iff, forms_iff, ← Paradigm.search_exact hw, Paradigm.mem_search_iff]
  constructor
  · rintro ⟨hl,hy,hw'⟩
    obtain ⟨rfl,hk⟩ := same_head hy hx hw' hw
    exact ⟨hl,hk,rfl,hw'⟩
  · rintro ⟨hl,hk,rfl,hw'⟩
    exact ⟨hl, by rwa [same_dictionary hk], hw'⟩

theorem identifiable {s t : Sense} {g : Gender} {b : Bool} {c d : Case} {n m : Count}
    {x y : Stem} {w : String} (h : (s,x,c,n) ∈ analyze g b w)
    (h' : (t,y,d,m) ∈ analyze g b w) :
    x = y ∧ n = m ∧ (s = t ∨ (s = .tool ∧ t = .pit) ∨ (s = .pit ∧ t = .tool)) := by
  obtain ⟨_,hx,hw⟩ := (forms_iff ..).mp ((analyze_iff ..).mp h)
  obtain ⟨_,hy,hw'⟩ := (forms_iff ..).mp ((analyze_iff ..).mp h')
  obtain ⟨rfl,hk⟩ := same_head hx hy hw hw'
  refine ⟨rfl,Paradigm.masculine_number hw hw',?_⟩
  simp only [key] at hk
  split at hk <;> split at hk <;> simp_all

/-! ## At 126 the earlier instrument/locus condition ends

Supply a linked upapada and an intended predication. In the first
four examples the object is understood and masculine singular.
For Vedic examples we realize just the cited yuc branch with su,
using a masculine nominative for Agni and the feminine accusative
for the cow. We take the contracted Vedic accusative. We do not
generate a Vedic reading from ease alone. The ordinary competitors
for upa-sad and duh are compared at suffix level only. For īṣat and
dus use the spellings in the Kāśikā, including the voiced dental
and the dur allomorph before the voiced stops of these examples.
The lexical choices do not cover the bhāṣā vārttika at 130.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.129.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.130.htm
-/

inductive Cue where
  | isat | dus | su
  deriving DecidableEq, Repr

def Cue.word : Cue → String
  | .isat => "īṣat" | .dus => "dus" | .su => "su"

def Cue.meaning : Cue → B055.Reading
  | .dus => .difficult | _ => .easy

inductive Task where
  | make | eat | drink | give | approach | milk
  deriving DecidableEq, Repr

def root : Task → String
  | .make => "kṛ" | .eat => "bhuj" | .drink => "pā" | .give => "dā"
  | .approach => "upasad" | .milk => "duh"

def suffix (u : Cue) (s : B055.Reading) (r : Task) (vedic : Bool) : Option B055.Krt :=
  B055.effort u.word s (root r) none vedic (r == .approach)

def choice (u : Cue) (r : Task) (vedic : Bool) : B055.Krt :=
  match r with
  | .drink | .give => .yuc
  | .approach => if vedic then .yuc else .khal
  | .milk => if vedic && u == .su then .yuc else .khal
  | _ => .khal

theorem suffix_eq (u : Cue) (s : B055.Reading) (r : Task) (v : Bool) :
    suffix u s r v = if s = u.meaning then some (choice u r v) else none := by
  cases u <;> cases s <;> cases r <;> cases v <;> rfl

theorem register_test (u : Cue) (s : B055.Reading) (r : Task) :
    suffix u s r true ≠ suffix u s r false ↔
      s = u.meaning ∧ (r = .approach ∨ (r = .milk ∧ u = .su)) := by
  cases u <;> cases s <;> cases r <;> decide

def toIAST (xs : List Char) : String :=
  String.mk (xs.map fun x => if x = 'A' then 'ā' else if x = 'U' then 'ū' else x)

def ana := B159.glideAffix true "yu".toList

def longRoot (c : Char) : String :=
  toIAST (B128.homogeneous [c] .a .long .a .short ana.tail)

def approach : String :=
  toIAST (B128.homogeneous ['s'] .u .short .u .short ("pasad".toList ++ ana))

def milk : String := "sud" ++ B174.guna 'u' ++ "h" ++ String.mk ana

def right : Task → B055.Krt → Option String
  | .make,.khal => (NegativeCompounds.derive .kr).map (·.head)
  | .eat,.khal => (NegativeCompounds.derive .bhuj).map (·.head)
  | .drink,.yuc => some (longRoot 'p')
  | .give,.yuc => some (longRoot 'd')
  | _,_ => none

def attach (u : Cue) (base : String) : List String :=
  match u with
  | .su => ["su" ++ base]
  | .isat =>
    let on := if base.toList.head? = some 'd' then some Sound.d else NegativeCompounds.onset base
    (on.map fun nxt => NegativeCompounds.joined nxt base).toList
  | .dus =>
    if base.toList.head? ∈ [some 'p', some 'k'] then
      B193.forms { left := "du", right := base, origin := .bare, link := .compound, indeclinable := true }
    else ["dur" ++ base]

def milkAcc : List String :=
  (B063.proposals .feminine (.regular milk ['c'])).filterMap fun
    | .extended stem .tap =>
        match B128.nominal .a .long .am .fem .vedic with
        | end1 :: _ => some (stem.dropRight 1 ++ toIAST end1)
        | _ => none
    | _ => none

def surface : Cue → Task → B055.Krt → List String
  | .su,.milk,.yuc => milkAcc
  | .su,.approach,.yuc => (Paradigm.derive? approach .masc .nom 1).getD []
  | u,r,a => ((right r a).toList.flatMap (attach u)).flatMap fun base =>
      (Paradigm.derive? base .masc .nom 1).getD []

def effort (u : Cue) (s : B055.Reading) (r : Task) (vedic : Bool) (role : B061.Role) :
    List String :=
  if role ∈ B061.readings { root := root r, objectId := some 1 } .khalartha then
    (suffix u s r vedic).toList.flatMap (surface u r)
  else []

def sampleWords : Task → Cue → List String
  | .make,.isat => ["īṣatkaraḥ"] | .make,.dus => ["duṣkaraḥ"] | .make,.su => ["sukaraḥ"]
  | .eat,.isat => ["īṣadbhojaḥ"] | .eat,.dus => ["durbhojaḥ"] | .eat,.su => ["subhojaḥ"]
  | .drink,.isat => ["īṣatpānaḥ"] | .drink,.dus => ["duṣpānaḥ"] | .drink,.su => ["supānaḥ"]
  | .give,.isat => ["īṣaddānaḥ"] | .give,.dus => ["durdānaḥ"] | .give,.su => ["sudānaḥ"]
  | .approach,.su => ["sūpasadanaḥ"] | .milk,.su => ["sudohanām"]
  | _,_ => []

private theorem spellings (u : Cue) (r : Task) (v : Bool) :
    surface u r (choice u r v) =
      if v ∨ (r ≠ .approach ∧ r ≠ .milk) then sampleWords r u else [] := by
  cases u <;> cases r <;> cases v <;> rfl

-- coverage: 3.3.126 | effort_eq | Three upapadas with their assigned senses derive khal on object-denoting kṛ and bhuj.
-- coverage: 3.3.128 | effort_eq | Pā and dā have yuc with a single ā at the junction, instead of khal.
-- coverage: 3.3.129 | effort_eq | Vedic motion upa-sad with su gives the yuc example sūpasadanaḥ.
-- coverage: 3.3.130 | effort_eq | The special Vedic milking example gives feminine accusative sudohanām on the contracted path.
-- connects: Panini.Batch.B055 | Panini.Batch.B061 | effort_eq | The meaning and suffix gates work with the object reading, excluding the earlier instrument and place readings.
-- connects: Panini.Batch.B055 | Panini.Batch.B193 | effort_eq | Dus in the difficulty sense yields ṣ before the voiceless stops of kara and pāna.
-- connects: Panini.Batch.B159 | Panini.Batch.B128 | effort_eq | The initial vowel of ana coalesces after the two long-ā roots.
-- connects: Panini.Batch.B055 | Panini.Batch.B063 | effort_eq | The yuc derivative of duh passes to feminine ṭāp on the cited accusative branch.
theorem effort_eq (u : Cue) (s : B055.Reading) (r : Task) (v : Bool) (k : B061.Role) :
    effort u s r v k =
      if k = .object ∧ s = u.meaning ∧ (v ∨ (r ≠ .approach ∧ r ≠ .milk))
      then sampleWords r u else [] := by
  simp only [effort, suffix_eq, B061.readings, B061.nonAgent, B061.addAgent]
  by_cases h : k = .object <;> by_cases e : s = u.meaning <;>
    simp [h,e,spellings]

/-! ## Acquiring wealth, 3.3.127

The second upapada and the meaning of the derivative are independent.
For the single bearer of āḍhya, test the acquisition reading using
HanCompounds' component history. An overt cvi marks a different
construction and is excluded here. We take the Kāśikā's ordered
pairing and the Nyāsa's insistence on simultaneous upapadas. Use
the homorganic nasal spelling after mum. These are prosaic readings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.127.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
-/

open B042 (ChangeRoot)
open HanCompounds (Change)

def gainHead : ChangeRoot → Option String
  | .kr => right .make .khal
  | .bhu => HanCompounds.bhuBody .o "a"

def companion (u : Cue) : Option String :=
  let adj := B042.Quality.adhya.text
  match u with
  | .isat => some (NegativeCompounds.joined .a adj)
  | .dus => some ("dur" ++ adj)
  | .su =>
      if B126.beforeVowel (.p .u) == [.p .v] then some ("sv" ++ adj)
      else none

def richStem (u : Cue) (r : ChangeRoot) : Option String := do
  let x ← companion u
  let y ← gainHead r
  let encoded := HanCompounds.code .adhya
  guard (B147.khit encoded y false = [encoded ++ "m"])
  let (phone,onset) := if r = .kr then
      (B192.Phone.stop .velar .tenuis, Sound.k)
    else (.stop .labial .voicedAsp, .bh)
  guard (B192.nasals B192.ordinary [.vowel .a] .labial phone [] = [.anusvara])
  let nasal ← (B200.parasavarna .anusvara onset true).findSome? fun
    | .bare .«ṅ» => some "ṅ" | .bare .m => some "m" | _ => none
  return x ++ nasal ++ y

def useOf : ChangeRoot → B061.Use
  | .bhu => {root := "bhū"}
  | .kr => {root := "kṛ", objectId := some 1}

def predication : ChangeRoot → B061.Role
  | .bhu => .process | .kr => .object

def second : ChangeRoot → B055.Role
  | .bhu => .agent | .kr => .object

def paired (u : Cue) (s : B055.Reading) (r : ChangeRoot) (e : Change) (role : B055.Role)
    (meaning : B061.Role) : List String :=
  let verb := useOf r
  let acq := (HanCompounds.cviBase .adhya e r).isSome && !e.overt
  let result := B055.effort u.word s verb.root (some ⟨role, acq⟩) false false
  if result = some .khal ∧ meaning ∈ B061.readings verb .khalartha then
    (richStem u r).toList.flatMap fun stem =>
      (Paradigm.derive? stem (if meaning = .process then .neuter else .masc) .nom 1).getD []
  else []

def wealthy : Cue → ChangeRoot → String
  | .isat,.bhu => "īṣadāḍhyambhavam" | .isat,.kr => "īṣadāḍhyaṅkaraḥ"
  | .dus,.bhu => "durāḍhyambhavam" | .dus,.kr => "durāḍhyaṅkaraḥ"
  | .su,.bhu => "svāḍhyambhavam" | .su,.kr => "svāḍhyaṅkaraḥ"

private theorem gain_words (u : Cue) (r : ChangeRoot) :
    ((richStem u r).toList.flatMap fun stem =>
      (Paradigm.derive? stem (if predication r = .process then .neuter else .masc) .nom 1).getD [])
    = [wealthy u r] := by
  cases u <;> cases r <;> rfl

private theorem acquired (e : Change) (r : ChangeRoot) :
    (HanCompounds.cviBase .adhya e r).isSome = true ↔ HanCompounds.novel e := by
  rw [← HanCompounds.cvi_iff .adhya e r]
  unfold HanCompounds.cviBase B117.cvi B117.offer
  split <;> decide

private theorem paired_gate (u : Cue) (s : B055.Reading) (r : ChangeRoot)
    (role : B055.Role) (novel : Bool) :
    B055.effort u.word s (useOf r).root (some ⟨role,novel⟩) false false = some .khal ↔
      s = u.meaning ∧ novel = true ∧ role = second r := by
  rw [B055.paired_khal_iff]
  have matchCue : B055.suits u.word s = true ↔ s = u.meaning := by
    cases u <;> cases s <;> decide
  rw [matchCue]
  cases r <;> simp [useOf,second]

-- coverage: 3.3.127 | paired_iff | The acquired state requires an agent upapada with bhū or an object upapada with kṛ, beside a suitable effort word.
-- connects: Panini.Derivation.HanCompounds | Panini.Batch.B055 | paired_iff | Transfer the independent acquisition criterion to the joint upapada condition without expressing cvi.
-- connects: Panini.Batch.B055 | Panini.Batch.B061 | paired_iff | An agent upapada with bhū results in a process reading of khal, and never a denoted agent.
-- connects: Panini.Batch.B147 | Panini.Batch.B200 | paired_iff | Realize mum as a labial before bhava and a velar before kara.
theorem paired_iff (u : Cue) (s : B055.Reading) (r : ChangeRoot) (e : Change)
    (role : B055.Role) (meaning : B061.Role) (w : String) :
    w ∈ paired u s r e role meaning ↔
      s = u.meaning ∧ HanCompounds.novel e ∧ e.overt = false ∧ role = second r ∧
      meaning = predication r ∧ w = wealthy u r := by
  have roleTest : meaning ∈ B061.readings (useOf r) .khalartha ↔ meaning = predication r := by
    cases r <;> simp [useOf,B061.readings,B061.nonAgent,B061.addAgent,predication]
  simp only [paired, List.mem_ite_nil_right, paired_gate, roleTest, Bool.and_eq_true,
    acquired, Bool.not_eq_true', and_assoc]
  by_cases hm : meaning = predication r
  · subst meaning
    simp [gain_words]
  · simp [hm]

/-- For these isolated words, identify both participants in the
derivation from the form, and determine exactly when the register
can be changed without changing the analysis. -/
private theorem sample_distinct :
    ∀ u ∈ [Cue.isat,.dus,.su], ∀ r ∈ [Task.make,.eat,.drink,.give,.approach,.milk],
    ∀ t ∈ [Cue.isat,.dus,.su], ∀ a ∈ [Task.make,.eat,.drink,.give,.approach,.milk],
    ∀ w ∈ sampleWords r u, w ∈ sampleWords a t → u = t ∧ r = a := by
  decide +kernel

theorem effort_inverse {u : Cue} {s : B055.Reading} {r : Task} {v : Bool}
    {k : B061.Role} {w : String} (h : w ∈ effort u s r v k)
    (t : Cue) (sense : B055.Reading) (a : Task) (vedic : Bool) (role : B061.Role) :
    w ∈ effort t sense a vedic role ↔ t = u ∧ sense = s ∧ a = r ∧ role = k ∧
      (vedic = true ∨ (r ≠ .approach ∧ r ≠ .milk)) := by
  rw [effort_eq, List.mem_ite_nil_right] at h ⊢
  obtain ⟨⟨rfl,rfl,_⟩,hw⟩ := h
  have uc (x : Cue) : x ∈ [Cue.isat,.dus,.su] := by cases x <;> decide
  have tr (x : Task) : x ∈ [Task.make,.eat,.drink,.give,.approach,.milk] := by
    cases x <;> decide
  constructor
  · rintro ⟨⟨rfl,rfl,hv⟩,hw'⟩
    obtain ⟨rfl,rfl⟩ := sample_distinct _ (uc u) _ (tr r) _ (uc t) _ (tr a) w hw hw'
    exact ⟨rfl,rfl,rfl,rfl,hv⟩
  · rintro ⟨rfl,rfl,rfl,rfl,hv⟩
    exact ⟨⟨rfl,rfl,hv⟩,hw⟩

example :
    forms .pit .masculine true .loc .sg =
      [((.gha,"ākhana"),"ākhane"),((.ghan,"ākhāna"),"ākhāne")] ∧
    forms .tool .masculine true .instr .sg =
      [((.gha,"ākhana"),"ākhanena"),((.ghan,"ākhāna"),"ākhānena")] ∧
    forms .net .neuter true .nom .sg = [] ∧
    forms .ford .masculine false .instr .sg = [((.ghan,"avatāra"),"avatāreṇa")] ∧
    forms .spread .masculine false .instr .sg = [] := by decide

example :
    forms .oil .masculine true .nom .sg = [((.ghan,"tailodaṅka"),"tailodaṅkaḥ")] ∧
    forms .water .masculine true .nom .sg = [((.lyut,"udakodañcana"),"udakodañcanaḥ")] ∧
    forms .net .masculine true .nom .sg = [((.ghan,"ānāya"),"ānāyaḥ")] := by decide

example :
    effort .isat .slight .make false .object = [] ∧
    effort .isat .easy .make false .instrument = [] ∧
    effort .dus .difficult .drink false .object = ["duṣpānaḥ"] ∧
    effort .su .easy .milk true .object = ["sudohanām"] ∧
    suffix .su .easy .milk false = some .khal ∧
    suffix .dus .difficult .milk true = some .khal := by decide

example :
    let gain : Change := ⟨[⟨false,true⟩],true,false⟩
    paired .su .easy .kr gain .object .object = ["svāḍhyaṅkaraḥ"] ∧
    paired .dus .difficult .bhu gain .agent .process = ["durāḍhyambhavam"] ∧
    paired .dus .difficult .bhu gain .agent .agent = [] ∧
    paired .su .easy .kr gain .agent .object = [] ∧
    paired .su .easy .kr {gain with overt := true} .object .object = [] ∧
    paired .su .easy .kr {gain with parts := [⟨true,true⟩]} .object .object = [] := by
  decide

/-- Both kinds of ambiguity occur in the same word. The long stem
and the singular never enter this list. -/
example : analyze .masculine true "ākhanau" =
    [(.tool,(.gha,"ākhana"),.nom,.du),(.tool,(.gha,"ākhana"),.acc,.du),
     (.pit,(.gha,"ākhana"),.nom,.du),(.pit,(.gha,"ākhana"),.acc,.du)] := by
  decide +kernel

end Panini.Derivation.PlaceNames
