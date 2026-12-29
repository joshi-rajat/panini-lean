import Panini.Batch.B030
import Panini.Batch.B076
import Panini.Batch.B078
import Panini.Batch.B079
import Panini.Batch.B084
import Panini.Batch.B131
import Panini.Batch.B132
import Panini.Grammar.Paradigm
import Panini.Derivation.AngaChange

/-!
# Residence, ancestral origin and devotion in the same case frame

Use three independent lists of facts about a person. Case and facts
are checked against the *input* stem even if the eventual base changes.
The result is a stem or a masculine nominative at pause. A separate
comparison measures independent accent for the ika and aka examples.
The caller supplies the intended lexical reading and whether a place is
a mountain. The following contrasts are restricted to the illustrated
senses and words. No general gaṇa completion, inference of identity from
a name, accent after declension or text parsing.

Kāśikā ad loc. including the account of exceptions and negative
examples. On 94 we follow the reading śālāturīya with long ī of the
Kaumudī and the chaṇ treatment in B084.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.94.htm
* https://sanskritvidya.com/panini/4/3/94
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.100.htm
-/

namespace Panini.Derivation.DevotionForms

open Panini.Batch Panini.Grammar
open B084 (Affix Plan Profile ObjectKind Country)

inductive Sense where
  | residence | origin | devotion
  deriving DecidableEq, Repr

/-- Convert the relevant sounds of these IAST names for tests on the
initial nucleus and the country lexicon. No hiatus of a with i or u. -/
private def encode : List Char → List Char
  | [] => []
  | 'a' :: 'u' :: cs => 'O' :: encode cs
  | 'a' :: 'i' :: cs => 'E' :: encode cs
  | 'd' :: 'h' :: cs => 'D' :: encode cs
  | 'ā' :: cs => 'A' :: encode cs | 'ī' :: cs => 'I' :: encode cs
  | 'ū' :: cs => 'U' :: encode cs | 'ṛ' :: cs => 'f' :: encode cs
  | 'ṇ' :: cs => 'R' :: encode cs | 'ṅ' :: cs => 'N' :: encode cs
  | c :: cs => c :: encode cs

structure Base where
  name : String
  kind : ObjectKind
  mountain : Bool := false
  deriving DecidableEq, Repr

/-- Earlier śaiṣika alternatives are restricted here to the human
kacchādi branch and the ordinary vṛddha test. No special eastern
e/o treatment or extra vāhīka, landscape or locality rules are used.
The dedicated territorial operation for rulers is checked below. -/
def Base.prior (x : Base) : Affix :=
  let s := encode x.name.toList
  let place := x.kind == .place
  if B079.fromCountry (String.mk s) place .person = some .vuY then .«vuñ»
  else if .cha ∈ B078.basic s (if place then .otherPlace else .nonPlace)
    then .cha else .«aṇ»

def Sense.facts (u : Profile) : Sense → List String
  | .residence => u.current
  | .origin => u.ancestral
  | .devotion => u.devotion

def supported (x : Base) (s : Sense) : Bool :=
  s == .devotion || x.kind == .place

abbrev Licensed (u : Profile) (c r : B084.Case) (x : Base) (s : Sense) :=
  supported x s = true ∧ c = .nom ∧ r = .gen ∧ x.name ∈ s.facts u

def select (u : Profile) (c r : B084.Case) (x : Base) (s : Sense) : Option Plan :=
  if !supported x s then none else
  match s with
  | .residence => B084.residence u c r x.name x.prior
  | .origin => B084.origin u c r x.name x.mountain x.prior
  | .devotion => B084.devotion u c r x.name x.kind x.prior

def proposal (x : Base) (arms : Bool) : Sense → Plan
  | .residence => B084.attach x.name x.prior
  | .origin => B084.attach x.name (B084.originAffix x.name x.mountain arms x.prior)
  | .devotion => B084.preferred x.name x.kind x.prior

theorem select_iff (u : Profile) (c r : B084.Case) (x : Base) (s : Sense) (p : Plan) :
    select u c r x s = some p ↔ Licensed u c r x s ∧ proposal x u.livesByArms s = p := by
  cases h : supported x s
  · simp [select, Licensed, h]
  · cases s <;> simp [select, h, B084.residence_iff, B084.origin_iff, B084.devotion_iff,
      Licensed, Sense.facts, proposal, and_assoc]

/-- Extend B084's a/i sample with the u + a junction. For Sindhu and
Varṇu the human vuñ gives the same graded beginning before -aka.
See the saindhavaka control on 4.2.134.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.134.htm -/
def realize (p : Plan) : Option String :=
  if p.stem ∈ ["sindhu", "varṇu"] ∧ !p.luk then
    match p.suffix with
    | .«aṇ» => some (B076.aStem p.stem)
    | .«vuñ» => some (B076.aStem p.stem ++ "ka")
    | _ => none
  else B084.simpleStem p

def forms (u : Profile) (c r : B084.Case) (x : Base) (s : Sense)
    (count : Nat := 1) : List String :=
  let words := do
    let p ← select u c r x s
    let stem ← realize p
    Paradigm.derive? stem .masc .nom count
  words.getD []

def surface (x : Base) (arms : Bool) (s : Sense) (n : Nat) : List String :=
  ((realize (proposal x arms s)).bind fun stem => Paradigm.derive? stem .masc .nom n).getD []

def recover (u : Profile) (c r : B084.Case) (x : Base) (n : Nat) (w : String) :
    List Sense :=
  [.residence, .origin, .devotion].filter fun s => w ∈ forms u c r x s n

-- coverage: 4.3.89 | recover_iff | The residence reading of the observed nominative requires the current location and retains the earlier suffix.
-- coverage: 4.3.90 | recover_iff | The origin reading tests the ancestral location and applies the origin-specific suffixes.
-- coverage: 4.3.95 | recover_iff | Devotion uses its own fact list and accepts non-geographical objects under the same case conditions.
-- connects: Panini.Batch.B084 | Panini.Grammar.Paradigm | recover_iff | An arbitrary masculine nominative query recovers exactly the licensed readings with a matching declension.
theorem recover_iff (u : Profile) (c r : B084.Case) (x : Base) (n : Nat)
    (w : String) (s : Sense) :
    s ∈ recover u c r x n w ↔
      Licensed u c r x s ∧ w ∈ surface x u.livesByArms s n := by
  have all : s ∈ [Sense.residence, .origin, .devotion] := by cases s <;> decide
  simp only [recover, List.mem_filter, all, true_and, decide_eq_true_eq]
  by_cases h : Licensed u c r x s
  · have hi := (select_iff u c r x s _).mpr ⟨h, rfl⟩
    rw [iff_true_intro h, true_and, forms, hi]
    rfl
  · have hi : select u c r x s = none := by
      cases e : select u c r x s with
      | none => rfl
      | some p => exact False.elim (h ((select_iff ..).mp e).1)
    rw [iff_false_intro h, false_and, forms, hi]
    exact iff_false_intro (List.not_mem_nil)

/-! ## When does the spelling identify the relation?

The first two place names are repeated in all three Kāśikā examples.
The following two normally receive the human vuñ. For origin the
explicit aṇ of 93 blocks it, making the difference audible. -/

inductive Seat where
  | srughna | mathura | sindhu | varnu
  deriving DecidableEq, Repr

def Seat.base (l : Seat) : Base :=
  ⟨match l with
    | .srughna => "srughna" | .mathura => "mathurā"
    | .sindhu => "sindhu" | .varnu => "varṇu", .place, false⟩

def Seat.word : Seat → String
  | .srughna => "sraughnaḥ" | .mathura => "māthuraḥ"
  | .sindhu => "saindhavakaḥ" | .varnu => "vārṇavakaḥ"

def Seat.ancestor : Seat → String
  | .srughna => "sraughnaḥ" | .mathura => "māthuraḥ"
  | .sindhu => "saindhavaḥ" | .varnu => "vārṇavaḥ"

-- coverage: 4.2.134 | shared | Human vuñ supplies the ordinary residence and devotion basis of the two kacchādi names.
-- connects: Panini.Batch.B079 | Panini.Batch.B084 | shared | In exactly the two kacchādi examples the ancestral rule suppresses the expected vuñ.
theorem shared (l : Seat) (arms : Bool) (s : Sense) :
    (l.base.prior = .«vuñ» ↔ l = .sindhu ∨ l = .varnu) ∧
    surface l.base arms s 1 = [if s = .origin then l.ancestor else l.word] ∧
    (l.word = l.ancestor ↔ l = .srughna ∨ l = .mathura) := by
  cases l <;> cases arms <;> cases s <;> decide

/-- No inference from devotion to residence or from residence to
ancestry. For an ancestor's word the two extra interpretations are
possible exactly on the first two stems and with independent evidence. -/
theorem ambiguity_iff (u : Profile) (c r : B084.Case) (l : Seat) (s : Sense) :
    s ∈ recover u c r l.base 1 l.ancestor ↔
      c = .nom ∧ r = .gen ∧ l.base.name ∈ s.facts u ∧
      (s = .origin ∨ l = .srughna ∨ l = .mathura) := by
  have ready : supported l.base s = true := by cases s <;> cases l <;> decide
  rw [recover_iff, (shared l u.livesByArms s).2.1]
  have h := (shared l u.livesByArms s).2.2
  by_cases hs : s = .origin
  · subst s
    simp [Licensed, ready]
  · simp [Licensed, ready, hs, ← h, and_assoc, eq_comm]

def place (s : String) (mountain : Bool := false) : Base := ⟨s, .place, mountain⟩

-- coverage: 4.3.91 | arms_iff | Ancestral Hṛdgola gives the plural hṛdgolīyāḥ only on the mountain and arms reading.
-- coverage: 4.3.92 | arms_iff | Śaṇḍika retains ñya even where the mountain and arms conditions coincide.
theorem arms_iff (u : Profile) (c r : B084.Case) (m : Bool) :
    (.origin ∈ recover u c r (place "hṛdgola" m) 3 "hṛdgolīyāḥ" ↔
      c = .nom ∧ r = .gen ∧ "hṛdgola" ∈ u.ancestral ∧ m = true ∧ u.livesByArms = true) ∧
    surface (place "śaṇḍika" m) u.livesByArms .origin 1 = ["śāṇḍikyaḥ"] := by
  rw [recover_iff]
  have he (b : Bool) : "hṛdgolīyāḥ" ∈ surface (place "hṛdgola" m) b .origin 3 ↔
      m = true ∧ b = true := by cases m <;> cases b <;> decide
  rw [he]
  constructor
  · simp [Licensed, supported, place, Sense.facts, and_assoc]
  · cases m <;> cases e : u.livesByArms <;> decide

def specialOrigins : List String :=
  ["śaṇḍika", "sarvasena", "sindhu", "varṇu", "takṣaśilā",
   "tūdī", "śalātura", "varmatī", "kūcavāra"]

-- coverage: 4.3.93 | ancestral_forms | The Sindhu and Takṣaśilā groups give aṇ and añ and include the u-final junction.
-- coverage: 4.3.94 | ancestral_forms | The four ordered pairs produce the distinct masculine nominatives in ḍhak, chaṇ, ḍhañ and yak order.
-- connects: Panini.Batch.B076 | Panini.Batch.B084 | ancestral_forms | Supply the missing u to av junction for the inherited country stems and check the ordered exceptions with their markers.
theorem ancestral_forms (arms : Bool) :
    specialOrigins.map (fun x =>
      ((proposal (place x) arms .origin).suffix, surface (place x) arms .origin 1)) =
      [(.«ñya», ["śāṇḍikyaḥ"]), (.«ñya», ["sārvasenyaḥ"]), (.«aṇ», ["saindhavaḥ"]),
       (.«aṇ», ["vārṇavaḥ"]), (.«añ», ["tākṣaśilaḥ"]), (.«ḍhak», ["taudeyaḥ"]),
       (.«chaṇ», ["śālāturīyaḥ"]), (.«ḍhañ», ["vārmateyaḥ"]), (.yak, ["kaucavāryaḥ"])] := by
  cases arms <;> decide

/-! ## Devotion

The personal-name interpretation of Vāsudeva includes the deity in
the Kāśikā. The tagged gotra and kṣatriya readings below are established
usage. Treat bahulam as the recorded distribution, without freely
adding vuñ on every member of those semantic classes. -/

inductive Focus where
  | apupa | payasa | summer | devadatta | maharaja | vasudeva | arjuna
  | aupagava | kapatava | panina | nakula | sahadeva | samba | paurava
  deriving DecidableEq, Repr

def Focus.base : Focus → Base
  | .apupa => ⟨"apūpa", .inanimate, false⟩
  | .payasa => ⟨"pāyasa", .inanimate, false⟩
  | .summer => ⟨"grīṣma", .period, false⟩
  | .devadatta => ⟨"devadatta", .person, false⟩
  | .maharaja => ⟨"mahārāja", .person, false⟩
  | .vasudeva => ⟨"vāsudeva", .person, false⟩
  | .arjuna => ⟨"arjuna", .person, false⟩
  | .aupagava => ⟨"aupagava", .gotra, false⟩
  | .kapatava => ⟨"kāpaṭava", .gotra, false⟩
  | .panina => ⟨"pāṇina", .gotra, false⟩
  | .nakula => ⟨"nakula", .«kṣatriyaName», false⟩
  | .sahadeva => ⟨"sahadeva", .«kṣatriyaName», false⟩
  | .samba => ⟨"sāmba", .«kṣatriyaName», false⟩
  | .paurava => ⟨"paurava", .«kṣatriyaName», false⟩

def Focus.reference : Focus → Affix × String
  | .apupa => (.«ṭhak», "āpūpikaḥ") | .payasa => (.«ṭhak», "pāyasikaḥ")
  | .summer => (.«aṇ», "graiṣmaḥ") | .devadatta => (.«aṇ», "daivadattaḥ")
  | .maharaja => (.«ṭhañ», "māhārājikaḥ")
  | .vasudeva => (.vun, "vāsudevakaḥ") | .arjuna => (.vun, "arjunakaḥ")
  | .aupagava => (.«vuñ», "aupagavakaḥ") | .kapatava => (.«vuñ», "kāpaṭavakaḥ")
  | .panina => (.cha, "pāṇinīyaḥ") | .nakula => (.«vuñ», "nākulakaḥ")
  | .sahadeva => (.«vuñ», "sāhadevakaḥ") | .samba => (.«vuñ», "sāmbakaḥ")
  | .paurava => (.cha, "pauravīyaḥ")

-- coverage: 4.3.96 | devotee | Ṭhak replaces both ordinary aṇ and vṛddha cha on food, excluding the time and person readings.
-- coverage: 4.3.97 | devotee | Mahārāja as an object of devotion selects ṭhañ and yields māhārājikaḥ.
-- coverage: 4.3.98 | devotee | Vāsudeva and Arjuna both use vun and retain their first vowel.
-- coverage: 4.3.99 | devotee | Two family and three warrior names take vuñ while pāṇina and paurava stay with cha.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | devotee | The prior depends on the first vowel and survives only outside the listed devotion prescriptions.
theorem devotee (x : Focus) (arms : Bool) :
    (proposal x.base arms .devotion).suffix = x.reference.1 ∧
    surface x.base arms .devotion 1 = [x.reference.2] ∧
    ((proposal x.base arms .devotion).suffix = x.base.prior ↔
      x = .summer ∨ x = .devadatta ∨ x = .panina ∨ x = .paurava) := by
  cases x <;> cases arms <;> decide

theorem devotee_iff (x : Focus) (u : Profile) (c r : B084.Case) (s : Sense) (w : String) :
    s ∈ recover u c r x.base 1 w ↔
      s = .devotion ∧ c = .nom ∧ r = .gen ∧ x.base.name ∈ u.devotion ∧ w = x.reference.2 := by
  rw [recover_iff]
  have k : x.base.kind ≠ .place := by cases x <;> decide
  cases s <;> simp [Licensed, supported, k, (devotee x u.livesByArms).2.1, Sense.facts, and_assoc]

/-! In the Nyāsa ad 97, ṭhañ places the peak initially and a hypothetical
ṭhak would place it finally. In the discussion ad 98, vun and vuñ
coincide in sound *and* accent on Vāsudeva. Test these claims against
the independently computed marker rules on the realized vowel list.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.165.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritvidya.com/panini/4/3/98
-/

def pitch (a : Affix) (xs : List Char) : Option (List Bool) :=
  let k := xs.length - 2
  let mark (m : B131.It) :=
    (B131.marked .taddhita [m] (xs.take k) (xs.drop k)).map fun t => t.map Prod.snd
  match a with
  | .«ṭhak» => mark .k
  | .«ṭhañ» | .«vuñ» => mark .nya
  | .vun => some ((B132.byMarker (k - 1) 2 "vun").map (· == .udatta))
  | _ => none

def heard (p : Plan) : Option (String × List Bool) := do
  let stem ← realize p
  let peaks ← pitch (← p.visible) ((encode stem.toList).filter B131.isVowel)
  return (stem, peaks)

-- coverage: 6.1.165 | contrast_ika | Kit ṭhak produces the final peak of āpūpika and differs from ṭhañ on the same mahārāja base.
-- connects: Panini.Batch.B084 | Panini.Batch.B131 | contrast_ika | The two plans coincide in all segmental material but yield different independent accent patterns.
theorem contrast_ika :
    let p := proposal Focus.maharaja.base false .devotion
    let alt := B084.attach p.stem .«ṭhak»
    realize p = realize alt ∧
    heard p = some ("māhārājika", [true, false, false, false, false]) ∧
    heard alt = some ("māhārājika", [false, false, false, false, true]) ∧
    heard (proposal Focus.apupa.base false .devotion) =
      some ("āpūpika", [false, false, false, true]) := by decide

-- coverage: 6.1.197 | contrast_aka | Vun and vuñ induce the same initial accent, even where a hypothetical vuñ would change the first vowel.
-- connects: Panini.Batch.B131 | Panini.Batch.B132 | contrast_aka | Compare ñit and nit accent computations on identical and distinct vowel grades.
theorem contrast_aka :
    let v := proposal Focus.vasudeva.base false .devotion
    let a := proposal Focus.arjuna.base false .devotion
    let initial := [true, false, false, false]
    heard v = some ("vāsudevaka", initial ++ [false]) ∧
    heard v = heard (B084.attach v.stem .«vuñ») ∧
    heard a = some ("arjunaka", initial) ∧
    heard (B084.attach a.stem .«vuñ») = some ("ārjunaka", initial) := by decide

/-! ## Computing the plural comparison of 4.3.100

Supply the ruler reading and the conventional tadrāja derivation of
the four rulers (aṇ for the first three and ñyaṅ for Vṛji). Their own
masculine plural loses the affix. Compute that form even where the
actual source is singular or dual. Compare against the country table.
A negative test with another plural or an ordinary non-ruler means only
that the transfer is absent. No claim for the general fallback there.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.100.htm
-/

open B063 (Count)

def individuals : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

/-- The identity of the affix is immaterial to the tadrāja loss test.
Use aṇ as a probe, since ñyaṅ itself is absent from B030's inventory. -/
def lost (k : Country) (n : Count) : Bool :=
  (B030.plural k.stem .other .tadraja .aN ⟨individuals n, .stem, .masculine⟩ []).isEmpty

theorem probe_independent (k : Country) (n : Count) (a : B030.Taddhita) :
    B030.plural k.stem .other .tadraja a ⟨individuals n, .stem, .masculine⟩ [] = [] ↔
      lost k n = true := by
  rw [B030.tadrajaPlural]
  cases k <;> cases n <;> decide

def ruler (k : Country) (n : Count) : String :=
  if lost k n then k.stem
  else if k = .«vṛji» then B076.strip (B076.strong k.stem) ++ "ya"
  else B076.aStem k.stem

/-- The nominative of the ruler being referred to, separately from the
nominative of the devotee. Restore the i-stem inflection for Vṛji. -/
def rulers (k : Country) (n : Count) : List String :=
  let s := ruler k n
  if s.toList.getLast? = some 'i' then AngaChange.decline (B076.strip s) .masc n
  else Paradigm.forms (B076.strip s) .masc .nom n

-- coverage: 2.4.62 | actual_iff | The four masculine ruler plurals lose tadrāja, unlike singulars and duals, yielding the country plurals.
-- connects: Panini.Batch.B030 | Panini.Derivation.AngaChange | actual_iff | After plural loss Vṛji needs the i-stem nominative plural, not the thematic ending of vārjya.
-- connects: Panini.Batch.B030 | Panini.Batch.B084 | actual_iff | Compute the plural string used by the ruler transfer test and compare the independently stored geographical forms.
theorem actual_iff (k : Country) (n : Count) :
    (ruler k n = k.stem ↔ n = .pl) ∧
    (k.plural ∈ rulers k n ↔ n = .pl) ∧ rulers k .pl = [k.plural] := by
  cases k <;> cases n <;> decide

/-- Independently derive the transferred plan on the *territorial*
lexically plural reading. -/
def territorial (k : Country) : List Plan :=
  (B078.country (encode k.stem.toList) .otherPlace .country .lexicalPlural).filterMap fun
    | .vuY => some (B084.attach k.stem .«vuñ»)
    | .kan => some (B084.attach k.stem .kan)
    | _ => none

def regional (k : Country) (n : Count) (king : Bool) (plural : String) : Base :=
  ⟨ruler k n, .regional k king plural, false⟩

def byRuler (k : Country) (n : Count) : Base :=
  regional k n true ((rulers k .pl).headD "")

def loyal : Country → String
  | .«aṅga» => "āṅgakaḥ" | .«vaṅga» => "vāṅgakaḥ"
  | .madra => "madrakaḥ" | .«vṛji» => "vṛjikaḥ"

-- coverage: 4.2.125 | territorial_eq | The lexically plural territory supplies vuñ to the two eastern examples even though the bases lack initial vṛddhi.
-- coverage: 4.2.131 | territorial_eq | The independent district computation selects kan on Madra and Vṛji.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | territorial_eq | All four stored transfer plans agree with new applications of district selection to the territorial names.
theorem territorial_eq (k : Country) :
    territorial k = [k.plan] ∧
    (k.plan.suffix = .kan ↔ k = .madra ∨ k = .«vṛji») ∧
    (realize k.plan).bind (fun s => Paradigm.derive? s .masc .nom 1) = some [loyal k] := by
  cases k <;> decide

-- coverage: 4.3.100 | transfer_iff | Both ruler status and matching plural are necessary even with singular or dual input, transferring affix and base together.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | transfer_iff | Compare against the independently selected geographical plan and exclude coincidence with the ordinary earlier suffix.
theorem transfer_iff (k : Country) (n : Count) (king : Bool) (pl : String) (b : Bool) :
    proposal (regional k n king pl) b .devotion ∈ territorial k ↔
      king = true ∧ pl = k.plural := by
  rw [(territorial_eq k).1, List.mem_singleton]
  simp only [proposal, regional, B084.ruler_transfer]
  split
  · simp_all
  · rename_i h
    rw [iff_false_intro h, iff_false]
    intro eq
    have hs := congrArg Plan.suffix eq
    simp [B084.attach, Base.prior, B079.fromCountry] at hs
    cases k <;> split at hs <;> contradiction

/-- Holding the marker fixed isolates the *base* part of the transfer.
The wrong base can be masked by vuñ in two territories. -/
theorem restoration_audible (k : Country) (n : Count) :
    realize (B084.attach (ruler k n) k.plan.suffix) ≠ realize k.plan ↔
      n ≠ .pl ∧ (k = .madra ∨ k = .«vṛji») := by
  cases k <;> cases n <;> decide

theorem actual_output (k : Country) (n : Count) (b : Bool) :
    surface (byRuler k n) b .devotion 1 = [loyal k] := by
  have he : proposal (byRuler k n) b .devotion ∈ territorial k := by
    rw [byRuler, transfer_iff, (actual_iff k n).2.2]
    exact ⟨rfl, rfl⟩
  rw [(territorial_eq k).1, List.mem_singleton] at he
  rw [surface, he, (territorial_eq k).2.2]
  rfl

def identify (w : String) : Option Country :=
  [Country.«aṅga», .«vaṅga», .madra, .«vṛji»].find? fun k => w == loyal k

theorem identify_iff (w : String) (k : Country) :
    identify w = some k ↔ w = loyal k := by
  constructor
  · intro h
    exact eq_of_beq (List.find?_some (p := fun y => w == loyal y) h)
  · rintro rfl
    cases k <;> decide

/-- Recover the country, but keep every number licensed by the profile.
The profile mentions the original ruler stem under the proposed number. -/
def candidates (u : Profile) (c r : B084.Case) (k : Country) (w : String) : List Count :=
  [.sg, .du, .pl].filter (fun n => Sense.devotion ∈ recover u c r (byRuler k n) 1 w)

-- connects: Panini.Batch.B030 | Panini.Batch.B078 | candidates_iff | Country identity is recoverable, but number survives only through profile facts on the pre-transfer stem.
theorem candidates_iff (u : Profile) (c r : B084.Case) (k : Country)
    (w : String) (n : Count) :
    n ∈ candidates u c r k w ↔
      c = .nom ∧ r = .gen ∧ ruler k n ∈ u.devotion ∧ identify w = some k := by
  have all : n ∈ [Count.sg, .du, .pl] := by cases n <;> decide
  simp only [candidates, List.mem_filter, all, true_and, decide_eq_true_eq,
    recover_iff, actual_output, List.mem_singleton, identify_iff]
  simp [Licensed, supported, byRuler, regional, Sense.facts, and_assoc]

/-- The inverse search can avoid inflecting every candidate separately. -/
theorem candidates_eq (u : Profile) (c r : B084.Case) (k : Country) (w : String) :
    candidates u c r k w =
      [Count.sg, .du, .pl].filter (fun n =>
        c = .nom ∧ r = .gen ∧ ruler k n ∈ u.devotion ∧ identify w = some k) := by
  unfold candidates
  apply List.filter_congr
  intro n hn
  have h := candidates_iff u c r k w n
  simp only [candidates, List.mem_filter, hn, true_and, decide_eq_true_eq] at h
  exact decide_eq_decide.mpr h

example :
    candidates {devotion := ["mādra"]} .nom .gen .madra "madrakaḥ" = [.sg, .du] ∧
    candidates {devotion := ["madra"]} .nom .gen .madra "madrakaḥ" = [.pl] ∧
    candidates {devotion := ["vṛji", "vārjya"]} .nom .gen .«vṛji» "vṛjikaḥ" =
      [.sg, .du, .pl] ∧
    candidates {devotion := ["vārjya"]} .nom .gen .«vṛji» "vārjyakaḥ" = [] ∧
    candidates {devotion := ["vāṅga"]} .gen .nom .«vaṅga» "vāṅgakaḥ" = [] := by
  simp only [candidates_eq]
  decide

end Panini.Derivation.DevotionForms
