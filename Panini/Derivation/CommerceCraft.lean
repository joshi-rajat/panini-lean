import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B088
import Panini.Batch.B089
import Panini.Batch.B090
import Panini.Batch.B126
import Panini.Batch.B131
import Panini.Batch.B158
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B194
import Panini.Grammar.Paradigm

/-!
# Dues, merchandise, skills and weapons

The inputs are lexical identities, case relations and a proposed meaning.
We test a closed selection of readings. In particular a sale of instruments
or weapons is a productive application of 4.4.51 to a stipulated situation.
A skill means playing the instrument. Ownership alone is insufficient.
The customary qualification is required for dharmya. Avakraya can be
customary or otherwise. We exclude hotṛ and additions in the vārttikas.
The Kāśikā gives the neuter and masculine witnesses used for the two dues.
Those genders are supplied for inflection, not inferred from 4.4.47–50.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.50.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.53.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.54.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.55.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.57.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.58.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.59.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.12.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.24.htm
-/

namespace Panini.Derivation.CommerceCraft
open Batch
open B063 (Case)
open B090 (Affix)

inductive Item where
  | tollHouse | shop | queen | patron | potr | udgatr | cake | salt
  | kisara | tagara | guggulu | turmeric | salalu
  | drum | vina | madduka | jharjhara
  | sword | wheel | bow | axe | spear | staff
  deriving DecidableEq, Repr

def items : List Item :=
  [.tollHouse, .shop, .queen, .patron, .potr, .udgatr, .cake, .salt,
   .kisara, .tagara, .guggulu, .turmeric, .salalu,
   .drum, .vina, .madduka, .jharjhara, .sword, .wheel, .bow, .axe, .spear, .staff]

theorem items_complete (x : Item) : x ∈ items := by cases x <;> decide

def Item.base : Item → String
  | .tollHouse => "SulkaSAlA" | .shop => "ApaRa" | .queen => "mahizI"
  | .patron => "yajamAna" | .potr => "potf" | .udgatr => "udgAtf"
  | .cake => "apUpa" | .salt => "lavaRa" | .kisara => "kiSara"
  | .tagara => "tagara" | .guggulu => "guggulu" | .turmeric => "haridrA"
  | .salalu => "SalAlu" | .drum => "mfdaNga" | .vina => "vIRA"
  | .madduka => "maqquka" | .jharjhara => "JarJara" | .sword => "asi"
  | .wheel => "cakra" | .bow => "Danus" | .axe => "paraSvaDa"
  | .spear => "Sakti" | .staff => "yazwi"

/-- SLP1 characters used here. -/
def iast (xs : List Char) : String :=
  String.join (xs.map fun c => match c with
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'E' => "ai"
    | 'O' => "au" | 'J' => "jh" | 'N' => "ṅ" | 'w' => "ṭ" | 'q' => "ḍ"
    | 'R' => "ṇ" | 'D' => "dh" | 'S' => "ś" | 'z' => "ṣ"
    | _ => String.singleton c)

def Item.name (x : Item) := iast x.base.data

inductive Sense where
  | due | levy | sale | play | weapon | ownership | living | mixture
  deriving DecidableEq, Repr

def readings : Item → List Sense
  | .tollHouse | .shop => [.due, .levy]
  | .queen | .patron | .potr | .udgatr => [.due]
  | .cake | .kisara | .tagara | .guggulu | .turmeric | .salalu => [.sale]
  | .salt => [.sale, .mixture]
  | .drum | .vina | .madduka | .jharjhara => [.sale, .play]
  | .bow | .spear => [.sale, .weapon, .living]
  | .sword | .wheel | .axe | .staff => [.sale, .weapon]

inductive Path where
  | overt (a : Affix)
  | lukThak
  deriving DecidableEq, Repr

/-- Generate at canonical support. No conversion of unrelated rules in
B088 or B089 into a ṭhak derivation is permitted. -/
def routes (x : Item) (r : Sense) : List Path :=
  let b := fun t => (B090.affixes x.name (B090.support t) t).map Path.overt
  match r with
  | .due => b .customaryDue
  | .levy => b (.levy true)
  | .sale => b (.possession .merchandise .gen)
  | .play => b (.possession .playing .gen)
  | .weapon => b (.possession .weapon .gen)
  | .ownership => b (.possession .object .gen)
  | .living => if B088.select .livelihood x.base = [.Wak] then [.overt .«ṭhak»] else []
  | .mixture => if B089.mixed .instr x.name = [.luk .thak] then [.lukThak] else []

def options (x : Item) (r : Sense) : List Path :=
  if r ∈ readings x then routes x r else []

structure Context where
  src : Case
  owner : Case := .gen
  customary : Bool := true
  deriving DecidableEq, Repr

def fits (c : Context) : Sense → Prop
  | .due => c.src = .gen ∧ c.customary = true
  | .levy => c.src = .gen
  | .living | .mixture => c.src = .instr
  | _ => c.src = .nom ∧ c.owner = .gen

instance (c : Context) (r : Sense) : Decidable (fits c r) := by
  cases r <;> unfold fits <;> infer_instance

def select (x : Item) (r : Sense) (c : Context) : List Path :=
  if fits c r then options x r else []

theorem productive (x : Item) (r : Sense) :
    options x r ≠ [] ↔ r ∈ readings x := by
  cases x <;> cases r <;> decide

theorem select_iff (x : Item) (r : Sense) (c : Context) :
    select x r c ≠ [] ↔ fits c r ∧ r ∈ readings x := by
  by_cases h : fits c r <;> simp [select, h, productive]

theorem noMerePossession (x : Item) (c : Context) :
    select x .ownership c = [] ∧
    B090.affixes x.name .nom (.possession .object .gen) = [] := by
  have h : Sense.ownership ∉ readings x := by cases x <;> decide
  simp [select, options, h, B090.affixes, B090.eligible]
/-!
## Local stem formation

Markers are supplied. In the ṭh series compute the allomorph on the
undeleted end of the base. Final u remains before consonantal ka. For
dhanus we supply the technical us division used at 7.3.51 and feed
its suffixal s to 8.3.59. Only the relevant ṛ + a contact is used.
The implementation of luk retains a history and applies no grading.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

def marker : Affix → B170.Marker
  | .«ṭhak» | .special .«īkak» => .kit
  | .special .«ṭhañ» | .special .«añ» => .nyit
  | .special .«aṇ» => .nit
  | _ => .plain

def ending (x : Item) (g : List Char) : Affix → List Char
  | .special .«añ» | .special .«aṇ» => ['a']
  | .special .«īkak» => ['I', 'k', 'a']
  | .special .«ṇya» => ['y', 'a']
  | _ =>
    if x = .bow then B173.thaSuffix (String.mk (g.dropLast.dropLast)) "us" ['W', 'a']
    else B173.thaSuffix (String.mk g) "" ['W', 'a']

def boundary (x : Item) (g suff : List Char) : List Char :=
  if x = .bow ∧ suff = ['k', 'a'] then
    let site := B194.inflect .affix [.sound .u] [.sound .k, .sound .a]
    match site with
    | [.sound .u, .sound .«ṣ», .sound .k, .sound .a] => g.dropLast ++ ['z']
    | _ => g
  else if g.getLast? = some 'f' ∧ suff = ['a'] then
    match B126.beforeVowel (.p .«ṛ») with
    | [.p .r] => g.dropLast ++ ['r']
    | _ => g
  else B158.aiEdit (.tad .other) g

def parts (x : Item) : Path → List Char × List Char
  | .lukThak => (x.base.data, [])
  | .overt a =>
    let g := B170.strengthen (.taddhita (marker a) false) x.base.data
    let s := ending x g a
    (boundary x g s, s)

def stem (x : Item) (p : Path) : String := iast ((parts x p).1 ++ (parts x p).2)

def forms (x : Item) (r : Sense) (c : Context) :=
  (select x r c).map (stem x)

structure History where
  x : Item
  r : Sense
  p : Path
  deriving DecidableEq, Repr

def histories : List History := items.flatMap fun x =>
  (readings x).flatMap fun r => (options x r).map (History.mk x r)

theorem generated (x : Item) (r : Sense) (p : Path) :
    ⟨x, r, p⟩ ∈ histories ↔ p ∈ options x r := by
  simp only [histories, List.mem_flatMap, List.mem_map, History.mk.injEq]
  constructor
  · rintro ⟨_, _, _, _, _, hp, rfl, rfl, rfl⟩
    exact hp
  · intro hp
    exact ⟨x, items_complete x, r, (productive x r).mp (List.ne_nil_of_mem hp),
      p, hp, rfl, rfl, rfl⟩

def History.word (h : History) := stem h.x h.p

def recover (w : String) := histories.filter fun h => h.word == w

def recoverIn (w : String) (c : Context) :=
  (recover w).filter fun h => decide (fits c h.r)

theorem recover_iff (w : String) (x : Item) (r : Sense) (p : Path) :
    ⟨x, r, p⟩ ∈ recover w ↔ p ∈ options x r ∧ stem x p = w := by
  simp [recover, generated, History.word]

theorem recoverIn_iff (w : String) (c : Context) (x : Item) (r : Sense) (p : Path) :
    ⟨x, r, p⟩ ∈ recoverIn w c ↔ p ∈ select x r c ∧ stem x p = w := by
  by_cases h : fits c r <;> simp [recoverIn, recover_iff, select, h]

theorem inverse (w : String) (c : Context) (x : Item) (r : Sense) :
    w ∈ forms x r c ↔ ∃ p, History.mk x r p ∈ recoverIn w c := by
  simp [forms, recoverIn_iff]
/-!
## Agreement and the limits of spelling alone

B090's sample spelling covers simple nuclei and u-final ṭh allomorphy.
The technical us case is evaluated separately. For silent ṭhak compare
the B089 material reading. A marker profile below records only the k
and ñ cases of B131. The other suffixes have no pitch prediction here.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.165.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
-/

def reference (h : History) : Option String :=
  match h.p with
  | .lukThak => B089.render h.x.name (.luk .thak)
  | .overt a => if h.x = .bow then some "dhānuṣka" else some (B090.sampleStem h.x.name a)

private theorem agreeAll :
    histories.all (fun h => decide (reference h = some h.word)) = true := by
  decide +kernel

-- connects: Panini.Batch.B090 | Panini.Batch.B170 | agreement | Every generated overt form within the simple spelling sample agrees with the independent IAST spelling after marker-sensitive grading.
-- connects: Panini.Batch.B158 | Panini.Batch.B173 | agreement | A ṭh allomorph observes the undeleted ending before the vowel edit in the simple sample.
theorem agreement (x : Item) (r : Sense) (a : Affix) (p : .overt a ∈ options x r) :
    stem x (.overt a) = if x = .bow then "dhānuṣka" else B090.sampleStem x.name a := by
  have h := of_decide_eq_true (List.all_eq_true.mp agreeAll _ ((generated x r _).mpr p))
  by_cases e : x = .bow <;> simp [reference, e, History.word] at h ⊢ <;> exact h.symm

def History.pitch (h : History) : Option B131.Trace :=
  let (b, s) := parts h.x h.p
  let apply := fun ms => B131.marked .taddhita ms (B131.nuclei (String.mk b))
    (B131.nuclei (String.mk s))
  match h.p with
  | .overt a =>
    match marker a with
    | .kit => apply [.k]
    | .nyit => apply [.nya]
    | _ => none
  | .lukThak => none

def accented (w : String) (t : B131.Trace) :=
  (recover w).filter fun h => decide (h.pitch = some t)

theorem accented_iff (w : String) (t : B131.Trace) (h : History) :
    h ∈ accented w t ↔ h ∈ histories ∧ h.word = w ∧ h.pitch = some t := by
  simp [accented, recover, and_assoc, and_comm, and_left_comm]

/-- A finite certificate comparing all pairs of distinct derivations
on the same spelling, irrespective of the source case. -/
def compatible (h k : History) : Prop :=
  (h.word == k.word) = true → h.x = k.x ∧ (h.p ≠ k.p → h.x = .axe ∧ h.pitch ≠ k.pitch)

instance (h k : History) : Decidable (compatible h k) := by
  unfold compatible
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem separation :
    histories.all (fun h => histories.all (fun k => decide (compatible h k))) = true := by
  decide +kernel

theorem spelling (w : String) (h k : History) (hh : h ∈ recover w) (hk : k ∈ recover w) :
    h.x = k.x ∧ (h.p ≠ k.p → h.x = .axe ∧ h.pitch ≠ k.pitch) := by
  simp only [recover, List.mem_filter, beq_iff_eq] at hh hk
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp separation h hh.1) k hk.1)
    (beq_iff_eq.mpr (hh.2.trans hk.2.symm))

theorem accentedUnique (w : String) (t : B131.Trace) (h k : History)
    (hh : h ∈ accented w t) (hk : k ∈ accented w t) :
    h.x = k.x ∧ h.p = k.p := by
  simp only [accented, List.mem_filter, decide_eq_true_eq] at hh hk
  have e := spelling w h k hh.1 hk.1
  exact ⟨e.1, Classical.byContradiction fun ne => (e.2 ne).2 (hh.2.trans hk.2.symm)⟩
/-! ## Inflection of the example dues -/

def genitive (customary : Bool := true) : Context := ⟨.gen, .gen, customary⟩
def possessed : Context := ⟨.nom, .gen, true⟩
def instrumental : Context := ⟨.instr, .gen, true⟩

def dues (x : Item) (r : Sense) (c : Context) (out : Case) : List String :=
  match r with
  | .due | .levy =>
    let gender := if r = .due then Grammar.Paradigm.Gender.neuter else .masc
    (forms x r c).flatMap fun w => Grammar.Paradigm.forms (String.mk w.data.dropLast) gender out .sg
  | _ => []

-- coverage: 4.4.47 | customaryDues | For the two revenue sites ṭhak with customary qualification yields the neuter example forms.
-- coverage: 4.4.50 | customaryDues | Custom is immaterial to avakraya, which shares the accusative with these customary dues.
-- connects: Panini.Batch.B090 | Panini.Grammar.Paradigm | customaryDues | Inflect the two illustrated readings with supplied genders, recovering the distinction only in the nominative of these two singular cells.
theorem customaryDues (x : Item) (hx : x = .shop ∨ x = .tollHouse) (customary : Bool) :
    let body := if x = .shop then "āpaṇik" else "śaulkaśālik"
    forms x .due (genitive false) = [] ∧
    select x .due (genitive true) = [.overt .«ṭhak»] ∧
    dues x .due (genitive true) .nom = [body ++ "am"] ∧
    dues x .levy (genitive customary) .nom = [body ++ "aḥ"] ∧
    dues x .due (genitive true) .acc = dues x .levy (genitive customary) .acc ∧
    dues x .due (genitive true) .acc = [body ++ "am"] := by
  rcases hx with rfl | rfl <;> cases customary <;> decide

-- coverage: 4.4.48 | dueChoice | The two selected mahiṣyādi dues are exactly the successful inputs yielding aṇ.
-- coverage: 4.4.49 | dueExceptions | The ṛ-final officiants give the two distinct añ histories after glide substitution.
-- connects: Panini.Batch.B090 | Panini.Batch.B126 | dueExceptions | A licensed ṛ-final due takes the prevocalic change before the surviving a of añ.
theorem dueExceptions :
    recover "māhiṣa" = [⟨.queen, .due, .overt (.special .«aṇ»)⟩] ∧
    recover "yājamāna" = [⟨.patron, .due, .overt (.special .«aṇ»)⟩] ∧
    recover "pautra" = [⟨.potr, .due, .overt (.special .«añ»)⟩] ∧
    recover "audgātra" = [⟨.udgatr, .due, .overt (.special .«añ»)⟩] ∧
    dues .queen .due (genitive true) .nom = ["māhiṣam"] ∧
    dues .potr .due (genitive true) .nom = ["pautram"] := by
  decide +kernel

theorem dueChoice (x : Item) (c : Context) (h : select x .due c ≠ []) :
    (.overt (.special .«aṇ») ∈ select x .due c ↔ x = .queen ∨ x = .patron) ∧
    (.overt (.special .«añ») ∈ select x .due c ↔ x.base.data.getLast? = some 'f') ∧
    (.overt .«ṭhak» ∈ select x .due c ↔ x = .tollHouse ∨ x = .shop) := by
  have hc := ((select_iff x .due c).mp h).1
  simp only [select, if_pos hc]
  cases x <;> decide

/-! ## Merchandise, perfumery and musical skills

For the seller stems tested here the ṣit route takes ṅīṣ. Where ṭhak
is licensed instead, its named-suffix rule takes ṅīp. The results retain
their different affix histories even though both feminine endings are ī.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
-/

def perfumers : List Item := [.kisara, .tagara, .guggulu, .turmeric, .salalu]

def feminine (x : Item) (c : Context) : List B065.Form :=
  if x ∈ perfumers then
    (select x .sale c).flatMap fun p =>
      let w := stem x p
      let b := String.mk (B158.aiEdit .feminineI w.data)
      match p with
      | .overt (.special .«ṣṭhan») => B065.markedOrGaura b (some 'ṣ')
      | .overt .«ṭhak» =>
        match B064.aChoice false .general .ordinary { stem := w, suffixName := "ṭhak" } with
        | .ngip => [B065.nip b]
        | _ => []
      | _ => []
  else []

-- coverage: 4.4.53 | sellers | Four kiśarādi sellers take exclusive ungraded ṣṭhan and give feminine ṅīṣ.
-- coverage: 4.4.54 | sellers | Both śalālu paths retain u before ka, with distinct vowel grades and feminine suffix identities.
-- coverage: 4.1.41 | sellers | Apply the ṣit condition to the five perfume derivations with ṣṭhan.
-- coverage: 4.1.15 | sellers | The competing ṭhak derivation of śālāluka takes ṅīp.
-- connects: Panini.Batch.B090 | Panini.Batch.B065 | sellers | Preserve the ṣ marker of the perfume seller suffix for feminine derivation.
-- connects: Panini.Batch.B064 | Panini.Batch.B065 | sellers | Compare the named ṭhak route and the ṣit route for feminine ī.
theorem sellers :
    perfumers.map (fun x => select x .sale possessed) =
      List.replicate 4 [.overt (.special .«ṣṭhan»)] ++ [[.overt (.special .«ṣṭhan»), .overt .«ṭhak»]] ∧
    perfumers.map (fun x => forms x .sale possessed) =
      [["kiśarika"], ["tagarika"], ["gugguluka"], ["haridrika"], ["śalāluka", "śālāluka"]] ∧
    perfumers.map (fun x => feminine x possessed) =
      [[B065.nis "kiśarik"], [B065.nis "tagarik"], [B065.nis "gugguluk"],
       [B065.nis "haridrik"], [B065.nis "śalāluk", B065.nip "śālāluk"]] ∧
    B065.stems (feminine .salalu possessed) = ["śalālukī", "śālālukī"] ∧
    feminine .salalu instrumental = [] := by decide +kernel

-- coverage: 4.4.24 | salt | Material salt in the instrumental mixture reading gives luk of ṭhak and an ungraded stem.
-- coverage: 4.4.52 | salt | The sale of the same substance gives ṭhañ alone and an initial accent.
-- connects: Panini.Batch.B089 | Panini.Batch.B090 | salt | Salt as an ingredient and salt as merchandise separate by case, overt suffix, grade and resulting stem.
theorem salt :
    recover "lavaṇa" = [⟨.salt, .mixture, .lukThak⟩] ∧
    select .salt .mixture instrumental = [.lukThak] ∧
    forms .salt .sale instrumental = [] ∧
    select .salt .sale possessed = [.overt (.special .«ṭhañ»)] ∧
    accented "lāvaṇika" (B131.firstHigh ['A','a','i','a']) =
      [⟨.salt, .sale, .overt (.special .«ṭhañ»)⟩] := by decide +kernel

-- coverage: 4.4.51 | merchandise | The cake merchant requires nominative support and genitive owner, with two wrong-case tests.
-- coverage: 4.4.55 | skillVsSale | Skilled players and sellers share the ṭhak outcome for all four instruments.
-- coverage: 4.4.56 | merchandise | Optional aṇ adds a separate spelling only on two instruments when playing them is the skill.
theorem merchandise :
    forms .cake .sale possessed = ["āpūpika"] ∧
    forms .cake .sale { possessed with owner := .dat } = [] ∧
    forms .cake .sale (genitive true) = [] ∧
    forms .drum .play possessed = ["mārdaṅgika"] ∧
    forms .vina .play possessed = ["vaiṇika"] ∧
    forms .madduka .play possessed = ["māḍḍuka", "māḍḍukika"] ∧
    forms .jharjhara .play possessed = ["jhārjhara", "jhārjharika"] ∧
    forms .madduka .sale possessed = ["māḍḍukika"] ∧
    forms .jharjhara .sale possessed = ["jhārjharika"] := by decide +kernel

theorem skillVsSale (x : Item) (h : .play ∈ readings x) (c : Context)
    (hc : fits c .play) :
    select x .sale c = [.overt .«ṭhak»] ∧
    select x .play c =
      (if x = .madduka ∨ x = .jharjhara then [.overt (.special .«aṇ»)] else []) ++
        select x .sale c := by
  have hs : fits c .sale := hc
  simp only [select, if_pos hc, if_pos hs]
  cases x <;> first | exact absurd h (by decide) | decide

/-! ## Weapons and accent -/

-- coverage: 4.4.12 | bow | Instrumental livelihood by the bow shares its surface stem with the weapon and sale derivations.
-- coverage: 4.4.57 | bow | Weapon ṭhak on asi, cakra and dhanus with a complete account of the bow histories.
-- coverage: 7.3.51 | bow | The supplied technical us ending of the bow licenses ka before internal ṣ substitution.
-- coverage: 8.3.59 | bow | The s of this suffixal us is internal before k and retroflexes after u.
-- connects: Panini.Batch.B088 | Panini.Batch.B090 | bow | Distinguish the livelihood route by instrumental support even on a spelling shared with two possession relations.
-- connects: Panini.Batch.B173 | Panini.Batch.B194 | bow | A consonantal allomorph after technical us creates the internal contact yielding dhānuṣka.
theorem bow :
    forms .sword .weapon possessed = ["āsika"] ∧
    forms .wheel .weapon possessed = ["cākrika"] ∧
    parts .bow (.overt .«ṭhak») = ("DAnuz".data, "ka".data) ∧
    recover "dhānuṣka" =
      [⟨.bow, .sale, .overt .«ṭhak»⟩, ⟨.bow, .weapon, .overt .«ṭhak»⟩,
       ⟨.bow, .living, .overt .«ṭhak»⟩] ∧
    recoverIn "dhānuṣka" instrumental = [⟨.bow, .living, .overt .«ṭhak»⟩] ∧
    recover "dhānusika" = [] := by decide +kernel

-- coverage: 4.4.58 | axe | Distinct accents identify the two suffixes of the weapon reading but the final accent still permits a sale.
-- coverage: 6.1.165 | axe | The k marker on ṭhak yields a final high on the derived axe stem.
-- coverage: 6.1.197 | axe | The ñ marker on ṭhañ yields an initial high on the homographic axe stem.
-- connects: Panini.Batch.B090 | Panini.Batch.B131 | axe | Competing ṭhañ and ṭhak feed marker-specific accent recovery after identical grade and allomorphy.
theorem axe :
    select .axe .weapon possessed = [.overt (.special .«ṭhañ»), .overt .«ṭhak»] ∧
    forms .axe .weapon possessed = ["pāraśvadhika", "pāraśvadhika"] ∧
    accented "pāraśvadhika" (B131.firstHigh ['A','a','a','i','a']) =
      [⟨.axe, .weapon, .overt (.special .«ṭhañ»)⟩] ∧
    accented "pāraśvadhika" (B131.lastHigh ['A','a','a','i','a']) =
      [⟨.axe, .sale, .overt .«ṭhak»⟩, ⟨.axe, .weapon, .overt .«ṭhak»⟩] ∧
    accented "pāraśvadhika" (B131.penultHigh ['A','a','a','i','a']) = [] := by
  decide +kernel

-- coverage: 4.4.59 | longVowel | Recover īkak on both weapon readings and exclude it for sale or livelihood of the spear.
-- connects: Panini.Batch.B088 | Panini.Batch.B090 | longVowel | Derivation from śakti as livelihood retains the short i where its weapon reading produces ī.
theorem longVowel :
    recover "śāktīka" = [⟨.spear, .weapon, .overt (.special .«īkak»)⟩] ∧
    recover "yāṣṭīka" = [⟨.staff, .weapon, .overt (.special .«īkak»)⟩] ∧
    recover "śāktika" =
      [⟨.spear, .sale, .overt .«ṭhak»⟩, ⟨.spear, .living, .overt .«ṭhak»⟩] ∧
    recover "yāṣṭika" = [⟨.staff, .sale, .overt .«ṭhak»⟩] ∧
    recoverIn "śāktīka" instrumental = [] ∧
    forms .spear .living instrumental = ["śāktika"] := by decide +kernel

def supportCase : Case → B090.Support
  | .nom => .nom | .acc => .acc | .gen => .gen | _ => .other

def roleSense : B090.Role → Sense
  | .merchandise => .sale
  | .playing => .play
  | .weapon => .weapon
  | .object => .ownership

-- coverage: 4.4.51 | possessionAgreement | All four possession roles in the lexical fragment project to the two relevant B090 case arguments.
theorem possessionAgreement (x : Item) (r : B090.Role) (c : Context) :
    select x (roleSense r) c =
      if roleSense r ∈ readings x then
        (B090.affixes x.name (supportCase c.src)
          (.possession r (supportCase c.owner))).map Path.overt
      else [] := by
  have hn : supportCase c.src = .nom ↔ c.src = .nom := by cases c.src <;> decide
  have hg : supportCase c.owner = .gen ↔ c.owner = .gen := by cases c.owner <;> decide
  have ho : Sense.ownership ∉ readings x := by cases x <;> decide
  cases r <;>
    simp [roleSense, select, fits, options, routes, B090.affixes, B090.support,
      B090.eligible, B090.policy, hn, hg, ho] <;>
    split <;> split <;> simp_all

end Panini.Derivation.CommerceCraft
