import Panini.Batch.B008
import Panini.Batch.B039
import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B123
import Panini.Batch.B152
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B173
import Panini.Batch.B198
import Panini.Grammar.Paradigm

/-!
# Agent nouns with the same overt endings

Use the Kāśikā restrictions of B039. We take one reading at a time,
with no nominal upapada. We add the Nyāsa's specific pra + du and
pra + nī control with ac. Other prefixes have no output here. A
blessing is a wish about the action. For that productive rule we
choose jīv, nand, the three performance roots, and nṛt and khan to
compare their ordinary vun with the artisan ṣvun. Applying the
productive rule to those last two gives model predictions.

SLP1 inside, IAST outside. The teaching form preserves the markers.
The nasal glide feature is supplied for yu and vu as in B159. Root
spellings are given after the initial treatment of nī, and gai has
already become gā. We use the local nasal deletion of rañj specified
for the artisan in the commentary. The cited thakan is used without iṭ.
We omit accent and other agent
suffixes. Empty lists are local exclusions. No parsing of an utterance
or general inference of a craft, skill or wish is assumed.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.145.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.149.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.150.htm
-/

namespace Panini.Derivation.CraftNouns

open Batch Grammar Integration
open B039 (Preverb Krt SimpleRoot Reading)
open B063 (Case Count)

/-! ## The choice and the markers

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
-/

def wishes : List SimpleRoot := [.jiv,.nand,.pru,.sr,.lu,.nrt,.khan]

def choices (r : SimpleRoot) (u : Reading) : List Krt :=
  if u = .blessing ∧ r ∉ wishes then []
  else if u = .ordinary ∧ (r = .du [.pra] ∨ r = .ni [.pra]) then [.ac]
  else B039.agent r u

private def retroN := B008.Phone.c (.stop .retroflex .nasal)
private def dentalN := B008.Phone.c (.stop .dental .nasal)
private def retroT := B008.Phone.c (.stop .retroflex .voiceless)
private def kSound := B008.Phone.c (.stop .velar .voiceless)

open B008 (Phone oral)

def citation : Krt → List Phone
  | .na => [retroN,oral .a]
  | .ac => [oral .a,.c (.stop .palatal .voiceless)]
  | .ka => [kSound,oral .a]
  | .thakan => [.c (.stop .dental .voicelessAsp),oral .a,kSound,oral .a,dentalN]
  | .nyut => [retroN,.c .y,oral .u,retroT]
  | .shvun => [.c .ss,.c .v,oral .u,dentalN]
  | .vun => [.c .v,oral .u,dentalN]
  | .an => [oral .a,retroN]
  | .tak => [retroT,oral .a,kSound]

def markers (a : Krt) : List Phone :=
  (B008.analyse (.affix false false) (citation a)).flatMap B008.Piece.lost

private def letter? : Phone → Option Char
  | .v .a _ false => some 'a'
  | .v .u _ false => some 'u'
  | .c .v => some 'v'
  | .c .y => some 'y'
  | .c (.stop .velar .voiceless) => some 'k'
  | .c (.stop .dental .voicelessAsp) => some 'T'
  | _ => none

def overt (a : Krt) := B008.surface (.affix false false) (citation a)

def exponent (a : Krt) : List Char :=
  B159.glideAffix (a ∈ [Krt.shvun,.vun,.nyut]) ((overt a).filterMap letter?)

def gradeMarker (a : Krt) : B170.Marker :=
  if retroN ∈ markers a then .nit
  else if kSound ∈ markers a then .kit
  else .plain

-- connects: Panini.Batch.B008 | Panini.Batch.B159 | common_ending | Apply the same glide substitution to the two distinct vu histories and a different one to yu.
-- coverage: 7.1.1 | common_ending | Vun and ṣvun both expose aka, ṇyuṭ exposes ana and thakan keeps thaka.
-- coverage: 1.3.6 | common_ending | Initial ṣ disappears from ṣvun while remaining available in the history.
theorem common_ending :
    markers .shvun = [.c .ss,dentalN] ∧ markers .vun = [dentalN] ∧
    overt .shvun = overt .vun ∧ exponent .shvun = "aka".toList ∧
    exponent .vun = "aka".toList ∧ exponent .nyut = "ana".toList ∧
    exponent .thakan = "Taka".toList := by decide

-- connects: Panini.Batch.B008 | Panini.Batch.B170 | markers_iff | The same exponent a covers the ṇ, k and unmarked grade decisions.
theorem markers_iff (a : Krt) :
    (overt a).length = ((overt a).filterMap letter?).length ∧
    (gradeMarker a = .nit ↔ a = .na ∨ a = .nyut ∨ a = .an) ∧
    (gradeMarker a = .kit ↔ a = .ka ∨ a = .tak) ∧
    (exponent a = ['a'] ↔ a ∈ [Krt.na,.ka,.ac,.an,.tak]) := by
  cases a <;> decide


/-! ## The base and the junction

B152 treats n in the underlying ranj before assimilation. The choice
of deletion here comes from 3.1.145. For ṇyuṭ we use the general
condition on a marked kṛt before adding y, since ṇyuṭ itself is
outside the affix inventory of B172. Only the four combinations of
ec with a are needed. For pra + nī the citation has original ṇ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.14.htm
-/

def iast (s : List Char) : String :=
  String.mk (s.flatMap fun c => match c with
    | 'A' => ['ā'] | 'I' => ['ī'] | 'U' => ['ū'] | 'f' => ['ṛ']
    | 'K' => ['k','h'] | 'T' => ['t','h'] | 'R' => ['ṇ'] | x => [x])

private def grahLetter? : B123.Phone → Option Char
  | .con .g => some 'g' | .con .r => some 'r' | .con .h => some 'h'
  | .vow .rv => some 'f' | .vow .a => some 'a' | _ => none

def bases (r : SimpleRoot) (a : Krt) : List (List Char) :=
  match r with
  | .grah =>
    let mark := if gradeMarker a = .kit then B123.Marker.kit else .plain
    [(B123.atMarker mark B123.grah).text.filterMap grahLetter?]
  | .ranj => B152.editN "ranj".toList (if a = .shvun then .drop else .keep)
  | .other => []
  | _ =>
    let name := match r with
      | .du _ => "du" | .ni _ => "nI" | .nrt => "nft" | .khan => "Kan"
      | .sing => "gA" | .haLeave | .haGo => "hA"
      | .pru => "pru" | .sr => "sf" | .lu => "lU" | .jiv => "jIv" | .nand => "nand"
      | _ => ""
    [name.toList]

def grade (a : Krt) (s : List Char) : List Char :=
  if gradeMarker a = .nit then
    let high := B170.strengthen (.ordinary (gradeMarker a)) s
    if s.getLast? = some 'A' then B172.perform high (.augment 'y') else high
  else
    B175.regular s .simple {
      kind := .ardha, first := (exponent a).head (by cases a <;> decide)
      rest := (exponent a).tail, mark := if gradeMarker a = .kit then .kit else .free }

private def ec? : Char → Option Sound
  | 'e' => some .e | 'o' => some .o | 'E' => some .ai | 'O' => some .au
  | _ => none

def junction (left right : List Char) : List Char :=
  match left.reverse, right with
  | x :: xs, 'a' :: _ =>
    match ec? x with
    | none => left ++ right
    | some vowel =>
      let link := (B126.ecExpansion vowel).map fun p =>
        if p = .aa then 'A' else B175.code p.radical
      xs.reverse ++ link ++ right
  | _, _ => left ++ right

def prefixForms (r : SimpleRoot) (xs : List Char) : List (List Char) :=
  match r with
  | .du [.pra] => ["pra".toList ++ xs]
  | .ni [.pra] =>
    (B198.initialN .pra true "RI" (String.mk xs.tail)).map String.toList
  | .du (_ :: _) | .ni (_ :: _) => []
  | _ => [xs]

structure Trace where
  suffix : Krt
  graded : List Char
  joined : List Char
  deriving DecidableEq, Repr

def Trace.stem (t : Trace) : String := iast t.joined

def build (r : SimpleRoot) (a : Krt) : List Trace :=
  (bases r a).flatMap fun root =>
    let g := grade a root
    (prefixForms r (junction g (exponent a))).map fun s => ⟨a,g,s⟩

def generate (r : SimpleRoot) (u : Reading) : List Trace :=
  (choices r u).flatMap (build r)

def stems (r : SimpleRoot) (u : Reading) : List String :=
  (generate r u).map Trace.stem

-- connects: Panini.Batch.B039 | Panini.Batch.B170 | prefix_contrast | Blocking ṇa leaves the cited pra controls with guṇa, the bare roots with vṛddhi.
-- connects: Panini.Batch.B175 | Panini.Batch.B198 | prefix_contrast | With pra, guṇa and the e to ay change of nī precede retroflexion of its initial n.
-- coverage: 3.1.142 | prefix_contrast | Only bare du and nī take ṇa, with ac for the specific pra controls and no fallback for longer lists here.
-- coverage: 7.2.115 | prefix_contrast | Ṇa grades final u and ī to au and ai before the a junction.
-- coverage: 6.1.78 | prefix_contrast | Before a the four ec vowels give av, ay, āv and āy in the two prefix contrasts.
-- coverage: 8.4.14 | prefix_contrast | Original ṇ in nī after linked pra gives praṇaya.
theorem prefix_contrast (ps : List Preverb) :
    stems (.du ps) .ordinary =
      (if ps = [] then ["dāva"] else if ps = [.pra] then ["pradava"] else []) ∧
    stems (.ni ps) .ordinary =
      (if ps = [] then ["nāya"] else if ps = [.pra] then ["praṇaya"] else []) := by
  match ps with
  | [] => decide
  | [p] => cases p <;> decide
  | _ :: _ :: _ => simp [stems, generate, choices, B039.agent]

-- connects: Panini.Batch.B123 | Panini.Batch.B170 | grah_bases | The kit branch vocalizes the glide, the ṇit branch lengthens a, and ac retains the short a.
-- coverage: 6.1.16 | grah_bases | Of these three affixes only ka causes grah to give gṛh.
-- coverage: 7.2.116 | grah_bases | The penultimate a of grah receives vṛddhi before ṇa.
theorem grah_bases :
    build .grah .na = [⟨.na,"grAh".toList,"grAha".toList⟩] ∧
    build .grah .ac = [⟨.ac,"grah".toList,"graha".toList⟩] ∧
    build .grah .ka = [⟨.ka,"gfh".toList,"gfha".toList⟩] := by decide


/-! ## Reading a word made from grah

Ordinary masculine for the two agent formations, neuter for a
building. Exclude the separate metonymic masculine plural in the
commentary. Assume the ordinary short-a paradigm at pause.
-/

def inflect (g : Paradigm.Gender) (c : Case) (n : Count) (s : String) : List String :=
  (Retroflex.base? s).toList.flatMap fun b => Paradigm.forms b g c n

def words (r : SimpleRoot) (u : Reading) (c : Case) (n : Count) : List String :=
  (stems r u).flatMap (inflect (if r = .grah ∧ u = .house then .neuter else .masc) c n)

private theorem parser (s b : String) (g : Paradigm.Gender) (c : Case) (n : Count)
    (h : Retroflex.base? s = some b) :
    inflect g c n s = Paradigm.forms b g c n := by simp [inflect,h]

-- connects: Panini.Batch.B039 | Panini.Grammar.Paradigm | grah_forms | The three histories have the same overt suffix but determine distinct stem changes and the dwelling gender.
-- coverage: 3.1.143 | grah_forms | Unrestricted grah has both agent stems, with just grāha in the aquatic use and graha for a celestial body.
-- coverage: 3.1.144 | grah_forms | Dwelling ka displaces both alternatives, giving neuter gṛha through all ordinary cells.
theorem grah_forms (u : Reading) (c : Case) (n : Count) :
    words .grah u c n = match u with
    | .ordinary => Paradigm.forms "grāh" .masc c n ++ Paradigm.forms "grah" .masc c n
    | .aquatic => Paradigm.forms "grāh" .masc c n
    | .celestial => Paradigm.forms "grah" .masc c n
    | .house => Paradigm.forms "gṛh" .neuter c n
    | _ => [] := by
  have bases_eq : stems .grah u = match u with
      | .ordinary => ["grāha","graha"] | .aquatic => ["grāha"]
      | .celestial => ["graha"] | .house => ["gṛha"] | _ => [] := by
    cases u with
    | performance good _ => cases good <;> rfl
    | _ => rfl
  rw [words, bases_eq]
  cases u <;> simp [parser "grāha" "grāh" .masc c n (by decide),
    parser "graha" "grah" .masc c n (by decide), parser "gṛha" "gṛh" .neuter c n (by decide)]

/-- Form hypotheses are for arbitrary case and number. The same word
can first be tested against the three independent paradigms. -/
-- connects: Panini.Batch.B123 | Panini.Grammar.Paradigm | grah_inverse | The root vowel contrast survives every case and number, leaving only the predictable ambiguities with ordinary usage.
theorem grah_inverse (u : Reading) (c : Case) (n : Count) (w : String) :
    (w ∈ Paradigm.forms "grāh" .masc c n →
      (w ∈ words .grah u c n ↔ u = .ordinary ∨ u = .aquatic)) ∧
    (w ∈ Paradigm.forms "grah" .masc c n →
      (w ∈ words .grah u c n ↔ u = .ordinary ∨ u = .celestial)) ∧
    (w ∈ Paradigm.forms "gṛh" .neuter c n → (w ∈ words .grah u c n ↔ u = .house)) := by
  have hh : w ∈ Paradigm.forms "grāh" .masc c n → w.data[2]? = some 'ā' := by
    intro h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  have hs : w ∈ Paradigm.forms "grah" .masc c n → w.data[2]? = some 'a' := by
    intro h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  have hn : w ∈ Paradigm.forms "gṛh" .neuter c n → w.data[2]? = some 'h' := by
    intro h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  rw [grah_forms]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have short := mt hs (by rw [hh h]; decide)
    have neuter := mt hn (by rw [hh h]; decide)
    cases u <;> simp [h,short,neuter]
  · have long := mt hh (by rw [hs h]; decide)
    have neuter := mt hn (by rw [hs h]; decide)
    cases u <;> simp [h,long,neuter]
  · have long := mt hh (by rw [hn h]; decide)
    have short := mt hs (by rw [hn h]; decide)
    cases u <;> simp [h,long,short]


/-! ## Professional terms and female agents

For the craft, performance and blessing inputs only. These are
principal simple stems, with no independent lexical feminine exception.
Ṭ and ṣ tests use the markers from the original analysis. For a direct
ṭāp extension, the default pre-k change is blocked by the Kāśikā
supplement under 7.3.45 for vun in a blessing. The Tattvabodhinī
on 3.1.150 also explicitly gives jīvakā. The Kāśikā gives nandakā
as well. We extend this condition to the other five wish roots as
model predictions. The feminine output is a stem, before inflection.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.150.htm

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
-/

def label : Krt → String
  | .na => "ṇa" | .an => "aṇ" | .ka => "ka" | .ac => "ac"
  | .shvun => "ṣvun" | .thakan => "thakan" | .nyut => "ṇyuṭ"
  | .vun => "vun" | .tak => "ṭak"

def route (t : Trace) : B064.Route :=
  let mark := if .c .ss ∈ markers t.suffix then some 'ṣ' else none
  if (B065.markedOrGaura (t.stem.dropRight 1) mark).isEmpty then
    B064.fromSuffix (label t.suffix) (retroT ∈ markers t.suffix)
  else .ngis

/-- Ordinary treatment before consulting the semantic context. -/
def female (t : Trace) : List String :=
  let left := t.stem.dropRight 1
  match route t with
  | .ngis => [B065.spell (B065.nis left)]
  | .ngip => [B065.spell (B065.nip left)]
  | .tap =>
    match t.joined.reverse with
    | 'a' :: 'k' :: 'a' :: rest =>
      (B173.feminine (String.mk rest.reverse) .simple).map fun w => iast w.toList
    | _ => []
  | _ => []

/-- A wish retains the a before k in a direct ṭāp extension of vun.
The same suffix in the performance reading follows the ordinary rule. -/
def wishFemale (t : Trace) : List String :=
  match t.suffix,route t,t.joined.reverse with
  | .vun,.tap,'a' :: 'k' :: 'a' :: rest => [iast (rest.reverse ++ ['a','k','A'])]
  | _,_,_ => female t

def partner (u : Reading) (t : Trace) : List String :=
  match u with
  | .blessing => wishFemale t
  | .artisan | .performance .. => female t
  | _ => []

def feminine (r : SimpleRoot) (u : Reading) : List String :=
  (generate r u).flatMap (partner u)

-- connects: Panini.Batch.B008 | Panini.Batch.B065 | marker_feminine | The ṣ marker still licenses ṅīṣ after the original sign has become invisible in the stem.
-- coverage: 4.1.41 | marker_feminine | For a simple ṣvun outcome, the ṣ test forces the regular feminine ī, independently of the lexical list.
theorem marker_feminine (t : Trace) (h : t.suffix = .shvun) :
    route t = .ngis ∧ female t = [t.stem.dropRight 1 ++ "ī"] := by
  have hr : route t = .ngis := by
    have hm : Phone.c .ss ∈ markers .shvun := by decide
    simp only [route,h,hm,if_true,(B065.marker_and_list _ _).1]
    rfl
  rw [hr, female, hr]
  exact ⟨rfl,rfl⟩

-- connects: Panini.Batch.B039 | Panini.Batch.B152 | artisan | Only the rañj craft has the special penultimate nasal deletion here.
-- connects: Panini.Batch.B064 | Panini.Batch.B173 | artisan | The thakan branch takes direct āp and the pre-k edit. The ṭ of ṇyuṭ instead gives ṅīp.
-- coverage: 3.1.145 | artisan | Restricted ṣvun yields nartaka, khanaka and rajaka, each with an ī feminine.
-- coverage: 3.1.146 | artisan | Only the singing profession realizes thakan, with gāthaka and gāthikā.
-- coverage: 3.1.147 | artisan | Alongside thakan the singer retains a distinct ṇyuṭ outcome, gāyana and gāyanī.
-- coverage: 4.1.15 | artisan | The ṭ marker of the singing ṇyuṭ formation yields feminine gāyanī.
-- coverage: 7.3.44 | artisan | Direct ṭāp on gāthaka changes the short a before the suffixal k to i.
-- coverage: 7.3.86 | artisan | The short penultimate ṛ of nṛt receives guṇa before ṣvun, yielding nartaka.
theorem artisan (r : SimpleRoot) :
    (stems r .artisan, feminine r .artisan) = match r with
    | .nrt => (["nartaka"], ["nartakī"])
    | .khan => (["khanaka"], ["khanakī"])
    | .ranj => (["rajaka"], ["rajakī"])
    | .sing => (["gāthaka","gāyana"], ["gāthikā","gāyanī"])
    | _ => ([],[]) := by
  cases r <;> rfl

theorem singer_history :
    (generate .sing .artisan).map (fun t => (t.suffix,t.stem,route t)) =
      [(.thakan,"gāthaka",.tap),(.nyut,"gāyana",.ngip)] := by decide

-- connects: Panini.Batch.B039 | Panini.Batch.B065 | same_word | Even all masculine inflectional cells can hide the different suffixes, while the feminine forms differ.
theorem same_word (r : SimpleRoot) (h : r = .nrt ∨ r = .khan) (c : Case) (n : Count) :
    (generate r .artisan).map Trace.suffix = [.shvun] ∧
    (generate r .blessing).map Trace.suffix = [.vun] ∧
    words r .artisan c n = words r .blessing c n ∧
    words r .artisan c n ≠ [] ∧
    feminine r .artisan ≠ feminine r .blessing := by
  have tables (s : SimpleRoot) (hs : s = .nrt ∨ s = .khan) :
      words s .artisan c n =
        Paradigm.forms (if s = .nrt then "nartak" else "khanak") .masc c n := by
    have eq : stems s .artisan = [if s = .nrt then "nartaka" else "khanaka"] := by
      rcases hs with rfl | rfl <;> decide
    rw [words,eq]
    rcases hs with rfl | rfl <;>
      simp [parser "nartaka" "nartak" .masc c n (by decide),
        parser "khanaka" "khanak" .masc c n (by decide)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rcases h with rfl | rfl <;> decide
  · rcases h with rfl | rfl <;> decide
  · rcases h with rfl | rfl <;> rfl
  · rw [tables _ h]
    exact Paradigm.forms_ne_nil _ _ _ _
  · rcases h with rfl | rfl <;> decide


/-! ## Performance and wishes

The number of further acts concerns the same performer. It is
independent of the grammatical number of the agents.
-/

-- connects: Panini.Batch.B039 | Panini.Batch.B175 | wish_stems | With vun a final ik receives guṇa while the long internal ī of jīv remains long.
-- coverage: 3.1.150 | wish_stems | In these seven wishes, including the action readings of jīv and nand, the root takes vun without requiring skilled execution.
-- coverage: 7.3.84 | wish_stems | Final u, ṛ and ū in the vun inputs give guṇa before the junction.
theorem wish_stems (r : SimpleRoot) :
    (stems r .blessing,feminine r .blessing) = match r with
    | .pru => (["pravaka"],["pravakā"])
    | .sr => (["saraka"],["sarakā"])
    | .lu => (["lavaka"],["lavakā"])
    | .jiv => (["jīvaka"],["jīvakā"])
    | .nand => (["nandaka"],["nandakā"])
    | .nrt => (["nartaka"],["nartakā"])
    | .khan => (["khanaka"],["khanakā"])
    | _ => ([],[]) := by
  cases r <;> rfl

/-- Counterfactual baseline with only the ordinary 7.3.44 operation.
It cannot distinguish the two readings of vun. -/
def regularWish (r : SimpleRoot) := (generate r .blessing).flatMap female

theorem regular_wish_stems (r : SimpleRoot) :
    (stems r .blessing,regularWish r) = match r with
    | .pru => (["pravaka"],["pravikā"])
    | .sr => (["saraka"],["sarikā"])
    | .lu => (["lavaka"],["lavikā"])
    | .jiv => (["jīvaka"],["jīvikā"])
    | .nand => (["nandaka"],["nandikā"])
    | .nrt => (["nartaka"],["nartikā"])
    | .khan => (["khanaka"],["khanikā"])
    | _ => ([],[]) := by
  cases r <;> rfl

theorem corrected (r : SimpleRoot) :
    regularWish r ≠ feminine r .blessing ↔ r ∈ wishes := by
  cases r <;> first | decide +kernel | simp [regularWish,feminine,generate,choices,wishes]

-- connects: Panini.Batch.B039 | Panini.Batch.B159 | performance | Even the full suffix and phonology traces agree for the two uses of vun on the overlap.
-- coverage: 3.1.149 | performance | Successful performance even once admits vun on pru, sṛ and lū. Any number of unsuccessful repetitions leaves the branch empty.
theorem performance (r : SimpleRoot) (well : Bool) (extra : Nat) :
    generate r (.performance well extra) =
      if well ∧ (r = .pru ∨ r = .sr ∨ r = .lu) then generate r .blessing else [] := by
  cases r <;> cases well <;> rfl

-- connects: Panini.Batch.B039 | Panini.Grammar.Paradigm | performance_inverse | For any word from the wish branch, characterize exactly the rival performance readings, throughout the inflectional paradigm.
theorem performance_inverse (r : SimpleRoot) (well : Bool) (extra : Nat)
    (c : Case) (n : Count) (w : String) (hw : w ∈ words r .blessing c n) :
    w ∈ words r (.performance well extra) c n ↔
      well = true ∧ (r = .pru ∨ r = .sr ∨ r = .lu) := by
  simp only [words,stems,performance,reduceCtorEq,and_false,if_false] at hw ⊢
  split
  · rename_i h
    exact iff_of_true hw h
  · rename_i h
    simp [h]

/-! ## From hāyana to a numeral compound

The Nyāsa on 3.1.148 distinguishes two hā roots. Only the time
reading supplies the year unit in this extension. Take an already
licensed numeral bahuvrīhi of two or three years, in the feminine.
The age reading is biological. The control is the example of a hall.
The age-specific ṇatva after tri uses the supplementary prescription
reported under 4.1.27, together with B198 for phonological reach.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.27.htm
-/

-- connects: Panini.Batch.B039 | Panini.Batch.B172 | rice_and_year | The same y augment appears in both hā analyses with ṇyuṭ, giving the same word with different lexical requirements.
-- coverage: 3.1.148 | rice_and_year | Only the appropriate hā root produces hāyana in each interpretation. Thakan does not extend with ṇyuṭ.
-- coverage: 7.3.33 | rice_and_year | Both long-ā bases receive y with the marked kṛt, producing hāyana.
theorem rice_and_year (r : SimpleRoot) :
    stems r .rice = (if r = .haLeave then ["hāyana"] else []) ∧
    stems r .year = (if r = .haGo then ["hāyana"] else []) ∧
    (generate r .rice).map Trace.suffix = (if r = .haLeave then [.nyut] else []) ∧
    (generate r .year).map Trace.suffix = (if r = .haGo then [.nyut] else []) := by
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

inductive Years where
  | two | three
  deriving DecidableEq, Repr

def Years.text : Years → String
  | .two => "dvi"
  | .three => "tri"

def attachYear (d : Years) (age : Bool) (t : Trace) : List String :=
  let options := B064.bahu [.numeral] t.stem age .ordinary
  match t.joined.reverse with
  | 'a' :: 'n' :: xs =>
    options.flatMap fun route =>
      let vowel := if route = .ngip then "I" else "A"
      let treatment := if age && d == .three then B198.Treatment.change else .keep
      (B198.edit d.text (String.mk xs.reverse) vowel treatment).map fun s => iast s.toList
  | _ => []

def years (r : SimpleRoot) (u : Reading) (d : Years) (age : Bool) : List String :=
  if u = .year then (generate r u).flatMap (attachYear d age) else []

def Years.feminine (d : Years) (age : Bool) : String :=
  d.text ++ "hāya" ++ (if d = .three ∧ age then "ṇ" else "n") ++
    (if age then "ī" else "ā")

-- connects: Panini.Batch.B039 | Panini.Batch.B064 | year_compound | The calendar sense alone feeds the feminine numeral bahuvrīhi, despite identical input spellings.
-- connects: Panini.Batch.B064 | Panini.Batch.B198 | year_compound | Age changes both the feminine suffix and, following tri, the nasal of hāyana.
-- coverage: 4.1.27 | year_compound | Two and three in the biological age sense give ṅīp. With a hall ṭāp survives and n stays dental.
theorem year_compound (r : SimpleRoot) (u : Reading) (d : Years) (age : Bool) :
    years r u d age =
      if u = .year ∧ r = .haGo then [d.feminine age] else [] := by
  by_cases h : u = .year
  · subst u
    cases r <;> cases d <;> cases age <;> rfl
  · simp [years,h]

theorem year_inverse (r : SimpleRoot) (u : Reading) (a b : Years) (age test : Bool) :
    b.feminine test ∈ years r u a age ↔
      u = .year ∧ r = .haGo ∧ a = b ∧ age = test := by
  rw [year_compound]
  split
  · rename_i h
    rw [and_iff_right h.1, and_iff_right h.2]
    cases a <;> cases b <;> cases age <;> cases test <;> decide
  · rename_i h
    exact iff_of_false (List.not_mem_nil) (fun hg => h ⟨hg.1,hg.2.1⟩)


/-! ## Inverse search

Collapse the unbounded repetition index because it changes no decision.
An optional feminine observation must come from the very same derivation
as the observed short-a stem. In particular the two singing routes
cannot be cross-paired. -/

def roots : List SimpleRoot :=
  [.du [], .du [.pra], .ni [], .ni [.pra], .grah, .nrt, .khan, .ranj, .sing,
   .haLeave, .haGo, .pru, .sr, .lu, .jiv, .nand]

def readings : List Reading :=
  [.ordinary,.aquatic,.celestial,.house,.artisan,.rice,.year,
   .performance true 0,.performance false 0,.blessing]

def canonical : Reading → Reading
  | .performance well _ => .performance well 0
  | u => u

def candidates : List (SimpleRoot × Reading) :=
  roots.flatMap fun r => readings.map (r,·)

def analyse (w : String) (f : Option String := none) : List (SimpleRoot × Reading) :=
  candidates.filter fun (r,u) =>
    (generate r u).any fun t =>
      t.stem == w && (match f with
        | none => true
        | some y => (partner u t).contains y)

theorem repeat_irrelevant (r : SimpleRoot) (u : Reading) :
    generate r (canonical u) = generate r u ∧ partner (canonical u) = partner u := by
  cases u <;> exact ⟨rfl,rfl⟩

private theorem in_roots (r : SimpleRoot) (u : Reading)
    {t : Trace} (h : t ∈ generate r u) : r ∈ roots := by
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp h
  cases r with
  | du ps =>
    match ps with
    | [] | [.pra] => decide
    | [p] => cases p <;> first | decide | simp [build,bases,prefixForms] at ht
    | _ :: _ :: _ => simp [build,bases,prefixForms] at ht
  | ni ps =>
    match ps with
    | [] | [.pra] => decide
    | [p] => cases p <;> first | decide | simp [build,bases,prefixForms] at ht
    | _ :: _ :: _ => simp [build,bases,prefixForms] at ht
  | other => simp [build,bases] at ht
  | _ => decide

-- connects: Panini.Batch.B039 | Panini.Batch.B065 | analyse_iff | Exact inverse on arbitrary prefix lists and repetition counts, including linked female and male evidence from the same suffix.
theorem analyse_iff (w : String) (f : Option String) (r : SimpleRoot) (u : Reading) :
    (r,canonical u) ∈ analyse w f ↔
      ∃ t ∈ generate r u, t.stem = w ∧ ∀ y, f = some y → y ∈ partner u t := by
  have hu : canonical u ∈ readings := by
    cases u with
    | performance well _ => cases well <;> simp only [canonical] <;> decide
    | _ => decide
  have hc : (r,canonical u) ∈ candidates ↔ r ∈ roots := by
    simp [candidates,hu]
  rw [analyse,List.mem_filter, hc]
  obtain ⟨he,hp⟩ := repeat_irrelevant r u
  simp only [he,hp, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  cases f <;> simp only [true_and,and_true, List.contains_iff_mem, reduceCtorEq, false_implies,
    implies_true, Option.some.injEq, forall_eq']
  all_goals
    exact ⟨And.right,fun h => ⟨by obtain ⟨_,ht,_⟩ := h; exact in_roots r u ht,h⟩⟩


theorem short_inverse (w : String) (r : SimpleRoot) (u : Reading) :
    (r,canonical u) ∈ analyse w ↔ w ∈ stems r u := by
  rw [analyse_iff]
  simp [stems]

theorem paired_evidence (w f : String) (r : SimpleRoot) (u : Reading)
    (h : (r,canonical u) ∈ analyse w (some f)) :
    w ∈ stems r u ∧ f ∈ feminine r u := by
  obtain ⟨t,ht,hw,hf⟩ := (analyse_iff ..).mp h
  exact ⟨List.mem_map.mpr ⟨t,ht,hw⟩, List.mem_flatMap.mpr ⟨t,ht,hf f rfl⟩⟩

theorem hidden_suffix :
    analyse "nartaka" = [(.nrt,.artisan),(.nrt,.blessing)] ∧
    analyse "nartaka" (some "nartakī") = [(.nrt,.artisan)] ∧
    analyse "nartaka" (some "nartakā") = [(.nrt,.blessing)] ∧
    analyse "nartaka" (some "nartikā") = [] := by decide

theorem singer_correlation :
    analyse "gāthaka" (some "gāthikā") = [(.sing,.artisan)] ∧
    analyse "gāyana" (some "gāyanī") = [(.sing,.artisan)] ∧
    analyse "gāthaka" (some "gāyanī") = [] ∧
    analyse "gāyana" (some "gāthikā") = [] := by decide

theorem distinguishing_pair :
    analyse "jīvaka" (some "jīvakā") = [(.jiv,.blessing)] ∧
    analyse "nandaka" (some "nandakā") = [(.nand,.blessing)] ∧
    analyse "jīvaka" (some "jīvikā") = [] ∧
    analyse "nandaka" (some "nandikā") = [] ∧
    analyse "pravaka" (some "pravikā") = [(.pru,.performance true 0)] ∧
    analyse "pravaka" (some "pravakā") = [(.pru,.blessing)] := by decide +kernel

theorem irreducible :
    analyse "pravaka" = [(.pru,.performance true 0),(.pru,.blessing)] ∧
    analyse "hāyana" = [(.haLeave,.rice),(.haGo,.year)] := by decide

example : words .grah .ordinary .nom .sg = ["grāhaḥ","grahaḥ"] ∧
    words .grah .house .nom .pl = ["gṛhāṇi"] ∧
    words .grah .house .acc .sg = ["gṛham"] ∧
    "grāhaḥ" ∉ words .grah .celestial .nom .sg := by decide

example : words (.du []) .ordinary .nom .sg = ["dāvaḥ"] ∧
    words (.ni [.pra]) .ordinary .nom .sg = ["praṇayaḥ"] ∧
    words (.du [.pra,.pra]) .ordinary .nom .sg = [] ∧
    words .sing .artisan .nom .sg = ["gāthakaḥ","gāyanaḥ"] := by decide

example : years .haLeave .rice .three true = [] ∧
    years .haGo .year .two true = ["dvihāyanī"] ∧
    years .haGo .year .three true = ["trihāyaṇī"] ∧
    years .haGo .year .three false = ["trihāyanā"] := by decide

example : stems .pru (.performance true 0) = ["pravaka"] ∧
    stems .pru (.performance false 500) = [] ∧
    stems .jiv (.performance true 500) = [] ∧
    stems .jiv .blessing = ["jīvaka"] := by decide

end Panini.Derivation.CraftNouns
