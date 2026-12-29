import Panini.Derivation.PastSpeech
import Panini.Derivation.AffixSurvival
import Panini.Derivation.RepeatedActions
import Panini.Batch.B001
import Panini.Batch.B166
import Panini.Batch.B057
import Panini.Batch.B058
import Panini.Batch.B062
import Panini.Batch.B174
import Panini.Batch.B194

/-!
# What information survives 3.4.94–101?

Keep the initial augment of leṭ separate from the initial vowel of
the termination. The ṅit comparison is ordinary laṅ. Start with
regular tiṅ agreement in the two padas, excluding person exchanges,
special substitutions for jhi, and accent. An optional operation is
recorded only if it can affect the chosen ending. The intermediate
outputs are phones before stem contact, jh substitution and pause.
Their complete enumeration is a morphological calculation. Attested
word derivations below use narrower lexical and register conditions.

Kāśikā ad 3.4.94–101, especially the pairs karavaite / karavaithe,
karavāva / karavāvaḥ, and the laṅ examples of pac
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/चतुर्थः_पादः
Nyāsa on position, scope of ā, and the exclusion at 96
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.96.htm
-/

namespace Panini.Derivation.LetEndings

open Panini.Batch Panini.Grammar
open B018 (Pada Person Vacana)
open Personal (Agreement Party spell)
open B062 (Sounds)

structure Slot where
  pada : Pada
  person : Person
  number : Vacana
  deriving DecidableEq, Repr

def Slot.agreement (i : Slot) : Agreement := ⟨i.person,i.number⟩

inductive Edit where
  | raiseE | dropI | dropS
  deriving DecidableEq, Repr

def optional : Slot → Option Edit
  | ⟨.parasmai,_,.eka⟩ | ⟨.parasmai,.prathama,.bahu⟩ => some .dropI
  | ⟨.parasmai,.uttama,_⟩ => some .dropS
  | ⟨.parasmai,_,_⟩ => none
  | ⟨.atmane,.prathama,.dvi⟩ | ⟨.atmane,.madhyama,.dvi⟩ => none
  | _ => some .raiseE

/-- A single slot enables at most one switch in addition to quantity. -/
def vedic (i : Slot) (long alternate : Bool) : Sounds :=
  let edit := if alternate then optional i else none
  B062.subjunctive long (edit == some .raiseE) (edit == some .dropI) (edit == some .dropS)
    (Personal.to62 i.pada) (Personal.person62 i.person) (Personal.number62 i.number)

def ngit (i : Slot) : Sounds :=
  B062.secondary (Personal.to62 i.pada) (Personal.person62 i.person) (Personal.number62 i.number)

def variants (i : Slot) : List (Bool × Bool) :=
  [false,true].flatMap fun long =>
    (if (optional i).isSome then [false,true] else [false]).map (long, ·)

def selectEdit (i : Slot) (e a s : Bool) : Bool :=
  match optional i with
  | none => false | some .raiseE => e | some .dropI => a | some .dropS => s

-- coverage: 3.4.95 | canonical | Both middle duals beginning in ā block the optional final change. Their ai is already present on the base path.
-- coverage: 3.4.96 | canonical | In each of the other seven middle positions only the e to ai choice affects the termination.
-- coverage: 3.4.97 | canonical | Only the three active singulars and active third plural respond to the i switch.
-- coverage: 3.4.98 | canonical | Only active first dual and plural respond to the s switch.
theorem canonical (i : Slot) (l e a s : Bool) :
    let alt := selectEdit i e a s
    (l,alt) ∈ variants i ∧
    vedic i l alt = B062.subjunctive l e a s (Personal.to62 i.pada)
      (Personal.person62 i.person) (Personal.number62 i.number) := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> cases e <;> cases a <;> cases s <;>
    exact ⟨by cases l <;> decide, rfl⟩

-- coverage: 3.4.94 | counts | Combining the two lengths with just the effective ending alternatives yields two or four distinct records.
theorem counts (i : Slot) :
    let words := (variants i).map fun z => vedic i z.1 z.2
    words.Nodup ∧ words.length = if (optional i).isSome then 4 else 2 := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> decide

/-- Compare the ending inventory that tracks markers with the one that
tracks elision. jh must expand on the latter side for active third plural.
The middle side of B061 is deliberately at the unexpanded stage. -/
def joint (i : Slot) : String :=
  if i.pada = .parasmai then
    VerbalStem.spellEnding (B159.jhEdit (.simple ['a']) (VerbalStem.encode (spell (ngit i)).data))
  else spell (ngit i)

-- connects: Panini.Batch.B061 | Panini.Batch.B062 | agreement | Independent laṅ implementations agree in all positions after reconciling jh.
-- connects: Panini.Batch.B062 | Panini.Batch.B159 | agreement | Jhi with i removed feeds the non-reduplicated ant replacement.
theorem agreement (i : Slot) (r : String) :
    (B061.forms (.ordinary r) .lang (Personal.to61 i.pada) (Personal.slot i.agreement)).map
      (fun z => (z.1,z.2.text)) = [(r,joint i)] := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> rfl

/-! ## Complete inverse for pre-contact ending records -/

def slots : List Slot :=
  [Pada.parasmai,.atmane].flatMap fun p =>
    [Person.prathama,.madhyama,.uttama].flatMap fun h =>
      [Vacana.eka,.dvi,.bahu].map (Slot.mk p h)

theorem exhaustive (i : Slot) : i ∈ slots := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> decide

inductive Path where
  | subj (slot : Slot) (long alternate : Bool)
  | past (slot : Slot)
  deriving DecidableEq, Repr

def phones : Path → Sounds
  | .subj i l x => vedic i l x
  | .past i => ngit i

def inventory : List Path :=
  slots.flatMap fun i => ((variants i).map fun z => Path.subj i z.1 z.2) ++ [.past i]

def analyze (xs : Sounds) : List Path := inventory.filter fun r => phones r == xs

theorem admit_subj (i : Slot) (l x : Bool) :
    .subj i l x ∈ inventory ↔ (l,x) ∈ variants i := by
  simp only [inventory, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_singleton]
  constructor
  · rintro ⟨j,_,⟨⟨a,b⟩,h,he⟩ | he⟩
    · cases he
      exact h
    · contradiction
  · intro h
    exact ⟨i,exhaustive i,.inl ⟨(l,x),h,rfl⟩⟩

theorem admit_past (i : Slot) : .past i ∈ inventory := by
  simp [inventory,exhaustive]

theorem analysis_iff (xs : Sounds) (r : Path) :
    r ∈ analyze xs ↔ r ∈ inventory ∧ phones r = xs := by
  simp [analyze]

def firstActive : Slot := ⟨.parasmai,.uttama,.eka⟩
def firstMiddle : Slot := ⟨.atmane,.uttama,.eka⟩
def thirdActive : Slot := ⟨.parasmai,.prathama,.eka⟩
def thirdMiddle : Slot := ⟨.atmane,.prathama,.eka⟩
def secondPlural : Slot := ⟨.parasmai,.madhyama,.bahu⟩

/-- Two different sources of am, and two of ta. -/
def readings (x : Path) : List Path :=
  if phones x = [.a,.m] then [.subj firstActive false true,.past firstActive]
  else if phones x = [.t,.a] then [.past secondPlural,.past thirdMiddle]
  else [x]

private theorem complete : ∀ x ∈ inventory, analyze (phones x) = readings x := by
  decide +kernel

-- coverage: 3.4.101 | recover | Am overlaps short leṭ with i loss and ta overlaps a middle laṅ ending. All other endings admit just one regular record.
theorem recover (x : Path) (h : x ∈ inventory) (y : Path) :
    (y ∈ inventory ∧ phones y = phones x) ↔ y ∈ readings x := by
  rw [← analysis_iff,complete x h]

theorem inventory_size :
    inventory.Nodup ∧ inventory.length = 80 ∧
    (inventory.map phones).eraseDups.length = 78 := by
  decide +kernel

/-!
## An ordinary laṅ paradigm

Use transitive, agentive, unprefixed pac with śap and an augmented
imperfect. There is no māṅ, causative, separately expressed reflexive
benefit or perfect/aorist competition. Number counts the agents. For
stop-final words keep both pause variants as in Paradigm. The last
nt is exposed only by the active third plural.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
-/

def terminal (x : String) : List String :=
  match x.data.reverse with
  | 't' :: 'n' :: xs =>
    let rest := B186.padaLopa [.basic .n, .basic .t]
    [String.mk xs.reverse ++ String.join (rest.map (Visarga.iast ∘ B186.Phone.base))]
  | _ => Paradigm.pause x

def pac (i : Slot) : List String :=
  let pit := (B061.basic (Personal.to61 i.pada) (Personal.slot i.agreement)).pit
  let tail := VerbalStem.boundary ⟨"",spell (ngit i),pit⟩
  (B035.vikarana .bhvadi "pac" none .ordinary (.sarva .kartari)).flatMap fun st =>
    terminal (PastSpeech.augmented (st.join.dropRight 1 ++ tail))

def imperfect : Slot → List String
  | ⟨.parasmai,.prathama,.eka⟩ => ["apacat","apacad"]
  | ⟨.parasmai,.prathama,.dvi⟩ => ["apacatām"]
  | ⟨.parasmai,.prathama,.bahu⟩ => ["apacan"]
  | ⟨.parasmai,.madhyama,.eka⟩ => ["apacaḥ"]
  | ⟨.parasmai,.madhyama,.dvi⟩ => ["apacatam"]
  | ⟨.parasmai,.madhyama,.bahu⟩ => ["apacata"]
  | ⟨.parasmai,.uttama,.eka⟩ => ["apacam"]
  | ⟨.parasmai,.uttama,.dvi⟩ => ["apacāva"]
  | ⟨.parasmai,.uttama,.bahu⟩ => ["apacāma"]
  | ⟨.atmane,.prathama,.eka⟩ => ["apacata"]
  | ⟨.atmane,.prathama,.dvi⟩ => ["apacetām"]
  | ⟨.atmane,.prathama,.bahu⟩ => ["apacanta"]
  | ⟨.atmane,.madhyama,.eka⟩ => ["apacathāḥ"]
  | ⟨.atmane,.madhyama,.dvi⟩ => ["apacethām"]
  | ⟨.atmane,.madhyama,.bahu⟩ => ["apacadhvam"]
  | ⟨.atmane,.uttama,.eka⟩ => ["apace"]
  | ⟨.atmane,.uttama,.dvi⟩ => ["apacāvahi"]
  | ⟨.atmane,.uttama,.bahu⟩ => ["apacāmahi"]

-- coverage: 3.4.99 | imperfect_eq | Vas and mas obligatorily lose s and yield apacāva and apacāma after thematic lengthening.
-- coverage: 3.4.100 | imperfect_eq | Tip and sip lose i. All three uttama middle endings preserve i through the deletion stage before vowel contact.
-- coverage: 3.4.101 | imperfect_eq | Tas, thas, tha and mip yield apacatām, apacatam, apacata and apacam respectively.
-- connects: Panini.Batch.B062 | Panini.Derivation.VerbalStem | imperfect_eq | Feed the revised whole endings to the thematic junction with their original p marker.
-- connects: Panini.Batch.B159 | Panini.Batch.B186 | imperfect_eq | Removing the i of jhi exposes the final cluster from ant, reducing it to n.
-- connects: Panini.Batch.B035 | Panini.Batch.B154 | imperfect_eq | Prefix the regular short past augment to the śap stem with the realized termination.
theorem imperfect_eq (i : Slot) : pac i = imperfect i := by
  rcases i with ⟨p,h,n⟩
  cases p <;> cases h <;> cases n <;> rfl

def parsePac (w : String) : List Slot := slots.filter fun i => w ∈ pac i

private theorem pac_cases :
    ∀ i ∈ slots, ∀ w ∈ imperfect i,
      slots.filter (fun j => w ∈ imperfect j) =
        if w = "apacata" then [secondPlural,thirdMiddle] else [i] := by
  decide +kernel

theorem parse_imperfect {w : String} {i : Slot} (hw : w ∈ pac i) :
    parsePac w = if w = "apacata" then [secondPlural,thirdMiddle] else [i] := by
  rw [imperfect_eq] at hw
  simpa only [parsePac, imperfect_eq] using pac_cases i (exhaustive i) w hw

/-- Principal beneficiary and reference to speech participants are
separate observations. An understood pronoun can still control person. -/
structure Scene where
  agents : Party
  beneficiary : Nat
  associate : Option B018.Associate := none

def chosen (q : Scene) : Pada :=
  if B011.forAgent .pac {actor := q.agents.id, beneficiary := q.beneficiary}
  then .atmane else .parasmai

def request (q : Scene) : Option Slot :=
  (Personal.controller q.agents q.associate).map fun a => ⟨chosen q,a.person,a.number⟩

def Fits (q : Scene) (i : Slot) : Prop :=
  (i.pada = .atmane ↔ q.beneficiary = q.agents.id) ∧
  i.person = B018.agree q.agents.id q.associate ∧ Personal.CountFits q.agents.count i.number

theorem request_iff (q : Scene) (i : Slot) : request q = some i ↔ Fits q i := by
  rcases i with ⟨p,h,n⟩
  have hp : chosen q = .atmane ↔ q.beneficiary = q.agents.id := by
    simp [chosen,B011.forAgent_iff,B011.mark]
  have he : chosen q = p ↔ (p = .atmane ↔ q.beneficiary = q.agents.id) := by
    rw [← hp]
    cases p <;> cases chosen q <;> decide
  rw [request, Fits]
  change _ ↔ (p = .atmane ↔ _) ∧ h = _ ∧ Personal.CountFits _ n
  rw [← he, ← Personal.controller_iff]
  cases hc : Personal.controller q.agents q.associate with
  | none => simp
  | some a => rcases a with ⟨x,y⟩; simp [and_assoc]

def cooked (q : Scene) : List String := (request q).toList.flatMap pac

-- connects: Panini.Grammar.Personal | Panini.Batch.B062 | speaker_iff | Coreference, participant count and the secondary ending jointly determine admission of each spoken imperfect.
theorem speaker_iff (q : Scene) (w : String) :
    w ∈ cooked q ↔ ∃ i ∈ parsePac w, Fits q i := by
  simp [cooked, parsePac, List.mem_flatMap, exhaustive, request_iff, and_comm]

-- connects: Panini.Batch.B011 | Panini.Batch.B018 | apacata_iff | Changing the intended beneficiary interchanges the second plural and third singular readings of the same word.
theorem apacata_iff (q : Scene) :
    "apacata" ∈ cooked q ↔
      (q.beneficiary ≠ q.agents.id ∧ B018.agree q.agents.id q.associate = .madhyama ∧
        3 ≤ q.agents.count) ∨
      (q.beneficiary = q.agents.id ∧ B018.agree q.agents.id q.associate = .prathama ∧
        q.agents.count = 1) := by
  have h : "apacata" ∈ pac thirdMiddle := by decide
  rw [speaker_iff, parse_imperfect h]
  simp [Fits, secondPlural, thirdMiddle, Personal.CountFits, eq_comm]

/-!
## Vedic witnesses and possible histories

Start from a supplied liṅ meaning. The special contexts in 3.4.8
remove the competing mood. Within a leṭ branch we compare endings,
without making sip, pada or a root's strong grade freely selectable.
The citation cases use the commentator's assignment of sip to juṣ
and its absence on pat. The first uses the ordinary iṭ of a seṭ
root, not the i of sip's citation. Take the text patāti as in the
Kāśikā, without reconciling the variant pad in some Nyāsa editions.
The kṛ witnesses have the strong grade of u as a lexical input.
For īś we take the athematic base as given, and for the passive
plural the already samprasārita gṛh. The patient reading of the
latter is supplied.

The computed alternatives for each cell illustrate local operations.
Only isolated examples explicitly identified below are claimed as
commentarial witnesses. Final t uses the voiceless pause spelling,
and final s is realized as visarga.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.70.htm
-/

inductive Witness where
  | jus | pat | fall | grant | lord | taken | makeDual | makeAddress | makePair | makeMany
  deriving DecidableEq, Repr

def position : Witness → Slot
  | .lord => firstMiddle
  | .taken => ⟨.atmane,.prathama,.bahu⟩
  | .makeDual => ⟨.atmane,.prathama,.dvi⟩
  | .makeAddress => ⟨.atmane,.madhyama,.dvi⟩
  | .makePair => ⟨.parasmai,.uttama,.dvi⟩
  | .makeMany | .fall => ⟨.parasmai,.uttama,.bahu⟩
  | _ => thirdActive

def modality : Witness → B058.Modality
  | .lord | .taken => .conditionalBargain
  | .fall => .fearedConsequence
  | _ => .otherLin

def alternatives (reg : B057.Register) (w : Witness) : List (Bool × Bool) :=
  if .finite .letVedic ∈ RepeatedActions.moods reg (modality w)
  then variants (position w) else []

theorem access (reg : B057.Register) (w : Witness) (l x : Bool) :
    (l,x) ∈ alternatives reg w ↔ reg = .vedic ∧ .subj (position w) l x ∈ inventory := by
  rw [admit_subj,alternatives,RepeatedActions.mood_exact]
  cases reg <;> cases modality w <;> simp

-- connects: Panini.Derivation.RepeatedActions | Panini.Batch.B062 | access_ending | The Vedic mood filter admits the same leṭ ending variants in the optional and the compulsory contexts.
theorem access_ending (reg : B057.Register) (w : Witness) (l e a s : Bool) :
    let i := position w
    let x := selectEdit i e a s
    ((l,x) ∈ alternatives reg w ↔ reg = .vedic) ∧
    vedic i l x = B062.subjunctive l e a s (Personal.to62 i.pada)
      (Personal.person62 i.person) (Personal.number62 i.number) := by
  have hc := canonical (position w) l e a s
  exact ⟨(access reg w l _).trans
    ⟨And.left, fun hr => ⟨hr, (admit_subj _ _ _).mpr hc.1⟩⟩, hc.2⟩

/-- Keep the historical short or long vowel through the junction.
This also distinguishes initial ai of the two dual terminations from
the separate ending-final e. -/
def vocalize (xs : Sounds) : String :=
  match xs with
  | q :: .ai :: rest =>
    VerbalStem.vowelJoin (if q = .aa then .long else .short) .ai
      (VerbalStem.encode (spell rest).data)
  | q :: .e :: rest =>
    VerbalStem.vowelJoin (if q = .aa then .long else .short) .e
      (VerbalStem.encode (spell rest).data)
  | _ => spell xs

/-- The juṣ witness with sip, ordinary iṭ, light penultimate guṇa
and retroflexion across the iṭ-s junction. -/
def withSip (xs : Sounds) : Option String := do
  let verb := B033.root "juz"
  guard (.add verb .sip ∈ B033.sipCandidates verb .leT)
  let added := B166.place (B166.usualIt .ardha ["s"]) ["s"]
  let ["i","s"] := added | none
  let grade := B175.regular "juz".toList .simple {kind := .ardha, first := 'i', rest := ['s']}
  let [j,o,'z'] := grade | none
  let vowel :: rest := xs | none
  let first := if vowel = .aa then B194.Phone.longA else .sound .a
  let [.sound .i,.sound .«ṣ»,_] := B194.inflect .affix [.sound .i] [first] | none
  return String.mk [j,o,'ṣ','i','ṣ'] ++ spell (vowel :: rest)

/-- Coalesce a thematic or retained stem-final a/ā with the augment.
The following jh is expanded only in the simple passive example. -/
def merge (stem : String) (xs : Sounds) : String :=
  match stem.data.reverse, xs with
  | a :: rev, q :: rest =>
    if a = 'a' ∨ a = 'ā' then
      let tail := B159.jhEdit (.simple stem.data) (VerbalStem.encode (spell rest).data)
      let body := B128.homogeneous [] .a (if a = 'ā' then .long else .short) .a
        (if q = .aa then .long else .short) tail
      let sounds := match body with
        | 'A' :: 'a' :: cs => 'A' :: cs
        | _ => body
      String.mk rev.reverse ++ VerbalStem.spellEnding sounds
    else stem ++ spell xs
  | _,_ => stem ++ spell xs

def falling (xs : Sounds) : List String :=
  if B033.root "pat" ∈ B033.sipCandidates (B033.root "pat") .leT then
    (B035.vikarana .bhvadi "pat" none .ordinary (.sarva .kartari)).map fun st =>
      merge st.join xs
  else []

def passive (xs : Sounds) : List String :=
  (B035.vikarana .bhvadi "gṛh" none .ordinary (.sarva .karma)).map fun st => merge st.join xs

def making (xs : Sounds) : List String :=
  (B035.vikarana .tanadi "kṛ" none .ordinary (.sarva .kartari)).filterMap fun st => do
    guard (st.sign = .u)
    let left := st.left.map (fun c => if c = 'ṛ' then 'f' else c)
    let grade := B175.regular left .simple {kind := .ardha, first := 'u'}
    let [.p .a,.p .v] := B126.beforeVowel (.p .o) | none
    return String.mk grade ++ "av" ++ vocalize xs

/-- Optional final loss on the actual reduplicated base of dā.
The witness flag in presentStage concerns an exceptional absence of
copying. It is off in this particular Vedic construction. -/
def giving : List String := Id.run do
  let some st := AffixSurvival.presentStage .da false | return []
  let 'ā' :: back := (AffixSurvival.iast st.base.data).data.reverse | return []
  return B174.stemLoss ⟨String.mk back.reverse,'ā',""⟩ (B001.isGhu .duda) .letVedic

def attach (w : Witness) (xs : Sounds) : List String :=
  match w with
  | .jus => (withSip xs).toList
  | .pat | .fall => falling xs
  | .grant => giving.map (merge · xs)
  | .lord => ["īś" ++ vocalize xs]
  | .taken => passive xs
  | _ => making xs

def realize (w : Witness) (l x : Bool) : List String :=
  (attach w (vedic (position w) l x)).filterMap fun text => (Paradigm.pause text).head?

def allForms (reg : B057.Register) (w : Witness) : List String :=
  (alternatives reg w).flatMap fun z => realize w z.1 z.2

def forms (reg : B057.Register) (w : Witness) := (allForms reg w).eraseDups

def histories (reg : B057.Register) (w : Witness) (word : String) : List (Bool × Bool) :=
  (alternatives reg w).filter fun z => word ∈ realize w z.1 z.2

theorem history_iff (reg : B057.Register) (w : Witness) (word : String) (l x : Bool) :
    (l,x) ∈ histories reg w word ↔ reg = .vedic ∧
      .subj (position w) l x ∈ inventory ∧ word ∈ realize w l x := by
  simp [histories, access, and_assoc]

def observed : Witness → List String
  | .jus => ["joṣiṣat"] | .pat => ["patāti"] | .fall => ["patāma"]
  | .grant => ["dadat","dadāt"] | .lord => ["īśai"] | .taken => ["gṛhyāntai"]
  | .makeDual => ["karavaite"] | .makeAddress => ["karavaithe"]
  | .makePair => ["karavāva","karavāvaḥ"] | .makeMany => ["karavāma","karavāmaḥ"]

/-- Identify the illustrated paths among all local operations. The
observations are the isolated examples in the commentaries cited above. -/
def illustrated (reg : B057.Register) (w : Witness) :=
  (forms reg w).filter fun word => word ∈ observed w

-- connects: Panini.Derivation.RepeatedActions | Panini.Batch.B062 | observations | All cited witnesses have a leṭ analysis in the supplied Vedic context. None passes in ordinary speech on this route.
theorem observations (reg : B057.Register) (w : Witness) (word : String) :
    word ∈ illustrated reg w ↔ reg = .vedic ∧ word ∈ observed w := by
  have inc : ∀ s ∈ observed w, s ∈ forms .vedic w := by cases w <;> decide +kernel
  cases reg with
  | ordinary =>
    have emp : forms .ordinary w = [] := by cases w <;> rfl
    simp [illustrated,emp]
  | vedic =>
    simp [illustrated]
    exact fun h => inc _ h

-- coverage: 3.1.34 | sip_contrast | The assigned sip path of juṣ contrasts with the bare candidate of pat, with no claim of free alternation.
-- coverage: 3.4.97 | sip_contrast | Joṣiṣat requires i loss and the short augment. Patāti requires retention, but both lengths coalesce with the theme.
-- connects: Panini.Batch.B033 | Panini.Batch.B166 | sip_contrast | The sip proposal supplies the val-initial affix for ordinary iṭ.
-- connects: Panini.Batch.B166 | Panini.Batch.B194 | sip_contrast | The inserted i precedes suffixal s and licenses ṣ in joṣiṣat.
theorem sip_contrast (long drop : Bool) :
    ("joṣiṣat" ∈ realize .jus long drop ↔ long = false ∧ drop = true) ∧
    ("patāti" ∈ realize .pat long drop ↔ drop = false) ∧
    ("patāma" ∈ realize .fall long drop ↔ drop = true) := by
  cases long <;> cases drop <;> decide

-- coverage: 3.4.95 | middle_dual | The augment and dual-initial ai fuse, retaining final e and distinguishing t from th.
-- connects: Panini.Batch.B062 | Panini.Batch.B127 | middle_dual | Quantities distinct in the raw record lose their contrast before initial ai in the kṛ duals.
theorem middle_dual (long : Bool) :
    vedic (position .makeDual) long false = [B062.initialA long,.ai,.t,.e] ∧
    vedic (position .makeAddress) long false = [B062.initialA long,.ai,.th,.e] ∧
    realize .makeDual long false = ["karavaite"] ∧
    realize .makeAddress long false = ["karavaithe"] := by cases long <;> decide

-- coverage: 3.4.96 | final_ai | In the passive plural ai diagnoses the optional edit. In īśai a long augment can also give ai before unraised e.
-- connects: Panini.Batch.B062 | Panini.Batch.B159 | final_ai | Final e or ai survives the jh to ant operation in the passive plural.
theorem final_ai (long raise : Bool) :
    ("gṛhyāntai" ∈ realize .taken long raise ↔ raise = true) ∧
    ("īśai" ∈ realize .lord long raise ↔ long = true ∨ raise = true) := by
  cases long <;> cases raise <;> decide

-- coverage: 3.4.98 | retained_s | The four kṛ citations recover both the first dual or plural and the s choice after long āṭ.
-- connects: Panini.Batch.B062 | Panini.Grammar.Paradigm | retained_s | S retention is visible as visarga at pause, with no counterpart in the first-person active laṅ endings.
theorem retained_s (long drop : Bool) :
    realize .makePair long drop =
      [(if long then "karavāva" else "karavava") ++ (if drop then "" else "ḥ")] ∧
    realize .makeMany long drop =
      [(if long then "karavāma" else "karavama") ++ (if drop then "" else "ḥ")] ∧
    ngit (position .makePair) = [.v,.a] ∧ ngit (position .makeMany) = [.m,.a] := by
  cases long <;> cases drop <;> decide

/-- Keep the surviving stem in the analysis. Dadāt has three
histories. Only a short result forces both loss and short aṭ. -/
def gift (stem : String) (long drop : Bool) : String :=
  merge stem (vedic thirdActive long drop)

-- coverage: 7.3.70 | gift_iff | In reduplicated dā final loss is forced by dadat but optional before a long augment yielding dadāt.
-- connects: Panini.Derivation.AffixSurvival | Panini.Batch.B174 | gift_iff | The copied ślu stage of dā feeds optional ghu loss.
-- connects: Panini.Batch.B174 | Panini.Batch.B128 | gift_iff | The retained final ā and either augment coalesce, while deletion lets the augment show its own quantity.
theorem gift_iff (stem : String) (long drop : Bool) (h : stem ∈ giving) :
    (gift stem long drop = "dadat" ↔ stem = "dad" ∧ long = false ∧ drop = true) ∧
    (gift stem long drop = "dadāt" ↔ (stem = "dadā" ∨ long = true) ∧ drop = true) := by
  have hg : giving = ["dadā","dad"] := rfl
  rw [hg] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> cases long <;> cases drop <;> decide

theorem witnesses :
    histories .vedic .grant "dadāt" = [(false,true),(true,true)] ∧
    histories .vedic .grant "dadat" = [(false,true)] ∧
    histories .vedic .makeDual "karavaitai" = [] ∧
    histories .vedic .makePair "karavāvaḥ" = [(true,false)] ∧
    histories .vedic .lord "īśai" = [(false,true),(true,false),(true,true)] ∧
    histories .ordinary .pat "patāti" = [] := by decide +kernel

example :
    cooked ⟨⟨1,4⟩,2,some ⟨.yusmad,1,.understood⟩⟩ = ["apacata"] ∧
    cooked ⟨⟨1,1⟩,1,none⟩ = ["apacata"] ∧
    cooked ⟨⟨1,1⟩,1,some ⟨.yusmad,1,.spoken⟩⟩ = ["apacathāḥ"] ∧
    cooked ⟨⟨1,0⟩,1,none⟩ = [] := by decide

end Panini.Derivation.LetEndings
