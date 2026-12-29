import Panini.Batch.B004
import Panini.Batch.B044
import Panini.Batch.B061
import Panini.Batch.B151
import Panini.Batch.B153
import Panini.Batch.B157
import Panini.Batch.B158
import Panini.Batch.B163
import Panini.Batch.B168
import Panini.Batch.B186
import Panini.Batch.B187

/-!
# Past nominal expressions, Aṣṭādhyāyī 3.2.97–109

Readings and examples follow the Kāśikā and the Nyāsa.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/

We use the event windows and the separate constructions of B044.
The ḍa output is a compound stem before gender-specific formations
(thus praja precedes the feminine prajā). Other outputs are selected
masculine nominative singulars and specified weak forms. No accent.
The input supplies the root sense, participant and pada as applicable.
Alternatives at separate semantic and syntactic sites are kept distinct.
This is a closed realization sample, with open parameters for time,
contexts and the locative first member.
-/

namespace Panini.Derivation.PastNominals

open Panini.Batch
open B044 (Window before Root Origin Preverb Support Reading Affix Register Pada)

/-! ## Birth compounds

The Kāśikā on 6.4.143 explicitly includes upasaraja and manduraja
under the extension of ṭi loss to non-bha material. We reuse the cut
implemented in B158 at this separately justified site. -/

def jan : List Char := B153.NasalRoot.bare .jan

def ja : String := String.mk (B158.ditEdit true jan) ++ "a"

-- coverage: 6.4.143 | jan_split | Apply the Kāśikā's non-bha extension at jan before ḍa, contrasting the nasal replacement before both niṣṭhā affixes.
-- connects: Panini.Batch.B004 | Panini.Batch.B158 | jan_split | The independent right-edge scan identifies exactly the an lost before ḍa.
-- connects: Panini.Batch.B153 | Panini.Batch.B158 | jan_split | Compare shortening the bare input by ṭi loss with replacement of the same an by long ā.
theorem jan_split :
    B004.ti jan = some ['a', 'n'] ∧
    B158.ditEdit true jan ++ ['a', 'n'] = jan ∧ ja = "ja" ∧
    B153.nasal .jan .kta = [['j', 'A']] ∧
    B153.nasal .jan .ktavatu = [['j', 'A']] := by decide

def origin : Origin → String
  | .buddhi => "buddhi" | .samskara => "saṃskāra" | .duhkha => "duḥkha"
  | .elephant => "hasti" | .horse => "aśva"
  | .brahmana => "brāhmaṇa" | .ksatriya => "kṣatriya"

def particle : Preverb → String
  | .anu => "anu" | .vi => "vi" | .pra => "pra" | .pari => "pari"
  | .abhi => "abhi" | .upa => "upa" | .sam => "sañ"

/-- The locative input is already stripped of its case ending. Supply
the two object combining forms and the junctions of the indeclinables.
Only the two Kāśikā objects are rendered in the anu construction. -/
def left : Option Preverb → Support → Option String
  | none, .locative x => some x
  | none, .ablative x => some (origin x)
  | some v, .bare => some (particle v)
  | some .anu, .object .male => some "pumanu"
  | some .anu, .object .female => some "stryanu"
  | none, .negation => some "a"
  | none, .twice => some "dvi"
  | _, _ => none

def birth (t : Window) (p : Option Preverb) (u : Support) (d : Reading) : Option String :=
  if B044.compound t .jan p u d = some (.da, .agent) then
    (left p u).map (· ++ ja)
  else none

theorem birth_iff (t : Window) (p : Option Preverb) (u : Support) (d : Reading)
    (w : String) :
    birth t p u d = some w ↔ before t 0 ∧
      (B044.regularJan p u d ∨ B044.observedJan p u d) ∧
      ∃ x, left p u = some x ∧ x ++ ja = w := by
  simp [birth, B044.jan_iff, and_assoc]

-- coverage: 3.2.97 | location | Any supplied locative combining stem yields its ja compound exactly when the window lies entirely in the past.
theorem location (t : Window) (x : String) :
    birth t none (.locative x) .ordinary = some (x ++ "ja") ↔ before t 0 := by
  simp [birth, B044.locative_birth, left, jan_split.2.2.1]

-- coverage: 3.2.98 | source_iff | Nonclass sources yield ja throughout the past window in the sampled ablative domain.
-- coverage: 3.2.101 | source_iff | The only class-source extensions realized are brāhmaṇa with dharma and kṣatriya with battle.
theorem source_iff (t : Window) (n : Origin) (d : Reading) :
    birth t none (.ablative n) d = some (origin n ++ "ja") ↔
      before t 0 ∧ (n.jati = false ∨ n = .brahmana ∧ d = .dharma ∨
        n = .ksatriya ∧ d = .battle) := by
  rw [birth_iff]
  cases n <;> cases d <;>
    simp [left, B044.regularJan, B044.observedJan, B044.Origin.jati, jan_split.2.2.1]

-- coverage: 3.2.100 | object_iff | For the two realized objects recover the anu condition and the past window from the compound.
theorem object_iff (t : Window) (p : Option Preverb) (n : B044.Noun) (w : String) :
    birth t p (.object n) .ordinary = some w ↔ before t 0 ∧ p = some .anu ∧
      ((n = .male ∧ w = "pumanuja") ∨ (n = .female ∧ w = "stryanuja")) := by
  unfold birth
  by_cases h : before t 0 ∧ p = some .anu
  · rw [if_pos ((B044.birth_object t p n).mpr h)]
    obtain ⟨ht, rfl⟩ := h
    cases n <;> simp [left, ht, ja, eq_comm] <;> rfl
  · rw [if_neg (mt (B044.birth_object t p n).mp h)]
    simp [← and_assoc, h]

/-- Compare three readings at a preverb with no additional support.
Supplying a naming reading is a hypothesis, not an attestation of a name. -/
def interpret (t : Window) (v : Preverb) (w : String) : List Reading :=
  [Reading.name, .ordinary, .hair].filter fun d => birth t (some v) .bare d = some w

-- coverage: 3.2.99 | bare_readings | Recover the naming reading for every modeled prefix whenever the expected ja stem is observed in a past window.
-- coverage: 3.2.101 | bare_readings | Anu retains an ordinary alternative and abhi and pari retain the hair reading alongside hypothetical names.
theorem bare_readings (t : Window) (v : Preverb) (w : String) :
    interpret t v w =
      (if t.last < 0 ∧ particle v ++ "ja" = w then
        match v with
        | .anu => [.name, .ordinary]
        | .abhi | .pari => [.name, .hair]
        | _ => [.name]
       else []) := by
  by_cases ht : t.last < 0
  · by_cases hw : particle v ++ "ja" = w
    · subst w
      cases v <;> simp [interpret, List.filter_cons, birth_iff, B044.before_iff,
        ht, left, B044.regularJan, B044.observedJan, jan_split.2.2.1]
    · simp [interpret, List.filter_cons, birth_iff, left, jan_split.2.2.1, hw]
  · simp [interpret, List.filter_cons, birth_iff, B044.before_iff, ht]

/-! ## Nominative singulars in -vān and -an

Compute on the affixal ending. These are exactly the segments needed
for the final vowel and cluster tests. Assume the nonvocative masculine
su and its independent loss before the pada operation. -/

inductive Tail where
  | vat | vas | at
  deriving DecidableEq

def Tail.text : Tail → String
  | .vat => "vat" | .vas => "vas" | .at => "at"

def lengthen (k : Tail) : List String :=
  B151.noun .ordinary .su k.text (if k = .vat then .atu else .lexical)

def segment : Char → Option B163.Phone
  | 'v' => some (.listed .v) | 'a' => some (.listed .a) | 'A' => some .aa
  | 't' => some (.listed .t) | 's' => some (.listed .s) | _ => none

def transport (x : B163.Phone) : B186.Phone :=
  match x with
  | .listed snd => .basic snd
  | .aa => .«ā» | .ii => .«ī» | .uu => .«ū» | .rr => .«ṝ»

def letter : B186.Phone → Option Char
  | .basic .v => some 'v' | .basic .a => some 'a' | .«ā» => some 'ā'
  | .basic .n => some 'n' | _ => none

def insert (k : Tail) (s : String) : List B186.Form :=
  match s.toList.mapM segment with
  | none => []
  | some sounds =>
    let marker := if k = .at then Sound.«ṛ» else .u
    (B163.nonNeuter sounds (.affix (some marker)) .su).map fun f => f.body.map transport

def nominative (k : Tail) : List String :=
  ((lengthen k).flatMap (insert k)).filterMap fun s =>
    ((B186.padaLopa s).mapM letter).map String.mk

-- coverage: 6.4.14 | tail_merger | Prior to num only vat with the atu feature and non-root vas lengthen in this sample, unlike at of atṛn.
-- coverage: 7.1.70 | tail_merger | Insert the nasal in three uk-marked nominative tails, leaving distinct nt and ns clusters.
-- coverage: 8.2.23 | tail_merger | The two affixal paths to vān have distinct final consonants until the pada operation.
-- connects: Panini.Batch.B151 | Panini.Batch.B163 | tail_merger | Feed the pre-num length calculation into the strong-ending test.
-- connects: Panini.Batch.B163 | Panini.Batch.B186 | tail_merger | Applying final cluster loss to the marked-affix outputs obscures the vat versus vas distinction.
theorem tail_merger :
    lengthen .vat = ["vAt"] ∧ lengthen .vas = ["vAs"] ∧ lengthen .at = ["at"] ∧
    (lengthen .vat).flatMap (insert .vat) =
      [[.basic .v, .«ā», .basic .n, .basic .t]] ∧
    (lengthen .vas).flatMap (insert .vas) =
      [[.basic .v, .«ā», .basic .n, .basic .s]] ∧
    nominative .vat = ["vān"] ∧ nominative .vas = ["vān"] ∧ nominative .at = ["an"] := by
  decide

/-! ## Filtering primary affixes by participant

For kta use B061's valency filter. Ktavatu, ṅvanip and atṛn in
this sample are agent expressions. The other roots in B044 have
no primary renderer here. For jṝ assume the grade jīr and supply
the subsequent ṇatva after r. For the two ṅvanip words the distinct
verbal allomorphs are supplied as in the commentary. -/

def asUse : Root → Option B061.Use
  | .jan => some { root := "jan" }
  | .age => some { root := "jṝ" }
  | .kr => some { root := "kṛ", objectId := some 0 }
  | .suPress => some { root := "su", objectId := some 0 }
  | .yaj => some { root := "yaj", objectId := some 0 }
  | _ => none

def participant (u : B061.Use) (q : B044.Role) (a : Affix) : Bool :=
  if a = .kta then
    (B061.readings u .kta).contains (if q = .agent then .agent else .object)
  else q == .agent

def dental (r : Root) (a : Affix) : List String :=
  let e := if a = .kta then B187.Ending.kta else .ktavatu
  match r with
  | .jan =>
    let k := if a = .kta then B153.NasalAffix.kta else .ktavatu
    (B153.nasal .jan k).flatMap fun stem =>
      match stem.reverse with
      | last :: rev =>
        (B187.forms (B187.participle "jan" e) ⟨rev.reverse, last, ['t', 'a']⟩).map
          fun body => String.mk (body.map fun c => if c = 'A' then 'ā' else c)
      | [] => []
  | .age =>
    (B187.forms (B187.participle "jF" e) ⟨['j', 'I'], 'r', ['t', 'a']⟩).map fun body =>
      String.mk (body.map fun c => if c = 'I' then 'ī' else if c = 'n' then 'ṇ' else c)
  | .kr => ["kṛta"] | .suPress => ["suta"] | .yaj => ["iṣṭa"]
  | _ => []

def spell (r : Root) : Affix → List String
  | .kta => (dental r .kta).map (· ++ "ḥ")
  | .ktavatu => (dental r .ktavatu).flatMap fun s => (nominative .vat).map (s ++ ·)
  | .atrn => if r = .age then (nominative .at).map ("jar" ++ ·) else []
  | .ngvanip =>
    match r with
    | .suPress => ["sut" ++ "vā"] | .yaj => ["yaj" ++ "vā"]
    | _ => []
  | _ => []

def primary (t : Window) (r : Root) (q : B044.Role) : List (Affix × String) :=
  (asUse r).toList.flatMap fun u =>
    ((B044.primary t r).filter (participant u q)).flatMap fun a =>
      (spell r a).map (a, ·)

-- coverage: 3.2.102 | primary_iff | For each realized past nominal the primary candidate must survive the participant filter, and every successful spelling is retained.
-- connects: Panini.Batch.B044 | Panini.Batch.B061 | primary_iff | Intersect the unfiltered past inventory with the readings licensed for kta, preserving the other agent affixes.
theorem primary_iff (t : Window) (r : Root) (q : B044.Role) (a : Affix) (w : String) :
    (a, w) ∈ primary t r q ↔ ∃ u, asUse r = some u ∧
      a ∈ B044.primary t r ∧ participant u q a ∧ w ∈ spell r a := by
  simp only [primary, List.mem_flatMap, Option.mem_toList, List.mem_filter,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨u, hu, _, ⟨ha,hq⟩, _, hw, rfl, rfl⟩
    exact ⟨u, hu, ha, hq, hw⟩
  · rintro ⟨u, hu, ha, hq, hw⟩
    exact ⟨u, hu, a, ⟨ha, hq⟩, w, hw, rfl, rfl⟩

-- coverage: 6.4.42 | jan_forms | The same jan whose ḍa branch has short a yields jātaḥ and jātavān as masculine born agents, with kṛ as a transitive control.
-- coverage: 3.4.72 | jan_forms | Kta has an agent reading for birth and lacks it for ordinary transitive kṛ in these supplied uses.
-- connects: Panini.Batch.B153 | Panini.Batch.B187 | jan_forms | Feed the two long jan outputs to the niṣṭhā contact computation.
theorem jan_forms (t : Window) (ht : before t 0) :
    primary t .jan .agent = [(.kta, "jātaḥ"), (.ktavatu, "jātavān")] ∧
    primary t .jan .patient = [] ∧
    primary t .kr .agent = [(.ktavatu, "kṛtavān")] ∧
    primary t .kr .patient = [(.kta, "kṛtaḥ")] := by
  simp only [primary, B044.primary, if_pos ((B044.before_iff ..).mp ht)]
  decide

-- coverage: 3.2.103 | other_primary | In the selected transitive pressing and sacrifice uses the agent has ṅvanip and ktavatu while the motion homonym lacks ṅvanip.
-- coverage: 3.2.104 | other_primary | Compute both niṣṭhā nominatives beside the atṛn nominative for the aging agent.
theorem other_primary (t : Window) (ht : before t 0) :
    primary t .suPress .agent = [(.ktavatu, "sutavān"), (.ngvanip, "sutvā")] ∧
    primary t .yaj .agent = [(.ktavatu, "iṣṭavān"), (.ngvanip, "yajvā")] ∧
    .ngvanip ∉ B044.primary t .suMove ∧
    primary t .age .agent = [(.kta, "jīrṇaḥ"), (.ktavatu, "jīrṇavān"), (.atrn, "jaran")] := by
  simp only [primary, B044.primary, if_pos ((B044.before_iff ..).mp ht)]
  decide

/-! ## A finite alternative is retained when a participle is available

Use B044's pada split and two-tense ordinary default. Additional liṭ
licenses are outside this comparison. The perfect stems other than
sed are supplied after reduplication and any coalescence. Count vowels
before attaching preverbs. For pā we supply the shorter allomorph
after iṭ selection. For anu-vas follow the short i in the Puṣpā text
at 3.2.108. The finite words are left at the lakāra level.
-/

inductive Site where
  | upaSad | anuVas | upaShru | pa | ci | press
  deriving DecidableEq, Repr

def Site.root : Site → Root
  | .upaSad => .sad | .anuVas => .vas | .upaShru => .sru
  | .pa => .other | .ci => .ci | .press => .suPress

def Site.pada : Site → Pada
  | .ci | .press => .atmane
  | _ => .parasmai

def sad : B157.Root := ⟨"s", 'a', "d", "sa"⟩

def kvasu (key shape front : String) : List String :=
  (B168.vasu (B168.plain key) shape.toList).flatMap fun aug =>
    (nominative .vas).map fun tail => front ++ (if aug then "i" else "") ++ tail

def perfectWords : Site → B044.Expression → List String
  | .upaSad, .kvasu =>
    (B157.perfectStems sad .kvasu false).flatMap fun g => kvasu "sad" g ("upa" ++ g)
  | .anuVas, .kvasu => kvasu "vas" "Uz" "anūṣ"
  | .upaShru, .kvasu => kvasu "Sru" "SuSru" "upaśuśru"
  | .pa, .kvasu => kvasu "pA" "papA" "pap"
  | .ci, .kanac => ["ciky" ++ "ānaḥ"]
  | .press, .kanac => ["suṣuv" ++ "āṇaḥ"]
  | _, _ => []

def expressions (t : Window) (g : Register) (x : Site) : List B044.Expression :=
  B044.choices t g x.pada x.root

def perfect (t : Window) (g : Register) (x : Site) : List String :=
  (expressions t g x).flatMap (perfectWords x)

-- coverage: 7.2.67 | count_after_contraction | At sad before kvasu only the contracted aṅga has one vowel. Prefixing upa too soon would incorrectly suppress iṭ.
-- connects: Panini.Batch.B157 | Panini.Batch.B168 | count_after_contraction | The contraction of sad changes the iṭ test and the resulting kvasu nominative.
theorem count_after_contraction :
    B157.perfectStems sad .kvasu false = ["sed"] ∧
    B168.vasu (B168.plain "sad") (B157.copied sad).toList = [false] ∧
    B168.vasu (B168.plain "sad") "upased".toList = [false] ∧
    B168.vasu (B168.plain "sad") "sed".toList = [true] ∧
    perfectWords .upaSad .kvasu = ["upasedivān"] := by decide

-- coverage: 3.2.105 | vedic | Every selected Vedic perfect site retains the finite liṭ alternative throughout a past window.
-- coverage: 3.2.106 | vedic | The two supplied middle sites yield cikyānaḥ and suṣuvāṇaḥ while retaining the finite path.
-- coverage: 3.2.107 | vedic | The parasmai site pā yields papivān via the ā-final iṭ test with shortened allomorph supplied.
-- connects: Panini.Batch.B044 | Panini.Batch.B168 | vedic | The Vedic liṭ alternative gates production of the augmented pā participle.
theorem vedic (t : Window) (ht : before t 0) :
    (∀ x, .finite .lit ∈ expressions t .vedic x) ∧
    perfect t .vedic .ci = ["cikyānaḥ"] ∧
    perfect t .vedic .press = ["suṣuvāṇaḥ"] ∧
    perfect t .vedic .pa = ["papivān"] := by
  constructor
  · exact fun x => (B044.vedic_perfect t x.pada x.root).mpr ht
  · simp only [perfect, expressions, B044.choices, if_pos ((B044.before_iff ..).mp ht)]
    decide

def spokenWord : Site → List String
  | .upaSad => ["upasedivān"] | .anuVas => ["anūṣivān"]
  | .upaShru => ["upaśuśruvān"] | _ => []

-- coverage: 3.2.108 | spoken | Realize the three spoken kvasu nominatives independently of the before-today test and exclude the three Vedic controls from this path.
-- connects: Panini.Batch.B044 | Panini.Batch.B157 | spoken | The register and pada gates feed the contracted kvasu path at upa-sad.
theorem spoken (t : Window) (x : Site) :
    perfect t .spoken x = if t.last < 0 then spokenWord x else [] := by
  by_cases ht : t.last < 0
  · cases x <;> simp only [perfect, expressions, B044.choices, if_pos ht] <;> rfl
  · simp [perfect, expressions, B044.choices, ht]

/-- A shift from wholly before today to a window that includes today
changes the ordinary finite competitor without moving the participle. -/
theorem unstable_finite (t u : Window) (x : Site)
    (ht : before t t.today) (hu : before u 0) (hnow : ¬before u u.today) :
    .finite .lang ∈ expressions t .spoken x ∧
    .finite .lung ∈ expressions u .spoken x ∧
    .finite .lang ∉ expressions u .spoken x ∧
    perfect t .spoken x = perfect u .spoken x := by
  have ht' := Int.lt_of_lt_of_le ((B044.before_iff ..).mp ht) t.begun
  simp only [expressions, B044.finite_preserved, B044.imperfect_iff, B044.aorist_iff,
    spoken, if_pos ht', if_pos ((B044.before_iff ..).mp hu)]
  exact ⟨ht, ⟨hu, hnow⟩, hnow, trivial⟩

/-- At pressing su, compare the two primary agent forms with the
perfect participle for the same past scene. -/
def agents (t : Window) (g : Register) (x : Site) : List String :=
  (primary t x.root .agent).map Prod.snd ++ perfect t g x

def registers (t : Window) (x : Site) (w : String) : List Register :=
  [Register.spoken, .vedic].filter fun g => w ∈ agents t g x

theorem register_recovery (t : Window) (ht : before t 0) :
    registers t .press "suṣuvāṇaḥ" = [.vedic] ∧
    registers t .press "sutavān" = [.spoken, .vedic] ∧
    registers t .press "sutvā" = [.spoken, .vedic] ∧
    registers t .upaSad "upasedivān" = [.spoken, .vedic] ∧
    registers t .pa "papivān" = [.vedic] := by
  simp only [registers, List.filter_cons, List.filter_nil, agents, spoken]
  simp only [primary, B044.primary, perfect, expressions, B044.choices,
    if_pos ((B044.before_iff ..).mp ht)]
  decide

/-! ## The lexical supplements are independent of the ordinary spoken test

The supplied bases in B044 already include the prefix, reduplication
or negative element. The kvasu genitive uses the same vocalization as
B157's weak vowel endings, with the final ṣ and aḥ specified here.
The kānac exception uses thematic genitive sya. -/

def paradigm : B044.Lexical → List (String × String)
  | .kvasu stem aug =>
    (nominative .vas).map fun ending =>
      (stem ++ (if aug then "i" else "") ++ ending, B157.vocalize stem "ṣaḥ" false)
  | .kanac stem => [(stem ++ "ānaḥ", stem ++ "āna" ++ "sya")]

def supplement (t : Window) (r : Root) (p : Option Preverb) (neg : Bool)
    (q : B044.Role) : List (String × String) :=
  (B044.lexical t r p neg q).toList.flatMap paradigm

/-- For a fixed lexical stem, a weak form alone cannot decide the
presence of strong iṭ. The pair of forms can always decide it. -/
theorem recover_augment (s : String) (a b : Bool) :
    (paradigm (.kvasu s a)).map Prod.snd = (paradigm (.kvasu s b)).map Prod.snd ∧
    (paradigm (.kvasu s a) = paradigm (.kvasu s b) ↔ a = b) := by
  have hn : nominative .vas = ["vān"] := rfl
  have hlen : s ++ "i" ++ "vān" ≠ s ++ "vān" := by
    intro he
    have hm := congrArg String.length he
    simp only [String.length_append] at hm
    have hi : "i".length = 1 := rfl
    omega
  cases a <;> cases b <;> simp [paradigm, hn, hlen, Ne.symm hlen]

def past : Window := ⟨-2, -1, -3, by decide, by decide⟩

theorem lexical_time (t : Window) (r : Root) (p : Option Preverb) (neg : Bool)
    (q : B044.Role) :
    B044.lexical t r p neg q =
      if t.last < 0 then B044.lexical past r p neg q else none := by
  rfl

-- coverage: 3.2.109 | special_pairs | Compute nominative and genitive pairs for upa-i, negative aś and agentive anu-vac, with negative and participant controls.
-- connects: Panini.Batch.B044 | Panini.Batch.B157 | special_pairs | The supplied kvasu stems feed weak vocalization while the corresponding strong path tests the stipulated iṭ.
theorem special_pairs (t : Window) (ht : before t 0) :
    supplement t .iGo (some .upa) false .agent = [("upeyivān", "upeyuṣaḥ")] ∧
    supplement t .asEat none true .agent = [("anāśvān", "anāśuṣaḥ")] ∧
    supplement t .asEat none false .agent = [] ∧
    supplement t .vac (some .anu) false .agent = [("anūcānaḥ", "anūcānasya")] ∧
    supplement t .vac (some .anu) false .patient = [] ∧
    .kvasu ∉ B044.choices t .spoken .parasmai .iGo := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rw [supplement, lexical_time, if_pos ((B044.before_iff ..).mp ht)]
      decide
    | simp [(B044.spoken_kvasu ..).1]

/-- A nonpast endpoint makes each of the realized paths empty,
including compounds and lexical supplements. -/
theorem outside (t : Window) (ht : ¬before t 0) (p : Option Preverb)
    (u : Support) (d : Reading) (g : Register) (x : Site)
    (r : Root) (q : B044.Role) (neg : Bool) :
    birth t p u d = none ∧ primary t r q = [] ∧ agents t g x = [] ∧
    supplement t r p neg q = [] := by
  have hj := (B044.outside_past t ht .jan p u d g x.pada neg q).1
  have hr := B044.outside_past t ht r p u d g x.pada neg q
  have hx := B044.outside_past t ht x.root p u d g x.pada neg q
  simp [birth, primary, agents, perfect, expressions, supplement, hj, hr.2.1,
    hr.2.2.2.2, hx.2.1, hx.2.2.2.1]

example :
    birth past none (.locative "upasara") .ordinary = some "upasaraja" ∧
    birth past none (.ablative .horse) .ordinary = none ∧
    birth past none (.ablative .ksatriya) .battle = some "kṣatriyaja" ∧
    birth past none (.ablative .ksatriya) .dharma = none ∧
    birth past none .twice .ordinary = some "dvija" ∧
    birth past none .negation .ordinary = some "aja" ∧
    interpret past .anu "anuja" = [.name, .ordinary] ∧
    interpret past .pra "praja" = [.name] := by decide

end Panini.Derivation.PastNominals
