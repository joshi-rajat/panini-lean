import Std

/-!
# Local kṛt choices in Aṣṭādhyāyī 3.2.52–71

Text and inherited headings from the ashtadhyayi.com data at
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Interpretation and examples follow the Kāśikā on these sūtras, available at
https://sa.wikisource.org/wiki/काशिकावृत्तिः/तृतीयोध्यायः
See also the individual commentary links below.

Inputs are already analysed, with normalized IAST lemmas. The outputs record
local candidates. An empty result makes no judgment about other rules. There
is no general competition algorithm, accent, inflection or sandhi. The first
two sections include selected conventional stem spellings, folding later
sound changes into the endings. Later sections keep suffix identity even
when several suffixes would disappear in the surface form.
-/

namespace Panini.Batch.B042

/-- In order, ṭak, khyun, khiṣṇuc, khukañ, kvin, kañ, kvip, ṇvi, ñyuṭ,
viṭ, aṇ, kap, ṇvin. The general aṇ is included only for the ad comparison. -/
inductive Krt where
  | tak | khyun | khisnuc | khukan | kvin | kan | kvip
  | nvi | nyut | vit | an | kap | nvin
  deriving DecidableEq, Repr

abbrev Stem := Krt × String

/-! ## Unprefixed han with an object

For 3.2.52 take the reading in which the human agent bears the mark.
The nonhuman use (3.2.53) is independent of a mark. The human readings
are considered separately. We omit the rājagha supplement and exceptional
competition with aṇ (e.g. cauraghāta).
https://sanskritvidya.com/panini/3/2/52
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.53.htm
-/

inductive Patient where
  | jaya | pati | hastin | kapata | pani | tada | pitta | akhu
  deriving DecidableEq, Repr

/-- Compound-initial forms, before the second member is joined. -/
def Patient.initial : Patient → String
  | .jaya => "jāyā"
  | .pati => "pati"
  | .hastin => "hasti"
  | .kapata => "kapāṭa"
  | .pani => "pāṇi"
  | .tada => "tāḍa"
  | .pitta => "pitta"
  | .akhu => "ākhu"

inductive Actor where
  | ordinaryHuman | markBearer | nonhuman | capableHuman | artisan
  deriving DecidableEq, Repr

def han (o : Patient) (a : Actor) : Option Stem :=
  let regular : Option Stem := some (.tak, o.initial ++ "ghna")
  match a with
  | .nonhuman => regular
  | .markBearer => if o = .jaya ∨ o = .pati then regular else none
  | .capableHuman => if o = .hastin ∨ o = .kapata then regular else none
  | .artisan =>
    if o = .pani ∨ o = .tada then some (.tak, o.initial ++ "gha") else none
  | .ordinaryHuman => none

-- coverage: 3.2.52 | spouse_mark | Human bearer of a mark with a spouse as the object of unprefixed han.
theorem spouse_mark (o : Patient) :
    han o .markBearer = some (.tak, o.initial ++ "ghna") ↔
      o = .jaya ∨ o = .pati := by
  cases o <;> decide

-- coverage: 3.2.53 | nonhuman_extends | Nonhuman agents extend the regular ṭak formation across the eight sampled objects.
theorem nonhuman_extends (o : Patient) :
    han o .nonhuman = some (.tak, o.initial ++ "ghna") ∧
    han o .ordinaryHuman = none := by
  exact ⟨rfl, rfl⟩

-- coverage: 3.2.54 | human_ability | Human ability reading with elephant or door, contrasted with a plain human action.
theorem human_ability (o : Patient) :
    (han o .capableHuman = han o .nonhuman ∧ han o .ordinaryHuman = none) ↔
      o = .hastin ∨ o = .kapata := by
  cases o <;> decide

-- coverage: 3.2.55 | artisan_exception | Artisan reading supplies the exceptional gha in pāṇigha and tāḍagha.
theorem artisan_exception (o : Patient) (s : Stem) :
    han o .artisan = some s ↔
      (o = .pani ∨ o = .tada) ∧ s = (.tak, o.initial ++ "gha") := by
  cases o <;> simp [han, eq_comm]

example : han .hastin .capableHuman = some (.tak, "hastighna") ∧
    han .hastin .ordinaryHuman = none ∧
    han .pani .artisan = some (.tak, "pāṇigha") ∧
    han .pani .ordinaryHuman = none := by decide

/-! ## Change of state

The same quality is evaluated before and after the action. The input
represents the intended change, with the previous state in view, as in
the Kāśikā's anāḍhya example. Whether cvi is overt is a separate fact.
Rakta is a control outside the seven words. Only the named formations
are tested, leaving the treatment of lyuṭ aside.
-/

inductive Quality where
  | adhya | subhaga | sthula | palita | nagna | andha | priya | rakta
  deriving DecidableEq, Repr

def Quality.text : Quality → String
  | .adhya => "āḍhya"
  | .subhaga => "subhaga"
  | .sthula => "sthūla"
  | .palita => "palita"
  | .nagna => "nagna"
  | .andha => "andha"
  | .priya => "priya"
  | .rakta => "rakta"

structure Transition where
  before : Quality → Bool
  after : Quality → Bool
  cvi : Bool

inductive Role where
  | agent | object | instrument
  deriving DecidableEq, Repr

inductive ChangeRoot where
  | kr | bhu
  deriving DecidableEq, Repr

def transformed (q : Quality) (t : Transition) (r : ChangeRoot) (result : Role) :
    List Stem :=
  if q ≠ .rakta ∧ t.before q = false ∧ t.after q = true ∧ t.cvi = false then
    match r, result with
    | .kr, .instrument => [(.khyun, q.text ++ "ṅkaraṇa")]
    | .bhu, .agent => [(.khisnuc, q.text ++ "ṃbhaviṣṇu"), (.khukan, q.text ++ "ṃbhāvuka")]
    | _, _ => []
  else []

-- coverage: 3.2.56 | kr_instrument | Acquiring one of seven qualities without overt cvi yields khyun for the instrument of kṛ.
theorem kr_instrument (q : Quality) (t : Transition) (role : Role) :
    transformed q t .kr role = [(.khyun, q.text ++ "ṅkaraṇa")] ↔
      q ≠ .rakta ∧ t.before q = false ∧ t.after q = true ∧ t.cvi = false ∧
        role = .instrument := by
  cases role <;> simp [transformed]

-- coverage: 3.2.57 | bhu_inherits | Both bhū agent endings inherit exactly the state and lexical conditions of the kṛ instrument.
theorem bhu_inherits (q : Quality) (t : Transition) (role : Role) :
    transformed q t .bhu role =
      [(.khisnuc, q.text ++ "ṃbhaviṣṇu"), (.khukan, q.text ++ "ṃbhāvuka")] ↔
      transformed q t .kr .instrument ≠ [] ∧ role = .agent := by
  unfold transformed
  split <;> cases role <;> simp

theorem cvi_blocks_both (q : Quality) (t : Transition) (r : ChangeRoot) (role : Role) :
    transformed q {t with cvi := true} r role = [] := by
  simp [transformed]

def becomeRich : Transition :=
  ⟨fun _ => false, fun q => decide (q = .adhya), false⟩

example : transformed .adhya becomeRich .kr .instrument = [(.khyun, "āḍhyaṅkaraṇa")] ∧
    transformed .adhya becomeRich .bhu .agent =
      [(.khisnuc, "āḍhyaṃbhaviṣṇu"), (.khukan, "āḍhyaṃbhāvuka")] ∧
    transformed .priya becomeRich .bhu .agent = [] := by decide

/-! ## Companion, register and affix choice

For 3.2.58–70 we restrict derived referents to agents. The role attached
to a nominal is that of the companion. The three pronouns are examples
of tyadādi. In 3.2.59 we represent the three productive cases, restricting
añc to nominal upapadas. The five stipulated words are outside the model.
The register distinguishes mantra from other chandas.

On the contrast of bare yuj with aśva-yuj and the interpretation of vid:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
https://sanskritvidya.com/panini/3/2/59
https://sa.wikisource.org/wiki/काशिकावृत्तिः/तृतीयोध्यायः (3.2.61)
On the pāda boundary and blocking aṇ:
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm
https://sanskritvidya.com/panini/3/2/69
-/

inductive Left where
  | bare
  | nominal (lemma : String) (role : Role)
  | preverb (lemma : String)
  deriving DecidableEq, Repr

inductive Register where
  | ordinary | vedic | mantra
  deriving DecidableEq, Repr

inductive VidSense where
  | know | exist | consider | acquire
  deriving DecidableEq, Repr

inductive DrsSense where
  | resemblance | seeing
  deriving DecidableEq, Repr

inductive Janadi where
  | jan | san | khan | kram | gam
  deriving DecidableEq, Repr

inductive Root where
  | sprs | anc | yuj | krunc | drs (sense : DrsSense)
  | sad | suAdadi | suTudadi | dvis | druh | duh | vid (sense : VidSense)
  | bhid | chid | ji | ni | raj | bhaj | sah | vah | janadi (member : Janadi)
  | ad
  deriving DecidableEq, Repr

/-- The three lexical cases are independent of metrical position.
In the havya case, the following words are those in this very pāda. -/
def vahChoice (lemma : String) (following : List String) : Krt :=
  if lemma ∈ ["kavya", "purīṣa", "purīṣya"] then .nyut
  else if lemma = "havya" ∧ following = [] then .nyut
  else .nvi

/-- An ordered list records alternatives, with no ranking implied.
For ad we include the competing general object suffix aṇ (3.2.1),
so the special force of 3.2.69 is observable. -/
def choices (r : Root) (l : Left) (v : Register) (following : List String) : List Krt :=
  match r with
  | .sprs =>
    match l with
    | .nominal s _ => if s = "udaka" then [] else [.kvin]
    | _ => []
  | .anc =>
    match l with
    | .nominal _ _ => [.kvin]
    | _ => []
  | .krunc => if l = .bare then [.kvin] else []
  | .yuj => if l = .bare then [.kvin] else [.kvip]
  | .drs .resemblance =>
    match l with
    | .nominal s _ => if s ∈ ["tyad", "tad", "yad"] then [.kan, .kvin] else []
    | _ => []
  | .drs .seeing | .suTudadi | .vid .acquire => []
  | .sad | .suAdadi | .dvis | .druh | .vid _ | .bhid | .chid | .ji | .ni | .raj =>
    if l = .bare then [] else [.kvip]
  | .duh => if l = .bare then [] else [.kvip, .kap]
  | .bhaj => if l = .bare then [] else [.nvi]
  | .sah => if l = .bare ∨ v = .ordinary then [] else [.nvi]
  | .vah =>
    match l with
    | .nominal s _ => if v = .ordinary then [] else [vahChoice s following]
    | _ => []
  | .janadi _ => if l = .bare ∨ v = .ordinary then [] else [.vit]
  | .ad =>
    match l with
    | .nominal s .object =>
      if s = "anna" then [.an]
      else if s = "kravya" then [.vit]
      else [.vit, .an]
    | _ => []

variable (v : Register) (tailWords : List String)

-- coverage: 3.2.58 | sprs_lexical_exception | Nominal companions of spṛś exclude the lemma udaka across roles, while jala is retained.
theorem sprs_lexical_exception (s : String) (role : Role) :
    .kvin ∈ choices .sprs (.nominal s role) v tailWords ↔ s ≠ "udaka" := by
  by_cases h : s = "udaka" <;> simp [choices, h]

example : choices .sprs (.nominal "jala" .instrument) .ordinary [] = [.kvin] ∧
    choices .sprs (.nominal "udaka" .instrument) .ordinary [] = [] := by decide

-- coverage: 3.2.59 | bare_kvin | Bare yuj and kruñc select kvin. A companion switches yuj to the kvip of 3.2.61.
theorem bare_kvin (l : Left) :
    (.kvin ∈ choices .krunc l v tailWords ↔ l = .bare) ∧
    (.kvin ∈ choices .yuj l v tailWords ↔ l = .bare) ∧
    (.kvip ∈ choices .yuj l v tailWords ↔ l ≠ .bare) := by
  cases l <;> simp [choices]

/-- Adding a nominal reverses the distribution of kvin across the three roots. -/
theorem anc_contrast (s : String) (role : Role) :
    let select := fun l => [Root.anc, .yuj, .krunc].filter fun r =>
      decide (.kvin ∈ choices r l v tailWords)
    select .bare = [.yuj, .krunc] ∧ select (.nominal s role) = [.anc] := by
  exact ⟨rfl, rfl⟩

-- coverage: 3.2.60 | drs_resemblance | With tyad, tad or yad, kañ and kvin occur together for resemblance and disappear for literal sight.
theorem drs_resemblance (s : String) (role : Role) (sense : DrsSense) :
    choices (.drs sense) (.nominal s role) v tailWords = [.kan, .kvin] ↔
      sense = .resemblance ∧ s ∈ ["tyad", "tad", "yad"] := by
  by_cases h : s ∈ ["tyad", "tad", "yad"] <;>
    cases sense <;> simp only [choices, h] <;> simp

example : choices (.drs .seeing) (.nominal "tad" .object) .ordinary [] = [] := by decide

-- coverage: 3.2.61 | kvip_family | With the twelve listed roots and three selected senses of vid, kvip accepts a nominal or a preverb.
theorem kvip_family (r : Root) (l : Left)
    (h : r ∈ [.sad, .suAdadi, .dvis, .druh, .duh, .yuj,
              .vid .know, .vid .exist, .vid .consider, .bhid, .chid, .ji, .ni, .raj]) :
    .kvip ∈ choices r l v tailWords ↔ l ≠ .bare := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> cases l <;> simp [choices]

theorem vid_with_companion (l : Left) (m : VidSense) :
    .kvip ∈ choices (.vid m) l v tailWords ↔ l ≠ .bare ∧ m ≠ .acquire := by
  cases l <;> cases m <;> simp [choices]

theorem su_class_matters (s : String) :
    choices .suAdadi (.preverb s) v tailWords = [.kvip] ∧
    choices .suTudadi (.preverb s) v tailWords = [] := by
  simp [choices]

-- coverage: 3.2.62 | bhaj_compound | Bhaj accepts a preverb or a nominal for ṇvi without a Vedic restriction.
theorem bhaj_compound (l : Left) :
    choices .bhaj l v tailWords = [.nvi] ↔ l ≠ .bare := by
  cases l <;> simp [choices]

-- coverage: 3.2.63 | sah_register | Sah inherits the bhaj choice only within the two Vedic registers.
theorem sah_register (l : Left) :
    choices .sah l v tailWords = [.nvi] ↔
      choices .bhaj l v tailWords = [.nvi] ∧ v ≠ .ordinary := by
  cases l <;> cases v <;> simp [choices]

-- coverage: 3.2.64 | vah_default | With a nominal outside four special words, vah agrees with the Vedic ṇvi choice of sah.
theorem vah_default (s : String) (role : Role)
    (h : s ∉ ["kavya", "purīṣa", "purīṣya"]) (hh : s ≠ "havya") :
    choices .vah (.nominal s role) v tailWords = choices .sah (.nominal s role) v tailWords := by
  simp only [choices, vahChoice, if_neg h, hh, false_and, if_false]
  simp

-- coverage: 3.2.65 | vah_lexical | Kavya, purīṣa and purīṣya select ñyuṭ in Vedic use regardless of remaining words.
theorem vah_lexical (s : String) (role : Role) (h : s ∈ ["kavya", "purīṣa", "purīṣya"]) :
    choices .vah (.nominal s role) v tailWords = [.nyut] ↔ v ≠ .ordinary := by
  simp only [choices, vahChoice, if_pos h]
  cases v <;> simp

-- coverage: 3.2.66 | havya_boundary | In Vedic havya plus vah, appending a word in this pāda switches ñyuṭ to ṇvi.
theorem havya_boundary (next : String) (role : Role) (hv : v ≠ .ordinary) :
    choices .vah (.nominal "havya" role) v [] = [.nyut] ∧
    choices .vah (.nominal "havya" role) v (next :: tailWords) = [.nvi] := by
  cases v <;> first | contradiction | exact ⟨rfl, rfl⟩

-- coverage: 3.2.67 | janadi_vedic | The five janādi roots share the Vedic and companion conditions for viṭ.
theorem janadi_vedic (j : Janadi) (l : Left) :
    .vit ∈ choices (.janadi j) l v tailWords ↔ l ≠ .bare ∧ v ≠ .ordinary := by
  cases l <;> cases v <;> simp [choices]

-- coverage: 3.2.68 | ad_non_anna | Viṭ on ad with a nominal object is independent of register and excludes anna.
theorem ad_non_anna (s : String) :
    .vit ∈ choices .ad (.nominal s .object) v tailWords ↔ s ≠ "anna" := by
  by_cases a : s = "anna" <;> by_cases k : s = "kravya" <;> simp [choices, a, k]

-- coverage: 3.2.69 | kravya_blocks_an | In the two-suffix comparison for ad, the literal object kravya blocks general aṇ.
theorem kravya_blocks_an (s : String) :
    (.an ∉ choices .ad (.nominal s .object) v tailWords ↔ s = "kravya") ∧
    choices .ad (.nominal "kravya" .object) v tailWords = [.vit] := by
  constructor
  · by_cases a : s = "anna"
    · subst s
      simp [choices]
    · by_cases k : s = "kravya" <;> simp [choices, a, k]
  · rfl

example : choices .ad (.nominal "anna" .object) .ordinary [] = [.an] ∧
    choices .ad (.nominal "sasya" .object) .ordinary [] = [.vit, .an] := by decide

/-! ## Root changes tied to the selected suffix

These pairs show the root just after the local change, before suffix
elision, vowel grading and final consonant rules.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.70.htm
https://sanskritvidya.com/panini/3/2/71
-/

def duhBases (l : Left) (reg : Register) (rest : List String) : List Stem :=
  (choices .duh l reg rest).map fun a => (a, if a = .kap then "dugh" else "duh")

-- coverage: 3.2.70 | duh_gh | The kap derivation changes h to gh while the alternate kvip derivation retains h at this stage.
theorem duh_gh (l : Left) :
    duhBases l v tailWords = [(.kvip, "duh"), (.kap, "dugh")] ↔ l ≠ .bare := by
  cases l <;> simp [duhBases, choices]

/-! In 3.2.71 the result can refer to the object, as with śveta + vah,
or to the agent, as with uktha + śaṃs. The first word's role is separate.
No role is assigned to the indeclinable puras. The output gives the root
after the stipulated change, so that śas shows the nasal loss and ḍāś
the substitution for d. The later pada-specific ḍas discussion is omitted. -/

inductive MantraRoot where
  | vah | sams | das
  deriving DecidableEq, Repr

def mantraBases (reg : Register) (r : MantraRoot) (word : String)
    (firstRole : Option Role) (result : Role) : List Stem :=
  if reg = .mantra then
    match r, firstRole, result with
    | .vah, some .agent, .object =>
      if word = "śveta" then [(.nvin, "vah")] else []
    | .sams, some .object, .agent | .sams, some .instrument, .agent =>
      if word = "uktha" then [(.nvin, "śas")] else []
    | .das, none, .object =>
      if word = "puras" then [(.nvin, "ḍāś")] else []
    | _, _, _ => []
  else []

-- coverage: 3.2.71 | uktha_mantra | Mantra uktha with śaṃs takes ṇvin and loses the nasal for object or instrumental companions.
theorem uktha_mantra (role : Role) :
    mantraBases v .sams "uktha" (some role) .agent = [(.nvin, "śas")] ↔
      v = .mantra ∧ (role = .object ∨ role = .instrument) := by
  cases role <;> cases v <;> decide

theorem mantra_objects (result : Role) :
    (mantraBases v .vah "śveta" (some .agent) result = [(.nvin, "vah")] ∧
     mantraBases v .das "puras" none result = [(.nvin, "ḍāś")]) ↔
      v = .mantra ∧ result = .object := by
  cases result <;> cases v <;> decide

example : mantraBases .vedic .sams "uktha" (some .object) .agent = [] ∧
    mantraBases .mantra .sams "uktha" (some .instrument) .agent = [(.nvin, "śas")] ∧
    mantraBases .mantra .sams "veda" (some .instrument) .agent = [] ∧
    mantraBases .mantra .vah "śveta" (some .object) .agent = [] ∧
    mantraBases .mantra .das "uktha" none .object = [] := by decide

end Panini.Batch.B042
