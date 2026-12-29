import Std

/-!
# Aṣṭādhyāyī 8.3.74–92 — local retroflexion

Source text and inherited conditions from the pinned sūtra list:
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Examples, counterexamples and scope follow the Kāśikāvṛtti ad 8.3.74–92:
https://sa.wikisource.org/wiki/काशिकावृत्तिः/अष्टमोध्यायः
See also https://avg-sanskrit.org/sutras/8-3-74.html and
https://avg-sanskrit.org/sutras/8-3-79.html .

The inputs are already analysed, adjacent members in continuous speech,
using precomposed IAST. The result lists the alternatives for the **right
member** at the specified morphological stage. In particular, root outputs
are root shapes, not finite words. We do not derive the initial analysis,
the meaning, the left member's sandhi, further inflection or distant ṇatva.
An unchanged result means no change by the indicated local group of rules.
-/

namespace Panini.Batch.B195

inductive Mode where
  | keep | optional | required
  deriving DecidableEq, Repr

def Mode.forms {α : Type} (mode : Mode) (dental retroflex : α) : List α :=
  match mode with
  | .keep => [dental]
  | .optional => [dental, retroflex]
  | .required => [retroflex]

theorem forms_exact {α : Type} (m : Mode) (d r x : α) :
    x ∈ m.forms d r ↔ (x = d ∧ m ≠ .required) ∨ (x = r ∧ m ≠ .keep) := by
  cases m <;> simp [Mode.forms]

/-- Local display of the subsequent ṣṭutva of adjacent t, th or n in
the examples (8.4.41, https://avg-sanskrit.org/sutras/8-4-41.html).
The h of the IAST digraph th stays in the tail. -/
def afterSha : List Char → List Char
  | 't' :: rest => 'ṭ' :: rest
  | 'n' :: rest => 'ṇ' :: rest
  | rest => rest

def sForms (m : Mode) (right : String) : List String :=
  match right.toList with
  | 's' :: rest => m.forms right (String.mk ('ṣ' :: afterSha rest))
  | _ => [right]

theorem sForms_exact (m : Mode) (rest : List Char) (x : String) :
    x ∈ sForms m (String.mk ('s' :: rest)) ↔
      (x = String.mk ('s' :: rest) ∧ m ≠ .required) ∨
      (x = String.mk ('ṣ' :: afterSha rest) ∧ m ≠ .keep) := by
  exact forms_exact m _ _ x

theorem sForms_keep (right : String) : sForms .keep right = [right] := by
  unfold sForms
  split <;> rfl

/-! ## Prefix plus root (8.3.74–77)

For 8.3.75 we use the Kāśikā's ac analysis of pariskandaḥ and restrict
the exceptional use to the eastern Bharatas. Its other proposed analysis
with t-lopa is outside this model. The usual niṣṭhā context is deliberately
separate, since the restriction of 8.3.73 does not extend to pari.
-/

inductive Derivation where
  | ordinary | nistha | acEasternBharatas
  deriving DecidableEq, Repr

def rootMode (pre root : String) (ctx : Derivation) : Mode :=
  if pre = "pari" ∧ root = "skand" then
    if ctx = .acEasternBharatas then .keep else .optional
  else if pre ∈ ["nis", "ni", "vi"] ∧ root ∈ ["sphur", "sphul"] then
    .optional
  else if pre = "vi" ∧ root = "skabh" then .required
  else .keep

def rootForms (pre root : String) (ctx : Derivation) : List String :=
  sForms (rootMode pre root ctx) root

-- coverage: 8.3.74 | pariSkand | Optional ṣ on the root after pari, even with ordinary niṣṭhā.
theorem pariSkand (ctx : Derivation) (h : ctx ≠ .acEasternBharatas) :
    rootForms "pari" "skand" ctx = ["skand", "ṣkand"] := by
  cases ctx <;> first | contradiction | rfl

-- coverage: 8.3.75 | easternBharatas | The ac reading of pariskandaḥ for the eastern Bharatas excludes the retroflex branch.
theorem easternBharatas :
    rootForms "pari" "skand" .acEasternBharatas = ["skand"] ∧
    "ṣkand" ∈ rootForms "pari" "skand" .nistha := by decide

-- coverage: 8.3.76 | sphurSphul | Both roots permit exactly the dental and retroflex initials after each of nis, ni and vi.
theorem sphurSphul (pre : String) (h : pre ∈ ["nis", "ni", "vi"]) :
    rootForms pre "sphur" .ordinary = ["sphur", "ṣphur"] ∧
    rootForms pre "sphul" .ordinary = ["sphul", "ṣphul"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

-- coverage: 8.3.77 | viSkabh | vi requires ṣ before skabh, contrasting with the optional reading of vi plus sphur.
theorem viSkabh :
    rootForms "vi" "skabh" .ordinary = ["ṣkabh"] ∧
    "sphur" ∈ rootForms "vi" "sphur" .ordinary ∧
    rootForms "ni" "skabh" .ordinary = ["skabh"] := by decide

/-! ## The dh of three ending families (8.3.78–79)

The argument `final` is the last phoneme of the aṅga before any iṭ.
It is one phoneme token, so kh is distinct from h. We use the longer
iṇ, including the semivowels, and no velar stop. Here iṭ is either absent
or immediately after the stem. The disputed intervening yuṭ case in the
Kāśikā ad 8.3.79 is excluded. We supply the analysed affix family rather
than deducing it from an identical surface ending.
-/

def inFinals : List String :=
  ["i", "ī", "u", "ū", "ṛ", "ṝ", "ḷ", "e", "o", "ai", "au",
   "h", "y", "v", "r", "l"]

inductive Ending where
  | sidhvam | lung | lit | lat
  deriving DecidableEq, Repr

def dhMode (final : String) (ending : Ending) (hasIt : Bool) : Mode :=
  if final ∈ inFinals ∧ ending ≠ .lat then
    if hasIt then .optional else .required
  else .keep

def dhForms (final : String) (ending : Ending) (hasIt : Bool) : List String :=
  let before := (if hasIt then "i" else "") ++ (if ending = .sidhvam then "ṣī" else "")
  let after := if ending = .lit ∨ ending = .lat then "ve" else "vam"
  (dhMode final ending hasIt).forms (before ++ "dh" ++ after) (before ++ "ḍh" ++ after)

-- coverage: 8.3.78 | directDh | All represented iṇ finals require ḍh in the three directly following endings, excluding laṭ.
theorem directDh (final : String) (h : final ∈ inFinals) :
    dhForms final .sidhvam false = ["ṣīḍhvam"] ∧
    dhForms final .lung false = ["ḍhvam"] ∧
    dhForms final .lit false = ["ḍhve"] ∧
    dhForms final .lat false = ["dhve"] := by
  simp [dhForms, dhMode, Mode.forms, h]

-- coverage: 8.3.79 | augmentedDh | Immediately intervening iṭ after an iṇ ending permits both dh and ḍh in the three families.
theorem augmentedDh (final : String) (h : final ∈ inFinals) :
    dhForms final .sidhvam true = ["iṣīdhvam", "iṣīḍhvam"] ∧
    dhForms final .lung true = ["idhvam", "iḍhvam"] ∧
    dhForms final .lit true = ["idhve", "iḍhve"] := by
  simp [dhForms, dhMode, Mode.forms, h]

theorem noTriggerDh (final : String) (h : final ∉ inFinals) (e : Ending) (aug : Bool) :
    dhMode final e aug = .keep := by simp [dhMode, h]

example : dhForms "k" .sidhvam false = ["ṣīdhvam"] ∧
    dhForms "s" .sidhvam true = ["iṣīdhvam"] ∧
    dhForms "v" .lit true = ["idhve", "iḍhve"] := by decide

/-! ## Compounds (8.3.80–85)

The right member is a stem. For soma the Kāśikā ad 8.3.82 requires
lengthened agnī, excluding short agni, e.g. two personal names.
For the kinship terms the left member already reflects luk or aluk
(cf. https://avg-sanskrit.org/sutras/6-3-24.html). Retained genitives
can be supplied in the r, visarga or s spellings discussed ad 8.3.85.
-/

def compoundMode (left right : String) : Mode :=
  if (left = "aṅguli" ∧ right = "saṅga") ∨
      (left = "bhīru" ∧ right = "sthāna") ∨
      (left = "agni" ∧ right ∈ ["stut", "stoma"]) ∨
      (left = "agnī" ∧ right = "soma") ∨
      (left ∈ ["jyotis", "āyus"] ∧ right = "stoma") ∨
      (left ∈ ["mātṛ", "pitṛ"] ∧ right = "svasṛ") then .required
  else if left ∈ ["mātur", "mātuḥ", "mātus", "pitur", "pituḥ", "pitus"] ∧
          right = "svasṛ" then .optional
  else .keep

def nominal (inCompound : Bool) (left right : String) : List String :=
  sForms (if inCompound then compoundMode left right else .keep) right

theorem freePhrase (l r : String) : nominal false l r = [r] := sForms_keep r

-- coverage: 8.3.80 | fingerContact | aṅguli changes the s of saṅga only within the compound among the tested contexts.
theorem fingerContact :
    nominal true "aṅguli" "saṅga" = ["ṣaṅga"] ∧
    nominal false "aṅguli" "saṅga" = ["saṅga"] ∧
    nominal true "bhīru" "saṅga" = ["saṅga"] := by decide

-- coverage: 8.3.81 | timidPlace | bhīru plus sthāna gives initial ṣ with adjacent ṭh in a compound, contrasting with a free phrase.
theorem timidPlace :
    nominal true "bhīru" "sthāna" = ["ṣṭhāna"] ∧
    nominal false "bhīru" "sthāna" = ["sthāna"] ∧
    nominal true "aṅguli" "sthāna" = ["sthāna"] := by decide

-- coverage: 8.3.82 | agniPairs | The stut and stoma compounds use agni, while the soma example needs long agnī.
theorem agniPairs :
    nominal true "agni" "stut" = ["ṣṭut"] ∧
    nominal true "agni" "stoma" = ["ṣṭoma"] ∧
    nominal true "agnī" "soma" = ["ṣoma"] ∧
    nominal true "agni" "soma" = ["soma"] ∧
    nominal false "agni" "stoma" = ["stoma"] := by decide

-- coverage: 8.3.83 | stomaPairs | Both jyotis and āyus select stoma in compounds without extending this to stut.
theorem stomaPairs (l : String) (h : l ∈ ["jyotis", "āyus"]) :
    nominal true l "stoma" = ["ṣṭoma"] ∧ nominal true l "stut" = ["stut"] ∧
    nominal false l "stoma" = ["stoma"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

-- coverage: 8.3.84 | sisterBare | Both bare kinship stems require ṣ on the following svasṛ in the compound.
theorem sisterBare (l : String) (h : l ∈ ["mātṛ", "pitṛ"]) :
    nominal true l "svasṛ" = ["ṣvasṛ"] ∧ nominal false l "svasṛ" = ["svasṛ"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

-- coverage: 8.3.85 | sisterRetained | The retained genitives allow both initials in compounds and only dental s in a free phrase.
theorem sisterRetained (l : String)
    (h : l ∈ ["mātur", "mātuḥ", "mātus", "pitur", "pituḥ", "pitus"]) :
    nominal true l "svasṛ" = ["svasṛ", "ṣvasṛ"] ∧
    nominal false l "svasṛ" = ["svasṛ"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Later contexts (8.3.86–92)

The compound condition is discharged at 8.3.86. Prefix chains are ordered
lists. sup is the samprasāraṇa form of svap. For 8.3.89 we work at the
snā root, for 8.3.90–92 at the specific lexical bases in the Kāśikā.
The semantic argument is supplied by the analysis of the utterance.
-/

inductive Sense where
  | ordinary | soundName | proficiency | sutra | lineage | goesFirst
  deriving DecidableEq, Repr

def specialMode (left : List String) (right : String) (use : Sense) : Mode :=
  if left = ["abhi", "nis"] ∧ right = "stan" ∧ use = .soundName then .optional
  else if (left ∈ [["su"], ["vi"], ["nir"], ["dur"]] ∧ right ∈ ["sup", "sūti", "sama"]) ∨
      (left ∈ [["ni"], ["nadī"]] ∧ right = "snā" ∧ use = .proficiency) ∨
      (left = ["prati"] ∧ right = "snātam" ∧ use = .sutra) ∨
      (left = ["kapi"] ∧ right = "sthala" ∧ use = .lineage) ∨
      (left = ["pra"] ∧ right = "stha" ∧ use = .goesFirst) then .required
  else .keep

def special (left : List String) (right : String) (use : Sense) : List String :=
  sForms (specialMode left right use) right

-- coverage: 8.3.86 | soundName | Optional ṣ of stan with the ordered pair abhi and nis in a sound name, blocked for ordinary speech.
theorem soundName :
    special ["abhi", "nis"] "stan" .soundName = ["stan", "ṣṭan"] ∧
    special ["abhi", "nis"] "stan" .ordinary = ["stan"] ∧
    special ["nis"] "stan" .soundName = ["stan"] ∧
    special ["nis", "abhi"] "stan" .soundName = ["stan"] := by decide

/-- 8.3.87 tests the character after s of reduced as. The left environments
are the Kāśikā's abhi, ni, vi and prādus examples. The lemma is supplied
separately so an initial s of another root cannot qualify by spelling. -/
def asti (left lemma : String) (tail : List Char) : List String :=
  let trigger := match tail with
    | [] => false
    | c :: _ => "yaāiīuūṛṝḷeo".toList.contains c
  let m := if left ∈ ["abhi", "ni", "vi", "prādus"] ∧ lemma = "as" ∧ trigger = true then
      Mode.required else .keep
  sForms m (String.mk ('s' :: tail))

-- coverage: 8.3.87 | astiFollowers | For four left contexts reduced as changes before y and a, but keeps s before t.
theorem astiFollowers (l : String) (h : l ∈ ["abhi", "ni", "vi", "prādus"]) :
    asti l "as" "yāt".toList = ["ṣyāt"] ∧
    asti l "as" "anti".toList = ["ṣanti"] ∧
    asti l "as" "taḥ".toList = ["staḥ"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

example : asti "dadhi" "as" "yāt".toList = ["syāt"] ∧
    asti "vi" "sṛ" "ṛtam".toList = ["sṛtam"] := by decide

-- coverage: 8.3.88 | supSutiSama | Each of four prefixes triggers ṣ on sup, sūti and sama, excluding uncontracted svap from this operation.
theorem supSutiSama (l : String) (h : l ∈ ["su", "vi", "nir", "dur"]) :
    special [l] "sup" .ordinary = ["ṣup"] ∧
    special [l] "sūti" .ordinary = ["ṣūti"] ∧
    special [l] "sama" .ordinary = ["ṣama"] ∧
    special [l] "svap" .ordinary = ["svap"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

-- coverage: 8.3.89 | skilledSna | For both ni and nadī, proficiency yields ṣṇā while ordinary bathing retains snā.
theorem skilledSna (l : String) (h : l ∈ ["ni", "nadī"]) :
    special [l] "snā" .proficiency = ["ṣṇā"] ∧
    special [l] "snā" .ordinary = ["snā"] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

-- coverage: 8.3.90 | pratiSnatam | The lexical prati plus snātam takes ṣṇ when qualifying a sūtra, retaining sn elsewhere.
theorem pratiSnatam (u : Sense) :
    special ["prati"] "snātam" u = if u = .sutra then ["ṣṇātam"] else ["snātam"] := by
  cases u <;> decide

-- coverage: 8.3.91 | kapiSthala | The lineage use of kapi plus sthala contrasts with the literal place sense.
theorem kapiSthala (u : Sense) :
    special ["kapi"] "sthala" u = if u = .lineage then ["ṣṭhala"] else ["sthala"] := by
  cases u <;> decide

-- coverage: 8.3.92 | praStha | The one going first has ṣṭh in pra plus stha, unlike the ordinary measure.
theorem praStha (u : Sense) :
    special ["pra"] "stha" u = if u = .goesFirst then ["ṣṭha"] else ["stha"] := by
  cases u <;> decide

end Panini.Batch.B195
