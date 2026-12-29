import Std

/-!
# Outer taddhita replacement and the opening ṭhak domain

The numbering follows the project's pinned Aṣṭādhyāyī text.
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

Readings, lexical groups, and examples follow the Kāśikā on 4.4.1–19
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
and the Kāśikā and Bālamanoramā on the last rule of 4.3
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.168.htm

Stems are normalized, unaccented SLP1, one character per segment including
the diphthongs E and O. Inputs are analysed nominal stems in compatible
semantic contexts. There is no inference of case, word sense, or acceptable
usage from running text. The main output records the underlying affix,
including its markers. An empty list means no choice from this fragment.
https://samagra.sanskritlibrary.org/help-text.html
-/

namespace Panini.Batch.B088

/-- SLP1 names in order, छ, यत्, यञ्, अञ्, अण्, ठक्, ठञ्, ठन्, ष्ठन्, ष्ठल्. -/
inductive Affix where
  | Ca | yat | yaY | aY | aR | Wak | WaY | Wan | zWan | zWal
  deriving Repr, DecidableEq

/-- The source's lexical analysis below the last nominal suffix is opaque. -/
structure Nominal (α : Type) where
  history : α
  base : String
  outer : Affix
  deriving Repr, DecidableEq

/-- 4.3.168, in the vikāra reading. Select the new affix and suppress the
old nominal affix in one operation. The unchanged history may include earlier
verbal derivation. The bases plus Ca and yat represent kaṃsīya and paraśavya. -/
def vikara {α : Type} (n : Nominal α) : Option (Nominal α) :=
  if n.base = "kaMsa" ∧ n.outer = .Ca then some {n with outer := .yaY}
  else if n.base = "paraSu" ∧ n.outer = .yat then some {n with outer := .aY}
  else none

-- coverage: 4.3.168 | outerLuk | In the material transformation reading replace the two specified outer suffixes in order, preserving earlier analysis
theorem outerLuk {α : Type} (n t : Nominal α) (h : vikara n = some t) :
    t.history = n.history ∧ t.base = n.base ∧
      ((n.base = "kaMsa" ∧ n.outer = .Ca ∧ t.outer = .yaY) ∨
       (n.base = "paraSu" ∧ n.outer = .yat ∧ t.outer = .aY)) := by
  unfold vikara at h
  split at h
  · rename_i e
    cases h
    exact ⟨rfl, rfl, Or.inl ⟨e.1, e.2, rfl⟩⟩
  · split at h
    · rename_i e
      cases h
      exact ⟨rfl, rfl, Or.inr ⟨e.1, e.2, rfl⟩⟩
    · contradiction

theorem vikaraPairs {α : Type} (h : α) :
    vikara ⟨h, "kaMsa", .Ca⟩ = some ⟨h, "kaMsa", .yaY⟩ ∧
    vikara ⟨h, "paraSu", .yat⟩ = some ⟨h, "paraSu", .aY⟩ ∧
    vikara ⟨h, "kaMsa", .yat⟩ = none ∧
    vikara ⟨h, "paraSu", .Ca⟩ = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The inherited default and its local exceptions

4.4.1 provides a default up to the start of 4.4.76. Each new semantic
heading receives it independently. For 4.4.2 we restrict lexical usage to
examples in the commentary, including the distinction between an agent
in the instrumental and an instrument.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.1.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/sarvanisutrani/4.4.2.htm
-/

inductive Link where
  | instrument | instrumentalAgent | otherCase
  deriving DecidableEq, Repr

inductive Sense where
  | plays | digs | wins | won | prepared | crosses | carati
  | livelihood | transports | broughtAbout
  deriving DecidableEq, Repr

def Sense.heading : Sense → Nat
  | .plays | .digs | .wins | .won => 2
  | .prepared => 3
  | .crosses => 5
  | .carati => 8
  | .livelihood => 12
  | .transports => 15
  | .broughtAbout => 19

def ordinary (n : Nat) : List Affix :=
  if 2 ≤ n ∧ n < 76 then [.Wak] else []

-- coverage: 4.4.1 | defaultDomain | Scope of the inherited ṭhak default in pāda 4.4 before any lexical exceptions
theorem defaultDomain (n : Nat) : .Wak ∈ ordinary n ↔ 2 ≤ n ∧ n < 76 := by
  unfold ordinary
  split <;> simp_all

def vocalic (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def nuclei (x : String) : Nat := (x.toList.filter vocalic).length

def penult (x : String) : Option Char := x.toList.reverse[1]?

/-! The gaṇas below are finite selections from the Kāśikā. The pāda
substitution in parpādi is outside this suffix selection. We include
dhanurdaṇḍa both together and separately, as also kraya and vikraya.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.13.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.19.htm
-/

def parpadi : List String :=
  ["parpa", "aSva", "aSvatTa", "raTa", "jAla", "nyAsa", "vyAla", "pAda"]

def vetanadi : List String :=
  ["vetana", "vAha", "arDavAha", "DanurdaRqa", "Danus", "daRqa", "jAla",
   "vesa", "upavesa", "prezaRa", "upasti", "suKa", "SayyA", "Sakti",
   "upaveza", "pAda", "upasTAna"]

def trade : List String := ["vasna", "krayavikraya", "kraya", "vikraya"]

def utsangadi : List String := ["utsaNga", "uqupa", "utpata", "piwaka"]

def bhastradi : List String :=
  ["BastrA", "Barawa", "BaraRa", "SIrzaBAra", "SIrzeBAra", "aMsaBAra", "aMseBAra"]

def aksadyutadi : List String :=
  ["akzadyUta", "jAnuprahfta", "jaNGAprahfta", "pAdasvedana", "kaRwakamardana",
   "gatAgata", "yAtopayAta", "anugata"]

/-- The meaning is supplied by the analysis. Prepared means improved or
seasoned with the given substance. Crossing includes floating. Carati
includes eating and going, with ākarṣa restricted to a touchstone.
Transport is carrying elsewhere, and broughtAbout is the nirvṛtta reading.
Lists encode alternatives, with no significance to their order.
The ṣ in the text of 4.4.7 is due to sandhi. We retain a distinct ṣṭhan
in 4.4.10, 11, 16, 17, including both choices in the reading of 4.4.11
given in the Kāśikā edition linked above. -/
def proposals (d : List Affix) (x : String) : Sense → List Affix
  | .plays | .won => if x ∈ ["akza", "SalAkA"] then d else []
  | .digs => if x ∈ ["aBri", "kuddAla"] then d else []
  | .wins => if x = "akza" then d else []
  | .prepared =>
    if x = "kulatTa" ∨ penult x = some 'k' then [.aR] else d
  | .crosses =>
    if x = "gopucCa" then [.WaY]
    else if x = "nO" ∨ nuclei x = 2 then [.Wan]
    else d
  | .carati =>
    if x = "SvagaRa" then [.WaY, .zWan]
    else if x = "Akarza" then [.zWal]
    else if x ∈ parpadi then [.zWan]
    else d
  | .livelihood =>
    if x = "AyuDa" then [.Ca, .Wan]
    else if x ∈ trade then [.Wan]
    else if x ∈ vetanadi then d
    else []
  | .transports =>
    if x = "vivaDa" ∨ x = "vIvaDa" then .zWan :: d
    else if x = "kuwilikA" then [.aR]
    else if x ∈ bhastradi then [.zWan]
    else if x ∈ utsangadi then d
    else []
  | .broughtAbout => if x ∈ aksadyutadi then d else []

def select (m : Sense) (x : String) (r : Link := .instrument) : List Affix :=
  if r = .instrument then proposals (ordinary m.heading) x m else []

theorem hasInstrument (m : Sense) (x : String) (r : Link)
    (h : select m x r ≠ []) : r = .instrument := by
  by_cases hr : r = .instrument
  · exact hr
  · exact (h (by simp [select, hr])).elim

theorem renewDefault (m : Sense) (x : String) :
    select m x = proposals [.Wak] x m := by
  cases m <;> rfl

-- coverage: 4.4.2 | instrumentalUses | All four senses on attested instruments with agent and unlicensed digging counterexamples
theorem instrumentalUses :
    select .plays "akza" = [.Wak] ∧ select .digs "aBri" = [.Wak] ∧
    select .wins "akza" = [.Wak] ∧ select .won "akza" = [.Wak] ∧
    select .won "akza" .instrumentalAgent = [] ∧
    select .won "devadatta" .instrumentalAgent = [] ∧
    select .digs "aNguli" = [] := by decide

-- coverage: 4.4.3 | seasoningDefault | The ṭhak default on compatible prepared-with bases outside the two 4.4.4 exceptions
theorem seasoningDefault (x : String) :
    select .prepared x = [.Wak] ↔ x ≠ "kulatTa" ∧ penult x ≠ some 'k' := by
  rw [renewDefault, proposals]
  split
  · rename_i h
    rcases h with h | h <;> simp [h]
  · simp_all

-- coverage: 4.4.4 | seasoningException | Kulattha or a computed penultimate k selects aṇ exclusively in the prepared sense
theorem seasoningException (x : String) :
    select .prepared x = [.aR] ↔ x = "kulatTa" ∨ penult x = some 'k' := by
  rw [renewDefault, proposals]
  split <;> simp_all

theorem penultimateK (left : List Char) (finalSound : Char) :
    select .prepared (String.mk (left ++ ['k', finalSound])) = [.aR] := by
  apply (seasoningException _).2
  exact Or.inr (by simp [penult])

-- coverage: 4.4.5 | crossingDefault | Renew ṭhak for compatible crossing instruments outside gopuccha, nau and two-vowel bases
theorem crossingDefault (x : String) :
    select .crosses x = [.Wak] ↔ x ≠ "gopucCa" ∧ x ≠ "nO" ∧ nuclei x ≠ 2 := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split
    · rename_i h
      rcases h with h | h <;> simp [h]
    · simp_all

-- coverage: 4.4.6 | cowTailOnly | ṭhañ replaces the default precisely for gopuccha in crossing
theorem cowTailOnly (x : String) :
    select .crosses x = [.WaY] ↔ x = "gopucCa" := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split <;> simp_all

-- coverage: 4.4.7 | boatOrTwoVowels | Exactly nau and bases with two computed vowels receive unmarked ṭhan for crossing
theorem boatOrTwoVowels (x : String) :
    select .crosses x = [.Wan] ↔ x = "nO" ∨ nuclei x = 2 := by
  rw [renewDefault, proposals]
  split
  · subst x
    decide
  · split <;> simp_all

theorem separatedVowels (p q r : List Char) (a b : Char)
    (hp : p.filter vocalic = []) (hq : q.filter vocalic = []) (hr : r.filter vocalic = [])
    (ha : vocalic a = true) (hb : vocalic b = true) :
    select .crosses (String.mk (p ++ [a] ++ q ++ [b] ++ r)) = [.Wan] := by
  apply (boatOrTwoVowels _).2
  exact Or.inr (by simp [nuclei, hp, hq, hr, ha, hb])

-- coverage: 4.4.8 | caratiDefault | Carati restores the default except for the two special nouns and the modelled parpādi set
theorem caratiDefault (x : String) :
    select .carati x = [.Wak] ↔ x ≠ "SvagaRa" ∧ x ≠ "Akarza" ∧ x ∉ parpadi := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 4.4.9 | touchstone | The touchstone receives ṣṭhal alone under carati
theorem touchstone (x : String) :
    select .carati x = [.zWal] ↔ x = "Akarza" := by
  rw [renewDefault, proposals]
  split
  · subst x
    decide
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 4.4.10 | parpaGroup | Exclusive ṣṭhan for the listed parpādi nouns under carati
theorem parpaGroup (x : String) :
    select .carati x = [.zWan] ↔ x ∈ parpadi := by
  rw [renewDefault, proposals]
  split
  · subst x
    decide
  · split
    · subst x
      decide
    · split <;> simp_all

-- coverage: 4.4.11 | dogPack | Carati on śvagaṇa combines ṭhañ with ṣṭhan and excludes the default
theorem dogPack (x : String) :
    select .carati x = [.WaY, .zWan] ↔ x = "SvagaRa" := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 4.4.12 | livingBy | Livelihood ṭhak licensed exactly on the finite vetanādi selection including dhanurdaṇḍa together and separately
theorem livingBy (x : String) :
    select .livelihood x = [.Wak] ↔ x ∈ vetanadi := by
  rw [renewDefault, proposals]
  split
  · subst x
    decide
  · split
    · rename_i h
      simp only [trade, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
    · split <;> simp_all

-- coverage: 4.4.13 | trading | Vasna and the compound and separate buying or selling terms take only ṭhan in livelihood
theorem trading (x : String) :
    select .livelihood x = [.Wan] ↔ x ∈ trade := by
  rw [renewDefault, proposals]
  split
  · subst x
    decide
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 4.4.14 | livingByArms | Only āyudha combines cha with ṭhan for livelihood
theorem livingByArms (x : String) :
    select .livelihood x = [.Ca, .Wan] ↔ x = "AyuDa" := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all

-- coverage: 4.4.15 | transportGroup | All four listed utsaṅgādi stems receive only ṭhak in the transport reading
theorem transportGroup (x : String) (h : x ∈ utsangadi) :
    select .transports x = [.Wak] := by
  simp only [utsangadi, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.4.16 | bagGroup | All seven listed bhastrādi stems receive ṣṭhan alone for transport
theorem bagGroup (x : String) (h : x ∈ bhastradi) :
    select .transports x = [.zWan] := by
  simp only [bhastradi, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.4.17 | optionalTransport | Optional ṣṭhan retains ṭhak precisely for the short and long vowel variants of vivadha
theorem optionalTransport (x : String) :
    select .transports x = [.zWan, .Wak] ↔ x = "vivaDa" ∨ x = "vIvaDa" := by
  rw [renewDefault, proposals]
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · split <;> simp_all

-- coverage: 4.4.18 | crookedInstrument | Within the transporting sense only kuṭilikā receives aṇ
theorem crookedInstrument (x : String) :
    select .transports x = [.aR] ↔ x = "kuwilikA" := by
  rw [renewDefault, proposals]
  split
  · rename_i h
    rcases h with rfl | rfl <;> decide
  · split
    · simp_all
    · split
      · simp_all
      · split <;> simp_all

-- coverage: 4.4.19 | causedBy | In the nirvṛtta sense the listed akṣadyūtādi bases license the renewed ṭhak default
theorem causedBy (x : String) :
    select .broughtAbout x = [.Wak] ↔ x ∈ aksadyutadi := by
  rw [renewDefault, proposals]
  split <;> simp_all

/-- The same noun can belong to two gaṇas with different affixes. A third
reading cannot inherit a license from either. Counting the vowels in
ghaṭa and uḍupa also tests the two branches of the crossing analysis. -/
theorem independentDomains :
    select .carati "jAla" = [.zWan] ∧ select .livelihood "jAla" = [.Wak] ∧
    select .transports "jAla" = [] ∧ select .crosses "Gawa" = [.Wan] ∧
    select .crosses "uqupa" = [.Wak] ∧ select .transports "uqupa" = [.Wak] ∧
    select .prepared "daDi" = [.Wak] ∧ select .carati "daDi" = [.Wak] ∧
    select .broughtAbout "akza" = [] ∧ select .broughtAbout "akzadyUta" = [.Wak] := by
  decide

/-- These are the only sites of multiple outputs across all ten senses,
including unrestricted input stems. -/
theorem twoChoices (m : Sense) (x : String) :
    (select m x).length = 2 ↔
      (m = .carati ∧ x = "SvagaRa") ∨
      (m = .livelihood ∧ x = "AyuDa") ∨
      (m = .transports ∧ (x = "vivaDa" ∨ x = "vIvaDa")) := by
  rw [renewDefault]
  cases m <;> rw [proposals] <;> (repeat' split) <;> simp_all

theorem boundedDistinct (m : Sense) (x : String) (r : Link) :
    (select m x r).length ≤ 2 ∧ (select m x r).Nodup := by
  by_cases h : r = .instrument
  · subst r
    rw [renewDefault]
    cases m <;> rw [proposals] <;> (repeat' split) <;> decide
  · simp [select, h]

/-! ## Unaccented stems for regular examples

This last check uses a restricted realization of the affixes. It assumes
regular a/ā/i/ī deletion, the usual initial vowel vṛddhi for ṭhak,
ṭhañ and aṇ, and no competing sound changes. Use only with examples
satisfying those assumptions. The special pāda substitution, the
u-final and nau examples, accent, and subsequent inflection are outside
this calculation. The spelling of śvagaṇa follows the Kāśikā on 4.4.11.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
-/

def raiseFirst : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c ∈ ['a', 'A'] then some ('A' :: rest)
    else if c ∈ ['i', 'I', 'e', 'E'] then some ('E' :: rest)
    else if c ∈ ['u', 'U', 'o', 'O'] then some ('O' :: rest)
    else if vocalic c then none
    else (raiseFirst rest).map (c :: ·)

def regularStem (x : String) (a : Affix) : Option String := do
  let c :: rest := x.toList.reverse | none
  guard (c ∈ ['a', 'A', 'i', 'I'])
  let base := rest.reverse
  let graded ← if a ∈ [.Wak, .WaY, .aR] then raiseFirst base else some base
  let ending ← match a with
    | .Wak | .WaY | .Wan | .zWan | .zWal => some "ika"
    | .aR => some "a"
    | .Ca => some "Iya"
    | _ => none
  return String.mk graded ++ ending

def regularStems (m : Sense) (x : String) : Option (List String) :=
  (select m x).mapM (regularStem x)

theorem regularExamples :
    regularStems .plays "akza" = some ["Akzika"] ∧
    regularStems .prepared "kulatTa" = some ["kOlatTa"] ∧
    regularStems .crosses "gopucCa" = some ["gOpucCika"] ∧
    regularStems .crosses "Gawa" = some ["Gawika"] ∧
    regularStems .livelihood "vetana" = some ["vEtanika"] ∧
    regularStems .transports "utsaNga" = some ["OtsaNgika"] ∧
    regularStems .transports "BastrA" = some ["Bastrika"] ∧
    regularStems .transports "kuwilikA" = some ["kOwilika"] ∧
    regularStems .broughtAbout "akzadyUta" = some ["AkzadyUtika"] := by
  decide

/-- The two alternatives remain distinct in each case, even without accent.
The two spellings of vivadha converge only on the ṭhak branch. -/
theorem distinctReadings (m : Sense) (x : String) (h : (select m x).length = 2) :
    ∃ a b, regularStems m x = some [a, b] ∧ a ≠ b := by
  rcases (twoChoices m x).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hv⟩
  · exact ⟨"SvAgaRika", "SvagaRika", by decide⟩
  · exact ⟨"AyuDIya", "AyuDika", by decide⟩
  · rcases hv with rfl | rfl
    · exact ⟨"vivaDika", "vEvaDika", by decide⟩
    · exact ⟨"vIvaDika", "vEvaDika", by decide⟩

end Panini.Batch.B088
