import Std

/-!
# Aṣṭādhyāyī 7.3.4–23 • Where does taddhita vṛddhi apply?

Numbering follows the pinned sūtra list
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt.
Readings, example stems and contrasts follow the Kāśikāvṛtti ad 7.3.3–23,
available rule by rule at Sanskrit Documents, e.g.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.23.htm

We transform the bases at the grading step only. Inputs are analysed stems
and a separately licensed taddhita with its final marker still visible.
Spellings use SLP1 (A ā, I ī, U ū, f ṛ, E ai, O au, S ś, z ṣ, Y ñ, R ṇ).
The two entry points handle disjoint samples of derivations. Lexical sets
are selections. No prediction of affix eligibility, no later junction,
stem-final deletion or inflection, no Vedic variation. An unrecognised
case receives only the background operation of this fragment.
-/

namespace Panini.Batch.B171

/-- The sample represents ñit, ṇit and kit by final markers. -/
def marked (t : String) : Bool :=
  match t.toList.getLast? with
  | some c => ['Y', 'R', 'k'].contains c
  | none => false

/-- The vowel inventory used here. The output Ar includes the r of 1.1.51. -/
def gradeVowel : Char → Option (List Char)
  | 'a' | 'A' => some ['A']
  | 'i' | 'I' | 'e' | 'E' => some ['E']
  | 'u' | 'U' | 'o' | 'O' => some ['O']
  | 'f' | 'F' => some ['A', 'r']
  | _ => none

def gradeFirst : List Char → List Char
  | [] => []
  | c :: cs =>
    match gradeVowel c with
    | some out => out ++ cs
    | none => c :: gradeFirst cs

def grade (s : String) : String := String.mk (gradeFirst s.toList)

/-- The comparison allows arbitrary later vowels, even ones of another grade. -/
theorem first_only (cs tail : List Char) (v : Char) (out : List Char)
    (hc : ∀ c ∈ cs, gradeVowel c = none) (hv : gradeVowel v = some out) :
    gradeFirst (cs ++ v :: tail) = cs ++ out ++ tail := by
  induction cs with
  | nil => simp [gradeFirst, hv]
  | cons c cs ih =>
    have hrest : ∀ x ∈ cs, gradeVowel x = none :=
      fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp [gradeFirst, hc c (by simp), ih hrest]

/-! ## 7.3.4–9 • Alternatives to grading the following vowel

The relevant y or v stands immediately before the first vowel.
The edge flag records a pada-final glide as in 7.3.3. A head is supplied
as a lexical constituent, so membership can extend to a longer base without
string-prefix guesses. Sva and SvA represent śvan in the selected compounds.
The length in śvāpada is given, following the Nyāsa on 7.3.9. We restrict
7.3.8 to iñ itself and 7.3.9 to the aṇ example.
-/

def insertAic : List Char → List Char
  | [] => []
  | c :: cs =>
    if (gradeVowel c).isSome then c :: cs
    else if (cs.head?.bind gradeVowel).isSome then
      if c == 'y' then 'E' :: c :: cs
      else if c == 'v' then 'O' :: c :: cs
      else c :: cs
    else c :: insertAic cs

/-- In vyV the first glide does not itself host the augment. -/
theorem adjacent_glide (v : Char) (tail : List Char) (hv : (gradeVowel v).isSome = true) :
    insertAic ('v' :: 'y' :: v :: tail) = 'v' :: 'E' :: 'y' :: v :: tail ∧
    insertAic ('d' :: 'v' :: v :: tail) = 'd' :: 'O' :: 'v' :: v :: tail := by
  have hy : gradeVowel 'y' = none := by decide
  have hw : gradeVowel 'v' = none := by decide
  have hd : gradeVowel 'd' = none := by decide
  simp [insertAic, hy, hw, hd, hv]

def dogHead (h : String) : Bool := h == "Sva" || h == "SvA"

def dvaradi (h : String) : Bool :=
  ["dvAra", "svara", "vyalkaSa", "svasti", "svar", "sPyakfta",
   "svAdumfdu", "sva"].contains h || dogHead h

def svagatadi (s : String) : Bool :=
  ["svAgata", "svaDvara", "svaNga", "vyaNga", "vyaqa", "vyavahAra", "svapati"].contains s

/-- The two prohibitions on the exceptional treatment restore regular grading.
The optional rule returns both alternatives in a fixed order. -/
def onset (head rest t : String) (edge : Bool := false) (reciprocal : Bool := false) :
    List String :=
  let s := head ++ rest
  let regular := grade s
  let insertion := String.mk (insertAic s.toList)
  if !marked t then [s]
  else if reciprocal || svagatadi s || (dogHead head && t == "iY") then [regular]
  else if dogHead head && rest == "pada" && t == "aR" then [regular, insertion]
  else if dvaradi head || (head == "nyagroDa" && rest == "") ||
          (edge && head != "nyagroDa") then [insertion]
  else [regular]

-- coverage: 7.3.4 | lexical_glides | Nonfinal v and y receive different augments, including the dvāra-initial compound.
theorem lexical_glides :
    onset "dvAra" "" "Wak" = ["dOvAra"] ∧
    onset "dvAra" "pAla" "aR" = ["dOvArapAla"] ∧
    onset "vyalkaSa" "" "aR" = ["vEyalkaSa"] ∧
    onset "svara" "" "aR" = ["sOvara"] ∧
    onset "dvAra" "" "ya" = ["dvAra"] := by decide

-- coverage: 7.3.5 | nyagrodha_alone | Insertion in independent nyagrodha contrasts with grading in nyagrodhamūla.
theorem nyagrodha_alone :
    onset "nyagroDa" "" "aR" = ["nEyagroDa"] ∧
    onset "nyagroDa" "mUla" "aR" = ["nyAgroDamUla"] := by decide

-- coverage: 7.3.6 | reciprocal_veto | Reciprocal sense cancels insertion and restores first-vowel grading for every marked input.
theorem reciprocal_veto (head rest t : String) (edge : Bool) (h : marked t = true) :
    onset head rest t edge true = [grade (head ++ rest)] := by
  simp [onset, h]

example : onset "vyAvakroSa" "" "aY" true true = ["vyAvakroSa"] ∧
          onset "vyAkaraRa" "" "aR" true = ["vEyAkaraRa"] := by decide

-- coverage: 7.3.7 | svagata_veto | Sample lexical vetoes override both edge-based and sva-based insertion.
theorem svagata_veto :
    onset "svAgata" "" "Wak" true = ["svAgata"] ∧
    onset "vyavahAra" "" "Wak" true = ["vyAvahAra"] ∧
    onset "sva" "pati" "Qak" = ["svApati"] ∧
    onset "sva" "grAma" "WaY" = ["sOvagrAma"] := by decide

-- coverage: 7.3.8 | inj_veto | In śvan-initial compounds iñ suppresses au insertion, unlike aṇ before the same grading step.
theorem inj_veto :
    onset "Sva" "Bastra" "iY" = ["SvABastra"] ∧
    onset "SvA" "daMzwra" "iY" = ["SvAdaMzwra"] ∧
    onset "SvA" "daMzwra" "aR" = ["SOvAdaMzwra"] := by decide

-- coverage: 7.3.9 | pada_options | Both paths in śvāpada with aṇ, contrasted with the different second member daṃṣṭra.
theorem pada_options :
    onset "SvA" "pada" "aR" = ["SvApada", "SOvApada"] ∧
    (onset "SvA" "daMzwra" "aR").length = 1 := by decide

/-! ## 7.3.10–23 • Grading the members of a compound

The second member is kept separate even when junction would coalesce
the adjacent vowels (7.3.14, 22). Relations and taddhita meanings are
supplied independently of the spelling. In particular, a use denoting
hiring is distinct from an affix denoting future time, even if the work
in question will take place later. The eastern settlement sample uses
the second segment of a village name or the name of a city (7.3.14).
-/

inductive Relation where
  | ordinary | partOf | direction | hymnDvandva | offeringDvandva
  deriving DecidableEq, BEq

inductive Sense where
  | ordinary | born | future | hired | properName
  deriving DecidableEq, BEq

def country (r : String) : Bool := ["paYcAla", "madra"].contains r

def easternSettlement (r : String) : Bool :=
  ["izukAmaSamI", "kfzRamfttikA", "pAwaliputra", "kAnyakubja"].contains r

def numeral (s : String) : Bool := ["dvi", "tri", "paYca", "zazwi", "saptati"].contains s

def measure (s : String) : Bool :=
  ["kuqava", "suvarRa", "nizka", "SARa", "kalApa", "lohita"].contains s

/-- Environments of 7.3.11–18. Temporal units have separate clauses,
following the Kāśikā at 7.3.15. -/
def secondContext (l r : String) (rel : Relation) (sense : Sense) : Bool :=
  (rel == .partOf && ["pUrva", "apara"].contains l && ["varza", "hemanta"].contains r) ||
  (["su", "sarva", "arDa"].contains l && country r) ||
  (rel == .direction && ["pUrva", "apara", "dakziRa"].contains l &&
    ((country r && r != "madra") || easternSettlement r)) ||
  (numeral l &&
    (r == "saMvatsara" || numeral r ||
     (r == "varza" && sense != .future) ||
     (measure r && sense != .properName && r != "SARa"))) ||
  (l == "prozWa" && r == "pada" && sense == .born)

/-- Selected entries of the open anuśatikādi group. The rājapuruṣa
qualification belongs to that entry alone. -/
def anusatikadi (l r t : String) : Bool :=
  [("anu", "Satika"), ("anu", "saMvatsara"), ("kuru", "paYcAla"),
   ("iha", "loka"), ("para", "loka"), ("sarva", "loka"), ("sarva", "puruza"),
   ("sarva", "BUmi")].contains (l, r) ||
  (l == "rAja" && r == "puruza" && t == "zyaY")

def deity (s : String) : Bool :=
  ["agni", "marut", "soma", "indra", "indrA", "mitrA", "varuRa", "skanda", "viSAKa"].contains s

def longFinal (s : String) : Bool :=
  match s.toList.getLast? with
  | some c => ['A', 'I', 'U', 'F', 'e', 'E', 'o', 'O'].contains c
  | none => false

/-- The input includes earlier member-final length changes, if any.
The two exceptions apply only in the deity-dvandva branch. -/
def bothContext (l r t : String) (rel : Relation) : Bool :=
  ["hfd", "Baga", "sinDu"].contains r || anusatikadi l r t ||
  ((rel == .hymnDvandva || rel == .offeringDvandva) && deity l && deity r &&
   r != "indra" && !(longFinal l && r == "varuRa"))

def compound (l r t : String) (rel : Relation := .ordinary) (sense : Sense := .ordinary) :
    String × String :=
  if marked t then
    if secondContext l r rel sense then (l, grade r)
    else if bothContext l r t rel then (grade l, grade r)
    else (grade l, r)
  else (l, r)

theorem unmarked_preserved (l r t : String) (rel : Relation) (sense : Sense)
    (ht : marked t = false) : compound l r t rel sense = (l, r) := by
  simp [compound, ht]

-- coverage: 7.3.10 | second_member_scope | In the 7.3.11–18 fragment only the second member's first vowel is graded, preserving its full tail.
theorem second_member_scope (l t : String) (rel : Relation) (sense : Sense)
    (cs tail : List Char) (v : Char) (out : List Char)
    (hc : ∀ c ∈ cs, gradeVowel c = none) (hv : gradeVowel v = some out)
    (ht : marked t = true)
    (hs : secondContext l (String.mk (cs ++ v :: tail)) rel sense = true) :
    compound l (String.mk (cs ++ v :: tail)) t rel sense =
      (l, String.mk (cs ++ out ++ tail)) := by
  simp [compound, ht, hs, grade, first_only cs tail v out hc hv]

-- coverage: 7.3.11 | season_part | Pūrva and apara in the part-of-season reading, with an ordinary modifier as control.
theorem season_part :
    compound "pUrva" "varza" "Wak" .partOf = ("pUrva", "vArza") ∧
    compound "apara" "hemanta" "aR" .partOf = ("apara", "hEmanta") ∧
    compound "pUrva" "varza" "WaY" = ("pOrva", "varza") := by decide

-- coverage: 7.3.12 | pancala_prefixes | Su, sarva and ardha shift grading to the country name Pañcāla.
theorem pancala_prefixes :
    compound "su" "paYcAla" "vuY" = ("su", "pAYcAla") ∧
    compound "sarva" "paYcAla" "vuY" = ("sarva", "pAYcAla") ∧
    compound "arDa" "paYcAla" "vuY" = ("arDa", "pAYcAla") := by decide

-- coverage: 7.3.13 | directional_country | Directional pūrva shifts grading for Pañcāla but excludes Madra and the non-directional reading.
theorem directional_country :
    compound "pUrva" "paYcAla" "vuY" .direction = ("pUrva", "pAYcAla") ∧
    compound "pUrva" "madra" "aY" .direction = ("pOrva", "madra") ∧
    compound "pUrva" "paYcAla" "vuY" = ("pOrva", "paYcAla") := by decide

-- coverage: 7.3.14 | eastern_places | Direction plus selected eastern village and city names before junction, with a reading contrast.
theorem eastern_places :
    compound "pUrva" "izukAmaSamI" "aR" .direction = ("pUrva", "EzukAmaSamI") ∧
    compound "apara" "kfzRamfttikA" "aR" .direction = ("apara", "kArzRamfttikA") ∧
    compound "pUrva" "pAwaliputra" "vuY" .direction = ("pUrva", "pAwaliputra") ∧
    compound "pUrva" "izukAmaSamI" "aR" = ("pOrva", "izukAmaSamI") := by decide

-- coverage: 7.3.15 | numbered_units | Dvi before saṃvatsara or numerals, including future meaning, contrasted with samā.
theorem numbered_units :
    compound "dvi" "saMvatsara" "WaY" .ordinary .future = ("dvi", "sAMvatsara") ∧
    compound "dvi" "zazwi" "WaY" = ("dvi", "zAzwi") ∧
    compound "dvi" "saptati" "WaY" = ("dvi", "sAptati") ∧
    compound "dvi" "samA" "WaY" = ("dvE", "samA") := by decide

-- coverage: 7.3.16 | years_by_sense | For tri-varṣa, future affix meaning alone restores grading of tri, including the hiring contrast.
theorem years_by_sense (s : Sense) :
    compound "tri" "varza" "WaY" .ordinary s =
      if s = .future then ("trE", "varza") else ("tri", "vArza") := by
  cases s <;> decide

-- coverage: 7.3.17 | measure_exceptions | Kuḍava and niṣka take the shift while śāṇa and the proper name with kalāpa retain initial grading.
theorem measure_exceptions :
    compound "dvi" "kuqava" "WaY" = ("dvi", "kOqava") ∧
    compound "dvi" "nizka" "WaY" = ("dvi", "nEzka") ∧
    compound "dvi" "SARa" "aR" = ("dvE", "SARa") ∧
    compound "paYca" "kalApa" "WaY" .ordinary .properName = ("pAYca", "kalApa") := by decide

-- coverage: 7.3.18 | birth_under_prosthapada | Birth under Proṣṭhapadā grades pada, contrasted with ordinary occurrence.
theorem birth_under_prosthapada :
    compound "prozWa" "pada" "aR" .ordinary .born = ("prozWa", "pAda") ∧
    compound "prozWa" "pada" "aR" = ("prOzWa", "pada") := by decide

-- coverage: 7.3.19 | double_grading | Both members undergo grading for hṛd, bhaga and sindhu after the indicated stems.
theorem double_grading :
    compound "su" "hfd" "aR" = ("sO", "hArd") ∧
    compound "su" "Baga" "zyaY" = ("sO", "BAga") ∧
    compound "dur" "Baga" "zyaY" = ("dOr", "BAga") ∧
    compound "saktu" "sinDu" "aR" = ("sAktu", "sEnDu") := by decide

-- coverage: 7.3.20 | lexical_double | Selected anuśatikādi pairs take both grades, with the suffix restriction for rājapuruṣa.
theorem lexical_double :
    compound "anu" "Satika" "aR" = ("Anu", "SAtika") ∧
    compound "kuru" "paYcAla" "aR" = ("kOru", "pAYcAla") ∧
    compound "iha" "loka" "WaY" = ("Eha", "lOka") ∧
    compound "rAja" "puruza" "zyaY" = ("rAja", "pOruza") ∧
    compound "rAja" "puruza" "PiY" = ("rAja", "puruza") := by decide

-- coverage: 7.3.21 | ritual_pair | Both members of the ritual Agni-Marut pair are graded, unlike ordinary deity coordination.
theorem ritual_pair :
    compound "agni" "marut" "aR" .hymnDvandva = ("Agni", "mArut") ∧
    compound "agni" "marut" "aR" .offeringDvandva = ("Agni", "mArut") ∧
    compound "skanda" "viSAKa" "aR" = ("skAnda", "viSAKa") := by decide

-- coverage: 7.3.22 | second_indra | Second Indra stays ungraded after Soma, while initial Indra permits both grades before junction.
theorem second_indra :
    compound "soma" "indra" "aR" .offeringDvandva = ("sOma", "indra") ∧
    compound "indra" "agni" "aR" .offeringDvandva = ("Endra", "Agni") := by decide

-- coverage: 7.3.23 | varuna_after_length | Varuṇa after final ā in two ritual compounds versus short i in Agni.
theorem varuna_after_length :
    compound "indrA" "varuRa" "aR" .offeringDvandva = ("EndrA", "varuRa") ∧
    compound "mitrA" "varuRa" "aR" .offeringDvandva = ("mEtrA", "varuRa") ∧
    compound "agni" "varuRa" "aR" .offeringDvandva = ("Agni", "vAruRa") := by decide

end Panini.Batch.B171
