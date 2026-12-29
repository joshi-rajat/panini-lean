import Std

/-!
# Affix choice in Aṣṭādhyāyī 4.4.20–39

The models take the case of the related expression in the paraphrase, a
disambiguated IAST stem or its analysis, and the intended relation. They
return the available taddhita steps within this passage. The default ṭhak
comes from 4.4.1. An empty list says that this fragment licenses no step.
A list containing an elision records a successful derivation.

The source for the scope, case changes and examples is the Kāśikā on
4.4.1, 4.4.19–39, available at
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/चतुर्थः_पादः .
Additional commentary is identified locally. The lexical samples below
are finite. We presuppose a coherent Sanskrit paraphrase, omit optional
use of the paraphrase itself, and do not infer word senses from spelling.
-/

namespace Panini.Batch.B089

-- coverage: 4.4.20 | ktri_obligatory | Given a ktri derivative in the result relation, only map is available.
-- coverage: 4.4.21 | result_pair | Match indeclinable apamitya and instrumental yācita to kak and kan respectively.
-- coverage: 4.4.22 | mixed_default | Instrumental mixture after excluding the two replacements and salt elision.
-- coverage: 4.4.23 | powder_iff | Select ini exclusively for cūrṇa in an instrumental mixture.
-- coverage: 4.4.24 | salt_luk_iff | Elide an introduced ṭhak exactly for substance-denoting lavaṇa.
-- coverage: 4.4.25 | bean_iff | Select aṇ exclusively for mudga in an instrumental mixture.
-- coverage: 4.4.26 | dressing_iff | Require instrumental relation and membership in a supplied list of condiments.
-- coverage: 4.4.27 | vartate_simple | Restrict simple instrumental bases to ojas, sahas and ambhas.
-- coverage: 4.4.28 | vartate_direction | Test both members and the accusative for the six directional analyses.
-- coverage: 4.4.29 | vartate_pari | Accusative parimukha and the Kāśikā extension paripārśva.
-- coverage: 4.4.30 | lender_default | Contrast an advance seeking a double or triple return with repayment.
-- coverage: 4.4.31 | lender_exceptions | Distinguish the two exceptional loan terms under the same role and case restrictions.
-- coverage: 4.4.32 | glean_iff | Accusative picking of fallen items one at a time.
-- coverage: 4.4.33 | guarded_stem | Derive an unaccented ika stem for the accusative object of guarding on the supported bases.
-- coverage: 4.4.34 | making_iff | Distinguish grammatical analysis and vessel production from noise-making.
-- coverage: 4.4.35 | quarry_iff | Test a sample of bird, fish and game terms in the accusative.
-- coverage: 4.4.36 | paripantha_both | Both standing and striking select ṭhak with accusative paripantha.
-- coverage: 4.4.37 | running_ordinary | Test compound-final mātha, padavī and the following sense of anupada.
-- coverage: 4.4.38 | running_two_iff | Preserve ṭhañ and ṭhak as two choices for accusative ākranda.
-- coverage: 4.4.39 | taking_iff | Require a genuine compound with final member pada in the accusative.

/-- `bare` is an indeclinable. `other` collects the remaining cases. -/
inductive Source where
  | instr | acc | bare | other
  deriving DecidableEq, Repr

inductive Affix where
  | map | kak | kan | thak | ini | an | shthan | shthac | thanj
  deriving DecidableEq, Repr

inductive Step where
  | keep (affix : Affix)
  | luk (affix : Affix)
  deriving DecidableEq, Repr

/-- Apply the default after checking a local condition and the inherited case. -/
def regular (src required : Source) (eligible : Bool) : List Step :=
  if src = required ∧ eligible = true then [.keep .thak] else []

theorem regular_iff (src required : Source) (ok : Bool) :
    regular src required ok = [.keep .thak] ↔ src = required ∧ ok = true := by
  simp [regular]

/-!
## Produced by a means, 4.4.20–21

The input to ktri is the root allomorph before the visible tri of 3.3.88.
The Nyāsa distinguishes this suffix from the numeral tri and treats
apamitya as an indeclinable despite the inherited instrumental relation.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.20.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.21.htm .
The supplementary imap prescription and 4.4.19's own list are omitted.
-/

inductive Means where
  | ktri (allomorph : String)
  | lyap (stem : String)
  | nominal (stem : String)
  deriving DecidableEq, Repr

def resultOf (src : Source) : Means → List Step
  | .ktri _ => if src = .instr then [.keep .map] else []
  | .lyap s => if src = .bare ∧ s = "apamitya" then [.keep .kak] else []
  | .nominal s => if src = .instr ∧ s = "yācita" then [.keep .kan] else []

theorem ktri_obligatory (s : String) (src : Source) (step : Step) :
    step ∈ resultOf src (.ktri s) ↔ src = .instr ∧ step = .keep .map := by
  cases src <;> simp [resultOf]

theorem result_pair (src : Source) (m : Means) :
    (resultOf src m = [.keep .kak] ↔ src = .bare ∧ m = .lyap "apamitya") ∧
    (resultOf src m = [.keep .kan] ↔ src = .instr ∧ m = .nominal "yācita") := by
  cases m <;> cases src <;> simp [resultOf] <;> split <;> simp_all

theorem result_boundaries :
    resultOf .instr (.nominal "tri") = [] ∧
    resultOf .instr (.lyap "apamitya") = [] ∧
    resultOf .bare (.nominal "yācita") = [] := by decide

/-!
## Mixing versus dressing, 4.4.22–26

First determine which affix is introduced, then check elision. The Nyāsa
on 4.4.24 distinguishes the substance from the quality. A test on a quality
below concerns the elision operation alone and presumes no mixture of a
quality with an object.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.24.htm
-/

inductive Denotation where
  | substance | quality
  deriving DecidableEq, Repr

def mixAffix (s : String) : Affix :=
  if s = "cūrṇa" then .ini else if s = "mudga" then .an else .thak

def mixElision (s : String) (d : Denotation) (a : Affix) : Step :=
  if s = "lavaṇa" ∧ d = .substance ∧ a = .thak then .luk a else .keep a

/-- A material ingredient in the saṃsṛṣṭa relation. -/
def mixed (src : Source) (s : String) : List Step :=
  if src = .instr then [mixElision s .substance (mixAffix s)] else []

theorem mix_choices (s : String) :
    (mixAffix s = .thak ↔ s ≠ "cūrṇa" ∧ s ≠ "mudga") ∧
    (mixAffix s = .ini ↔ s = "cūrṇa") ∧
    (mixAffix s = .an ↔ s = "mudga") := by
  by_cases hc : s = "cūrṇa"
  · subst s
    decide
  · by_cases hm : s = "mudga" <;> simp_all [mixAffix]

theorem mixed_kept_iff (src : Source) (s : String) (a : Affix) :
    mixed src s = [.keep a] ↔ src = .instr ∧ mixAffix s = a ∧ s ≠ "lavaṇa" := by
  by_cases hs : s = "lavaṇa"
  · subst s
    cases src <;> simp [mixed, mixElision, mixAffix]
  · cases src <;> simp [mixed, mixElision, hs]

theorem mixed_default (src : Source) (s : String) :
    mixed src s = [.keep .thak] ↔
      src = .instr ∧ s ≠ "cūrṇa" ∧ s ≠ "mudga" ∧ s ≠ "lavaṇa" := by
  rw [mixed_kept_iff, (mix_choices s).1, and_assoc]

theorem powder_iff (src : Source) (s : String) :
    mixed src s = [.keep .ini] ↔ src = .instr ∧ s = "cūrṇa" := by
  rw [mixed_kept_iff, (mix_choices s).2.1]
  by_cases h : s = "cūrṇa" <;> simp_all

theorem salt_luk_iff (s : String) (d : Denotation) (a : Affix) :
    mixElision s d a = .luk .thak ↔
      s = "lavaṇa" ∧ d = .substance ∧ a = .thak := by
  unfold mixElision
  split <;> simp_all

theorem bean_iff (src : Source) (s : String) :
    mixed src s = [.keep .an] ↔ src = .instr ∧ s = "mudga" := by
  rw [mixed_kept_iff, (mix_choices s).2.2]
  by_cases h : s = "mudga" <;> simp_all

theorem salt_trace :
    mixAffix "lavaṇa" = .thak ∧
    mixed .instr "lavaṇa" = [.luk .thak] ∧
    mixed .acc "lavaṇa" = [] ∧
    mixElision "lavaṇa" .quality .thak = .keep .thak := by decide

def dressed (src : Source) (condiments : List String) (s : String) : List Step :=
  regular src .instr (condiments.contains s)

theorem dressing_iff (src : Source) (condiments : List String) (s : String) :
    dressed src condiments s = [.keep .thak] ↔ src = .instr ∧ s ∈ condiments := by
  simp [dressed, regular_iff]

theorem curd_and_water :
    mixed .instr "dadhi" = dressed .instr ["dadhi", "sūpa"] "dadhi" ∧
    dressed .instr ["dadhi", "sūpa"] "udaka" = [] := by decide

/-!
## Vartate, 4.4.27–29

Use a segmentation before sandhi, so prati + īpa is represented separately
from anu + īpa. The accusative in these expressions is adverbial.
See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.28.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.29.htm .
-/

/-- One level of analysis. The first member of a compound may itself be
complex. The separate bahuc constructor describes an affixed expression. -/
inductive Base where
  | simple (s : String)
  | compound (left right : String)
  | bahuc (s : String)
  deriving DecidableEq, Repr

def vartate (src : Source) : Base → List Step
  | .simple s => regular src .instr (["ojas", "sahas", "ambhas"].contains s)
  | .compound l r =>
      regular src .acc
        ((["prati", "anu"].contains l && ["īpa", "loma", "kūla"].contains r) ||
         (l == "pari" && ["mukha", "pārśva"].contains r))
  | .bahuc _ => []

theorem vartate_simple (src : Source) (s : String) :
    vartate src (.simple s) = [.keep .thak] ↔
      src = .instr ∧ (s = "ojas" ∨ s = "sahas" ∨ s = "ambhas") := by
  simp [vartate, regular_iff]

theorem vartate_direction (src : Source) (l r : String) (h : l ≠ "pari") :
    vartate src (.compound l r) = [.keep .thak] ↔
      src = .acc ∧ (l = "prati" ∨ l = "anu") ∧
        (r = "īpa" ∨ r = "loma" ∨ r = "kūla") := by
  simp [vartate, regular_iff, h]

theorem vartate_pari (src : Source) (r : String) :
    vartate src (.compound "pari" r) = [.keep .thak] ↔
      src = .acc ∧ (r = "mukha" ∨ r = "pārśva") := by
  simp [vartate, regular_iff]

theorem vartate_case_shift :
    vartate .instr (.simple "ojas") = [.keep .thak] ∧
    vartate .acc (.simple "ojas") = [] ∧
    vartate .instr (.compound "prati" "īpa") = [] ∧
    vartate .acc (.compound "prati" "īpa") = [.keep .thak] ∧
    vartate .acc (.compound "anu" "mukha") = [] := by decide

/-!
## Giving, 4.4.30–31

In this restricted loan vocabulary the stipulated advance is for a censured
return. A debtor paying back the same amount is outside that reading.
See the Nyāsa and Bālamanoramā at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.30.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.31.htm .
No judgment about lending in general is being computed.
-/

inductive Role where
  | creditor | debtor
  deriving DecidableEq, Repr

def give (src : Source) (role : Role) (s : String) : List Step :=
  if src = .acc ∧ role = .creditor then
    if s = "kusīda" then [.keep .shthan]
    else if s = "daśaikādaśa" then [.keep .shthac]
    else if s ∈ ["dviguṇa", "triguṇa"] then [.keep .thak]
    else []
  else []

theorem lender_default (src : Source) (role : Role) (s : String) :
    give src role s = [.keep .thak] ↔
      src = .acc ∧ role = .creditor ∧ (s = "dviguṇa" ∨ s = "triguṇa") := by
  unfold give
  split
  · split
    · subst s
      simp
    · split
      · subst s
        simp
      · by_cases h : s = "dviguṇa" <;> simp_all
  · simp_all [← and_assoc]

theorem lender_exceptions (src : Source) (role : Role) :
    (give src role "kusīda" = [.keep .shthan] ↔ src = .acc ∧ role = .creditor) ∧
    (give src role "daśaikādaśa" = [.keep .shthac] ↔ src = .acc ∧ role = .creditor) ∧
    give src role "kusīda" ≠ [.keep .thak] ∧
    give src role "daśaikādaśa" ≠ [.keep .thak] := by
  cases src <;> cases role <;> decide

theorem repayment_blocked (src : Source) (s : String) :
    give src .debtor s = [] := by simp [give]

/-!
## Accusative objects, 4.4.32–36

The source paraphrase for gleaning describes picking up individual fallen
items. For karoti, distinguish a grammarian's analysis and a potter's work
from making a sound. The sample of prey names includes a synonym and
species names, with no inference from a descriptive epithet. See
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.32.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.34.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.35.htm .
-/

inductive Work where
  | grammar | pottery | noise
  deriving DecidableEq, Repr

inductive Action where
  | pick (fallen : Bool) (atOnce : Nat)
  | guard
  | make (work : Work)
  | strike
  | stand
  deriving DecidableEq, Repr

def birds := ["pakṣin", "śakuna", "mayūra"]
def fish := ["matsya", "mīna"]
def game := ["mṛga", "hariṇa", "sūkara"]

def action (src : Source) (s : String) (act : Action) : List Step :=
  regular src .acc <| match act with
    | .pick fallen n => fallen && n == 1
    | .guard => true
    | .make .grammar => s == "śabda"
    | .make .pottery => s == "dardura"
    | .make .noise => false
    | .strike => (birds ++ fish ++ game).contains s || s == "paripantha"
    | .stand => s == "paripantha"

theorem glean_iff (src : Source) (s : String) (fallen : Bool) (n : Nat) :
    action src s (.pick fallen n) = [.keep .thak] ↔
      src = .acc ∧ fallen = true ∧ n = 1 := by
  simp [action, regular_iff]

theorem guard_iff (src : Source) (s : String) :
    action src s .guard = [.keep .thak] ↔ src = .acc := by
  simp [action, regular_iff]

theorem making_iff (src : Source) (s : String) (w : Work) :
    action src s (.make w) = [.keep .thak] ↔
      src = .acc ∧ ((s = "śabda" ∧ w = .grammar) ∨ (s = "dardura" ∧ w = .pottery)) := by
  cases w <;> simp [action, regular_iff]

theorem quarry_iff (src : Source) (s : String) (h : s ≠ "paripantha") :
    action src s .strike = [.keep .thak] ↔
      src = .acc ∧ (s ∈ birds ∨ s ∈ fish ∨ s ∈ game) := by
  simp [action, regular_iff, h, or_assoc]

theorem paripantha_both (src : Source) :
    action src "paripantha" .strike = action src "paripantha" .stand ∧
    (action src "paripantha" .stand = [.keep .thak] ↔ src = .acc) := by
  simp [action, regular_iff]

theorem object_boundaries :
    action .acc "kaṇa" (.pick true 2) = [] ∧
    action .acc "śabda" (.make .noise) = [] ∧
    action .acc "samāja" .guard = [.keep .thak] ∧
    action .acc "samāja" (.make .grammar) = [] ∧
    action .acc "mīna" .strike = [.keep .thak] ∧
    action .acc "mayūra" .strike = [.keep .thak] ∧
    action .acc "sūkara" .strike = [.keep .thak] ∧
    action .acc "animiṣa" .strike = [] ∧
    action .acc "mīna" .stand = [] := by decide

/-!
## Paths, destinations and compound members, 4.4.37–39

The flag `follows` describes the sense of anu in anupada. The Nyāsa
restricts this example to going after someone. Either of the two glosses
of ākranda in the Kāśikā can use the same disambiguated key. The two
affixes remain distinct even where their unaccented spellings coincide.
For taking, the stem pada must itself be the second member of a compound.
References are
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.37.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.38.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.39.htm .
-/

def Base.finalMember : Base → Option String
  | .compound _ r => some r
  | _ => none

theorem finalMember_iff (b : Base) (s : String) :
    b.finalMember = some s ↔ ∃ l, b = .compound l s := by
  cases b <;> simp [Base.finalMember]

def running (src : Source) (b : Base) (follows : Bool) : List Step :=
  if src = .acc ∧ b = .simple "ākranda" then [.keep .thanj, .keep .thak]
  else regular src .acc
    (b.finalMember == some "mātha" || b == .simple "padavī" ||
      (b == .compound "anu" "pada" && follows))

theorem running_ordinary (src : Source) (b : Base) (follows : Bool) :
    running src b follows = [.keep .thak] ↔
      src = .acc ∧ ((∃ l, b = .compound l "mātha") ∨ b = .simple "padavī" ∨
        (b = .compound "anu" "pada" ∧ follows = true)) := by
  unfold running
  split
  · next h =>
    rw [h.2]
    simp
  · simp [regular_iff, finalMember_iff, or_assoc]

theorem running_two_iff (src : Source) (b : Base) (follows : Bool) :
    running src b follows = [.keep .thanj, .keep .thak] ↔
      src = .acc ∧ b = .simple "ākranda" := by
  unfold running
  split
  · simp_all
  · unfold regular
    split <;> simp_all

def taking (src : Source) (b : Base) : List Step :=
  regular src .acc (b.finalMember == some "pada")

theorem taking_iff (src : Source) (b : Base) :
    taking src b = [.keep .thak] ↔ src = .acc ∧ ∃ l, b = .compound l "pada" := by
  simp [taking, regular_iff, finalMember_iff]

theorem member_boundaries :
    running .acc (.simple "mātha") false = [] ∧
    running .acc (.compound "daṇḍa" "mātha") false = [.keep .thak] ∧
    running .acc (.compound "anu" "pada") true = [.keep .thak] ∧
    running .acc (.compound "anu" "pada") false = [] ∧
    running .instr (.simple "ākranda") false = [] ∧
    taking .acc (.simple "pada") = [] ∧
    taking .acc (.bahuc "pada") = [] ∧
    taking .acc (.compound "pūrva" "pada") = [.keep .thak] := by decide

/-!
## Checking stem spellings against the Kāśikā

This final projection uses the lexical stem after any internal sandhi.
It handles only the regular examples below. For ṭhak and ṭhañ we take the
first vowel to be a, ā, i, ī, u, ū, e or o before a distinct final a, i,
ī or the ending as. The corresponding vṛddhi step also applies to kak
and aṇ here. The ṣṭhan, ṣṭhac, ini and kan examples keep their first vowel.
No accent, inflection, feminine formation or exceptional sound changes are
computed. Unsupported endings give `none` within the list of candidates.

The relevant downstream rules are 7.2.117–118 for vṛddhi, 7.3.50 for ika,
and 6.4.148 for final vowel loss. See the Kāśikā at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm ,
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
and https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm .
-/

def gradeFirst : List Char → List Char
  | [] => []
  | c :: cs =>
    if c ∈ ['a', 'ā'] then 'ā' :: cs
    else if c ∈ ['i', 'ī', 'e'] then 'a' :: 'i' :: cs
    else if c ∈ ['u', 'ū', 'o'] then 'a' :: 'u' :: cs
    else c :: gradeFirst cs

def grade (s : String) := String.mk (gradeFirst s.toList)

def beforeVowel (s : String) : Option String :=
  match s.toList.reverse with
  | 'a' :: cs | 'i' :: cs | 'ī' :: cs => some (String.mk cs.reverse)
  | 's' :: 'a' :: _ => some s
  | _ => none

def render (s : String) : Step → Option String
  | .luk _ => some s
  | .keep .map => some (s ++ "ma")
  | .keep .kak => some (grade s ++ "ka")
  | .keep .kan => some (s ++ "ka")
  | .keep .ini => (beforeVowel s).map fun t => t ++ "in"
  | .keep .an => (beforeVowel s).map fun t => grade t ++ "a"
  | .keep .thak | .keep .thanj => (beforeVowel s).map fun t => grade t ++ "ika"
  | .keep .shthan | .keep .shthac => (beforeVowel s).map fun t => t ++ "ika"

def forms (s : String) (steps : List Step) := steps.map (render s)

theorem ktri_formed (s : String) :
    forms (s ++ "tri") (resultOf .instr (.ktri s)) = [some (s ++ "trima")] := by
  simp [forms, resultOf, render, String.append_assoc]

theorem guarded_stem (src : Source) (s t : String) (h : beforeVowel s = some t) :
    forms s (action src s .guard) = [some (grade t ++ "ika")] ↔ src = .acc := by
  cases src <;> simp [forms, action, regular, render, h]

theorem akranda_spellings (follows : Bool) :
    forms "ākranda" (running .acc (.simple "ākranda") follows) =
      [some "ākrandika", some "ākrandika"] := by
  rw [(running_two_iff ..).2 ⟨rfl, rfl⟩]
  decide

theorem result_examples :
    forms "kṛtri" (resultOf .instr (.ktri "kṛ")) = [some "kṛtrima"] ∧
    forms "apamitya" (resultOf .bare (.lyap "apamitya")) = [some "āpamityaka"] ∧
    forms "yācita" (resultOf .instr (.nominal "yācita")) = [some "yācitaka"] := by decide

theorem food_examples :
    forms "dadhi" (mixed .instr "dadhi") = [some "dādhika"] ∧
    forms "cūrṇa" (mixed .instr "cūrṇa") = [some "cūrṇin"] ∧
    forms "lavaṇa" (mixed .instr "lavaṇa") = [some "lavaṇa"] ∧
    forms "mudga" (mixed .instr "mudga") = [some "maudga"] ∧
    forms "sūpa" (dressed .instr ["dadhi", "sūpa"] "sūpa") = [some "saupika"] := by decide

theorem vartate_examples :
    forms "ojas" (vartate .instr (.simple "ojas")) = [some "aujasika"] ∧
    forms "pratīpa" (vartate .acc (.compound "prati" "īpa")) = [some "prātīpika"] ∧
    forms "anvīpa" (vartate .acc (.compound "anu" "īpa")) = [some "ānvīpika"] ∧
    forms "parimukha" (vartate .acc (.compound "pari" "mukha")) =
      [some "pārimukhika"] := by decide

theorem giving_examples :
    forms "dviguṇa" (give .acc .creditor "dviguṇa") = [some "dvaiguṇika"] ∧
    forms "dviguṇa" (give .acc .debtor "dviguṇa") = [] ∧
    forms "kusīda" (give .acc .creditor "kusīda") = [some "kusīdika"] ∧
    forms "daśaikādaśa" (give .acc .creditor "daśaikādaśa") =
      [some "daśaikādaśika"] := by decide

theorem action_examples :
    forms "badara" (action .acc "badara" (.pick true 1)) = [some "bādarika"] ∧
    forms "samāja" (action .acc "samāja" .guard) = [some "sāmājika"] ∧
    forms "śabda" (action .acc "śabda" (.make .grammar)) = [some "śābdika"] ∧
    forms "mīna" (action .acc "mīna" .strike) = [some "mainika"] ∧
    forms "paripantha" (action .acc "paripantha" .stand) = [some "pāripanthika"] := by decide

theorem path_examples :
    forms "daṇḍamātha" (running .acc (.compound "daṇḍa" "mātha") false) =
      [some "dāṇḍamāthika"] ∧
    forms "padavī" (running .acc (.simple "padavī") false) = [some "pādavika"] ∧
    forms "pūrvapada" (taking .acc (.compound "pūrva" "pada")) =
      [some "paurvapadika"] := by decide

end Panini.Batch.B089
