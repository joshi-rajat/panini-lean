import Panini.Batch.B008
import Panini.Batch.B030
import Panini.Batch.B063
import Panini.Batch.B132
import Panini.Batch.B136
import Panini.Batch.B154
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Derivation.IndeclinablePractice
import Panini.Grammar.Paradigm
import Panini.Grammar.Visarga
import Panini.Grammar.VowelJunction

/-!
# Recognizing Vedic suffixes and reconstructing selected citations

We distinguish an affix inventory from the pairings illustrated for
particular verbs. The inventory comparison uses B058's two general
lists in full. Word generation is a restricted sample of the Kāśikā
and Nyāsa, excluding uncited combinations in the sample, without
predicting that those combinations would be impossible in Vedic usage.

The labels tum and kṛtya refer to the two headings, without resolving
the discussion of the exact role expressed by tavai in 3.4.14. Words
are in IAST at pause, without outside particles or dependents. We
separately test the location of simultaneous accents on tavai.
Accent differences are otherwise deliberately left unresolved.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.17.htm
-/

namespace Panini.Derivation.VedicInfinitives

open Batch Grammar
open B008 (Phone oral)
open B058 (Register Reading Governor Timing)

/-! ## From the citation to the ending after removal of markers

The names match B058. In particular we use the kse spelling of its
inventory. Nasality of the indicatory u of ṇamul, kamul, tosun and
kasun is supplied in the phonological input. Surface s and m are
therefore internal to the original affix at the moment of 1.3.3.
The names kai, iṣyai, ke and eś follow the individual commentaries
on the six fixed words. For dṛśe we take ke as in 3.4.11.
-/

inductive Affix where
  | se | sen | ase | asen | kse | kasen
  | adhyai | adhyain | kadhyai | kadhyain | shadhyai | shadhyain
  | tavai | taveng | taven | ken | kenya | tvan
  | kai | isyai | ke | esh
  | namul | kamul | tosun | kasun
  deriving DecidableEq, Repr

def Affix.name : Affix → String
  | .se => "से" | .sen => "सेन्" | .ase => "असे" | .asen => "असेन्"
  | .kse => "क्से" | .kasen => "कसेन्"
  | .adhyai => "अध्यै" | .adhyain => "अध्यैन्"
  | .kadhyai => "कध्यै" | .kadhyain => "कध्यैन्"
  | .shadhyai => "शध्यै" | .shadhyain => "शध्यैन्"
  | .tavai => "तवै" | .taveng => "तवेङ्" | .taven => "तवेन्"
  | .ken => "केन्" | .kenya => "केन्य" | .tvan => "त्वन्"
  | .kai => "कै" | .isyai => "इष्यै" | .ke => "के" | .esh => "एश्"
  | .namul => "णमुल्" | .kamul => "कमुल्" | .tosun => "तोसुन्" | .kasun => "कसुन्"

def k : Phone := .c (.stop .velar .voiceless)
def t : Phone := .c (.stop .dental .voiceless)
def n : Phone := .c (.stop .dental .nasal)
def ng : Phone := .c (.stop .velar .nasal)
def retroN : Phone := .c (.stop .retroflex .nasal)
def m : Phone := .c (.stop .labial .nasal)
def nasalU : Phone := .v .u .unspecified true

def adh : List Phone := [oral .a,.c (.stop .dental .voicedAsp),.c .y,oral .ai]

def Affix.taught : Affix → List Phone
  | .se => [.c .s,oral .e] | .sen => [.c .s,oral .e,n]
  | .ase => [oral .a,.c .s,oral .e] | .asen => [oral .a,.c .s,oral .e,n]
  | .kse => [k,.c .s,oral .e] | .kasen => [k,oral .a,.c .s,oral .e,n]
  | .adhyai => adh | .adhyain => adh ++ [n]
  | .kadhyai => k :: adh | .kadhyain => k :: adh ++ [n]
  | .shadhyai => .c .sh :: adh | .shadhyain => .c .sh :: adh ++ [n]
  | .tavai => [t,oral .a,.c .v,oral .ai]
  | .taveng => [t,oral .a,.c .v,oral .e,ng]
  | .taven => [t,oral .a,.c .v,oral .e,n]
  | .ken => [k,oral .e,n] | .kenya => [k,oral .e,n,.c .y,oral .a]
  | .tvan => [t,.c .v,oral .a,n]
  | .kai => [k,oral .ai] | .isyai => [oral .i,.c .ss,.c .y,oral .ai]
  | .ke => [k,oral .e] | .esh => [oral .e,.c .sh]
  | .namul => [retroN,oral .a,m,nasalU,.c .l]
  | .kamul => [k,oral .a,m,nasalU,.c .l]
  | .tosun => [t,oral .o,.c .s,nasalU,n]
  | .kasun => [k,oral .a,.c .s,nasalU,n]

def reading? : Phone → Option Sound
  | .v .a _ false => some .a | .v .i _ false => some .i
  | .v .e _ false => some .e | .v .o _ false => some .o
  | .v .ai _ false => some .ai
  | .c .v => some .v | .c .ss => some .«ṣ» | .c .s => some .s
  | .c .y => some .y | .c (.stop .labial .nasal) => some .m
  | .c (.stop .dental .voiceless) => some .t
  | .c (.stop .dental .voicedAsp) => some .dh
  | .c (.stop .dental .nasal) => some .n
  | _ => none

def Affix.overt (a : Affix) := B008.surface (.affix false false) a.taught
def Affix.marks (a : Affix) :=
  (B008.analyse (.affix false false) a.taught).flatMap B008.Piece.lost
def Affix.sounds (a : Affix) := a.overt.filterMap reading?
def Affix.text (a : Affix) := String.join (a.sounds.map Visarga.iast)

theorem read_all (a : Affix) :
    a.overt.mapM reading? = some a.sounds ∧ a.sounds ≠ [] := by
  cases a <;> decide

def recognize (names : List String) (overt : String) (as : List Affix) : List Affix :=
  as.filter fun a => names.contains a.name && a.text == overt

def inventory : List Affix :=
  [.se,.sen,.ase,.asen,.kse,.kasen,.adhyai,.adhyain,.kadhyai,.kadhyain,
   .shadhyai,.shadhyain,.tavai,.taveng,.taven,.ken,.kenya,.tvan,
   .kai,.isyai,.ke,.esh,.namul,.kamul,.tosun,.kasun]

def candidates (reg : Register) (u : Reading) (w : String) :=
  recognize (B058.generalPool reg u) w inventory

theorem all_affixes (a : Affix) : a ∈ inventory := by cases a <;> decide

theorem candidates_iff (r : Register) (u : Reading) (w : String) (a : Affix) :
    a ∈ candidates r u w ↔ a.name ∈ B058.generalPool r u ∧ a.text = w := by
  simp [candidates,recognize,all_affixes]

-- coverage: 3.4.9 | collapsed | All fifteen tum affixes are accounted for. Six share adhyai and two share tave if accent is omitted.
-- coverage: 3.4.14 | collapsed | Tavai survives intact in both general inventories. The other three kṛtya citations diverge from the tum inventory.
-- connects: Panini.Batch.B058 | Panini.Batch.B008 | collapsed | Recover the competing citations after simultaneous marker removal.
theorem collapsed :
    (inventory.map Affix.name).Nodup ∧
    (inventory.take 15).map Affix.name = B058.generalPool .vedic .tum ∧
    ((inventory.drop 12).take 1 ++ (inventory.drop 15).take 3).map Affix.name =
      B058.generalPool .vedic .krtya ∧
    candidates .vedic .tum "adhyai" =
      [.adhyai,.adhyain,.kadhyai,.kadhyain,.shadhyai,.shadhyain] ∧
    candidates .vedic .tum "tave" = [.taveng,.taven] ∧
    candidates .vedic .tum "ase" = [.ase,.asen,.kasen] ∧
    candidates .vedic .krtya "e" = [.ken] ∧
    candidates .vedic .tum "tavai" = [.tavai] ∧
    candidates .vedic .krtya "tavai" = [.tavai] := by
  repeat' first | apply And.intro | decide +kernel

/-! ## Effects of the markers

The vowel test takes a suffix's own sounds. A following nominal ending
is never counted as part of those sounds. For tvan we take the neuter
singular of kartva in the citation with havis. No inflection is claimed
for kenya here. The probe tests treatment of an external su only.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
-/

def Affix.krt (a : Affix) : Indeclinables.Krt :=
  match a with
  | .tosun => .tosun
  | .kasun => .kasun
  | _ => .other a.sounds

def Affix.su (a : Affix) :=
  IndeclinablePractice.defaultSu (IndeclinablePractice.derived (.krt a.krt))

-- coverage: 1.3.2 | pair_markers | The nasalized u of the four governed suffixes is lost in the marker scan.
-- coverage: 1.3.3 | pair_markers | Terminal l and n are removed without exposing the earlier m and s as new markers.
-- coverage: 1.3.7 | pair_markers | Initial ṇ in ṇamul remains in the marker list.
-- coverage: 1.3.8 | pair_markers | Initial k in kamul and kasun is removed but remains available to control grading.
theorem pair_markers :
    Affix.namul.marks = [retroN,nasalU,.c .l] ∧
    Affix.kamul.marks = [k,nasalU,.c .l] ∧
    Affix.tosun.marks = [nasalU,n] ∧ Affix.kasun.marks = [k,nasalU,n] ∧
    Affix.namul.text = "am" ∧ Affix.kamul.text = "am" ∧
    Affix.tosun.text = "tos" ∧ Affix.kasun.text = "as" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 1.1.39 | ending_test | All surviving m and eC endings in this sample cause su loss. Kenya and tvan have final a instead.
-- coverage: 1.1.40 | ending_test | Tosun and kasun are the two exceptions to the purely phonological test on this inventory.
-- coverage: 2.4.82 | ending_test | The external probe is erased for all the independently designated Vedic indeclinables.
-- connects: Panini.Batch.B008 | Panini.Indeclinables | ending_test | Classify from actual overt phonemes or from the two special identities.
-- connects: Panini.Indeclinables | Panini.Derivation.IndeclinablePractice | ending_test | The identity exceptions affect external su in spite of final s.
theorem ending_test (a : Affix) :
    a.su = (if a = .kenya ∨ a = .tvan then [["su̐"]] else [[]]) ∧
    (a.su = [[]] ∧ Indeclinables.mej a.sounds = false ↔ a = .tosun ∨ a = .kasun) := by
  cases a <;> decide +kernel

def finish (a : Affix) (before : String) : List String :=
  let stem := before ++ a.text
  if a.su = [[]] then Paradigm.pause stem
  else if a = .tvan then (Paradigm.derive? stem .neuter .nom 1).getD []
  else []

/-- We compute the ordinary class diagnostic from the markers. For
these cited passages we take the corresponding member of the Vedic
pool, including the Nyāsa's explicit retention of cakṣ before eś.
This makes no claim to resolve all uses of 3.4.117.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm -/
def description (a : Affix) : B063.Affix :=
  .otherVerbal a.name (a.marks.filterMap fun x => if x == .c .sh then some 'ś' else none)

def normal (a : Affix) := B063.classes .ordinary (description a)
def ardha (a : Affix) := (normal a).contains .ardhadhatuka

-- coverage: 3.4.113 | class_iff | Eś and both śadhyai suffixes carry a recovered ś marker for the regular class decision.
-- coverage: 3.4.114 | class_iff | The remaining verbal affixes in this inventory have the ordinary ārdhadhātuka diagnostic.
-- connects: Panini.Batch.B008 | Panini.Batch.B063 | class_iff | The recovered marker class is always among the two Vedic possibilities.
theorem class_iff (a : Affix) :
    (normal a = [.sarvadhatuka] ↔ a ∈ [.esh,.shadhyai,.shadhyain]) ∧
    (ardha a = true ↔ a ∉ [.esh,.shadhyai,.shadhyain]) ∧
    ∀ c ∈ normal a, c ∈ B063.classes .vedic (description a) := by
  cases a <;> decide

def Affix.code (a : Affix) := a.sounds.map B175.code

def Affix.mark (a : Affix) : B175.ItMark :=
  if k ∈ a.marks then .kit else if ng ∈ a.marks then .ngit else .free

def slot (a : Affix) (aug : Bool := false) : B175.Affix :=
  let xs := if aug then 'i' :: a.code else a.code
  {kind := if ardha a then .ardha else .sarvaOther
   first := xs.headD ' '
   rest := xs.tail
   mark := a.mark}

def aaStem (a : Affix) (xs : List Char) : List Char :=
  let marker : B154.Marker :=
    match a.mark with
    | .kit => .kit | .ngit => .ngit | _ => .plain
  B154.beforeVowel xs ⟨a.code,marker,ardha a,false⟩

/-- SLP1 on the stems in this sample, with iṭ specified on the
applicable roots. The vṛddhi and guṇa decisions use different markers.
The few changes outside this step are local to individual examples. -/
def grade (a : Affix) (root : String) (aug : Bool := false) :=
  let mark : B170.Marker := if retroN ∈ a.marks then .nit else .plain
  let xs := B170.strengthen (.ordinary mark) root.toList
  B175.regular xs .simple (slot a aug) ++ (if aug then ['i'] else [])

def iast (xs : List Char) := String.join (xs.map fun
  | 'f' => "ṛ" | 'A' => "ā" | 'I' => "ī" | 'U' => "ū"
  | 'B' => "bh" | 'D' => "dh" | 'K' => "kh" | 'T' => "th"
  | 'S' => "ś" | 'z' => "ṣ" | c => String.singleton c)

def inflect (a : Affix) (pre root : String) (aug : Bool := false) :=
  finish a (pre ++ iast (grade a root aug))

/-! ## The six separately taught words

The selector checks B058's Devanagari lexical inputs, but the returned
word is built independently. We take khyā itself in vikhye, one of
the Nyāsa's two analyses. For avacakṣe ś on eś blocks replacement of
cakṣ, unlike the ordinary nonperfect ārdhadhātuka control. For the two
iṣyai words we take the entire suffix cited in 3.4.10 as given.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.54.htm
-/

inductive Fixed where
  | ya | ruh | vyath | drs | khya | caks
  deriving DecidableEq, Repr

def Fixed.key : Fixed → String
  | .ya => "या" | .ruh => "रुह्" | .vyath => "व्यथ्"
  | .drs => "दृश्" | .khya => "ख्या" | .caks => "चक्ष्"

def Fixed.pre : Fixed → String
  | .ya => "प्र" | .vyath => "नञ्" | .khya => "वि" | .caks => "अव"
  | _ => ""

def Fixed.use : Fixed → Reading
  | .caks => .krtya | _ => .tum

def Fixed.affix : Fixed → Affix
  | .ya => .kai | .ruh | .vyath => .isyai
  | .drs | .khya => .ke | .caks => .esh

def retains (a : Affix) : Bool :=
  (normal a).contains .sarvadhatuka &&
    decide (B030.choices .cakshing [.sarva] = some [.cakshing])

def putFixed (x : Fixed) (a : Affix) : List String :=
  match x with
  | .ya => finish a ("pra" ++ iast (aaStem a B154.RootA.ya.onset))
  | .ruh => inflect a "" "ruh"
  | .vyath => inflect a "a" "vyaT"
  | .drs => inflect a "" "dfS"
  | .khya => finish a ("vi" ++ iast (aaStem a ['K','y']))
  | .caks => if retains a then inflect a "ava" "cakz" else []

def tagged (a : Affix) (ws : List String) := ws.map (a, ·)

def fixed (r : Register) (u : Reading) (pre : String) (x : Fixed) :=
  if (B058.fixedWord r u pre x.key).isSome then tagged x.affix (putFixed x x.affix)
  else []

def Fixed.word : Fixed → String
  | .ya => "prayai" | .ruh => "rohiṣyai" | .vyath => "avyathiṣyai"
  | .drs => "dṛśe" | .khya => "vikhye" | .caks => "avacakṣe"

theorem fixed_gate (r : Register) (u : Reading) (pre : String) (x : Fixed) :
    (B058.fixedWord r u pre x.key).isSome = true ↔
      r = .vedic ∧ u = x.use ∧ pre = x.pre := by
  unfold B058.fixedWord
  split <;> cases x <;> simp_all [Fixed.key,Fixed.pre,Fixed.use]

-- coverage: 3.4.10 | fixed_iff | Pra-yā, bare ruh and nañ-vyath recover their precise prefix, tum heading and kai or iṣyai.
-- coverage: 3.4.11 | fixed_iff | The ke of dṛśe and vikhye gives two different roots with distinct prefix requirements.
-- coverage: 3.4.15 | fixed_iff | Ava-cakṣ with eś is a kṛtya citation and cannot be recovered on the tum branch.
-- connects: Panini.Batch.B058 | Panini.Batch.B154 | fixed_iff | The lexical gate and the actual k-marked endings recover prayai and vikhye after deleting ā.
-- connects: Panini.Batch.B058 | Panini.Batch.B175 | fixed_iff | Ruh and dṛś contrast in guṇa eligibility through their actual suffix markers.
theorem fixed_iff (r : Register) (u : Reading) (pre : String) (x : Fixed)
    (a : Affix) (w : String) :
    (a,w) ∈ fixed r u pre x ↔ r = .vedic ∧ u = x.use ∧ pre = x.pre ∧
      a = x.affix ∧ w = x.word := by
  have hw : tagged x.affix (putFixed x x.affix) = [(x.affix,x.word)] := by
    cases x <;> rfl
  simp [fixed,fixed_gate,hw,and_assoc]

-- coverage: 6.4.64 | invisible_conditions | Only the kit ending in this pair deletes ā despite a common overt e.
-- coverage: 2.4.54 | invisible_conditions | The śit eś preserves cakṣ in avacakṣe, contrasting with the ārdhadhātuka tumun control.
-- connects: Panini.Batch.B063 | Panini.Batch.B030 | invisible_conditions | A lost ś supplies the class under which the ordinary substitution does not apply.
-- connects: Panini.Batch.B008 | Panini.Batch.B154 | invisible_conditions | A lost k makes an actual difference to ā deletion at an e onset.
theorem invisible_conditions :
    Affix.ke.text = Affix.esh.text ∧
    aaStem .ke ['K','y'] = ['K','y'] ∧ aaStem .esh ['K','y'] = ['K','y','A'] ∧
    retains .esh = true ∧ retains .ke = false ∧
    B030.choices .cakshing [.ardha .tumun] = some [.khyAJ] ∧
    fixed .vedic .krtya "अव" .caks = [(.esh,"avacakṣe")] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## The governing word

The Nyāsa on 3.4.12 gives apalupam, while the Kāśikā gives apalumpam.
We supply the nasal as a reading of the stem in the latter text. This
parameter records a textual distinction, without positing optional num.
For 3.4.13 take the cited iṭ on car. Other combinations of the two
affixes with those roots are not decided by this illustration.

* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/चतुर्थः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.13.htm
-/

inductive Witness where
  | kasika | nyasa
  deriving DecidableEq, Repr

inductive Example where
  | divide | cut (w : Witness) | act | incise | pierce
  deriving DecidableEq, Repr

def Example.governor : Example → Governor
  | .divide | .cut _ => .sak
  | _ => .isvara

def Example.suffix : Example → Affix
  | .divide => .namul
  | .cut _ => .kamul
  | .act => .tosun
  | .incise | .pierce => .kasun

def Example.word : Example → String
  | .divide => "vibhājam"
  | .cut .kasika => "apalumpam"
  | .cut .nyasa => "apalupam"
  | .act => "abhicaritoḥ"
  | .incise => "vilikhaḥ"
  | .pierce => "vitṛdaḥ"

def realize (a : Affix) : Example → List String
  | .divide => inflect a "vi" "Baj"
  | .cut w => inflect a "apa" (if w = .kasika then "lump" else "lup")
  | .act => inflect a "abhi" "car" true
  | .incise => inflect a "vi" "liK"
  | .pierce => inflect a "vi" "tfd"

def governed (r : Register) (u : Reading) (g : Governor) (x : Example) :=
  if x.suffix.name ∈ B058.governedPool r u g then
    tagged x.suffix (realize x.suffix x)
  else []

-- coverage: 3.4.12 | governed_iff | Recover śak and tum from the two am suffixes including both textual states of the lup example.
-- coverage: 3.4.13 | governed_iff | The three isolated forms in toḥ or aḥ require īśvara and distinguish tosun from kasun.
-- connects: Panini.Batch.B058 | Panini.Batch.B170 | governed_iff | The ṇ marker from the governing-word pool produces vṛddhi in vibhājam.
-- connects: Panini.Batch.B058 | Panini.Grammar.Paradigm | governed_iff | Only the s-final governed forms have visarga at pause.
theorem governed_iff (r : Register) (u : Reading) (g : Governor) (x : Example)
    (a : Affix) (w : String) :
    (a,w) ∈ governed r u g x ↔ r = .vedic ∧ u = .tum ∧ g = x.governor ∧
      a = x.suffix ∧ w = x.word := by
  have cover : x.suffix.name ∈ B058.governedPool r u g ↔
      r = .vedic ∧ u = .tum ∧ g = x.governor := by
    cases x with
    | cut w => cases w <;> cases r <;> cases u <;> cases g <;> decide
    | _ => cases r <;> cases u <;> cases g <;> decide
  have hw : realize x.suffix x = [x.word] := by
    cases x with
    | cut witness => cases witness <;> rfl
    | _ => rfl
  simp [governed,cover,hw,tagged,and_assoc]

/-- A counterfactual suffix substitution tests the grading difference
without asserting an attestation of the substituted word. -/
-- coverage: 7.2.116 | grade_controls | The ṇ marker, unlike k, triggers the ā grade of bhaj.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | grade_controls | Changing a silent affix marker changes grade even before the same audible am.
theorem grade_controls :
    Affix.namul.text = Affix.kamul.text ∧
    grade .namul "Baj" = "BAj".toList ∧ grade .kamul "Baj" = "Baj".toList ∧
    grade .kamul "lup" = "lup".toList ∧ grade .namul "lup" = "lop".toList ∧
    grade .kasun "tfd" = "tfd".toList ∧ grade .tosun "tfd" = "tard".toList :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## One event dates another

Each entry uses the preverb and iṭ status in 3.4.16–17. The separate
limits ā and purā are not included in the word. For example the initial
ā in ātṛdaḥ belongs to the verb, whereas the one in ā hotoḥ is a
separate limit. Preverb allomorphs are supplied including saṃ before
sthā. Likh from 3.4.13 tests that permission after īśvara does not
by itself license the timed construction.
-/

inductive Limit where
  | aa | pura | absent
  deriving DecidableEq, Repr

structure Relation where
  marker : Limit
  reference : Nat
  dated : Nat
  deriving DecidableEq, Repr

/-- An analysed temporal link is supplied. A reference to the same
event cannot express this two-action construction. -/
def timing (e : Relation) : Timing :=
  if e.reference = e.dated then .unmarked
  else match e.marker with
  | .aa => .untilEvent | .pura => .beforeEvent | .absent => .unmarked

theorem timing_iff (e : Relation) :
    timing e ≠ .unmarked ↔ e.reference ≠ e.dated ∧ e.marker ≠ .absent := by
  unfold timing
  split <;> cases e.marker <;> simp_all

inductive Event where
  | stha | i | kr | vad | car | hu | tam | jan | srp | trd | likh
  deriving DecidableEq, Repr

def Event.key : Event → String
  | .stha => "स्था" | .i => "इ" | .kr => "कृ" | .vad => "वद्"
  | .car => "चर्" | .hu => "हु" | .tam => "तम्" | .jan => "जन्"
  | .srp => "सृप्" | .trd => "तृद्" | .likh => "लिख्"

def Event.build (a : Affix) : Event → List String
  | .stha => inflect a "saṃ" "sTA"
  | .i => inflect a "ud" "i"
  | .kr => inflect a "apa" "kf"
  | .vad => inflect a "pra" "vad" true
  | .car => inflect a "pra" "car" true
  | .hu => inflect a "" "hu"
  | .tam => inflect a "" "tam" true
  | .jan => inflect a "vi" "jan" true
  | .srp => inflect a "vi" "sfp"
  | .trd => inflect a "ā" "tfd"
  | .likh => inflect a "vi" "liK"

def Event.attested : Event → List (Affix × String)
  | .stha => [(.tosun,"saṃsthātoḥ")]
  | .i => [(.tosun,"udetoḥ")]
  | .kr => [(.tosun,"apakartoḥ")]
  | .vad => [(.tosun,"pravaditoḥ")]
  | .car => [(.tosun,"pracaritoḥ")]
  | .hu => [(.tosun,"hotoḥ")]
  | .tam => [(.tosun,"tamitoḥ")]
  | .jan => [(.tosun,"vijanitoḥ")]
  | .srp => [(.kasun,"visṛpaḥ")]
  | .trd => [(.kasun,"ātṛdaḥ")]
  | .likh => []

def timed (r : Register) (u : Reading) (e : Relation) (x : Event) :=
  (B058.boundaryAffix r u (timing e) x.key).toList.flatMap fun name =>
    let a := if name = Affix.tosun.name then Affix.tosun else Affix.kasun
    tagged a (x.build a)

-- coverage: 3.4.16 | timed_eq | The eight cited stem and prefix choices give distinct tosun forms in a genuine temporal link.
-- coverage: 3.4.17 | timed_eq | The same temporal condition gives kasun for sṛp and tṛd. Likh is excluded from the timed pool.
-- connects: Panini.Batch.B058 | Panini.Batch.B175 | timed_eq | After a temporal license the silent k protects ṛ of sṛp and tṛd while i, kṛ and hu take guṇa.
-- connects: Panini.Batch.B058 | Panini.Grammar.Paradigm | timed_eq | The marker-stripped temporal suffixes retain final s before the computation at pause.
theorem timed_eq (r : Register) (u : Reading) (e : Relation) (x : Event) :
    timed r u e x =
      if r = .vedic ∧ u = .tum ∧ e.reference ≠ e.dated ∧ e.marker ≠ .absent
      then x.attested else [] := by
  simp only [timed,B058.boundaryAffix,timing_iff]
  split
  · cases x <;> rfl
  · rfl

theorem event_recovery (r : Register) (u : Reading) (e : Relation) (x y : Event)
    (a : Affix) (w : String) (h : (a,w) ∈ y.attested) :
    (a,w) ∈ timed r u e x ↔
      r = .vedic ∧ u = .tum ∧ e.reference ≠ e.dated ∧ e.marker ≠ .absent ∧ x = y := by
  have uniq : (a,w) ∈ x.attested ↔ x = y := by
    cases y <;> simp [Event.attested] at h
    all_goals obtain ⟨rfl,rfl⟩ := h
    all_goals cases x <;> decide
  rw [timed_eq]
  simp [uniq,and_assoc]

theorem governor_is_not_time :
    governed .vedic .tum .isvara .incise = [(.kasun,"vilikhaḥ")] ∧
    timed .vedic .tum ⟨.pura,4,5⟩ .likh = [] ∧
    governed .vedic .tum .isvara .pierce = [(.kasun,"vitṛdaḥ")] ∧
    timed .vedic .tum ⟨.pura,4,5⟩ .trd = [(.kasun,"ātṛdaḥ")] ∧
    timed .vedic .tum ⟨.pura,4,4⟩ .trd = [] ∧
    timed .vedic .tum ⟨.absent,4,5⟩ .trd = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## General pools and ambiguity after marker elision

A suffix still has to be paired with its illustrated base. We retain
both analyses of jīvase as the Kāśikā on 9 separates them by accent.
Tavai is paired with pā under 9 and three prefixed roots under 14.
The independent marker tests separate kṛ's kartave and kartvam even
though both begin with the same guṇa base kar. For anvetavai we take
the verbal prefix anu before the already graded e.
-/

inductive Base where
  | jiv | kr | hr | su | pa | anuI | pariDha | pariStr | avaGah
  deriving DecidableEq, Repr

def sample : Base → Reading → List Affix
  | .jiv, .tum => [.ase,.asen]
  | .kr, .tum | .hr, .tum => [.taven]
  | .su, .tum => [.taveng]
  | .pa, .tum | .anuI, .krtya | .pariDha, .krtya | .pariStr, .krtya => [.tavai]
  | .avaGah, .krtya => [.ken]
  | .kr, .krtya => [.tvan]
  | _, _ => []

def realizeBase (a : Affix) : Base → List String
  | .jiv => inflect a "" "jIv"
  | .kr => inflect a "" "kf"
  | .hr => inflect a "" "hf"
  | .su => inflect a "" "sU"
  | .pa => inflect a "" "pA"
  | .anuI =>
    if grade a "i" = ['e'] then
      (VowelJunction.surfaces "an" .internal false .u .e "").flatMap (finish a)
    else []
  | .pariDha => inflect a "pari" "DA"
  | .pariStr => inflect a "pari" "stf" true
  | .avaGah => inflect a "ava" "gAh"

def general (r : Register) (u : Reading) (x : Base) : List (Affix × String) :=
  ((sample x u).filter (fun a => (B058.generalPool r u).contains a.name)).flatMap
    fun a => tagged a (realizeBase a x)

def expected : Base → Reading → List (Affix × String)
  | .jiv, .tum => [(.ase,"jīvase"),(.asen,"jīvase")]
  | .kr, .tum => [(.taven,"kartave")]
  | .hr, .tum => [(.taven,"hartave")]
  | .su, .tum => [(.taveng,"sūtave")]
  | .pa, .tum => [(.tavai,"pātavai")]
  | .anuI, .krtya => [(.tavai,"anvetavai")]
  | .pariDha, .krtya => [(.tavai,"paridhātavai")]
  | .pariStr, .krtya => [(.tavai,"paristaritavai")]
  | .avaGah, .krtya => [(.ken,"avagāhe")]
  | .kr, .krtya => [(.tvan,"kartvam")]
  | _, _ => []

-- coverage: 3.4.9 | general_eq | Ase and asen preserve distinct analyses of jīvase. Taveṅ keeps ū in sūtave and taven allows ṛ grading in kartave.
-- coverage: 3.4.14 | general_eq | The prefixed tavai words and avagāhe contrast with kartvam, where the neuter ending is realized.
-- connects: Panini.Batch.B058 | Panini.Grammar.VowelJunction | general_eq | The actual guṇa of i under tavai feeds u to v in anvetavai.
-- connects: Panini.Derivation.IndeclinablePractice | Panini.Grammar.Paradigm | general_eq | The su test separates indeclinable kartave from the declinable kartva stem.
theorem general_eq (r : Register) (u : Reading) (x : Base) :
    general r u x = if r = .vedic then expected x u else [] := by
  cases r <;> cases u <;> cases x <;> rfl

def parse (r : Register) (u : Reading) (x : Base) (w : String) : List Affix :=
  ((general r u x).filter (fun z => z.2 == w)).map Prod.fst

theorem parse_iff (r : Register) (u : Reading) (x : Base) (w : String) (a : Affix) :
    a ∈ parse r u x w ↔ r = .vedic ∧ (a,w) ∈ expected x u := by
  rw [parse,general_eq]
  split <;> simp_all

theorem ambiguity (r : Register) (u : Reading) (x : Base) (w : String) :
    (parse r u x w).length = 2 ↔
      r = .vedic ∧ u = .tum ∧ x = .jiv ∧ w = "jīvase" := by
  rw [parse,general_eq]
  cases r <;> cases u <;> cases x <;> simp [expected,List.filter_cons]
  all_goals split <;> simp_all [eq_comm]

theorem no_interchange :
    parse .vedic .tum .jiv "jīvase" = [.ase,.asen] ∧
    parse .vedic .tum .su "sūtave" = [.taveng] ∧
    parse .vedic .tum .su "sotave" = [] ∧
    parse .vedic .tum .kr "kartave" = [.taven] ∧
    parse .vedic .krtya .kr "kartave" = [] ∧
    parse .vedic .krtya .kr "kartvam" = [.tvan] ∧
    parse .ordinary .krtya .kr "kartvam" = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Two peaks in one reading

We record zero-based vowel indices. B136 counts the prefix before
sandhi, so the last mark in anu + e + tavai has index 4 on the
segmented input. The u that becomes v in anvetavai no longer supplies
a separate vowel. This word needs a one-place offset in the output.
The two pari words need no such correction. No dependent tones or
general treatment of accent across a glide are claimed.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.200.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.51.htm
-/

def acuteIndices (p : B132.Pattern) : List B136.Mark :=
  p.zipIdx.filterMap fun (tone,i) =>
    if tone = .udatta then some (B136.high i) else none

def segmented : Base → B136.Readings
  | .pa => (B132.derive (B132.nuclei (String.mk (grade .tavai "pA")) - 1) .tavai).map acuteIndices
  | .anuI => B136.fromGatis [.anu] (.tavai (iast (grade .tavai "i")))
  | .pariDha => B136.fromGatis [.pari] (.tavai (iast (grade .tavai "DA")))
  | .pariStr => B136.fromGatis [.pari] (.tavai (iast (grade .tavai "stf" true)))
  | _ => []

def peaks (x : Base) : B136.Readings :=
  (segmented x).map fun ms => ms.map fun a =>
    if x = .anuI ∧ 1 < a.idx then {a with idx := a.idx - 1} else a

-- coverage: 6.1.200 | tavai_peaks | In the unprefixed pā example, initial and final udāttas are simultaneous.
-- coverage: 6.2.51 | tavai_peaks | In anvetavai, paridhātavai and paristaritavai the first vowel of the gati and the final ai are high together.
-- connects: Panini.Batch.B058 | Panini.Batch.B132 | tavai_peaks | The bare example selected under the tum heading has both peaks on its realized word.
-- connects: Panini.Batch.B136 | Panini.Grammar.VowelJunction | tavai_peaks | Correct the final index after loss of syllabicity in anu before e, preserving the first accent.
theorem tavai_peaks (r : Register) (u : Reading) (x : Base) (w : String)
    (h : Affix.tavai ∈ parse r u x w) :
    peaks x = [[B136.high 0,B136.high (B136.width w - 1)]] ∧
    0 < B136.width w - 1 := by
  rw [parse_iff] at h
  cases u <;> cases x <;> simp [expected] at h
  all_goals obtain ⟨_,rfl⟩ := h
  all_goals decide +kernel

theorem accent_controls :
    segmented .anuI = [[B136.high 0,B136.high 4]] ∧
    peaks .anuI = [[B136.high 0,B136.high 3]] ∧
    peaks .pariStr = [[B136.high 0,B136.high 5]] ∧
    peaks .pa = [[B136.high 0,B136.high 2]] ∧
    segmented .su = [] := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.VedicInfinitives
