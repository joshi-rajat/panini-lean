import Panini.RuleExact
import Panini.Certified.AccentRemainders

/-!
# Accent conditions after stem changes

Read against Kāśikā (Puṣpā),
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
References use the pinned numbering, matching by text where Nyāsa
headings have a different offset. As in AccentBases the strings are
SLP1 at the relevant step. The upstream analysis supplies morpheme
boundaries, lexical entries, source accents, markers and the history
of replacements. Positions count vowel nuclei, beginning at zero.
The output patterns represent independent accents before sentence
operations. For a prohibition we check the change to the affected
tier, leaving later prescriptions to operate in turn.
-/

namespace Panini.Certified.PitchConditions
open Panini.Batch
open Panini.Certified.AccentBases
open Panini.Certified.AccentRemainders

/-! ## Substitutions for an acute vowel

Use the same following environments as for 173. A yaṇ replacement
is independently identified by the parse. Inspect the realized
substitute and the sound immediately before it, with the former
vowel's tone supplied separately. Nyāsa's second reading includes
n in place of an acute vowel, as in vākpatnī.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.174.htm
-/

inductive Change where | yan | nSub | other
  deriving DecidableEq

structure Glide where
  q : Ask
  kind : Change
  old : B132.Tone
  nadi : Bool
  source : B131.Origin

def actual (x : Glide) :=
  match x.q.f.base.toList.reverse with
  | last :: prev :: _ =>
    consonant prev && ((x.kind == Change.yan && "yvrl".toList.contains last) ||
      (x.kind == Change.nSub && last == 'n'))
  | _ => false

def Actual (x : Glide) :=
  ∃ last prev pre, x.q.f.base.toList.reverse = last :: prev :: pre ∧
    prev ∈ "JBGQDjbgqdKPCWTcwtkpSzshyvrlYmNRn".toList ∧
    ((x.kind = .yan ∧ last ∈ "yvrl".toList) ∨ (x.kind = .nSub ∧ last = 'n'))

theorem actual_iff (x : Glide) : actual x = true ↔ Actual x := by
  cases h : x.q.f.base.data.reverse with
  | nil => simp [actual,Actual,h]
  | cons a r =>
    cases r with
    | nil => simp [actual,Actual,h]
    | cons c cs => simp [actual,Actual,h,consonant_iff,and_assoc]

def following (x : Glide) : Participle :=
  ⟨x.q,false,false,x.nadi,[]⟩

def promote (x : Glide) :=
  endingHigh x.q (actual x && x.old == .udatta && feminineOrWeak (following x))

def Promote (x : Glide) :=
  Actual x ∧ x.old = .udatta ∧ FeminineOrWeak (following x) ∧ EndingHigh x.q

private def maker : Glide :=
  ⟨⟨{base := "kartr",ending := "I"},[.low,.udatta]⟩,.yan,.udatta,true,.nominal⟩

-- coverage: 6.1.174 | exactPromotion | Give udātta to nadī or a vowel-initial weak ending after consonant-preceded yaṇ or n replacing an acute vowel.
-- reading: 6.1.174 | exactPromotion | Kāśikā with Nyāsa on the inclusion of n, prior to the prohibition in 175. | Substitution history with source tone, last two actual sounds, nadī or inflectional analysis, and whole pitch proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPromotion : RuleExact "6.1.174" promote Promote := by
  refine ⟨?_,⟨maker,rfl⟩,⟨{maker with old := .low},rfl⟩⟩
  intro x
  simp [promote,Promote,ending_iff,actual_iff,feminineOrWeak_iff,and_assoc]

/-- Padamañjarī explains Kāśikā's tṛtīyādi as the usual situation,
not an exclusion of śas after a root glide. The inherited cases
are those of 174. A subsequent nadī is impossible after either
of these glides. Subsequent 8.2.4 can supply a svarita. -/
structure Prevention where
  x : Glide
  out : B132.Pattern

def prevent (p : Prevention) :=
  let x := p.x
  promote x && x.kind == .yan && !x.nadi &&
    x.source != .nominal && p.out == x.q.out.map clearAcute

def Prevent (p : Prevention) :=
  Promote p.x ∧ p.x.kind = .yan ∧ p.x.nadi = false ∧
    (p.x.source = .uung ∨ p.x.source = .verbalRoot) ∧
    ClearedAux p.x.q.out p.out

private def kinswoman : Glide :=
  ⟨⟨{base := "vIrabanDv",ending := "A",caseNo := 3},[.low,.low,.low,.udatta]⟩,
    .yan,.udatta,false,.uung⟩

-- coverage: 6.1.175 | exactPrevention | Cancel the independent acute in a weak case ending proposed by 174 when the yaṇ comes from ūṅ or a root.
-- reading: 6.1.175 | exactPrevention | Padamañjarī includes śas after a root glide, taking Kāśikā's tṛtīyādi as typical. Later yaṇ svarita is separate. | The triggering history and 174 proposal, case, origin of the glide and proposed tones after suppression. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/षष्ठोऽध्यायः/प्रथमः_पादः
theorem exactPrevention : RuleExact "6.1.175" prevent Prevent := by
  refine ⟨?_,⟨⟨kinswoman,B132.lows 4⟩,rfl⟩,⟨⟨kinswoman,kinswoman.q.out⟩,rfl⟩⟩
  intro p
  have h : p.out = p.x.q.out.map clearAcute ↔ ClearedAux p.x.q.out p.out :=
    cleared_iff ⟨p.x.q.f,p.x.q.out,p.out⟩
  cases e : p.x.source <;>
    simp [prevent,Prevent,e,exactPromotion.iff_spec,h,and_assoc]

theorem glideChecks :
    promote ⟨⟨{base := "vAkpatn",ending := "I"},[.low,.low,.udatta]⟩,
      .nSub,.udatta,true,.nominal⟩ = true ∧
    prevent ⟨{kinswoman with source := .verbalRoot},B132.lows 4⟩ = true ∧
    prevent ⟨{kinswoman with source := .nominal},B132.lows 4⟩ = false := by decide


/-! ## Matup and genitive plural nām

For 176 ending is matup itself, preceding any inflection. Distinguish
the augment nuṭ from an ordinary final consonant. Include the re
addition and tri exclusion explicitly recorded by Kāśikā. For 177
brevity is read on the stem as it would stand before matup. The
actual surface stem can already show 6.4.3 lengthening. The supplied
original for 177 is the shape before possessive matup. In addition
inspect the actual stem in the plural. Tisṛ and catasṛ are special
case-dependent replacements unavailable before matup. Padamañjarī
on 177 explicitly reserves both for the obligatory ending accent
of 179, even though the i of original tri is itself short.
For 176 the lexical key is effective re after the change from rayi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.177.htm
-/

structure Boundary where
  q : Ask
  prior : B132.Pattern
  nut : Bool

def matup (b : Boundary) :=
  let f := b.q.f
  endingHigh b.q (f.suffix == .matup && f.key != "tri" &&
    (f.key == "re" || b.nut || (finalHigh b.prior && f.base.toList.getLast?.any B131.isShort)))

def Matup (b : Boundary) :=
  b.q.f.suffix = .matup ∧ b.q.f.key ≠ "tri" ∧
    (b.q.f.key = "re" ∨ b.nut = true ∨
      (FinalHigh b.prior ∧ ∃ pre v, b.q.f.base.toList = pre ++ [v] ∧ v ∈ "aiufx".toList)) ∧
    EndingHigh b.q

private def possess (s t : String) (p : B132.Pattern) : Boundary :=
  ⟨⟨{base := s,key := s,ending := t,suffix := .matup},p⟩,[.udatta],false⟩

-- coverage: 6.1.176 | exactMatup | Accent matup after a short final acute or nuṭ, adding re and excluding tri.
-- reading: 6.1.176 | exactMatup | Kāśikā reads nuṭ separately and does not skip a stem-final consonant in the short-vowel test. Include both supplementary lexical provisions. | Effective base and lexical key, prior vowel tones, nuṭ analysis, overt matup and proposed tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactMatup : RuleExact "6.1.176" matup Matup := by
  refine ⟨?_,⟨{possess "agni" "mat" [.low,.low,.udatta] with prior := [.low,.udatta]},rfl⟩,
    ⟨possess "tri" "vat" [.low,.udatta],rfl⟩⟩
  intro x
  simp only [matup,Matup,ending_iff,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,finalHigh_iff,endsShort,and_assoc,or_assoc]

theorem matupChecks :
    matup (possess "re" "vat" [.low,.udatta]) = true ∧
    matup {possess "marut" "vat" [.low,.low,.udatta] with prior := [.low,.udatta]} = false ∧
    matup {possess "akzaR" "vat" [.low,.low,.udatta] with nut := true} = true ∧
    matup {possess "vasu" "mat" [.low,.low,.udatta] with prior := [.udatta,.low]} = false := by decide

/-- The ending is classified by the actual āṃ morpheme and its
number. A bare ām of some other case cannot trigger this. -/
inductive Ending where | amPlural | amElsewhere | other
  deriving DecidableEq

structure Plural extends Boundary where
  ending : Ending
  original : String

def augmented (p : Plural) :=
  p.ending == .amPlural && p.nut && p.q.f.caseNo == 6 && !(seats p.q.f.ending).isEmpty

def Augmented (p : Plural) :=
  p.ending = .amPlural ∧ p.nut = true ∧ p.q.f.caseNo = 6 ∧ B132.nuclei p.q.f.ending ≠ 0

theorem augmented_iff (p : Plural) : augmented p = true ↔ Augmented p := by
  simp [augmented,Augmented,← lengthSeats,and_assoc]

def optionNam (p : Plural) :=
  augmented p && !["tisf","catasf"].contains p.q.f.base &&
    finalHigh p.prior && p.original.toList.getLast?.any B131.isShort &&
    (beforeSuffix p.q true || ult p.q true)

def OptionNam (p : Plural) :=
  Augmented p ∧ p.q.f.base ≠ "tisf" ∧ p.q.f.base ≠ "catasf" ∧ FinalHigh p.prior ∧
    (∃ pre v, p.original.toList = pre ++ [v] ∧ v ∈ "aiufx".toList) ∧
    (BeforeSuffix p.q ∨ Ult p.q)

private def fires (ts : B132.Pattern) : Plural :=
  ⟨⟨⟨{base := "agnI",ending := "nAm",caseNo := 6},ts⟩,[.low,.udatta],true⟩,.amPlural,"agni"⟩

-- coverage: 6.1.177 | exactNam | Allow stem or genitive plural ending accent after an originally short final acute, excluding tisṛ and catasṛ.
-- reading: 6.1.177 | exactNam | Kāśikā with Padamañjarī on the vowel as before possessive matup. Require nuṭ with ām and reserve tisṛ and catasṛ for obligatory 179. | Shape and accent at matup, actual base and ending, case, number, augment and proposed tones. | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/षष्ठोऽध्यायः/प्रथमः_पादः
theorem exactNam : RuleExact "6.1.177" optionNam OptionNam := by
  refine ⟨?_,⟨fires [.low,.udatta,.low],rfl⟩,
    ⟨{fires [.low,.low,.udatta] with original := "agnI"},rfl⟩⟩
  intro p
  simp only [optionNam,OptionNam,augmented_iff,finalHigh_iff,endsShort,Bool.and_eq_true,
    Bool.or_eq_true,before_iff,ult_iff,true_and,and_assoc,Bool.not_eq_true',
    Bool.eq_false_iff,Ne,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,not_or]

theorem reservedForNumerals (p : Plural)
    (h : p.q.f.base = "tisf" ∨ p.q.f.base = "catasf") : optionNam p = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have g := (exactNam.iff_spec p).mp e
  exact h.elim g.2.1 g.2.2.1

private def numeralPlural (source current : String) (prior proposed : B132.Pattern) : Plural :=
  ⟨⟨⟨{base := current,citation := source,caseNo := 6,ending := "RAm"},proposed⟩,
    prior,true⟩,.amPlural,source⟩

theorem numeralControls :
    let three := numeralPlural "tri" "tisf" [.udatta] [.low,.udatta,.low]
    let four := numeralPlural "catur" "catasf" [.low,.udatta] [.low,.low,.udatta,.low]
    optionNam three = false ∧ optionNam four = false ∧
    afterNumber three.q = false ∧ afterNumber four.q = false ∧
    afterNumber {three.q with out := [.low,.low,.udatta]} = true ∧
    afterNumber {four.q with out := [.low,.low,.low,.udatta]} = true := by decide

theorem namChecks :
    optionNam (fires [.low,.low,.udatta]) = true ∧
    optionNam {fires [.low,.low,.udatta] with nut := false} = false ∧
    optionNam {fires [.low,.low,.udatta] with prior := [.udatta,.low]} = false := by decide

/-! In 178 an attested reading decides the bahulam distribution.
Citation keys are passage identity, analyzed sounds of the relevant
word and its independent tones. We test actual alternative contours
against these records. Nonapplication preserves the existing stem
tone, which need not be on the last vowel (jayantīnām). -/

structure VedicPlural where
  p : Plural
  ngi : Bool
  passage : Nat
  citations : List (Nat × String × B132.Pattern)

def vedicNam (v : VedicPlural) :=
  let q := v.p.q
  augmented v.p && v.ngi && q.f.register != .ordinary &&
    (ult q true || q.out == v.p.prior ++ B132.lows (seats q.f.ending).length) &&
    v.citations.contains (v.passage,q.f.base ++ q.f.ending,q.out)

def VedicNam (v : VedicPlural) :=
  Augmented v.p ∧ v.ngi = true ∧ v.p.q.f.register ≠ .ordinary ∧
  (Ult v.p.q ∨ v.p.q.out = v.p.prior ++ B132.lows (B132.nuclei v.p.q.f.ending)) ∧
  ∃ a ∈ v.citations, a.1 = v.passage ∧ a.2.1 = v.p.q.f.base ++ v.p.q.f.ending ∧
    a.2.2 = v.p.q.out

private def rivers : VedicPlural :=
  ⟨⟨⟨⟨{base := "nadI",ending := "nAm",caseNo := 6,register := .mantra},
    [.low,.udatta,.low]⟩,[.low,.udatta],true⟩,.amPlural,"nadI"⟩,true,1,
    [(1,"nadInAm",[.low,.udatta,.low])]⟩

-- coverage: 6.1.178 | exactVedicNam | Select cited nām accent or retention of the prior stem accent on Vedic ṅī derivatives.
-- reading: 6.1.178 | exactVedicNam | Kāśikā includes both application and nonapplication. Bahulam is resolved by the actual passage, without requiring a final stem peak. | Ṅī analysis, prior stem tones, genitive plural and nuṭ, register and a collection of accented passages. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVedicNam : RuleExact "6.1.178" vedicNam VedicNam := by
  refine ⟨?_,⟨rivers,rfl⟩,⟨{rivers with passage := 2},rfl⟩⟩
  intro v
  simp only [vedicNam,VedicNam,Bool.and_eq_true,augmented_iff,bne_iff_ne,Bool.or_eq_true,
    beq_iff_eq,ult_iff,true_and,lengthSeats,List.contains_iff_mem,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl,rfl⟩
  · rintro ⟨⟨a,b,c⟩,h,rfl,rfl,rfl⟩
    exact h


/-! ## Special prohibition

Nyāsa explains that the prohibition reaches the earlier chapter-six
accent proposals on the following item. The query concerns those
affix accents, including matup, excluding any 161 transfer on
loss of udātta as explained in Padamañjarī. The tier being
considered belongs to the item following this base. Its ordinary
accent, if any, is settled separately after cancellation. Include
compounds by using the final lexical member even when its visible
shape has changed, as in su-gu. Test the whole stem in the nominative
singular before final n deletion for the independent avarṇa test.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.182.htm
-/

inductive Derivation where
  | kvip | kvin | other
  deriving DecidableEq

structure Block where
  ending : Check
  member : String
  history : Derivation
  nasalSurvives : Bool
  beforeSu : String
  ruleIn61 : Nat

def classified (b : Block) :=
  ["go","Svan"].contains b.member ||
  (b.history == .kvip && ["rAj","kf","kft"].contains b.member) ||
  (b.history == .kvin && (b.member == "kruYc" || (b.member == "aYc" && b.nasalSurvives))) ||
  b.beforeSu.toList.getLast?.any (fun c => c == 'a' || c == 'A')

def Classified (b : Block) :=
  b.member = "go" ∨ b.member = "Svan" ∨
  (b.history = .kvip ∧ (b.member = "rAj" ∨ b.member = "kf" ∨ b.member = "kft")) ∨
  (b.history = .kvin ∧ (b.member = "kruYc" ∨
    (b.member = "aYc" ∧ b.nasalSurvives = true))) ∨
  (∃ pre, b.beforeSu.toList = pre ++ ['a']) ∨ ∃ pre, b.beforeSu.toList = pre ++ ['A']

theorem classified_iff (b : Block) : classified b = true ↔ Classified b := by
  have h : b.beforeSu.toList.getLast?.any (fun c => c == 'a' || c == 'A') = true ↔
      b.beforeSu.toList.getLast? = some 'a' ∨ b.beforeSu.toList.getLast? = some 'A' := by
    cases b.beforeSu.toList.getLast? <;> simp
  simp only [classified,Classified,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,h,
    List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    List.getLast?_eq_some_iff,or_assoc]

def suppress (b : Block) :=
  classified b && decide (161 < b.ruleIn61 ∧ b.ruleIn61 < 182) &&
    b.ending.prior.length == (seats b.ending.f.ending).length &&
    b.ending.prior.contains .udatta && b.ending.out == b.ending.prior.map clearAcute

def Suppress (b : Block) :=
  Classified b ∧ 161 < b.ruleIn61 ∧ b.ruleIn61 < 182 ∧
    b.ending.prior.length = B132.nuclei b.ending.f.ending ∧
    B132.Tone.udatta ∈ b.ending.prior ∧ Cleared b.ending

private def worship : Block :=
  ⟨⟨{base := "prAYc",ending := "A"},[.udatta],[.low]⟩,"aYc",.kvin,true,"prAYc",168⟩

-- coverage: 6.1.182 | exactSuppression | Cancel prior chapter-six udātta on material after the listed bases, including their final-member uses and the nominative avarṇa class.
-- reading: 6.1.182 | exactSuppression | Kāśikā and Nyāsa on go, śvan, the nominative singular diagnostic, kvip rāj and both kṛt formations, kvin kruñc and nasal-retaining añc. | Earlier chapter-six proposal on the following item, final lexeme or source root and suffix, nasal history and whole nominative stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSuppression : RuleExact "6.1.182" suppress Suppress := by
  refine ⟨?_,⟨worship,rfl⟩,⟨{worship with nasalSurvives := false},rfl⟩⟩
  intro b
  simp [suppress,Suppress,classified_iff,cleared_iff,lengthSeats,and_assoc]

theorem nominativeControl :
    suppress {worship with ruleIn61 := 161} = false ∧
    classified {worship with member := "tad",history := .other,beforeSu := "ta"} = true ∧
    classified {worship with member := "rAjan",history := .other,beforeSu := "rAjan"} = false ∧
    classified {worship with member := "rAj",history := .kvip,beforeSu := "rAj"} = true := by decide

/-! ## Verbal alternatives

Nyāsa restricts svapādi to the three adādi entries before the
abhyasta section, because 189 makes their successors obligatory.
The fourth root is the rudhādi hiṃs. Gana and key identify the roots,
while the surface base includes any contracted formative before the
ending. Test effective ṅit status, including that obtained by transfer.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.188.htm
-/

def sleepGroup (f : Form) :=
  (f.gana == 2 && ["svap","Svas","an"].contains f.key) ||
  (f.gana == 7 && f.key == "hiMs")

def sleep (q : Ask) :=
  let f := q.f
  choose q (sleepGroup f && f.fromL && f.sarva && f.markers.contains 'N' &&
    !f.itAug && onset f B131.isVowel) [0,(seats f.base).length]

def Sleep (q : Ask) :=
  let f := q.f
  ((f.gana = 2 ∧ (f.key = "svap" ∨ f.key = "Svas" ∨ f.key = "an")) ∨
    (f.gana = 7 ∧ f.key = "hiMs")) ∧
  f.fromL = true ∧ f.sarva = true ∧ 'N' ∈ f.markers ∧ f.itAug = false ∧
  (∃ c rest, f.ending.toList = c :: rest ∧ c ∈ "aAiIuUfFxXeEoO".toList) ∧
  (Initial q ∨ Peak q (B132.nuclei f.base))

private def sleepers : Ask :=
  ⟨{base := "svap",key := "svap",gana := 2,ending := "anti",fromL := true,sarva := true,markers := ['N']},
    [.udatta,.low,.low]⟩

-- coverage: 6.1.188 | exactSleep | Offer root-initial or ending-initial acute on svap, śvas, an and hiṃs before vowel-initial aniṭ ṅit l-sārvadhātuka.
-- reading: 6.1.188 | exactSleep | Kāśikā with Nyāsa on the effective adādi span before 189 and the ṅit restriction excluding svapāni. | Root identity and class, l-origin and sārvadhātuka status, effective markers, iṭ, actual base and ending and complete pitch proposal. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSleep : RuleExact "6.1.188" sleep Sleep := by
  refine ⟨?_,⟨sleepers,rfl⟩,⟨{sleepers with f := {sleepers.f with markers := []}},rfl⟩⟩
  intro q
  simp [sleep,Sleep,sleepGroup,pair,Initial,onset_iff,B131.isVowel,lengthSeats,and_assoc]

theorem sleepControls :
    sleep {sleepers with out := [.low,.udatta,.low]} = true ∧
    sleep {sleepers with f := {sleepers.f with key := "hiMs",base := "hiMs",gana := 7}} = true ∧
    sleep {sleepers with f := {sleepers.f with ending := "itas",itAug := true}} = false ∧
    sleep {sleepers with f := {sleepers.f with ending := "Ani",markers := ['p']}} = false ∧
    sleep {sleepers with f := {sleepers.f with key := "jakz",base := "jakz",ending := "ati"}} = false := by decide


/-! ## Svarita on a tit affix

Use the affix reading of Kāśikā and Vasu,
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.185/
Here the ordinary suffix-initial accent of 3.1.3 is replaced with
svarita. Markers belong to the affix itself. This is the proposal
before the initial udātta exceptions of 213–214. Treating t-marked
substitutes separately accords with the affix-only interpretation
discussed in Padamañjarī ad 185.
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/षष्ठोऽध्यायः/प्रथमः_पादः
-/

def falling (q : Ask) :=
  let i := (seats q.f.base).length
  q.f.markers.contains 't' && !q.f.elided && decide (i < (word q.f).length) &&
    q.out == (B130.place .falling i (word q.f)).map readTone

def Falling (q : Ask) :=
  't' ∈ q.f.markers ∧ q.f.elided = false ∧ B132.nuclei q.f.ending > 0 ∧
    q.out = B132.lows (B132.nuclei q.f.base) ++
      .svarita :: B132.lows (B132.nuclei q.f.ending - 1)

theorem fallingPattern (xs : List B130.Seat) (i : Nat) (h : i < xs.length) :
    (B130.place .falling i xs).map readTone =
      B132.lows i ++ .svarita :: B132.lows (xs.length - i - 1) := by
  obtain ⟨pre,v,post,rfl,rfl⟩ := decompose xs i h
  rw [B130.placeAt,List.map_append,List.map_cons,lowered,lowered]
  simp [readTone,B130.Mark.tone]
  congr 1
  omega

private def work : Ask :=
  ⟨{base := "kAr",ending := "ya",markers := ['R','t']},[.low,.svarita]⟩

-- coverage: 6.1.185 | exactFalling | Replace the ordinary affix accent with independent svarita on a t-marked affix.
-- reading: 6.1.185 | exactFalling | Kāśikā on the exception to 3.1.3, with the affix interpretation in Vasu, before more specific initial accents. | Base, overt affix and it markers, elision and proposed complete pitch pattern. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFalling : RuleExact "6.1.185" falling Falling := by
  refine ⟨?_,⟨work,rfl⟩,⟨{work with out := [.low,.udatta]},rfl⟩⟩
  intro q
  have h : (seats q.f.base).length < (word q.f).length ↔ B132.nuclei q.f.ending > 0 := by
    simp [lengthSeats,size_iff,size]
  by_cases ne : B132.nuclei q.f.ending > 0
  · unfold falling
    simp only [fallingPattern _ _ (h.mpr ne)]
    simp [Falling,ne,lengthSeats,size_iff,size,and_assoc,Nat.add_sub_cancel_left]
  · simp [falling,Falling,h,ne]

theorem otherPitch :
    fromNyat ⟨{work with out := [.udatta,.low],f := {work.f with key := "kf"}},.nyat⟩ = false ∧
    falling ⟨{base := "cikIrz",ending := "ya",markers := ['t']},[.low,.low,.svarita]⟩ = true ∧
    falling {work with f := {work.f with elided := true}} = false := by decide


/-! ## Sic

The base includes sic and any iṭ, the ending lies beyond that
boundary. Without initial accent the surviving iṭ bears udātta
under the c marker. With no iṭ the following ending receives its
ordinary initial accent, extended even to pit by the supplementary
provision. This local step precedes any competing accent of aṭ and
sentence lowering. A voiceless suffix with no vowel offers no seat.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.187.htm
-/

structure Sic where
  q : Ask
  formative : String

def aorist (x : Sic) :=
  let q := x.q
  let n := (seats q.f.base).length
  choose q (x.formative == "sic" && !q.f.elided && n > 0)
    [0, if q.f.itAug then n-1 else n]

def AoristPitch (x : Sic) :=
  x.formative = "sic" ∧ x.q.f.elided = false ∧ B132.nuclei x.q.f.base > 0 ∧
  (Initial x.q ∨ (x.q.f.itAug = true ∧ Peak x.q (B132.nuclei x.q.f.base - 1)) ∨
    (x.q.f.itAug = false ∧ Peak x.q (B132.nuclei x.q.f.base)))

private def aoristForm (it : Bool) (ending : String) (p : B132.Pattern) : Sic :=
  ⟨⟨{base := if it then "lAviz" else "kArz",ending,itAug := it},p⟩,"sic"⟩

-- coverage: 6.1.187 | exactSic | Alternate initial udātta on a sic formation with accent on iṭ when present or on the following ending without iṭ.
-- reading: 6.1.187 | exactSic | Kāśikā with Padamañjarī on an augment bearing the c accent and on including even a pit ending after aniṭ sic. | Identity and survival of sic, base through sic, iṭ, ensuing ending and proposed complete word tones. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSic : RuleExact "6.1.187" aorist AoristPitch := by
  refine ⟨?_,⟨aoristForm true "wAm" [.low,.udatta,.low],rfl⟩,
    ⟨aoristForm true "wAm" [.low,.low,.udatta],rfl⟩⟩
  intro x
  cases h : x.q.f.itAug <;>
    simp [aorist,AoristPitch,pair,Initial,h,lengthSeats,and_assoc]

theorem sicControls :
    aorist (aoristForm false "wAm" [.udatta,.low]) = true ∧
    aorist (aoristForm false "wAm" [.low,.udatta]) = true ∧
    aorist (aoristForm false "am" [.low,.udatta]) = true ∧
    aorist (aoristForm true "am" [.low,.low,.udatta]) = false := by decide

end Panini.Certified.PitchConditions

