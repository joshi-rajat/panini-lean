import Panini.RuleExact
import Panini.Batch.B084
import Panini.Batch.B109
import Panini.Batch.B112
import Panini.Batch.B113
import Panini.Batch.B114

/-!
# Adverbial extension, diminution, selection, similarity and collective names

The local outputs identify marked taddhita affixes on the given
support, retaining distinctions such as ka and kan. Some steps instead
edit a stem, suppress a previously selected suffix by lup, or assign
a grammatical designation. Each such output is explicit. A query for a
derived form presupposes the affix branch of the general option in
4.1.82. The unchanged choice is shown explicitly too in the selection
constructions where the commentary contrasts it with local vā.

These are separate prescriptions. A general prescription is observable
before the rules that replace its result. A refusal by one prescription
does not preclude a derivation by another. Grammatical status, the
lexical entry and the speaker's intended sense are supplied by the
analysis. Orthography is normalized IAST. The form after unrelated
inflection, accent and sandhi operations is outside these claims.

References use the numbering of tools/sutras.tsv. The principal text
for this file is the Kāśikā, Puṣpā edition, chapter five, pāda three.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.99.htm
-/

namespace Panini.Certified.Diminutives

open Batch

structure Query (X Y : Type) where
  base : X
  result : Y

variable {X Y : Type}

def run [DecidableEq Y] (build : X → List Y) (q : Query X Y) :=
  (build q.base).contains q.result

theorem run_iff [DecidableEq Y] (build : X → List Y) (q : Query X Y) :
    run build q ↔ q.result ∈ build q.base := by simp [run]

def give (b : Bool) (options : List Y) := if b then options else []

theorem give_iff (b : Bool) (ys : List Y) (y : Y) :
    y ∈ give b ys ↔ b ∧ y ∈ ys := by cases b <;> simp [give]

/-!
## 5.3.14. What can be extended to a different case?

The [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.14.htm)
requires evidence from established usage. First determine the
possible *new* suffixes using 5.3.2 and 5.3.7–13. An ablative already
has tasil, so for it this extension concerns the locative series.
Conversely for a locative. Particle derivation and replacing an
existing tasi are independent. In 5.3.12 we follow the reading that
carries vā back from 13, giving both kva and kutra.

Then require evidence for the construction. The Puṣpā Kāśikā on 14
gives the seven forms of tad with bhavat, including tasya bhavataḥ
with tato bhavataḥ and tatra bhavataḥ. It extends that paradigm to
the other three honorifics. The full tad paradigm therefore supplies
standing evidence. For further hosts we need a matching written
form in a citation with the very same case, companion and register.
A locative kuha from 13 is not evidence for nominative use.

Citations are independently parsed occurrences in accepted usage.
They supply the adverb at a normalized word boundary (tataḥ for
tato before bh), its source lexeme and the accompanying inflected
expression analysed for lemma and case. No suffix identifier is
taken from a citation. Distinctions like tasi from another
construction are external to the corpus of uses considered here.
As in 5.3.2 the analysis separates kim, idam, tad and numerical
bahu from the residual classes. A further pronoun comes with its
lexical key and the pre-junction stem for tasil and tral, e.g.
yad with ya or etad with a. This is a local claim relative to
the evidence supplied, not a census of attested Sanskrit.
-/

inductive AdverbHost where
  | kim | idam | tad | numericalBahu | remainingDvyadi | residual
  | furtherPronoun (lexeme stem : String)
  deriving DecidableEq

structure Evidence where
  lexicalKey : String
  vedic : Bool
  phraseCase : B084.Case
  honorific : String
  adverb : String
  deriving DecidableEq

structure Context where
  host : AdverbHost
  sourceCase : B084.Case
  companion : String
  vedic : Bool := false
  corpus : List Evidence := []

def localSeries (x : Context) : List B109.Affix :=
  match x.host with
  | .idam => [.ha]
  | .kim => [.atSuffix,.tral] ++ give x.vedic [.ha]
  | _ => [.tral]

def candidates (x : Context) : List B109.Affix :=
  give (["bhavat","dīrghāyus","āyuṣmat","devānāṃpriya"].contains x.companion &&
        ![AdverbHost.remainingDvyadi,.residual].contains x.host)
    (give (x.sourceCase != .abl) [.tasil] ++ give (x.sourceCase != .loc) (localSeries x))

def Locative (x : Context) (a : B109.Affix) : Prop :=
  (a = .ha ∧ (x.host = .idam ∨ (x.host = .kim ∧ x.vedic))) ∨
    (a = .atSuffix ∧ x.host = .kim) ∨ (a = .tral ∧ x.host ≠ .idam)

theorem locative_iff (x : Context) (a : B109.Affix) :
    a ∈ localSeries x ↔ Locative x a := by
  cases h : x.host <;> simp [localSeries,h,give_iff,Locative,or_comm,or_assoc,or_left_comm,and_comm]

def AdverbHost.parts : AdverbHost → String × String
  | .kim => ("kim","ku")
  | .idam => ("idam","i")
  | .tad => ("tad","ta")
  | .numericalBahu => ("bahu","bahu")
  | .furtherPronoun k s => (k,s)
  | _ => ("","")

def word (x : Context) (a : B109.Affix) : String :=
  if a == .atSuffix then "kva"
  else x.host.parts.2 ++ String.join a.sounds

def documented (x : Context) (a : B109.Affix) :=
  x.host == .tad || x.corpus.contains
    ⟨x.host.parts.1,x.vedic,x.sourceCase,x.companion,word x a⟩

def Witnessed (x : Context) (a : B109.Affix) :=
  x.host = .tad ∨ ∃ r ∈ x.corpus, r.honorific = x.companion ∧
    r.phraseCase = x.sourceCase ∧ r.lexicalKey = x.host.parts.1 ∧
    r.vedic = x.vedic ∧
    r.adverb = match a with
      | .tasil => x.host.parts.2 ++ "taḥ"
      | .tral => x.host.parts.2 ++ "tra"
      | .ha => x.host.parts.2 ++ "ha"
      | .atSuffix => "kva"
      | _ => x.host.parts.2 ++ String.join a.sounds

theorem documented_iff (x : Context) (a : B109.Affix) :
    documented x a = true ↔ Witnessed x a := by
  simp only [documented,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,Witnessed]
  apply or_congr Iff.rfl
  have hw : word x a = match a with
      | .tasil => x.host.parts.2 ++ "taḥ"
      | .tral => x.host.parts.2 ++ "tra"
      | .ha => x.host.parts.2 ++ "ha"
      | .atSuffix => "kva"
      | _ => x.host.parts.2 ++ String.join a.sounds := by
    cases a <;> rfl
  rw [← hw]
  constructor
  · exact fun h => ⟨_,h,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨k,v,c,h,s⟩,hm,hh,hc,hk,hv,hs⟩
    simp only at hh hc hk hv hs
    subst k v c h s
    exact hm

def extend (x : Context) : List B109.Affix :=
  (candidates x).filter (documented x)

def extensionSpec (q : Query Context B109.Affix) : Prop :=
  let x := q.base
  (x.companion = "bhavat" ∨ x.companion = "dīrghāyus" ∨ x.companion = "āyuṣmat" ∨
    x.companion = "devānāṃpriya") ∧
    (x.host = .kim ∨ x.host = .idam ∨ x.host = .tad ∨ x.host = .numericalBahu ∨
     ∃ k s, x.host = .furtherPronoun k s) ∧
    ((x.sourceCase ≠ .abl ∧ q.result = .tasil) ∨
     (x.sourceCase ≠ .loc ∧ Locative x q.result)) ∧ Witnessed x q.result

-- coverage: 5.3.14 | exactBhavat | Extend tasil and the locative series to their respective other cases with a bhavadādi companion only on the established tad paradigm or matching citation evidence.
-- reading: 5.3.14 | exactBhavat | Nyāsa on śiṣṭa usage, the Puṣpā Kāśikā tad paradigm and all four honorifics, retaining tral for kim under the optional reading of 12. | Host class, pronoun stem, case, accompanying lemma, register, independently analysed examples with whole adverb spelling and proposed suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.14.htm
theorem exactBhavat : RuleExact "5.3.14" (run extend) extensionSpec := by
  refine ⟨?_,⟨⟨⟨.tad,.gen,"bhavat",false,[]⟩,.tral⟩,by decide⟩,
    ⟨⟨⟨.kim,.nom,"bhavat",true,[]⟩,.ha⟩,by decide⟩⟩
  intro q
  cases h : q.base.host <;>
    simp [run_iff,extend,List.mem_filter,candidates,give_iff,locative_iff,
      extensionSpec,documented_iff,h,and_assoc]

example : (extend ⟨.tad,.gen,"bhavat",false,[]⟩).flatMap (B109.render .tad) =
    ["tataḥ","tatra"] := by decide

theorem inheritedLimits :
    extend ⟨.tad,.abl,"āyuṣmat",false,[]⟩ = [.tral] ∧
    extend ⟨.tad,.loc,"dīrghāyus",false,[]⟩ = [.tasil] ∧
    extend ⟨.tad,.nom,"devānāṃpriya",false,[]⟩ = [.tasil,.tral] ∧
    extend ⟨.tad,.gen,"devadatta",false,[]⟩ = [] := by decide

/-- A citation of a different case, word, register, construction or
host cannot serve as the missing evidence. No occurrence is asserted. -/
theorem kimNeedsEvidence (xs : List Evidence) :
    B109.Affix.ha ∈ extend ⟨.kim,.nom,"bhavat",true,xs⟩ ↔
      Evidence.mk "kim" true .nom "bhavat" "kuha" ∈ xs := by
  change B109.Affix.ha ∈ ([B109.Affix.tasil,.atSuffix,.tral,.ha].filter
    (documented ⟨.kim,.nom,"bhavat",true,xs⟩)) ↔ _
  rw [List.mem_filter]
  have h : B109.Affix.ha ∈ [B109.Affix.tasil,.atSuffix,.tral,.ha] := by decide
  rw [and_iff_right h]
  change xs.contains (Evidence.mk "kim" true .nom "bhavat" "kuha") = true ↔ _
  exact List.contains_iff_mem

theorem mismatches :
    extend ⟨.kim,.nom,"bhavat",true,
      [⟨"kim",true,.loc,"bhavat","kuha"⟩,⟨"kim",false,.nom,"bhavat","kuha"⟩,
       ⟨"kim",true,.nom,"āyuṣmat","kuha"⟩,⟨"idam",true,.nom,"bhavat","kuha"⟩]⟩ = [] := by
  decide

/-!
## The third vowel before sandhi

The input has an already assigned affix in the compassionate-name
section, or none for an unrelated derivation. This local replacement
of the second-vowel operation does not license new affixes. Test the
original first member. A sound change at its junction with the rest
of the name has not yet applied. All five eligible first members
contain the third vowel, so the suffix of the name is unrestricted,
including names containing diphthongs or multiple further members.
-/

structure Name where
  first : String
  rest : String
  human : Bool
  ending : Option B113.Affix

def clip (x : Name) :=
  give (x.human && B113.thirdMembers.contains x.first && x.ending.any B113.clipping.contains)
    [String.mk (B113.through 3 (x.first.toList ++ x.rest.toList))]

def Clippable (a : Option B113.Affix) : Prop :=
  a = some .«ṭhac» ∨ a = some .ghan ∨ a = some .ilac ∨
  a = some .«aḍac» ∨ a = some .vuc

def Clipped (x y : String) : Prop :=
  (x = "śevala" ∧ y = "śevala") ∨ (x = "supari" ∧ y = "supari") ∨
  (x = "viśāla" ∧ y = "viśāla") ∨ (x = "varuṇa" ∧ y = "varuṇa") ∨
  (x = "aryaman" ∧ y = "aryama")

def clipSpec (q : Query Name String) :=
  q.base.human ∧ Clippable q.base.ending ∧ Clipped q.base.first q.result

private theorem cut_iff (w r y : String) :
    (B113.thirdMembers.contains w ∧ y = String.mk (B113.through 3 (w.toList ++ r.toList))) ↔
      Clipped w y := by
  simp only [List.contains_iff_mem,B113.thirdMembers,List.mem_cons,List.not_mem_nil,or_false]
  generalize r.toList = tail
  constructor
  · rintro ⟨h,rfl⟩
    rcases h with rfl | rfl | rfl | rfl | rfl
    · cases tail <;> exact .inl ⟨rfl,rfl⟩
    · cases tail <;> exact .inr (.inl ⟨rfl,rfl⟩)
    · cases tail <;> exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    · cases tail <;> exact .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    · cases tail <;> exact .inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      cases tail <;> exact ⟨by decide,rfl⟩

private theorem eligible_iff (a : Option B113.Affix) :
    a.any B113.clipping.contains ↔ Clippable a := by
  cases a <;> simp [B113.clipping,Clippable]

-- coverage: 5.3.84 | exactThird | Delete everything after the third vowel of a human name with any of the five specified first members before the designated endings.
-- reading: 5.3.84 | exactThird | Kāśikā and Nyāsa on cutting the unsandhied name, including the pre-junction vowel of supari | Complete first lexical member, arbitrary remainder and affix previously licensed under compassionate naming | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.84.htm
theorem exactThird : RuleExact "5.3.84" (run clip) clipSpec := by
  refine ⟨?_, ⟨⟨⟨"supari","āśīrdatta",true,some .«ṭhac»⟩,"supari"⟩,by decide⟩,
    ⟨⟨⟨"aryaman","datta",true,some .ilac⟩,"aryaman"⟩,by decide⟩⟩
  intro q
  rw [clipSpec,← cut_iff _ q.base.rest]
  simp only [run_iff,clip,give_iff,Bool.and_eq_true,eligible_iff,List.mem_singleton,
    and_assoc,and_comm,and_left_comm]

/-!
## Diminished quantity and short length

Values and standards are ranks on the relevant scale. Choosing
independent scales distinguishes a small amount of oil from a short
tree. In the naming case the analysis supplies the basis on which the
name was motivated. The preceding host system selects ka versus akac,
including akac before ṭi on tiṅ forms for small quantity. The
shortness prescriptions resume the prātipadika restriction from
5.3.86, so finite words are excluded throughout that series. The phonological placement of
akac belongs to 5.3.71–72. Special suffixes below are independent of
that default. We use lexical citations in their indicated senses, thus
kutū is the container, kāsū a spear and goṇī a bag.
-/

inductive Scale where
  | amount | length | other
  deriving DecidableEq

structure Comparison where
  word : String
  host : B112.Host := .nominal
  axis : Scale := .length
  value : Nat := 1
  standard : Nat := 2
  nameFrom : Option Scale := none

def lower (s : Scale) (x : Comparison) :=
  x.axis == s && decide (x.value < x.standard)

def Below (s : Scale) (x : Comparison) : Prop :=
  x.axis = s ∧ ∃ n, x.standard = x.value + (n+1)

theorem lower_iff (s : Scale) (x : Comparison) : lower s x ↔ Below s x := by
  simp only [lower,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Below]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨x.standard - x.value - 1,by omega⟩
  · rintro ⟨_,h⟩
    omega

def defaultSuffix (s : Scale) (x : Comparison) :=
  give (lower s x) [B112.ordinary x.host]

def Ordinary (x : Comparison) (a : B112.Affix) : Prop :=
  ((x.host = .nominal ∨ x.host = .personName) ∧ a = .ka) ∨
  ((x.host = .finite ∨ x.host = .pronoun ∨ x.host = .indeclinable) ∧ a = .akac)

def sizeSpec (s : Scale) (q : Query Comparison B112.Affix) :=
  Below s q.base ∧ Ordinary q.base q.result

theorem size_iff (s : Scale) (q : Query Comparison B112.Affix) :
    run (defaultSuffix s) q ↔ sizeSpec s q := by
  cases h : q.base.host <;>
    simp [run_iff,defaultSuffix,give_iff,lower_iff,sizeSpec,Ordinary,B112.ordinary,h]

-- coverage: 5.3.85 | exactAmount | In the small-amount sense select ka or akac according to host, including finite verbs.
-- reading: 5.3.85 | exactAmount | Kāśikā on decreased quantity and the inherited distribution of ka and akac | Intended dimension, value and contextual standard in comparable ranks, host analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.85.htm
theorem exactAmount : RuleExact "5.3.85" (run (defaultSuffix .amount)) (sizeSpec .amount) := by
  exact ⟨size_iff _,⟨⟨{word := "pacati",host := .finite,axis := .amount},.akac⟩,by decide⟩,
    ⟨⟨{word := "taila",axis := .amount,value := 2},.ka⟩,by decide⟩⟩

def shortDefault (x : Comparison) := give (x.host != .finite) (defaultSuffix .length x)

def lengthSpec (q : Query Comparison B112.Affix) :=
  q.base.host ≠ .finite ∧ sizeSpec .length q

-- coverage: 5.3.86 | exactLength | At the general shortness step select the prātipadika's ka or akac on the length comparison.
-- reading: 5.3.86 | exactLength | Kāśikā and Nyāsa contrasting short with long independently of diminished quantity, before replacements | Host, intended dimension, length and reference ranks | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.86.htm
theorem exactLength : RuleExact "5.3.86" (run shortDefault) lengthSpec := by
  refine ⟨?_,⟨⟨{word := "vṛkṣa"},.ka⟩,by decide⟩,
    ⟨⟨{word := "pacati",host := .finite},.akac⟩,by decide⟩⟩
  intro q
  rw [run_iff,shortDefault,give_iff,lengthSpec,← size_iff,run_iff]
  simp

def shortRule (test : Comparison → Bool) (a : B113.Affix) (x : Comparison) :=
  give (x.host != .finite && lower .length x && test x) [a]

theorem short_iff (t : Comparison → Bool) (a : B113.Affix) (q : Query Comparison B113.Affix) :
    run (shortRule t a) q ↔ q.base.host ≠ .finite ∧ Below .length q.base ∧ t q.base ∧ q.result = a := by
  simp [run_iff,shortRule,give_iff,lower_iff,and_assoc]

def named := shortRule (fun x => x.nameFrom == some .length) .kan

def namedSpec (q : Query Comparison B113.Affix) : Prop :=
  q.base.host ≠ .finite ∧ Below .length q.base ∧ q.base.nameFrom = some .length ∧ q.result = .kan

-- coverage: 5.3.87 | exactShortName | When shortness motivates a name, prescribe kan instead of the default diminutive.
-- reading: 5.3.87 | exactShortName | Kāśikā requiring the nominal shortness analysis as cause of the designation | Length and standard, current sense and actual basis of the name if any | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.87.htm
theorem exactShortName : RuleExact "5.3.87" (run named) namedSpec := by
  refine ⟨?_,⟨⟨{word := "daṇḍa",nameFrom := some .length},.kan⟩,by decide⟩,
    ⟨⟨{word := "daṇḍa",nameFrom := some .other},.kan⟩,by decide⟩⟩
  intro q
  simp [named,short_iff,namedSpec]

example : named {word := "pacati",host := .finite,nameFrom := some .length} = [] := by decide

def hut := shortRule (fun x => B113.raStems.contains x.word) .ra
def vessel := shortRule (fun x => x.word == "kutū") .«ḍupac»
def weaponBag := shortRule (fun x => B113.spearBag.contains x.word) .«ṣṭarac»

def hutSpec (q : Query Comparison B113.Affix) : Prop :=
  q.base.host ≠ .finite ∧ Below .length q.base ∧
    (q.base.word = "kuṭī" ∨ q.base.word = "śamī" ∨ q.base.word = "śuṇḍā") ∧
    q.result = .ra

def vesselSpec (q : Query Comparison B113.Affix) : Prop :=
  q.base.host ≠ .finite ∧ Below .length q.base ∧ q.base.word = "kutū" ∧ q.result = .«ḍupac»

def weaponSpec (q : Query Comparison B113.Affix) : Prop :=
  q.base.host ≠ .finite ∧ Below .length q.base ∧ (q.base.word = "kāsū" ∨ q.base.word = "goṇī") ∧
    q.result = .«ṣṭarac»

-- coverage: 5.3.88 | exactRa | Short kuṭī, śamī and śuṇḍā take ra without a naming condition.
-- reading: 5.3.88 | exactRa | Kāśikā resuming general shortness and leaving gender to actual usage | Lexical citation in the specified sense, intended scale, value and reference | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.88.htm
theorem exactRa : RuleExact "5.3.88" (run hut) hutSpec := by
  refine ⟨?_,⟨⟨{word := "kuṭī"},.ra⟩,by decide⟩,
    ⟨⟨{word := "kuṭī",axis := .amount},.ra⟩,by decide⟩⟩
  intro q
  simp [hut,short_iff,hutSpec,B113.raStems]

-- coverage: 5.3.89 | exactVessel | Shortness of the vessel kutū prescribes ḍupac.
-- reading: 5.3.89 | exactVessel | Kāśikā taking the source of kutvā as kutū and retaining hrasve | Lexical identification of the container and length relative to its standard | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactVessel : RuleExact "5.3.89" (run vessel) vesselSpec := by
  refine ⟨?_,⟨⟨{word := "kutū"},.«ḍupac»⟩,by decide⟩,
    ⟨⟨{word := "kuṭī"},.«ḍupac»⟩,by decide⟩⟩
  intro q
  simp [vessel,short_iff,vesselSpec]

-- coverage: 5.3.90 | exactWeaponBag | Short kāsū and goṇī take ṣṭarac, preserving the marker relevant to feminine formation.
-- reading: 5.3.90 | exactWeaponBag | Kāśikā on the spear and sack, before a separate ṅīṣ step | Lexical identification in the stated senses and intended length comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactWeaponBag : RuleExact "5.3.90" (run weaponBag) weaponSpec := by
  refine ⟨?_,⟨⟨{word := "kāsū"},.«ṣṭarac»⟩,by decide⟩,
    ⟨⟨{word := "goṇī",value := 3},.«ṣṭarac»⟩,by decide⟩⟩
  intro q
  simp [weaponBag,short_iff,weaponSpec,B113.spearBag]

/-- Each animal has a different classificatory characteristic.
The supplied stage denotes the attained period of life. Parentage is
biological, and capacity is measured against ordinary burden bearing. -/
inductive Sire where
  | horse | donkey | other
  deriving DecidableEq

structure Animal where
  stage : Nat
  damHorse : Bool
  sire : Sire
  loadCapacity : Nat
  normalLoad : Nat

abbrev AnimalQuery := Query (String × Animal) B113.Affix

def attenuation (x : String × Animal) : List B113.Affix :=
  let a := x.2
  give ((x.1 == "vatsa" && a.stage == 2) ||
    (x.1 == "ukṣan" && a.stage == 3) ||
    (x.1 == "aśva" && a.damHorse && a.sire == .donkey) ||
    (x.1 == "ṛṣabha" && decide (a.loadCapacity < a.normalLoad))) [.«ṣṭarac»]

def animalSpec (q : AnimalQuery) : Prop :=
  let s := q.base.1
  let a := q.base.2
  ((s = "vatsa" ∧ a.stage = 2) ∨ (s = "ukṣan" ∧ a.stage = 3) ∨
   (s = "aśva" ∧ a.damHorse ∧ a.sire = .donkey) ∨
   (s = "ṛṣabha" ∧ a.loadCapacity < a.normalLoad)) ∧ q.result = .«ṣṭarac»

-- coverage: 5.3.91 | exactWeakened | Replace shortness by attenuation of the defining trait, granting ṣṭarac on the four respective animal analyses.
-- reading: 5.3.91 | exactWeakened | Kāśikā with Nyāsa on the second and third life stages, a mare and donkey sire and reduced draught capacity in order | Animal term, stage, parent species and capacity ranks | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.91.htm
theorem exactWeakened : RuleExact "5.3.91" (run attenuation) animalSpec := by
  refine ⟨?_,⟨⟨("aśva",⟨1,true,.donkey,7,7⟩),.«ṣṭarac»⟩,by decide⟩,
    ⟨⟨("aśva",⟨1,true,.other,7,7⟩),.«ṣṭarac»⟩,by decide⟩⟩
  rintro ⟨⟨w,a⟩,o⟩
  simp [run_iff,attenuation,animalSpec,give_iff,and_assoc,or_assoc]

/-!
## One from a group

A member records the relevant class, activity, quality and name in
this analysis. The questioner need not know the member's identity.
The distinguished ID is that of the referent in the analysis. A test
of any of the four kinds can distinguish one member. The implementation
checks distinct IDs, computes the matches and verifies the identity.

The Kāśikā takes jāti as applying to all three pronouns among many
and actual questioning to kim only. The local vā of 5.3.93 allows
akac, in addition to declining the derivation altogether. We follow
the main reading, leaving the other teachers' extension of ḍatarac
to kim among many aside. For eka we take prācām as honorific and
use the general option without importing akac, as in Bālamanoramā.
-/

structure Selection where
  word : String
  members : List B113.Member
  test : B113.Test
  selected : Nat

inductive Choice where
  | unchanged | akac | datarac | datamac
  deriving DecidableEq

def chosen (x : Selection) := B113.singlesOut x.members x.test &&
  (x.members.filter x.test.holds).any (fun m => m.identity == x.selected)

def Unique (x : Selection) : Prop :=
  (x.members.map B113.Member.identity).Nodup ∧
    ∃ m, x.members.filter x.test.holds = [m] ∧ m.identity = x.selected

theorem chosen_iff (x : Selection) : chosen x ↔ Unique x := by
  simp only [chosen,Bool.and_eq_true,B113.singlesOut_iff,Unique]
  constructor
  · rintro ⟨⟨h,m,e⟩,i⟩
    exact ⟨h,m,e,by simpa [e] using i⟩
  · rintro ⟨h,m,e,i⟩
    exact ⟨⟨h,m,e⟩,by simp [e,i]⟩

def pair (x : Selection) :=
  give (chosen x && B113.pronouns.contains x.word && x.members.length == 2)
    [Choice.unchanged,.datarac]

def many (x : Selection) :=
  give (chosen x && B113.pronouns.contains x.word && decide (2 < x.members.length) &&
    x.test.basis == .kind && (x.word != "kim" || x.test.question))
    [Choice.unchanged,.akac,.datamac]

def eka (x : Selection) :=
  give (chosen x && x.word == "eka")
    (if x.members.length == 2 then [Choice.unchanged,.datarac] else
      give (decide (2 < x.members.length)) [.unchanged,.datamac])

def Pronoun (x : Selection) : Prop := x.word = "kim" ∨ x.word = "yad" ∨ x.word = "tad"

def pairSpec (q : Query Selection Choice) : Prop :=
  Unique q.base ∧ Pronoun q.base ∧ q.base.members.length = 2 ∧
    (q.result = .datarac ∨ q.result = .unchanged)

def manySpec (q : Query Selection Choice) : Prop :=
  Unique q.base ∧ Pronoun q.base ∧ 2 < q.base.members.length ∧ q.base.test.basis = .kind ∧
    (q.base.word = "kim" → q.base.test.question = true) ∧
    (q.result = .datamac ∨ q.result = .akac ∨ q.result = .unchanged)

def ekaSpec (q : Query Selection Choice) : Prop :=
  Unique q.base ∧ q.base.word = "eka" ∧
  ((q.base.members.length = 2 ∧ (q.result = .unchanged ∨ q.result = .datarac)) ∨
    (2 < q.base.members.length ∧ (q.result = .unchanged ∨ q.result = .datamac)))

private def one : B113.Member := ⟨1,"kaṭha","reads","strong","devadatta"⟩
private def two : B113.Member := ⟨2,"kalāpa","writes","quick","yajñadatta"⟩
private def three : B113.Member := ⟨3,"kalāpa","reads","quick","viṣṇumitra"⟩
private def both : Selection := ⟨"kim",[one,two],⟨.name,"devadatta",true⟩,1⟩
private def threeWay : Selection := ⟨"kim",[one,two,three],⟨.kind,"kaṭha",true⟩,1⟩

-- coverage: 5.3.92 | exactPair | Choose ḍatarac or the unsuffixed expression on kim, yad and tad for one distinguished member of a pair.
-- reading: 5.3.92 | exactPair | Kāśikā on class, activity, quality or name and the general option | Distinct individuals with analyzed features, chosen criterion, intended member and lexical base | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.92.htm
theorem exactPair : RuleExact "5.3.92" (run pair) pairSpec := by
  refine ⟨?_,⟨⟨both,.datarac⟩,by decide⟩,⟨⟨{both with selected := 2},.datarac⟩,by decide⟩⟩
  intro q
  simp [run_iff,pair,give_iff,chosen_iff,B113.pronouns,pairSpec,Pronoun,and_assoc,or_comm]

-- coverage: 5.3.93 | exactMany | For class distinction among many permit ḍatamac, akac and the unsuffixed alternative, testing actual inquiry for kim.
-- reading: 5.3.93 | exactMany | Kāśikā's main jāti restriction with the local vā for akac and general optionality distinct | Pronoun use, group, member, feature test and interrogative status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.93.htm
theorem exactMany : RuleExact "5.3.93" (run many) manySpec := by
  refine ⟨?_,⟨⟨threeWay,.akac⟩,by decide⟩,
    ⟨⟨{threeWay with test := ⟨.kind,"kaṭha",false⟩},.datamac⟩,by decide⟩⟩
  intro q
  by_cases h : q.base.word = "kim" <;>
    simp [run_iff,many,give_iff,chosen_iff,B113.pronouns,manySpec,Pronoun,h,
      and_assoc,or_assoc,or_comm,or_left_comm]

-- coverage: 5.3.94 | exactEka | On eka choose ḍatarac for two and ḍatamac for more, or decline the suffix, without requiring class inquiry.
-- reading: 5.3.94 | exactEka | Kāśikā's honorific prācām, with Bālamanoramā on general optionality without akac | Lexeme, complete group and distinguishing criterion, intended individual | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.94.htm
theorem exactEka : RuleExact "5.3.94" (run eka) ekaSpec := by
  refine ⟨?_,⟨⟨{both with word := "eka"},.datarac⟩,by decide⟩,
    ⟨⟨{threeWay with word := "eka"},.datarac⟩,by decide⟩⟩
  intro q
  by_cases h : q.base.members.length = 2 <;>
    simp [run_iff,eka,give_iff,chosen_iff,ekaSpec,h,and_assoc]

structure Reproach where
  referent : Nat
  target : Option Nat
  invoked : List Nat

def rebuke (x : Reproach) := (B113.rebuke x.referent x.target x.invoked).toList

def rebukeSpec (q : Query Reproach B113.Affix) : Prop :=
  q.base.referent ∈ q.base.invoked ∧
    (∃ t, q.base.target = some t ∧ t ≠ q.base.referent) ∧ q.result = .kan

-- coverage: 5.3.95 | exactReproach | Prescribe kan when the base refers to a means of disparaging someone else.
-- reading: 5.3.95 | exactReproach | Kāśikā on the instrument of reproach, excluding direct depreciation | Nominal referent ID, actual grounds invoked and target if present | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.95.htm
theorem exactReproach : RuleExact "5.3.95" (run rebuke) rebukeSpec := by
  refine ⟨?_,⟨⟨⟨1,some 2,[1]⟩,.kan⟩,by decide⟩,⟨⟨⟨1,some 1,[1]⟩,.kan⟩,by decide⟩⟩
  rintro ⟨⟨x,t,gs⟩,a⟩
  cases t <;> simp [run_iff,rebuke,B113.rebuke,rebukeSpec,ne_comm]
  rw [and_assoc,eq_comm (a := B113.Affix.kan)]

/-!
## Likeness, replicas, names and lup

The comparison is directed from the thing described to the model
denoted by the base. Only comparisons intended in this reading go
in the list. A separate graph records actual representations.
Naming concerns the entire derivative. Human status, commerce,
means of livelihood and use of an image concern the thing described.

Each resulting token carries the original kind of kan even when
the ending is subsequently suppressed. The Bālamanoramā on 5.3.99
restricts that suppression to replica kan. On 5.3.100 the Kāśikā
explicitly admits both sources. Devapathādi is an ākṛtigaṇa. Its
contextual membership comes from the lexicon, including further
attested entries. Worship images, paintings and representations on
standards receive a direct test as well.
-/

inductive Image where
  | worship | painting | banner | other
  deriving DecidableEq

inductive LexicalClass where
  | devapathadi | other
  deriving DecidableEq

inductive CompoundUse where
  | notCompound | literal | partCompared | wholeCompared (relation : Nat)
  deriving DecidableEq

structure Likeness where
  word : String
  target : Nat := 1
  model : Nat := 2
  analogies : List (Nat × Nat) := []
  replicas : List (Nat × Nat) := []
  naming : Bool := false
  human : Bool := false
  livelihood : Bool := false
  merchandise : Bool := false
  image : Image := .other
  family : LexicalClass := .other
  worthy : Bool := false
  vedic : Bool := false
  compound : CompoundUse := .notCompound
  outerRelation : Nat := 0

inductive Origin where
  | replica | name
  deriving DecidableEq, Repr

structure Token where
  stem : String
  history : Origin
  ending : Option String
  deriving DecidableEq, Repr

def iva (x : Likeness) := x.analogies.contains (x.target,x.model)
def Iva (x : Likeness) : Prop := (x.target,x.model) ∈ x.analogies
def Copy (x : Likeness) : Prop := (x.target,x.model) ∈ x.replicas

def kan (k : Origin) (x : Likeness) :=
  let context := match k with
    | .replica => x.replicas.contains (x.target,x.model)
    | .name => x.naming
  give (iva x && context) [Token.mk x.word k (some "kan")]

abbrev KanQuery := Query Likeness Token

def replicaSpec (q : KanQuery) : Prop :=
  Iva q.base ∧ Copy q.base ∧ q.result = ⟨q.base.word,.replica,some "kan"⟩

def nameSpec (q : KanQuery) : Prop :=
  Iva q.base ∧ q.base.naming ∧ q.result = ⟨q.base.word,.name,some "kan"⟩

private def like (w : String) : Likeness := {word := w,analogies := [(1,2)]}
private def object (w : String) : Likeness := {like w with replicas := [(1,2)]}

-- coverage: 5.3.96 | exactReplica | Append kan on the model of an intended comparison when the thing described is a replica of that model.
-- reading: 5.3.96 | exactReplica | Kāśikā on iva qualified by pratikṛti, excluding accidental resemblance alone | Model and referent identities, directed comparison and actual copy facts | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.96.htm
theorem exactReplica : RuleExact "5.3.96" (run (kan .replica)) replicaSpec := by
  refine ⟨?_,⟨⟨object "aśva","aśva",.replica,some "kan"⟩,by decide⟩,
    ⟨⟨like "go","go",.replica,some "kan"⟩,by decide⟩⟩
  intro q
  simp [run_iff,kan,give_iff,iva,replicaSpec,Iva,Copy,and_assoc]

-- coverage: 5.3.97 | exactLookalike | Append kan when the derivative names a lookalike without requiring a replica.
-- reading: 5.3.97 | exactLookalike | Kāśikā on naming by the entire expression, retaining iva and kan | Directed comparison, nominal base and use of the result as a name | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.97.htm
theorem exactLookalike : RuleExact "5.3.97" (run (kan .name)) nameSpec := by
  refine ⟨?_,⟨⟨{like "aśva" with naming := true},"aśva",.name,some "kan"⟩,by decide⟩,
    ⟨⟨like "aśva","aśva",.name,some "kan"⟩,by decide⟩⟩
  intro q
  simp [run_iff,kan,give_iff,iva,nameSpec,Iva,and_assoc]

def lup (k : Origin) (x : Likeness) :=
  (kan k x).map fun token => {token with ending := none}

def silent (k : Origin) (q : KanQuery) : Prop := q.result = ⟨q.base.word,k,none⟩

theorem lup_iff (k : Origin) (q : KanQuery) :
    q.result ∈ lup k q.base ↔ Iva q.base ∧
      (match k with | .replica => Copy q.base | .name => q.base.naming = true) ∧ silent k q := by
  cases k <;> simp [lup,kan,give,iva,Iva,Copy,silent,apply_ite (List.map _),-List.mem_map,and_assoc]

def human (x : Likeness) := give x.human (lup .name x)
def living (x : Likeness) := give (x.livelihood && !x.merchandise) (lup .replica x)

def humanSpec (q : KanQuery) : Prop :=
  Iva q.base ∧ q.base.naming ∧ q.base.human ∧ silent .name q
def livingSpec (q : KanQuery) : Prop :=
  Iva q.base ∧ Copy q.base ∧ q.base.livelihood ∧ q.base.merchandise = false ∧ silent .replica q

-- coverage: 5.3.98 | exactHuman | Suppress name kan by lup on a human referent and keep the original stem and name history.
-- reading: 5.3.98 | exactHuman | Kāśikā retaining the naming condition, even where the model itself is nonhuman | Name analysis, directed comparison and humanity of the thing denoted | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.98.htm
theorem exactHuman : RuleExact "5.3.98" (run human) humanSpec := by
  refine ⟨?_,⟨⟨{like "cañcā" with naming := true,human := true},"cañcā",.name,none⟩,by decide⟩,
    ⟨⟨{like "cañcā" with naming := true},"cañcā",.name,none⟩,by decide⟩⟩
  intro q
  simp [run_iff,human,give_iff,lup_iff,humanSpec,and_assoc,and_left_comm,and_comm]

-- coverage: 5.3.99 | exactLivelihood | Apply lup to replica kan for a livelihood image provided it is outside commerce.
-- reading: 5.3.99 | exactLivelihood | Bālamanoramā on suppressing only the kan of 5.3.96 and excluding sale goods | Comparison and replica relations, livelihood function and merchandise status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.99.htm
theorem exactLivelihood : RuleExact "5.3.99" (run living) livingSpec := by
  refine ⟨?_,⟨⟨{object "śiva" with livelihood := true},"śiva",.replica,none⟩,by decide⟩,
    ⟨⟨{object "aśva" with livelihood := true,merchandise := true},"aśva",.replica,none⟩,by decide⟩⟩
  intro q
  simp [run_iff,living,give_iff,lup_iff,livingSpec,and_assoc,and_left_comm,and_comm]

def paths (x : Likeness) :=
  give (x.family == .devapathadi) (lup .name x) ++
  give (x.family == .devapathadi || x.image != .other) (lup .replica x)

def pathSpec (q : KanQuery) : Prop :=
  (q.base.family = .devapathadi ∧ Iva q.base ∧ q.base.naming ∧ silent .name q) ∨
  ((q.base.family = .devapathadi ∨ q.base.image = .worship ∨ q.base.image = .painting ∨
      q.base.image = .banner) ∧ Iva q.base ∧ Copy q.base ∧ silent .replica q)

-- coverage: 5.3.100 | exactPaths | Apply lup to either kan history after devapathādi and to replica kan for cult images, paintings and banners.
-- reading: 5.3.100 | exactPaths | Kāśikā on both sources and the open class, with its image verse applying to replicas | External contextual devapathādi classification, purpose of depiction and comparison, name or copy analysis | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.100.htm
theorem exactPaths : RuleExact "5.3.100" (run paths) pathSpec := by
  refine ⟨?_,⟨⟨{object "kapi" with image := .banner},"kapi",.replica,none⟩,by decide⟩,
    ⟨⟨object "kapi","kapi",.replica,none⟩,by decide⟩⟩
  intro q
  cases h : q.base.image <;> simp [run_iff,paths,give_iff,lup_iff,pathSpec,h]


/-!
## Similitude beyond replicas

From 5.3.101 onward, a comparison can motivate the suffix with or
without an actual replica or a name. A result is the underlying
affix on the supplied nominal support. The B114 constructor names
DhaNy, Dha and Thac stand for ḍhañ, ḍha and ṭhac. We use the full
Puṣpā lists below. The occurrence of uras in both 5.3.103 and 108
is preserved. The two licenses are local to their own lists.

For śilā this is the principal Kāśikā analysis. A reported alternative
splitting the rule gives an additional ḍhañ. For the nipātana in
5.3.104 the output includes the special spelling itself. Lexical keys
denote the cited terms, including dru 'tree', karka 'white horse'
and lohita 'red'. Compound readings and surface strings are separate.
-/

open B114 (Affix)
abbrev IvaQuery := Query Likeness Affix

def forModels (models : List String) (xs : List Affix) (x : Likeness) :=
  give (iva x && models.contains x.word) xs

theorem models_iff (ms : List String) (as_ : List Affix) (q : IvaQuery) :
    run (forModels ms as_) q ↔ Iva q.base ∧ q.base.word ∈ ms ∧ q.result ∈ as_ := by
  simp [run_iff,forModels,give_iff,iva,Iva,and_assoc]

def vastiSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ q.base.word = "vasti" ∧ q.result = .DhaNy
def stoneSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ q.base.word = "śilā" ∧ q.result = .Dha

-- coverage: 5.3.101 | exactVasti | Append ḍhañ to vasti for any intended resemblance including a replica.
-- reading: 5.3.101 | exactVasti | Kāśikā and Nyāsa dropping pratikṛti as a restriction while retaining iva | Lexical citation and intended comparison of the target with this model | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.101.htm
theorem exactVasti : RuleExact "5.3.101" (run (forModels ["vasti"] [.DhaNy])) vastiSpec := by
  refine ⟨?_,⟨⟨like "vasti",.DhaNy⟩,by decide⟩,⟨⟨object "vasti",.Dha⟩,by decide⟩⟩
  intro q
  simp [models_iff,vastiSpec]

-- coverage: 5.3.102 | exactStone | Assign ḍha alone in a comparison with śilā.
-- reading: 5.3.102 | exactStone | Kāśikā's unsplit reading with ḍha alone, excluding the separately reported yogavibhāga | Lexical citation and intended comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactStone : RuleExact "5.3.102" (run (forModels ["śilā"] [.Dha])) stoneSpec := by
  refine ⟨?_,⟨⟨like "śilā",.Dha⟩,by decide⟩,⟨⟨like "śilā",.DhaNy⟩,by decide⟩⟩
  intro q
  simp [models_iff,stoneSpec]

def branches := ["śākhā","mukha","jaghana","śṛṅga","megha","caraṇa","skandha",
  "śiras","uras","agra","śaraṇa"]

def branchSpec (q : IvaQuery) : Prop :=
  let w := q.base.word
  Iva q.base ∧ (w = "śākhā" ∨ w = "mukha" ∨ w = "jaghana" ∨ w = "śṛṅga" ∨
    w = "megha" ∨ w = "caraṇa" ∨ w = "skandha" ∨ w = "śiras" ∨
    w = "uras" ∨ w = "agra" ∨ w = "śaraṇa") ∧ q.result = .yat

-- coverage: 5.3.103 | exactBranches | Assign yat in comparison with any of the eleven śākhādi citations.
-- reading: 5.3.103 | exactBranches | Kāśikā Puṣpā recension through śaraṇa with the marked suffix yat | Normalized lexical key and intended comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactBranches : RuleExact "5.3.103" (run (forModels branches [.yat])) branchSpec := by
  refine ⟨?_,⟨⟨like "śaraṇa",.yat⟩,by decide⟩,⟨⟨like "śilā",.yat⟩,by decide⟩⟩
  intro q
  simp [models_iff,branches,branchSpec]

def promising (x : Likeness) :=
  give (x.human && x.worthy) ((forModels ["dru"] [.yat] x).map fun a => (a,B114.derive x.word a))

def promisingSpec (q : Query Likeness (Affix × String)) : Prop :=
  Iva q.base ∧ q.base.word = "dru" ∧ q.base.human ∧ q.base.worthy ∧ q.result = (.yat,"dravya")

-- coverage: 5.3.104 | exactDravya | Derive dravya with yat from dru under the bhavya restriction.
-- reading: 5.3.104 | exactDravya | Kāśikā on a person fit to attain desired ends as the target of the tree comparison | Lexical dru, intended comparison and independent appraisal of the referent's fitness | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.104.htm
theorem exactDravya : RuleExact "5.3.104" (run promising) promisingSpec := by
  refine ⟨?_,⟨⟨{like "dru" with human := true, worthy := true},.yat,"dravya"⟩,by decide⟩,
    ⟨⟨{like "dru" with worthy := true},.yat,"dravya"⟩,by decide⟩⟩
  intro q
  have he : B114.derive "dru" .yat = "dravya" := by decide
  by_cases h : q.base.word = "dru" <;>
    simp [run_iff,promising,give_iff,forModels,iva,Iva,promisingSpec,h,he,
      List.mem_map,and_assoc,eq_comm (a := q.result),and_comm,and_left_comm]

def pointSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ q.base.word = "kuśāgra" ∧ q.result = .cha

-- coverage: 5.3.105 | exactPoint | A comparison with kuśāgra takes cha without requiring an internal comparison.
-- reading: 5.3.105 | exactPoint | Kāśikā on resemblance to the grass tip, as of intellect or an instrument | Lexical kuśāgra and comparison of the target with that model | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactPoint : RuleExact "5.3.105" (run (forModels ["kuśāgra"] [.cha])) pointSpec := by
  refine ⟨?_,⟨⟨like "kuśāgra",.cha⟩,by decide⟩,⟨⟨{word := "kuśāgra"},.cha⟩,by decide⟩⟩
  intro q
  simp [models_iff,pointSpec]

def further (x : Likeness) : List Affix :=
  match x.compound with
  | .wholeCompared r => give (iva x && r != x.outerRelation) [.cha]
  | _ => []

def furtherSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ (∃ r, q.base.compound = .wholeCompared r ∧ r ≠ q.base.outerRelation) ∧
    q.result = .cha

-- coverage: 5.3.106 | exactFurther | Assign cha to a comparison expressed by an entire compound when a second, distinct comparison is intended.
-- reading: 5.3.106 | exactFurther | Kāśikā and Nyāsa distinguishing comparison expressed by a member from comparison expressed by the whole and a further analogy | Compound construction, distinct comparison identities and directed outer analogy | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.106.htm
theorem exactFurther : RuleExact "5.3.106" (run further) furtherSpec := by
  refine ⟨?_,⟨⟨{like "kākatāla" with compound := .wholeCompared 1},.cha⟩,by decide⟩,
    ⟨⟨{like "kākatāla" with compound := .wholeCompared 0},.cha⟩,by decide⟩⟩
  intro q
  cases h : q.base.compound <;> simp [run_iff,further,give_iff,furtherSpec,iva,Iva,h,and_assoc]


def gravel := ["śarkarā","kapālikā","piṣṭika","puṇḍarīka","śatapatra",
  "goloman","gopuccha","narāli","nakulā","sikatā"]

def gravelSpec (q : IvaQuery) : Prop :=
  let w := q.base.word
  Iva q.base ∧ (w = "śarkarā" ∨ w = "kapālikā" ∨ w = "piṣṭika" ∨ w = "puṇḍarīka" ∨
    w = "śatapatra" ∨ w = "goloman" ∨ w = "gopuccha" ∨ w = "narāli" ∨
    w = "nakulā" ∨ w = "sikatā") ∧ q.result = .aN

-- coverage: 5.3.107 | exactGravel | Prescribe aṇ for similitude on all ten śarkarādi members.
-- reading: 5.3.107 | exactGravel | Kāśikā on the śarkarā to sikatā enumeration without replica or naming restrictions | Lexical citation and intended comparison | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.107.htm
theorem exactGravel : RuleExact "5.3.107" (run (forModels gravel [.aN])) gravelSpec := by
  refine ⟨?_,⟨⟨like "goloman",.aN⟩,by decide⟩,⟨⟨like "gopuccha",.aNy⟩,by decide⟩⟩
  intro q
  simp [models_iff,gravel,gravelSpec]

def fingers := ["aṅguli","bharuja","babhru","valgu","maṇḍara","maṇḍala",
  "śaṣkula","kapi","udaśvit","goṇī","uras","śikhara","kuliśa"]

def fingerSpec (q : IvaQuery) : Prop :=
  let w := q.base.word
  Iva q.base ∧ (w = "aṅguli" ∨ w = "bharuja" ∨ w = "babhru" ∨ w = "valgu" ∨
    w = "maṇḍara" ∨ w = "maṇḍala" ∨ w = "śaṣkula" ∨ w = "kapi" ∨ w = "udaśvit" ∨
    w = "goṇī" ∨ w = "uras" ∨ w = "śikhara" ∨ w = "kuliśa") ∧ q.result = .Thak

-- coverage: 5.3.108 | exactFingers | Prescribe ṭhak on all thirteen aṅgulyādi members for an intended comparison.
-- reading: 5.3.108 | exactFingers | Kāśikā enumeration including uras and ending with kuliśa | Normalized lexical citation and intended comparison | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.108.htm
theorem exactFingers : RuleExact "5.3.108" (run (forModels fingers [.Thak])) fingerSpec := by
  refine ⟨?_,⟨⟨like "uras",.Thak⟩,by decide⟩,⟨⟨like "uras",.Thac⟩,by decide⟩⟩
  intro q
  simp [models_iff,fingers,fingerSpec]

def hallSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ q.base.word = "ekaśālā" ∧ (q.result = .Thak ∨ q.result = .Thac)

-- coverage: 5.3.109 | exactHall | Permit both ṭhac and ṭhak after ekaśālā in a comparison.
-- reading: 5.3.109 | exactHall | Kāśikā interpreting anyatarasyām as retaining the preceding ṭhak beside ṭhac | Actual lexical stem and intended comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactHall :
    RuleExact "5.3.109" (run (forModels ["ekaśālā"] [.Thac,.Thak])) hallSpec := by
  refine ⟨?_,⟨⟨like "ekaśālā",.Thak⟩,by decide⟩,⟨⟨like "śālā",.Thac⟩,by decide⟩⟩
  intro q
  simp [models_iff,hallSpec,or_comm]

example :
    (forModels ["ekaśālā"] [.Thac,.Thak] (like "ekaśālā")).map (B114.derive "ekaśālā") =
      ["ekaśālika","aikaśālika"] := by decide

def paleSpec (q : IvaQuery) : Prop :=
  Iva q.base ∧ (q.base.word = "karka" ∨ q.base.word = "lohita") ∧ q.result = .Ikak

-- coverage: 5.3.110 | exactIkak | Prescribe īkak separately on karka and lohita for resemblance.
-- reading: 5.3.110 | exactIkak | Kāśikā on the two lexical models exemplified by a white horse and red appearance | Lexical identity in the intended sense and comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactIkak :
    RuleExact "5.3.110" (run (forModels ["karka","lohita"] [.Ikak])) paleSpec := by
  refine ⟨?_,⟨⟨like "karka",.Ikak⟩,by decide⟩,⟨⟨like "karkalohita",.Ikak⟩,by decide⟩⟩
  intro q
  simp [models_iff,paleSpec]

def vedicModels (x : Likeness) :=
  give x.vedic (forModels ["pratna","pūrva","viśva","ima"] [.thAl] x)

def vedicSpec (q : IvaQuery) : Prop :=
  let w := q.base.word
  q.base.vedic ∧ Iva q.base ∧ (w = "pratna" ∨ w = "pūrva" ∨ w = "viśva" ∨ w = "ima") ∧
    q.result = .thAl

-- coverage: 5.3.111 | exactVedic | Give thāl on pratna, pūrva, viśva and ima in Vedic comparisons only.
-- reading: 5.3.111 | exactVedic | Kāśikā retaining iva and citing four Vedic forms | Source lexical identity, comparison relation and actual register | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactVedic : RuleExact "5.3.111" (run vedicModels) vedicSpec := by
  refine ⟨?_,⟨⟨{like "ima" with vedic := true},.thAl⟩,by decide⟩,
    ⟨⟨like "ima",.thAl⟩,by decide⟩⟩
  intro q
  simp [run_iff,vedicModels,give_iff,forModels,iva,Iva,vedicSpec,and_assoc]


/-!
## Affixes in the stem's own sense and their shared designation

A social analysis distinguishes the heterogeneous, unfixed-occupation
associations called pūga and vrāta (artha-kāma-pradhāna and utsedha-jīvin
respectively) from other groups and individuals. The initial unit of a
name is morphological. For devadattaka it is devadatta even though the
remaining part is just a suffix. The leaders' names come from an
independent description of the group. See the Nyāsa at 5.3.112.

Here `word` is a lexical identifier, `source` the input to the last affix
if any. The two sense identifiers are referential analyses at the
precision appropriate to svārtha. They need not be equal. The operative
grant is still before blocking by a narrower prescription and before
plural luk. Its rule of origin is preserved.
-/

open B114 (Grant)

inductive Association where
  | puga | vrata | otherGroup | individual
  deriving DecidableEq

structure Community where
  word : String
  kind : Association := .individual
  initial : Option String := none
  leaders : List String := []
  feminine : Bool := false
  armedLivelihood : Bool := false
  vahika : Bool := false
  brahmin : Bool := false
  lastAffix : Option String := none
  source : String := ""
  descentGotra : Bool := false
  stemSense : Nat := 0
  requestedSense : Nat := 0

abbrev GroupQuery := Query Community Grant

def ownSense (x : Community) := x.stemSense == x.requestedSense
def Same (x : Community) : Prop := x.requestedSense = x.stemSense

theorem own_iff (x : Community) : ownSense x ↔ Same x := by
  simp only [ownSense,Same,beq_iff_eq]
  exact eq_comm

def puga (x : Community) : List Grant :=
  give (ownSense x && x.kind == .puga && !x.initial.any x.leaders.contains)
    [⟨112,.nya⟩]

def pugaSpec (q : GroupQuery) : Prop :=
  Same q.base ∧ q.base.kind = .puga ∧
    (∀ n, q.base.initial = some n → n ∉ q.base.leaders) ∧ q.result = ⟨112,.nya⟩

-- coverage: 5.3.112 | exactPuga | Give ñya in the pūga stem's own sense except for leader-initial names.
-- reading: 5.3.112 | exactPuga | Kāśikā and Nyāsa taking pūga semantically and pūrva as a constituent | Association type, intended senses, initial constituent and leader names | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.112.htm
theorem exactPuga : RuleExact "5.3.112" (run puga) pugaSpec := by
  refine ⟨?_,⟨⟨{word := "śibi", kind := .puga},⟨112,.nya⟩⟩,by decide⟩,
    ⟨⟨{word := "devadattaka", kind := .puga, initial := some "devadatta",
        leaders := ["devadatta"]},⟨112,.nya⟩⟩,by decide⟩⟩
  intro q
  cases h : q.base.initial <;>
    simp [run_iff,puga,give_iff,own_iff,pugaSpec,h,Option.any,and_assoc]

def vrata (x : Community) : List Grant :=
  give (ownSense x && !x.feminine && (x.kind == .vrata || x.lastAffix == some "cphañ"))
    [⟨113,.nya⟩]

def vrataSpec (q : GroupQuery) : Prop :=
  Same q.base ∧ q.base.feminine = false ∧
    (q.base.kind = .vrata ∨ q.base.lastAffix = some "cphañ") ∧ q.result = ⟨113,.nya⟩

-- coverage: 5.3.113 | exactVrata | Give ñya in nonfeminine self-reference for vrāta designations and cphañ derivatives.
-- reading: 5.3.113 | exactVrata | Kāśikā taking the two sources independently with astriyām on both | Association type, intended senses, gender and final affix provenance | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.113.htm
theorem exactVrata : RuleExact "5.3.113" (run vrata) vrataSpec := by
  refine ⟨?_,⟨⟨{word := "kapotapāka", kind := .vrata},⟨113,.nya⟩⟩,by decide⟩,
    ⟨⟨{word := "kauñjāyana", lastAffix := some "cphañ", feminine := true},
      ⟨113,.nya⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,vrata,give_iff,own_iff,vrataSpec,and_assoc]

def warriors (x : Community) :=
  ownSense x && (x.kind != .individual && x.armedLivelihood)

def Armed (x : Community) : Prop :=
  Same x ∧ x.kind ≠ .individual ∧ x.armedLivelihood

theorem warriors_iff (x : Community) : warriors x ↔ Armed x := by
  simp [warriors,Armed,own_iff]

def regional (x : Community) : List Grant :=
  give (warriors x && (x.vahika && !x.brahmin && x.word != "rājanya")) [⟨114,.nyaT⟩]

def regionalSpec (q : GroupQuery) : Prop :=
  Armed q.base ∧ q.base.vahika ∧ q.base.brahmin = false ∧
    q.base.word ≠ "rājanya" ∧ q.result = ⟨114,.nyaT⟩

def force (w : String) : Community := {word := w, kind := .otherGroup, armedLivelihood := true}

-- coverage: 5.3.114 | exactVahika | Give ñyaṭ to self-denoting Vāhīka armed collectives with both exclusions, even in the feminine.
-- reading: 5.3.114 | exactVahika | Kāśikā excluding Brahmin subgroups semantically and rājanya by lexical identity, with the regional reading of Vāhīka | Senses, social and regional analysis, collective status and livelihood by arms | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactVahika : RuleExact "5.3.114" (run regional) regionalSpec := by
  refine ⟨?_,⟨⟨{force "mālava" with vahika := true, feminine := true},⟨114,.nyaT⟩⟩,by decide⟩,
    ⟨⟨{force "rājanya" with vahika := true},⟨114,.nyaT⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,regional,give_iff,warriors_iff,regionalSpec,and_assoc]

def wolf (x : Community) : List Grant :=
  give (warriors x && x.word == "vṛka") [⟨115,.TeNyaN⟩]

def wolfSpec (q : GroupQuery) : Prop :=
  Armed q.base ∧ q.base.word = "vṛka" ∧ q.result = ⟨115,.TeNyaN⟩

-- coverage: 5.3.115 | exactVrka | Give ṭeṇyaṇ on vṛka denoting an association living by arms, in its own sense.
-- reading: 5.3.115 | exactVrka | Kāśikā carrying the armed collective restriction, excluding the animal use | Lexical identity, senses, collective status and livelihood by arms | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
theorem exactVrka : RuleExact "5.3.115" (run wolf) wolfSpec := by
  refine ⟨?_,⟨⟨force "vṛka",⟨115,.TeNyaN⟩⟩,by decide⟩,
    ⟨⟨{word := "vṛka"},⟨115,.TeNyaN⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,wolf,give_iff,warriors_iff,wolfSpec,and_assoc]

/- The three gaṇas and the six traditional names are those printed with
the Kāśikā. For the fifth of the six we read brāhmagupta with initial
vṛddhi. Nyāsa records another tradition without the taddhita. -/
def damani := ["dāmanī","aulapi","ākidantī","kākaranti","kākadanti","śatruntapi",
  "sārvaseni","bindu","mauñjāyana","ulabha","sāvitrīputra"]
def six := ["kauṇḍoparatha","dāṇḍaki","krauṣṭaki","jālamāni","brāhmagupta","jānaki"]
def parsu := ["parśu","asura","rakṣas","bāhlīka","vayas","marut","daśārha",
  "piśāca","viśāla","aśani","kārṣāpaṇa","satvat","vasu"]
def yaudheya := ["yaudheya","kauśeya","krauśeya","śaukreya","śaubhreya","dhārteya",
  "vārteya","jābāleya","trigarta","bharata","uśīnara"]

def associated (x : Community) : List Grant :=
  give (warriors x && (damani ++ six).contains x.word) [⟨116,.cha⟩]

def associatedSpec (q : GroupQuery) : Prop :=
  Armed q.base ∧ (q.base.word ∈ damani ∨ q.base.word ∈ six) ∧ q.result = ⟨116,.cha⟩

-- coverage: 5.3.116 | exactDamani | Give cha for the dāmanyādi and Trigarta-six names of armed associations in their own sense.
-- reading: 5.3.116 | exactDamani | Kāśikā with both enumerations and brāhmagupta in the quoted verse, retaining āyudhajīvisaṃgha | Lexical identity, senses, collective status and livelihood by arms | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.116.htm
theorem exactDamani : RuleExact "5.3.116" (run associated) associatedSpec := by
  refine ⟨?_,⟨⟨force "jālamāni",⟨116,.cha⟩⟩,by decide⟩,
    ⟨⟨{force "dāmanī" with armedLivelihood := false},⟨116,.cha⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,associated,give_iff,warriors_iff,associatedSpec,and_assoc]

def paired (x : Community) : List Grant :=
  give (warriors x) (give (parsu.contains x.word) [⟨117,.aN⟩] ++
                     give (yaudheya.contains x.word) [⟨117,.aNy⟩])

def pairedSpec (q : GroupQuery) : Prop :=
  Armed q.base ∧ ((q.base.word ∈ parsu ∧ q.result = ⟨117,.aN⟩) ∨
    (q.base.word ∈ yaudheya ∧ q.result = ⟨117,.aNy⟩))

-- coverage: 5.3.117 | exactParsu | Pair aṇ with parśvādi and añ with yaudheyādi in self-reference by groups living by arms.
-- reading: 5.3.117 | exactParsu | Kāśikā lists in order with āyudhajīvisaṃgha retained from the preceding prescriptions | Lexical identity, senses, collective status and livelihood by arms | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.117.htm
theorem exactParsu : RuleExact "5.3.117" (run paired) pairedSpec := by
  refine ⟨?_,⟨⟨force "parśu",⟨117,.aN⟩⟩,by decide⟩,
    ⟨⟨force "yaudheya",⟨117,.aN⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,paired,give_iff,warriors_iff,pairedSpec]

def lineage (x : Community) : List Grant :=
  give (ownSense x && x.lastAffix == some "aṇ" && x.descentGotra &&
    B114.abhijitSeries.contains x.source) [⟨118,.yaNy⟩]

def lineageSpec (q : GroupQuery) : Prop :=
  let w := q.base.source
  Same q.base ∧ q.base.lastAffix = some "aṇ" ∧ q.base.descentGotra ∧
    (w = "abhijit" ∨ w = "vidabhṛt" ∨ w = "śālāvat" ∨ w = "śikhāvat" ∨
      w = "śamīvat" ∨ w = "ūrṇāvat" ∨ w = "śrumat") ∧ q.result = ⟨118,.yaNy⟩

def abhijita : Community :=
  {word := "ābhijita", lastAffix := some "aṇ", source := "abhijit", descentGotra := true}

-- coverage: 5.3.118 | exactAbhijit | Add yañ in the same sense to gotra aṇ derivatives from the seven stated bases.
-- reading: 5.3.118 | exactAbhijit | Kāśikā limiting aṇ to gotra and ending the armed group condition, excluding the time and offering readings | Original stem, final affix, sense of the prior derivation and sense identities | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.118.htm
theorem exactAbhijit : RuleExact "5.3.118" (run lineage) lineageSpec := by
  refine ⟨?_,⟨⟨abhijita,⟨118,.yaNy⟩⟩,by decide⟩,
    ⟨⟨{abhijita with descentGotra := false},⟨118,.yaNy⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,lineage,give_iff,own_iff,lineageSpec,B114.abhijitSeries,and_assoc]

/-- Full source-sensitive domain of the designation. The question is
about an occurrence with a particular support and provenance. An aṇ
from another rule, for instance, gains no status here. -/
def issued (x : Community) :=
  puga x ++ (vrata x ++ (regional x ++ (wolf x ++
    (associated x ++ (paired x ++ lineage x)))))

inductive Status where
  | tadraja (g : Grant)
  | other (g : Grant)
  deriving DecidableEq

def designate (q : GroupQuery) : List Status :=
  give ((issued q.base).contains q.result) [.tadraja q.result]

def designationSpec (q : Query GroupQuery Status) : Prop :=
  let a := q.base
  (pugaSpec a ∨ vrataSpec a ∨ regionalSpec a ∨ wolfSpec a ∨ associatedSpec a ∨
    pairedSpec a ∨ lineageSpec a) ∧ q.result = .tadraja a.result

theorem licenses {r : String} {f : Community → List Grant} {s : GroupQuery → Prop}
    (h : RuleExact r (run f) s) (q : GroupQuery) : q.result ∈ f q.base ↔ s q :=
  (run_iff f q).symm.trans (h.iff_spec q)

-- coverage: 5.3.119 | exactTadraja | Assign tadrāja to exactly the occurrences generated by the seven preceding local prescriptions.
-- reading: 5.3.119 | exactTadraja | Kāśikā interpreting ñyādayaḥ by derivational source from pūga through the abhijit series inclusive | Proposed occurrence and underlying stem analysis for those rules, before plural luk | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.119.htm
theorem exactTadraja : RuleExact "5.3.119" (run designate) designationSpec := by
  refine ⟨?_,⟨⟨⟨force "yaudheya",⟨117,.aNy⟩⟩,.tadraja ⟨117,.aNy⟩⟩,by decide⟩,
    ⟨⟨⟨force "yaudheya",⟨117,.aN⟩⟩,.tadraja ⟨117,.aN⟩⟩,by decide⟩⟩
  intro q
  simp [run_iff,designate,give_iff,issued,designationSpec,
    licenses exactPuga, licenses exactVrata, licenses exactVahika, licenses exactVrka,
    licenses exactDamani, licenses exactParsu, licenses exactAbhijit]

end Panini.Certified.Diminutives
