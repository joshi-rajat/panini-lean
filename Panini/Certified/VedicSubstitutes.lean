import Panini.RuleExact
import Panini.Certified.NasalPositions

/-!
# Vedic substitutions and the evidence for an irregular use

An enumerated form is treated at its stated grammatical boundary.
For open groups the input is a lexical or textual analysis supplied
independently of the candidate output. All theorems quantify over
arbitrary such inventories. A positive decision is local, prior to
any further phonology or alternative license under a different rule.
Text fields use unaccented precomposed IAST.
-/
namespace Panini.Certified.VedicSubstitutes

abbrev Text := List Char

/-- The quoted pair is evaluated before the subsequent external
anusvāra. The Bahvṛca reading reported by Rāma stipulates only m
loss. Apply ordinary vṛddhi to the exposed a and e. This preserves
v as in the pinned text, unlike the variant with y. -/
structure Address where
  vedic : Bool
  verb : String
  following : String
  out : Text

def worship (x : Address) :=
  x.vedic && x.verb == "yajadhvam" && x.following == "enam" &&
    x.out == x.verb.toList.dropLast.dropLast ++ "ai".toList ++ x.following.toList.tail

def Worship (x : Address) :=
  x.vedic = true ∧ x.verb = "yajadhvam" ∧ x.following = "enam" ∧
    x.out = "yajadhvainam".toList

-- coverage: 7.1.43 | exactWorship | Delete m of yajadhvam before enam in the Vedic citation and realize the vowel join as ai.
-- reading: 7.1.43 | exactWorship | Bahvṛca reading with final m loss alone reported by Rāma, matching the v of the pinned citation | Register, immediately consecutive words and proposed combined form before external sandhi | https://akshara.ru/sutraani/7/1/43
theorem exactWorship : RuleExact "7.1.43" worship Worship := by
  refine ⟨fun x => ?_, ⟨⟨true,"yajadhvam","enam","yajadhvainam".toList⟩, by decide⟩,
    ⟨⟨true,"yajadhvam","enam","yajadhyainam".toList⟩, by decide⟩⟩
  by_cases h : x.verb = "yajadhvam" <;> by_cases e : x.following = "enam" <;>
    simp [worship,Worship,h,e,and_assoc] <;> rfl

/-! ## Absolutives

For the extension beyond compounds in 38, record Vedic lexical
analyses classified independently by the presence of a ya-final
absolutive. A record pairs the underlying root and current host
with a citation at the unjoined boundary. The inventory includes
arcya and can include other such uses. It does not make lyap
universally available outside the usual environment.

For 49 the adverbial ādi indicates a type according to Nyāsa.
Use an open lexicon of cited absolutives, indexed by their ordinary
ktvā formations and underlying lexical entries. Each extra entry
is the ordinary counterpart of a Vedic absolutive in the cited
lexical class. It gives no replacement vowel. No arbitrary root
becomes a Vedic exception merely by ending in tvā.

The final-compound interpretation follows the Kāśikā on
[37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm).
In Left the key of an indeclinable excludes nañ by construction
of the lexical analysis. The suffix output precedes operations
such as tuk. The chandas scope of 38 also supplies the register
restriction of the subsequent rules through 50 inclusive. -/

structure Citation where
  root : String
  stem : String
  deriving DecidableEq

structure Absolutive where
  vedic : Bool
  source : Citation
  affix : String
  additional : List Citation := []
  out : Text

def bath := [Citation.mk "snā" "snātvā",⟨"pā.drink","pītvā"⟩]

def snatvi (q : Absolutive) :=
  let s := q.source.stem.toList
  q.vedic && q.affix == "ktvā" && (bath ++ q.additional).contains q.source &&
    s.getLast? == some 'ā' && q.out == s.dropLast ++ ['ī']

def Snatvi (q : Absolutive) :=
  q.vedic = true ∧ q.affix = "ktvā" ∧
    (q.source = ⟨"snā","snātvā"⟩ ∨ q.source = ⟨"pā.drink","pītvā"⟩ ∨
     q.source ∈ q.additional) ∧
    ∃ left, q.source.stem.toList = left ++ ['ā'] ∧ q.out = left ++ ['ī']

theorem longI_iff (s t : Text) : (s.getLast? = some 'ā' ∧ t = s.dropLast ++ ['ī']) ↔
    ∃ left, s = left ++ ['ā'] ∧ t = left ++ ['ī'] := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp h
    exact ⟨l,rfl,by simp⟩
  · rintro ⟨l,rfl,rfl⟩
    simp

def bathing : Absolutive :=
  {vedic := true, source := ⟨"snā","snātvā"⟩, affix := "ktvā", out := "snātvī".toList}

-- coverage: 7.1.49 | exactSnatvi | Replace the final ā of the Vedic snātvī type of ktvā absolutives by ī, retaining the entire preceding form.
-- reading: 7.1.49 | exactSnatvi | Kāśikā and Nyāsa take ādi as indication of a type, with snā and drinking pā expressly cited, not a closed list | Register, actual ktvā analysis, ordinary stem and independent additional lexical entries in the Vedic class | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.49.htm
theorem exactSnatvi : RuleExact "7.1.49" snatvi Snatvi := by
  refine ⟨fun q => ?_, ⟨bathing,by decide⟩,⟨{bathing with vedic := false}, by decide⟩⟩
  simp [snatvi, Snatvi, bath, and_assoc, or_assoc, longI_iff]

inductive Left where
  | simple | negative | indeclinable (key : String) | declined (key : String)
  deriving DecidableEq

structure Gerund where
  vedic : Bool
  left : Left
  final : Bool
  root : String
  host : String
  affix : String
  citations : List Citation := []
  out : String × Text

def normal : Left → Bool
  | .indeclinable _ => true
  | _ => false

def regular (q : Gerund) := normal q.left && q.final

def Regular (q : Gerund) := (∃ k, q.left = .indeclinable k) ∧ q.final = true

theorem regular_iff (q : Gerund) : regular q = true ↔ Regular q := by
  cases h : q.left <;> simp [regular,Regular,h,normal]

def atypical (q : Gerund) :=
  let forms := Citation.mk "arc" "arcya" :: q.citations
  forms.any fun c => c.root == q.root && c.stem.toList == q.host.toList ++ ['y','a']

def Atypical (q : Gerund) :=
  ∃ c ∈ Citation.mk "arc" "arcya" :: q.citations,
    c.root = q.root ∧ c.stem.toList = q.host.toList ++ ['y','a']

def alternatives (q : Gerund) :=
  let keep := ("ktvā","tvā".toList)
  let replace := ("lyap","ya".toList)
  q.vedic && q.affix == "ktvā" &&
    (if regular q then [keep,replace] else
     if q.left == .simple && atypical q then [replace] else []).contains q.out

def Alternatives (q : Gerund) :=
  q.vedic = true ∧ q.affix = "ktvā" ∧
    ((Regular q ∧ (q.out = ("ktvā",['t','v','ā']) ∨ q.out = ("lyap",['y','a']))) ∨
     (q.left = .simple ∧ Atypical q ∧ q.out = ("lyap",['y','a'])))

def praise : Gerund :=
  {vedic := true, left := .simple, final := false, root := "arc", host := "arc",
   affix := "ktvā", out := ("lyap","ya".toList)}

/-! Rule 38 has two effects. It governs an absolutive directly and
adds a register requirement to the other inherited conditions of
every following rule up to and including 50. Positions in the
heading operation are local to 7.1. The Kāśikā explicitly
[applies the restriction at 50](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.50.htm)
and [removes it at 51](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.51.htm).
-/
inductive Demand where
  | chandas | inherited (name : String)
  deriving DecidableEq

inductive Operation where
  | suffix (q : Gerund)
  | heading (number : Nat) (prior result : List Demand)

def applyApi : Operation → Bool
  | .suffix q => alternatives q
  | .heading n prior result =>
    (List.range' 39 12).contains n && result == .chandas :: prior

def Api : Operation → Prop
  | .suffix q => Alternatives q
  | .heading n prior result => 38 < n ∧ n < 51 ∧ result = .chandas :: prior

-- coverage: 7.1.38 | exactAlternatives | Offer ktvā and lyap at the ordinary Vedic compound site, extend lyap to attested uncompounded use and transmit the Vedic requirement to 7.1.39–50 inclusive.
-- reading: 7.1.38 | exactAlternatives | Kāśikā and Nyāsa on api and arcya, with the final-compound analysis of 37. Ordinary simple ktvā is independently available. Kāśikā withdraws the heading at 51 | Register, left member, suffix position, verb and host, citation inventory and suffix proposal, or following position in 7.1 with inherited and proposed requirements | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.38.htm
theorem exactAlternatives : RuleExact "7.1.38" applyApi Api := by
  refine ⟨?_, ⟨.suffix praise,by decide⟩,⟨.suffix {praise with left := .negative},by decide⟩⟩
  intro x
  cases x with
  | suffix q =>
    have h : atypical q = true ↔ Atypical q := by
      simp [atypical,Atypical,List.any_eq_true]
    cases l : q.left <;> cases f : q.final <;>
      simp [applyApi, Api, alternatives, Alternatives, regular, Regular, l, f, normal,
        List.mem_ite_nil_right, h, String.toList, and_assoc]
  | heading n prior result =>
    simp only [applyApi,Api,Bool.and_eq_true,List.contains_iff,List.mem_range'_1,beq_iff_eq]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨by omega,by omega,rfl⟩
    · rintro ⟨h,k,rfl⟩
      exact ⟨by omega,rfl⟩

example : let a := Demand.inherited "aṅgasya"
    applyApi (.heading 39 [a] [.chandas,a]) = true ∧
    applyApi (.heading 50 [a] [.chandas,a]) = true ∧
    applyApi (.heading 38 [a] [.chandas,a]) = false ∧
    applyApi (.heading 51 [a] [.chandas,a]) = false ∧
    applyApi (.heading 43 [a] [a]) = false ∧
    applyApi (.heading 49 [a] [.chandas]) = false := by decide

example : let x := {praise with left := .indeclinable "ud", final := true, root := "hṛ", host := "hṛ"}
    alternatives x = true ∧ alternatives {x with out := ("ktvā","tvā".toList)} = true := by decide


/-! ## Observed uses of anaṅ

A witness records a parsed Vedic token, before external sandhi.
The source ending is identified by its full technical spelling, so
śas and jas are distinct even where their later sounds coincide.
The observed stem is segmented from that ending, retaining the
effects of n-loss, lengthening or retroflexion. We normalize these
reflexes of an at the **right edge** only. New textual material can
contain ordinary i-stems too. The rule is not generalized to every
occurrence of a particular case. Its output precedes those later
changes and has a determinate accent position. Rule 75 continues
to apply independently at ordinary sites.
-/
open Batch.B163
open Sound Phone
open CompoundGender (Query check)
open NasalPositions (EndingSite Position Changed change changed_iff)
local instance : Coe Sound Phone := ⟨Phone.listed⟩

structure Token where
  lemma : Stem
  position : Option Position
  ending : Stem
  dual : Bool
  observed : Stem

def vedicTokens : List Token :=
  [⟨[a,s,th,i],some .instrumental,[bh,i,s],false,[a,s,th,a]⟩,
   ⟨[a,k,«ṣ»,i],some .instrumental,[bh,i,s],false,[a,k,«ṣ»,a]⟩,
   ⟨[a,s,th,i],some .direct,[«ś»,a,s],false,[a,s,th,aa,n]⟩,
   ⟨[a,k,«ṣ»,i],none,[m,a,t,u,p],false,[a,k,«ṣ»,a,«ṇ»]⟩,
   ⟨[a,s,th,i],none,[m,a,t,u,p],false,[a,s,th,a,n]⟩,
   ⟨[a,n,a,s,th,i],some .direct,[s,u],false,[a,n,a,s,th,aa]⟩]

structure Evidence where
  corpus : List Token
  test : Query EndingSite Form

def witnessed (corpus : List Token) (x : EndingSite) :=
  let tails : List Stem := [[a],[aa],[a,n],[aa,n],[a,«ṇ»],[aa,«ṇ»]]
  x.vedic && (vedicTokens ++ corpus).any fun tok =>
    tok.lemma == x.env.sounds && tok.position == x.position &&
    tok.ending == x.ending && tok.dual == x.dual &&
    tails.any fun z => tok.observed == tok.lemma.dropLast ++ z

def vedicAn (e : Evidence) :=
  check (change (witnessed e.corpus) [a,n]) e.test

def VedicAn (e : Evidence) :=
  let x := e.test.site
  (x.vedic = true ∧ ∃ tok ∈ vedicTokens ++ e.corpus,
    tok.lemma = x.env.sounds ∧ tok.position = x.position ∧
    tok.ending = x.ending ∧ tok.dual = x.dual ∧
    ∃ z ∈ ([[a],[aa],[a,n],[aa,n],[a,«ṇ»],[aa,«ṇ»]] : List Stem),
      tok.observed = tok.lemma.dropLast ++ z) ∧ Changed e.test [a,n]

def bones : EndingSite := ⟨[],.known .asthi,some .instrumental,[bh,i,s],true,false⟩

-- coverage: 7.1.76 | exactVedicAn | Extend replacement of i by accented an for asthi, dadhi, sakthi and akṣi in observed Vedic uses, admitting direct cases, consonant-initial and non-case suffixes.
-- reading: 7.1.76 | exactVedicAn | Kāśikā and Nyāsa relax all three ordinary restrictions at cited sites including compound anasthi, before later changes to an | Parsed lexical final member and prefix, register, case, technical suffix, duality and open Vedic corpus with independently segmented stem reflexes | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.76.htm
theorem exactVedicAn : RuleExact "7.1.76" vedicAn VedicAn := by
  refine ⟨fun e => ?_, ⟨⟨[],⟨bones,⟨[a,s,th,a,n],some 3⟩⟩⟩,by decide⟩,
    ⟨⟨[],⟨{bones with vedic := false},⟨[a,s,th,a,n],some 3⟩⟩⟩,by decide⟩⟩
  simp only [vedicAn,changed_iff,VedicAn,witnessed,Bool.and_eq_true,List.any_eq_true,
    beq_iff_eq,and_assoc]

example : let x : EndingSite := ⟨[],.known .aksi,none,[m,a,t,u,p],true,false⟩
    vedicAn ⟨[],⟨x,⟨[a,k,«ṣ»,a,n],some 3⟩⟩⟩ = true ∧
    vedicAn ⟨[],⟨{x with last := .known .dadhi},⟨[d,a,dh,a,n],some 3⟩⟩⟩ = false := by decide

example : let x : EndingSite := ⟨[],.known .dadhi,none,[m,a,t,u,p],true,false⟩
    let tok : Token := ⟨[d,a,dh,i],none,[m,a,t,u,p],false,[d,a,dh,i]⟩
    vedicAn ⟨[tok],⟨x,⟨[d,a,dh,a,n],some 3⟩⟩⟩ = false := by decide

end Panini.Certified.VedicSubstitutes
