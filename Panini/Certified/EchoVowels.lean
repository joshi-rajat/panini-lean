import Panini.Certified.CompoundGender
import Panini.Batch.B178
import Panini.Batch.B177

/-!
# Local changes to the aṅga in 7.4

Numbers follow the working edition. See the
[Kāśikā on 7.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/).
Queries supply lexical identity, the constituent currently undergoing
the change, the operative suffix, and a proposed output. A preceding
preverb, reduplicative syllable and other surrounding material outside
the constituent are unaffected. Within the constituent these are full
sound sequences, not just the edited segment. The following affix
is outside the output window. No inference from unparsed text is made.
-/
namespace Panini.Certified.EchoVowels

open Batch.B177 (Base Vowel Sounds)
open CompoundGender (Query check check_iff)

/-! ## Before aṅ

For 16 the productive class ranges over all ṛ- and ṝ-final stems.
The special dṛś analysis is lexical as well as phonetic. Root
identifiers distinguish homonyms, especially the throwing verb as.
General grading would be blocked by the marker on the affix.
The five prescriptions apply to aṅ itself without requiring that
aṅ be licensed by any one particular source.
-/

inductive Identity where
  | drsh | throwAs | beAs | shvi | pat | vac | other
  deriving DecidableEq

structure Input where
  root : Identity
  stem : Base
  suffix : String

abbrev Question := Query Input Sounds

def rGrade (x : Input) : List Sounds :=
  if x.suffix == "aṅ" then
    if (Batch.B177.isR x.stem.vowel && x.stem.coda.isEmpty) ||
       (x.root == .drsh && x.stem == ⟨["d"],.vocalR,["ś"]⟩) then
      [x.stem.replace Batch.B177.arGrade]
    else []
  else []

def Graded (q : Question) :=
  q.site.suffix = "aṅ" ∧
  ((q.site.stem.coda = [] ∧
    (q.site.stem.vowel = .vocalR ∨ q.site.stem.vowel = .longR) ∧
    q.out = q.site.stem.onset ++ ["a","r"]) ∨
   (q.site.root = .drsh ∧ q.site.stem = ⟨["d"],.vocalR,["ś"]⟩ ∧ q.out = ["d","a","r","ś"]))

-- coverage: 7.4.16 | exactRGrade | Before aṅ replace any final ṛ or ṝ by ar and give darś for dṛś, preserving the rest.
-- reading: 7.4.16 | exactRGrade | Kāśikā ṛvarṇa and dṛś with Nyāsa on overriding the general ban on grading before a ṅit suffix. | Root identity, whole stem segmented at the final vowel, affix citation and proposed sound sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.16.htm
theorem exactRGrade : RuleExact "7.4.16" (check rGrade) Graded := by
  refine ⟨?_,⟨⟨⟨.drsh,⟨["d"],.vocalR,["ś"]⟩,"aṅ"⟩,["d","a","r","ś"]⟩,rfl⟩,
    ⟨⟨⟨.other,⟨["v"],.vocalR,["t"]⟩,"aṅ"⟩,["v","a","r","t"]⟩,rfl⟩⟩
  intro q
  have hr (v : Vowel) : Batch.B177.isR v = true ↔ v = .vocalR ∨ v = .longR := by
    cases v <;> decide
  by_cases h : q.site.stem = ⟨["d"],.vocalR,["ś"]⟩
  · simp [check_iff,rGrade,Graded,h,List.mem_ite_nil_right,Base.replace,Batch.B177.arGrade,and_assoc]
  · by_cases hc : q.site.stem.coda = [] <;>
      simp [check_iff,rGrade,Graded,h,hc,hr,List.mem_ite_nil_right,Base.replace,
        Batch.B177.arGrade,and_assoc]

inductive Edit where
  | afterStem (aug : String)
  | afterVowel (aug : String)
  | replaceNucleus (sym : String)

def Edit.apply (b : Base) : Edit → Sounds
  | .afterStem a => b.insert .kit a
  | .afterVowel a => b.insert .mit a
  | .replaceNucleus a => b.replace [a]

def atAng (id : Identity) (b : Base) (operation : Edit) (x : Input) :=
  if x.root == id && x.suffix == "aṅ" && x.stem == b
  then [operation.apply x.stem] else []

def Applies (q : Question) (id : Identity) (b : Base) :=
  q.site.root = id ∧ q.site.suffix = "aṅ" ∧ q.site.stem = b

theorem atAng_iff (q : Question) (id : Identity) (b : Base) (op : Edit) :
    check (atAng id b op) q = true ↔ Applies q id b ∧ q.out = op.apply b := by
  by_cases hb : q.site.stem = b <;>
    simp [check_iff,atAng,Applies,hb,List.mem_ite_nil_right,and_assoc]

def asStem : Base := ⟨[],.a,["s"]⟩
def shviStem : Base := ⟨["ś","v"],.i,[]⟩
def patStem : Base := ⟨["p"],.a,["t"]⟩
def vacStem : Base := ⟨["v"],.a,["c"]⟩

-- coverage: 7.4.17 | exactThuk | Add th at the end of the throwing root as before aṅ, excluding its homonym.
-- reading: 7.4.17 | exactThuk | Bālamanoramā on the k marker placing thuk at the end, with u for pronunciation. | Lexical root, stem, following affix and proposed augmented sound sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.17.htm
theorem exactThuk : RuleExact "7.4.17" (check (atAng .throwAs asStem (.afterStem "th")))
    (fun q => Applies q .throwAs asStem ∧ q.out = ["a","s","th"]) := by
  exact ⟨fun q => atAng_iff q .throwAs asStem (.afterStem "th"),
    ⟨⟨⟨.throwAs,asStem,"aṅ"⟩,["a","s","th"]⟩,rfl⟩,
    ⟨⟨⟨.beAs,asStem,"aṅ"⟩,["a","s","th"]⟩,rfl⟩⟩

-- coverage: 7.4.18 | exactShvi | Replace final i of śvi by a before aṅ.
-- reading: 7.4.18 | exactShvi | Bālamanoramā reading śvayateḥ as the lexical root śvi, before coalescence with the following vowel. | Root identity, stem, following affix and proposed changed sound sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.18.htm
theorem exactShvi : RuleExact "7.4.18" (check (atAng .shvi shviStem (.replaceNucleus "a")))
    (fun q => Applies q .shvi shviStem ∧ q.out = ["ś","v","a"]) := by
  exact ⟨fun q => atAng_iff q .shvi shviStem (.replaceNucleus "a"),
    ⟨⟨⟨.shvi,shviStem,"aṅ"⟩,["ś","v","a"]⟩,rfl⟩,
    ⟨⟨⟨.shvi,shviStem,"aṅ"⟩,["ś","v","ā"]⟩,rfl⟩⟩

-- coverage: 7.4.19 | exactPum | Insert p after the last vowel of pat before aṅ, giving papt.
-- reading: 7.4.19 | exactPum | Bālamanoramā placing the m-marked augment immediately after the last vowel. | Root identity, stem, following affix and proposed augmented sound sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.19.htm
theorem exactPum : RuleExact "7.4.19" (check (atAng .pat patStem (.afterVowel "p")))
    (fun q => Applies q .pat patStem ∧ q.out = ["p","a","p","t"]) := by
  exact ⟨fun q => atAng_iff q .pat patStem (.afterVowel "p"),
    ⟨⟨⟨.pat,patStem,"aṅ"⟩,["p","a","p","t"]⟩,rfl⟩,
    ⟨⟨⟨.pat,patStem,"aṅ"⟩,["p","a","t","p"]⟩,rfl⟩⟩

-- coverage: 7.4.20 | exactUm | Insert u after a of vac before aṅ, preserving c to its right.
-- reading: 7.4.20 | exactUm | Nyāsa m-marked augment, prior to the independent a and u contraction to o. | Root identity, stem, following affix and proposed pre-contraction sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.20.htm
theorem exactUm : RuleExact "7.4.20" (check (atAng .vac vacStem (.afterVowel "u")))
    (fun q => Applies q .vac vacStem ∧ q.out = ["v","a","u","c"]) := by
  exact ⟨fun q => atAng_iff q .vac vacStem (.afterVowel "u"),
    ⟨⟨⟨.vac,vacStem,"aṅ"⟩,["v","a","u","c"]⟩,rfl⟩,
    ⟨⟨⟨.vac,vacStem,"aṅ"⟩,["v","o","c"]⟩,rfl⟩⟩

/-! ## Śīṅ, ūh and iṇ

The current suffixal onset and operative marker can come from an
earlier prescription. They do not depend on whether the marker is
still audible. At 21 we include the more specific environment of 22
as a veto on guṇa. At 23–24 we require an independent prefix and a
separate root. A single coalesced vowel shared by both cannot at once
count as the end of the prefix and the beginning of the root.
-/
inductive Verb where | sleep | reason | go | other
  deriving DecidableEq

inductive Left where
  | noPrefix
  | independent (name : String)
  | merged (name : String)
  deriving DecidableEq

structure YSite where
  word : Verb
  stem : Base
  suffix : Batch.B177.Following
  left : Left := .noPrefix
  ling : Bool := false

abbrev YTest := Query YSite Sounds

def MarkedY (x : YSite) :=
  (∃ tail, x.suffix.form = "y" :: tail) ∧
    (x.suffix.marker = .kit ∨ x.suffix.marker = .ngit)

theorem markedY_iff (x : YSite) :
    Batch.B177.markedY x.suffix = true ↔ MarkedY x := by
  simp [Batch.B177.markedY,MarkedY,List.head?_eq_some_iff]

def sleeping (x : YSite) :=
  x.word == .sleep && x.stem == Batch.B177.shing

def Sleeping (x : YSite) :=
  x.word = .sleep ∧ x.stem = ⟨["ś"],.ii,[]⟩

def sleepGrade (x : YSite) :=
  if sleeping x && x.suffix.sarva && !Batch.B177.markedY x.suffix
  then [x.stem.replace ["e"]] else []

def sleepAy (x : YSite) :=
  if sleeping x && Batch.B177.markedY x.suffix
  then [x.stem.replace ["a","y"]] else []

def SleepGrade (q : YTest) :=
  Sleeping q.site ∧ q.site.suffix.sarva = true ∧ ¬ MarkedY q.site ∧ q.out = ["ś","e"]

def SleepAy (q : YTest) :=
  Sleeping q.site ∧ MarkedY q.site ∧ q.out = ["ś","a","y"]

private def sleeper (onset : Sounds) (m : Batch.B177.Marker) (sarva : Bool) : YSite :=
  {word := .sleep, stem := Batch.B177.shing, suffix := ⟨onset,m,sarva⟩}

-- coverage: 7.4.21 | exactSleep | Give śe before a sārvadhātuka affix, including the ṅit domain but excluding the marked y exception.
-- reading: 7.4.21 | exactSleep | Kāśikā general grade with 22 applied as an exception. The result is local before subsequent vowel junction. | Lexical identity, current stem, suffix class, onset, operative marker and proposed sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.21.htm
theorem exactSleep : RuleExact "7.4.21" (check sleepGrade) SleepGrade := by
  refine ⟨?_,⟨⟨sleeper ["t","e"] .ngit true,["ś","e"]⟩,rfl⟩,
    ⟨⟨sleeper ["y","a"] .kit true,["ś","e"]⟩,rfl⟩⟩
  intro q
  have hm : Batch.B177.markedY q.site.suffix = false ↔ ¬ MarkedY q.site := by
    rw [← markedY_iff]; simp
  by_cases hs : q.site.stem = Batch.B177.shing <;>
    simp [check_iff,sleepGrade,SleepGrade,sleeping,Sleeping,List.mem_ite_nil_right,
      hs,hm,and_assoc,Batch.B177.shing,Base.replace] at * <;> simp_all

-- coverage: 7.4.22 | exactAy | Give śay before a y-initial kit or ṅit suffix whether or not it is sārvadhātuka.
-- reading: 7.4.22 | exactAy | Kāśikā and Nyāsa on ayaṅ in yak, yaṅ and lyap, before any subsequent reduplication. | Lexical identity, current stem, full suffix sound sequence and marker, proposed sound sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.22.htm
theorem exactAy : RuleExact "7.4.22" (check sleepAy) SleepAy := by
  refine ⟨?_,⟨⟨sleeper ["y","a"] .kit false,["ś","a","y"]⟩,rfl⟩,
    ⟨⟨sleeper ["y","a"] .other false,["ś","a","y"]⟩,rfl⟩⟩
  intro q
  by_cases hs : q.site.stem = Batch.B177.shing <;>
    simp [check_iff,sleepAy,SleepAy,sleeping,Sleeping,List.mem_ite_nil_right,
      hs,markedY_iff,and_assoc,Batch.B177.shing,Base.replace] at * <;> simp_all

def preceding : Left → Bool
  | .independent _ => true
  | _ => false

def Preceding (x : YSite) := ∃ name, x.left = .independent name

theorem preceding_iff (x : YSite) : preceding x.left = true ↔ Preceding x := by
  cases h : x.left <;> simp [preceding,Preceding,h]

def uhShort (x : YSite) :=
  if preceding x.left && x.word == .reason && x.stem == Batch.B177.uh &&
      Batch.B177.markedY x.suffix then [x.stem.replace ["u"]] else []

def ShortUh (q : YTest) :=
  Preceding q.site ∧ q.site.word = .reason ∧ q.site.stem = ⟨[],.uu,["h"]⟩ ∧
  MarkedY q.site ∧ q.out = ["u","h"]

private def reason (p : Left) : YSite :=
  {word := .reason,stem := Batch.B177.uh,suffix := ⟨["y","a"],.kit,true⟩,left := p}

-- coverage: 7.4.23 | exactUh | Shorten ū to u in prefixed ūh immediately before a y-initial kit or ṅit suffix.
-- reading: 7.4.23 | exactUh | Kāśikā and Nyāsa on the preceding preverb, inherited aṇ and y condition. An o after coalescence is excluded. | Current vowel, lexical root, preceding constituent and junction history, suffix onset and marker, proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.23.htm
theorem exactUh : RuleExact "7.4.23" (check uhShort) ShortUh := by
  refine ⟨?_,⟨⟨reason (.independent "sam"),["u","h"]⟩,rfl⟩,
    ⟨⟨reason .noPrefix,["u","h"]⟩,rfl⟩⟩
  intro q
  by_cases hs : q.site.stem = Batch.B177.uh <;>
    simp [check_iff,uhShort,ShortUh,List.mem_ite_nil_right,hs,preceding_iff,
      markedY_iff,and_assoc,Batch.B177.uh,Base.replace] at * <;> simp_all

def goShort (x : YSite) :=
  if preceding x.left && x.word == .go && x.stem == ⟨[],.ii,[]⟩ &&
      x.ling && x.suffix.form.head? == some "y" && x.suffix.marker == .kit
  then [x.stem.replace ["i"]] else []

def ShortGo (q : YTest) :=
  Preceding q.site ∧ q.site.word = .go ∧ q.site.stem = ⟨[],.ii,[]⟩ ∧
    q.site.ling = true ∧ (∃ tail, q.site.suffix.form = "y" :: tail) ∧
    q.site.suffix.marker = .kit ∧ q.out = ["i"]

private def prefixedGo (p : Left) : YSite :=
  ⟨.go,⟨[],.ii,[]⟩,⟨["y","ā","t"],.kit,false⟩,p,true⟩

-- coverage: 7.4.24 | exactIn | Shorten the lengthened ī of iṇ in liṅ where an independent preverb precedes and the kit suffix begins with y.
-- reading: 7.4.24 | exactIn | Bālamanoramā kit reading after lengthening, barring double use of a shared vowel in abhīyāt. | Root, stem after lengthening, preverb boundary history, liṅ, marker, suffix sounds and proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.24.htm
theorem exactIn : RuleExact "7.4.24" (check goShort) ShortGo := by
  refine ⟨?_,⟨⟨prefixedGo (.independent "ud"),["i"]⟩,rfl⟩,
    ⟨⟨prefixedGo (.merged "abhi"),["i"]⟩,rfl⟩⟩
  intro q
  by_cases hs : q.site.stem = ⟨[],.ii,[]⟩ <;>
    simp [check_iff,goShort,ShortGo,List.mem_ite_nil_right,hs,preceding_iff,
      List.head?_eq_some_iff,and_assoc,Base.replace]

/-! ## Competing realizations of short ṛ

The query isolates the final vowel of the aṅga. The initial consonants
are the maximal initial cluster of that aṅga. A single aspirate
occupies one position. An external preverb or suṭ belongs to the
separate context. The y-initial liṅ in this group is the
non-sārvadhātuka benedictive. For other affixes the unrestricted
feature record explicitly includes kṛt, onset and class.
The general prescription at 27 is evaluated before 28–30. We also
prove that the two special outputs ri and ar are mutually exclusive.
-/

open Batch.B178 (Context)

structure Liquid where
  outer : Sounds
  initial : Sounds
  inside : Sounds
  last : Vowel
  arti : Bool
  next : Context

abbrev LTest := Query Liquid Sounds

def liquid (mark : Liquid → Bool) (replacement : Sounds) (x : Liquid) :=
  if x.last == .vocalR && mark x then
    [x.outer ++ (x.initial ++ (x.inside ++ replacement))] else []

def LiquidAnswer (q : LTest) (v : Sounds) :=
  q.site.last = .vocalR ∧ q.out = q.site.outer ++ q.site.initial ++ q.site.inside ++ v

theorem liquid_iff (mark : Liquid → Bool) (v : Sounds) (q : LTest) :
    check (liquid mark v) q = true ↔ mark q.site = true ∧ LiquidAnswer q v := by
  simp [liquid,check_iff,List.mem_ite_nil_right,LiquidAnswer,and_assoc,and_left_comm,and_comm]

def generalR (x : Liquid) :=
  x.next == .cvi || x.next.yDomain

def GeneralR (x : Liquid) :=
  x.next = .cvi ∨ x.next = .kyac ∨ x.next = .yak ∨ x.next = .yang ∨
    x.next = .benedictiveY ∨
    ∃ m, x.next = .other ⟨true,false,false,m⟩

theorem generalR_iff (x : Liquid) : generalR x = true ↔ GeneralR x := by
  cases h : x.next with
  | other f =>
    rcases f with ⟨a,b,c,d⟩
    simp [generalR,GeneralR,h,Context.yDomain,Batch.B178.Features.yDomain,and_assoc]
  | _ => simp [generalR,GeneralR,h,Context.yDomain]

private def matter (onset : Sounds) (s : Context) (r := Vowel.vocalR) (arti := false) :
    Liquid := ⟨[],onset,[],r,arti,s⟩

-- coverage: 7.4.27 | exactLongRi | Give rī for final short ṛ before cvi and non-kṛt non-sārvadhātuka y, without requiring a k or ṅ marker.
-- reading: 7.4.27 | exactLongRi | Kāśikā core rīṅ proposal before narrower rules 28–30. Short ṛ only, dropping the marker test of 25. | Current vowel and left context, y onset, affix identity, kṛt and sārvadhātuka classes, proposed sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.27.htm
theorem exactLongRi : RuleExact "7.4.27" (check (liquid generalR ["r","ī"]))
    (fun q => GeneralR q.site ∧ LiquidAnswer q ["r","ī"]) := by
  let e : Liquid := ⟨[],["p"],["i","t"],.vocalR,false,.other ⟨true,false,false,false⟩⟩
  refine ⟨?_,⟨⟨e,["p","i","t","r","ī"]⟩,rfl⟩,
    ⟨⟨{e with last := .longR},["p","i","t","r","ī"]⟩,rfl⟩⟩
  intro q
  simp only [liquid_iff,generalR_iff]

def clusterRoot (x : Liquid) := x.arti || 2 ≤ x.initial.length

def ClusterRoot (x : Liquid) :=
  x.arti = true ∨ ∃ a b rest, x.initial = a :: b :: rest

theorem cluster_iff (x : Liquid) : clusterRoot x = true ↔ ClusterRoot x := by
  match h : x.initial with
  | [] | [_] | _ :: _ :: _ => simp [clusterRoot,ClusterRoot,h]

def shortR (x : Liquid) :=
  match x.next with
  | .sha => true
  | .yak | .benedictiveY => !clusterRoot x
  | _ => false

def ShortR (x : Liquid) :=
  x.next = .sha ∨ ((x.next = .yak ∨ x.next = .benedictiveY) ∧ ¬ ClusterRoot x)

theorem shortR_iff (x : Liquid) : shortR x = true ↔ ShortR x := by
  have hh : clusterRoot x = false ↔ ¬ ClusterRoot x := by
    rw [← cluster_iff]; simp
  cases h : x.next <;> simp [shortR,ShortR,h,hh]

-- coverage: 7.4.28 | exactShortRi | Replace ṛ by ri before śa, yak or y-initial non-sārvadhātuka liṅ, taking the 29 exception into account.
-- reading: 7.4.28 | exactShortRi | Kāśikā short riṅ with no subsequent general lengthening. The 29 restriction is confined to yak and the indicated liṅ. | Affix class, short or long vowel, root identity and intrinsic consonants separated from outer material, proposed sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.28.htm
theorem exactShortRi : RuleExact "7.4.28" (check (liquid shortR ["r","i"]))
    (fun q => ShortR q.site ∧ LiquidAnswer q ["r","i"]) := by
  refine ⟨?_,⟨⟨matter ["k"] .yak,["k","r","i"]⟩,rfl⟩,
    ⟨⟨matter ["s","m"] .yak,["s","m","r","i"]⟩,rfl⟩⟩
  intro q
  simp only [liquid_iff,shortR_iff]

def specialR (x : Liquid) := [.yak,Context.benedictiveY].contains x.next && clusterRoot x

def SpecialR (x : Liquid) :=
  (x.next = .yak ∨ x.next = .benedictiveY) ∧ ClusterRoot x

theorem specialR_iff (x : Liquid) : specialR x = true ↔ SpecialR x := by
  simp [specialR,SpecialR,cluster_iff]

-- coverage: 7.4.29 | exactSpecialR | Substitute ar for short ṛ of arti or a cluster-initial stem before yak and y-initial non-sārvadhātuka liṅ.
-- reading: 7.4.29 | exactSpecialR | Kāśikā excluding śa and leaving a preverb and external suṭ out of the consonant count, as in saṃskriyate. | Stem boundary, current sounds, arti identity, affix analysis and proposed complete output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.29.htm
theorem exactSpecialR : RuleExact "7.4.29" (check (liquid specialR Batch.B177.arGrade))
    (fun q => SpecialR q.site ∧ LiquidAnswer q ["a","r"]) := by
  refine ⟨?_,⟨⟨matter ["s","m"] .yak,["s","m","a","r"]⟩,rfl⟩,
    ⟨⟨{matter ["k"] .yak with outer := ["s"]},["s","k","a","r"]⟩,rfl⟩⟩
  intro q
  simp only [liquid_iff,specialR_iff,Batch.B177.arGrade]

theorem noOverlap (x : Liquid) (hs : SpecialR x) : ¬ ShortR x := by
  rintro (h | h)
  · rcases hs.1 with he | he <;> rw [he] at h <;> contradiction
  · exact h.2 hs.2

def intensive (x : Liquid) := x.next == .yang && clusterRoot x

-- coverage: 7.4.30 | exactIntensive | Give ar before yaṅ in the same two classes, leaving a simple onset without this exception.
-- reading: 7.4.30 | exactIntensive | Kāśikā with Nyāsa on the exception to rīṅ. The intensive is supplied, including the supplementary grant for arti. | Short or long vowel, root identity and intrinsic initial consonants, external context, affix and proposed sequence. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.30.htm
theorem exactIntensive : RuleExact "7.4.30" (check (liquid intensive Batch.B177.arGrade))
    (fun q => (q.site.next = .yang ∧ ClusterRoot q.site) ∧ LiquidAnswer q ["a","r"]) := by
  refine ⟨?_,⟨⟨matter [] .yang .vocalR true,["a","r"]⟩,rfl⟩,
    ⟨⟨matter ["k"] .yang,["k","a","r"]⟩,rfl⟩⟩
  intro q
  simp [liquid_iff,intensive,Batch.B177.arGrade,cluster_iff]

/-! ## The scope of ī and its exceptions

The input is now a constituent with a nonempty canonical IAST spelling
split at the final character. All edited vowels here have a single
character. An arbitrary earlier prefix and later suffix are outside
this site. The scope on the general prescription is before the special
lexical and Vedic rules below. A prohibition has an observable output
of its own, the identity of the step that is blocked.
-/
open Batch.B178 (Sense)
inductive Register where
  | speech | verse | yajus (kathaka : Bool) | otherVedic
  deriving DecidableEq

structure Nominal where
  body : String
  last : Char
  suffix : Context
  sense : Sense := .ordinaryWish
  register : Register := .speech

def Nominal.text (x : Nominal) := x.body.push x.last

def replaceLast (test : Nominal → Bool) (toSound : Char) (x : Nominal) :=
  if test x then [x.body.push toSound] else []

abbrev NTest := Query Nominal String

theorem replaceLast_iff (test : Nominal → Bool) (c : Char) (q : NTest) :
    check (replaceLast test c) q = true ↔
    test q.site = true ∧ q.out = q.site.body.push c := by
  simp [check_iff,replaceLast,List.mem_ite_nil_right]

def nasalRoot (x : Nominal) :=
  x.suffix == .yang && x.last == 'ā' && ["ghr","dhm"].contains x.body

def SpecialIntensive (q : NTest) :=
  q.site.suffix = .yang ∧ q.site.last = 'ā' ∧
    ((q.site.body = "ghr" ∧ q.out = "ghrī") ∨ (q.site.body = "dhm" ∧ q.out = "dhmī"))

-- coverage: 7.4.31 | exactIntensiveI | Change the stem of ghrā to ghrī and dhmā to dhmī before yaṅ.
-- reading: 7.4.31 | exactIntensiveI | Kāśikā on yaṅ carried over from 30, with the reduplicative syllable outside this root. | Root in citation spelling, suffix class and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactIntensiveI : RuleExact "7.4.31" (check (replaceLast nasalRoot 'ī')) SpecialIntensive := by
  refine ⟨?_,⟨⟨{body := "ghr", last := 'ā', suffix := .yang},"ghrī"⟩,rfl⟩,
    ⟨⟨{body := "dhm", last := 'ā', suffix := .yak},"dhmī"⟩,rfl⟩⟩
  intro q
  rw [replaceLast_iff]
  by_cases h : q.site.body = "ghr"
  ·
    simp [nasalRoot,SpecialIntensive,h,and_assoc]
    intro _ _
    rfl
  · by_cases k : q.site.body = "dhm" <;> simp [nasalRoot,SpecialIntensive,h,k,and_assoc]
    intro _ _
    rfl

def aLetter (x : Nominal) := ['a','ā'].contains x.last
def ordinaryI (s : Context) (x : Nominal) := x.suffix == s && aLetter x
def FinalI (s : Context) (q : NTest) :=
  q.site.suffix = s ∧ (q.site.last = 'a' ∨ q.site.last = 'ā') ∧
  q.out = q.site.body ++ "ī"

theorem ordinaryI_iff (s : Context) (q : NTest) :
    check (replaceLast (ordinaryI s) 'ī') q = true ↔ FinalI s q := by
  have he (b : String) : b.push 'ī' = b ++ "ī" := by
    cases b
    rfl
  simp [replaceLast_iff,ordinaryI,FinalI,aLetter,he,and_assoc]

-- coverage: 7.4.32 | exactCviI | Replace either a or ā at the end of a stem by ī before cvi.
-- reading: 7.4.32 | exactCviI | Kāśikā reading avarṇa to include long ā, with ī carried over from 31. | The stem and following affix before combination and the proposed full result within the stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactCviI : RuleExact "7.4.32" (check (replaceLast (ordinaryI .cvi) 'ī')) (FinalI .cvi) := by
  exact ⟨ordinaryI_iff .cvi,⟨⟨{body := "khaṭv", last := 'ā', suffix := .cvi},"khaṭvī"⟩,rfl⟩,
    ⟨⟨{body := "śukl", last := 'a', suffix := .cvi},"śuklā"⟩,rfl⟩⟩

-- coverage: 7.4.33 | exactKyacI | Propose ī instead of ordinary lengthening for a stem ending in a or ā before kyac.
-- reading: 7.4.33 | exactKyacI | Kāśikā avarṇa prescription before application of 34–39. | The stem and following affix before exceptions, proposed stem excluding the suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactKyacI : RuleExact "7.4.33" (check (replaceLast (ordinaryI .kyac) 'ī')) (FinalI .kyac) := by
  exact ⟨ordinaryI_iff .kyac,⟨⟨{body := "māl", last := 'ā', suffix := .kyac},"mālī"⟩,rfl⟩,
    ⟨⟨{body := "putr", last := 'a', suffix := .yak},"putrī"⟩,rfl⟩⟩


/-- A lexical prescription can change the last vowel, remove it,
extend the input or replace the whole stem. Its restriction is tested
against the actual constituent and any additional sense condition. -/
inductive Change where
  | vowel (c : Char)
  | drop
  | add (c : Char)
  | replace (text : String)

def Change.run (x : Nominal) : Change → String
  | .vowel c => x.body.push c
  | .drop => x.body
  | .add c => x.text.push c
  | .replace text => text

structure Entry where
  body : String
  last : Char
  meaning : Option Sense
  action : Change

def Entry.run (x : Nominal) (e : Entry) :=
  if x.body == e.body && x.last == e.last &&
    (e.meaning.isNone || some x.sense == e.meaning)
  then some (e.action.run x) else none

def lexemes (domain : Register → Bool) (entries : List Entry) (x : Nominal) :=
  if x.suffix == .kyac && domain x.register then entries.filterMap (Entry.run x) else []

def AppliesEntry (q : NTest) (e : Entry) :=
  q.site.body = e.body ∧ q.site.last = e.last ∧
  (e.meaning = none ∨ some q.site.sense = e.meaning) ∧
  q.out = e.action.run {q.site with body := e.body, last := e.last}

theorem entry_iff (q : NTest) (e : Entry) :
    Entry.run q.site e = some q.out ↔ AppliesEntry q e := by
  by_cases hb : q.site.body = e.body <;> by_cases hc : q.site.last = e.last <;>
    simp [Entry.run,AppliesEntry,hb,hc,and_assoc]
  cases e.action <;> simp [Change.run,Nominal.text,hb,hc] <;> exact fun _ => eq_comm

theorem lexemes_iff (q : NTest) (reg : Register → Bool) (entries : List Entry) :
    check (lexemes reg entries) q = true ↔
    q.site.suffix = .kyac ∧ reg q.site.register = true ∧
    ∃ e ∈ entries, AppliesEntry q e := by
  simp [lexemes,List.mem_ite_nil_right,check_iff,entry_iff,and_assoc]

def desires : List Entry :=
  [⟨"aśan",'a',some .hunger,.vowel 'ā'⟩, ⟨"udak",'a',some .thirst,.replace "udan"⟩,
   ⟨"dhan",'a',some .greed,.vowel 'ā'⟩]

def Desire (q : NTest) :=
  q.site.suffix = .kyac ∧
  ((q.site.body = "aśan" ∧ q.site.last = 'a' ∧ q.site.sense = .hunger ∧ q.out = "aśanā") ∨
   (q.site.body = "udak" ∧ q.site.last = 'a' ∧ q.site.sense = .thirst ∧ q.out = "udan") ∨
   (q.site.body = "dhan" ∧ q.site.last = 'a' ∧ q.site.sense = .greed ∧ q.out = "dhanā"))

def word (b : String) (c : Char) (r := Register.speech) (s := Sense.ordinaryWish) : Nominal :=
  ⟨b,c,.kyac,s,r⟩

-- coverage: 7.4.34 | exactDesire | Before kyac give aśanā for hunger, udan for thirst and dhanā for greed on their corresponding stems only.
-- reading: 7.4.34 | exactDesire | Kāśikā paired meanings and stem substitutions. The sense-neutral desire for water alone does not give udan. | Stem before kyac, suffix, contextual sense and proposed stem, independent of the later ending. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactDesire : RuleExact "7.4.34" (check (lexemes (fun _ => true) desires)) Desire := by
  refine ⟨?_,⟨⟨word "udak" 'a' .speech .thirst,"udan"⟩,rfl⟩,
    ⟨⟨word "udak" 'a' .speech .hunger,"udan"⟩,rfl⟩⟩
  intro q
  simp [lexemes_iff,desires,AppliesEntry,Change.run,Desire]
  intro _
  rfl


inductive Step where
  | lengthen | changeToI | shorten | delete
  deriving DecidableEq

def vedic (r : Register) := r != .speech

def ban (x : Nominal) :=
  if vedic x.register && ordinaryI .kyac x && x.text != "putra"
  then [Step.lengthen,.changeToI] else []

def Blocked (q : Query Nominal Step) :=
  q.site.suffix = .kyac ∧ q.site.register ≠ .speech ∧
    (q.site.last = 'a' ∨ q.site.last = 'ā') ∧
    q.site.body.push q.site.last ≠ "putra" ∧ (q.out = .lengthen ∨ q.out = .changeToI)

-- coverage: 7.4.35 | exactBan | In Vedic use before kyac, block both general lengthening and substitution of ī for a or ā, except on putra.
-- reading: 7.4.35 | exactBan | Kāśikā on the two steps negated. The exception here is putra in the sūtra itself, before the supplementary expansion to putrādi. | Usage, suffix, original spelling and proposed step to prohibit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactBan : RuleExact "7.4.35" (check ban) Blocked := by
  refine ⟨?_,⟨⟨word "mitr" 'a' .verse,.lengthen⟩,rfl⟩,⟨⟨word "putr" 'a' .verse,.changeToI⟩,rfl⟩⟩
  intro q
  simp [check_iff,ban,List.mem_ite_nil_right,vedic,ordinaryI,Blocked,aLetter,Nominal.text,
    and_assoc,and_left_comm,and_comm]

def special : List Entry :=
  [⟨"duṣṭ",'a',none,.replace "duras"⟩, ⟨"draviṇ",'a',none,.add 's'⟩,
   ⟨"vṛṣ",'a',none,.add 'ṇ'⟩, ⟨"riṣṭ",'a',none,.replace "riṣaṇ"⟩]

def Form (q : NTest) (b : String) (c : Char) (s : String) :=
  q.site.body = b ∧ q.site.last = c ∧ q.out = s

def Stipulated (q : NTest) :=
  q.site.suffix = .kyac ∧ q.site.register ≠ .speech ∧
  (Form q "duṣṭ" 'a' "duras" ∨ Form q "draviṇ" 'a' "draviṇas" ∨
   Form q "vṛṣ" 'a' "vṛṣaṇ" ∨ Form q "riṣṭ" 'a' "riṣaṇ")

-- coverage: 7.4.36 | exactStipulated | Produce the four Vedic replacements duras, draviṇas, vṛṣaṇ and riṣaṇ from the corresponding stems before kyac.
-- reading: 7.4.36 | exactStipulated | Kāśikā deriving the quoted Vedic forms by four stipulations about the base before kyac. Later inflection is outside this step. | Original stem, register, affix and proposed stem before the sound y. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactStipulated : RuleExact "7.4.36" (check (lexemes vedic special)) Stipulated := by
  refine ⟨?_,⟨⟨word "vṛṣ" 'a' .verse,"vṛṣaṇ"⟩,rfl⟩,⟨⟨word "vṛṣ" 'a' .speech,"vṛṣaṇ"⟩,rfl⟩⟩
  intro q
  simp [lexemes_iff,special,AppliesEntry,Change.run,Nominal.text,Stipulated,vedic,Form]
  intro _ _
  rfl

def vedicA : List Entry :=
  [⟨"aśv",'a',none,.vowel 'ā'⟩, ⟨"agh",'a',none,.vowel 'ā'⟩]

def HorseAndEvil (q : NTest) :=
  q.site.suffix = .kyac ∧ q.site.register ≠ .speech ∧
  (Form q "aśv" 'a' "aśvā" ∨ Form q "agh" 'a' "aghā")

-- coverage: 7.4.37 | exactHorse | Give aśvā from aśva and aghā from agha before kyac in Vedic usage.
-- reading: 7.4.37 | exactHorse | Kāśikā on the specific ā prescription despite 35. Vedic usage continues here. | Register, stem, following suffix and proposed changed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactHorse : RuleExact "7.4.37" (check (lexemes vedic vedicA)) HorseAndEvil := by
  refine ⟨?_,⟨⟨word "aśv" 'a' .verse,"aśvā"⟩,rfl⟩,⟨⟨word "agh" 'a' .verse,"aghī"⟩,rfl⟩⟩
  intro q
  simp [lexemes_iff,vedicA,AppliesEntry,Change.run,HorseAndEvil,vedic,Form]
  intro _ _
  rfl

def yajusA : List Entry :=
  [⟨"dev",'a',none,.vowel 'ā'⟩, ⟨"sumn",'a',none,.vowel 'ā'⟩]

def SpecialYajus (q : NTest) :=
  q.site.suffix = .kyac ∧ q.site.register = .yajus true ∧
  (Form q "dev" 'a' "devā" ∨ Form q "sumn" 'a' "sumnā")

-- coverage: 7.4.38 | exactYajus | Give devā and sumnā for deva and sumna before kyac specifically in Kāṭhaka Yajus.
-- reading: 7.4.38 | exactYajus | Kāśikā treating both the Yajus restriction and the Kāṭhaka specification as necessary. | Passage type and school, stem, suffix and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactYajus : RuleExact "7.4.38" (check (lexemes (· == .yajus true) yajusA)) SpecialYajus := by
  refine ⟨?_,⟨⟨word "sumn" 'a' (.yajus true),"sumnā"⟩,rfl⟩,
    ⟨⟨word "sumn" 'a' (.yajus false),"sumnā"⟩,rfl⟩⟩
  intro q
  simp [lexemes_iff,yajusA,AppliesEntry,Change.run,SpecialYajus,Form]
  intro _ _
  rfl

def verseDrop : List Entry :=
  [⟨"kav",'i',none,.drop⟩, ⟨"adhvar",'a',none,.drop⟩, ⟨"pṛtan",'ā',none,.drop⟩]

def VerseLoss (q : NTest) :=
  q.site.suffix = .kyac ∧ q.site.register = .verse ∧
  (Form q "kav" 'i' "kav" ∨ Form q "adhvar" 'a' "adhvar" ∨ Form q "pṛtan" 'ā' "pṛtan")

-- coverage: 7.4.39 | exactVerseLoss | Delete the last vowel of kavi, adhvara or pṛtanā before kyac in a ṛc.
-- reading: 7.4.39 | exactVerseLoss | Kāśikā analysis of the three bases including feminine pṛtanā. Verse denotes ṛc, not every Vedic passage. | Passage type, underlying constituent spelling, affix and proposed resulting stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactVerseLoss : RuleExact "7.4.39" (check (lexemes (· == .verse) verseDrop)) VerseLoss := by
  refine ⟨?_,⟨⟨word "pṛtan" 'ā' .verse,"pṛtan"⟩,rfl⟩,
    ⟨⟨word "adhvar" 'a' (.yajus true),"adhvar"⟩,rfl⟩⟩
  intro q
  simp [lexemes_iff,verseDrop,AppliesEntry,Change.run,VerseLoss,Form]


/-! ## Before t and bh

The root analysis distinguishes homonyms and a retained intensive
with yaṅ elided. A derivative can still carry external syllables outside
the edited radical. The three mā readings at 40, the distinction between
a vow and other uses at 41, and the yaṅ-luk contrasts at 40 and 42
follow the Nyāsa. The suffix data for ktvā and kta include the sound
sequence and k marker by construction, while every other suffix can
have any onset with or without a marker.
-/

inductive Radical where
  | dyati | syati | ma | mang | meng | stand | sha | cha
  | place | abandon | depart | give | other
  deriving DecidableEq

inductive Right where
  | kta | ktva | other (sounds : Sounds) (kit : Bool)
  deriving DecidableEq

def Right.sounds : Right → Sounds
  | .kta => ["t","a"]
  | .ktva => ["t","v","ā"]
  | .other s _ => s

def Right.k : Right → Bool
  | .other _ b => b
  | _ => true

structure TSite where
  root : Radical
  onset : String
  right : Right
  intensive : Bool := false
  vow : Bool := false
  register : Register := .speech

abbrev TTest := Query TSite String

def takit (x : TSite) := x.right.k && x.right.sounds.head? == some "t"

def Takit (x : TSite) :=
  x.right = .kta ∨ x.right = .ktva ∨ ∃ s, x.right = .other ("t" :: s) true

theorem takit_iff (x : TSite) : takit x = true ↔ Takit x := by
  cases h : x.right <;> simp [takit,Takit,h,Right.sounds,Right.k,List.head?_eq_some_iff,and_comm]

/-- In this group onset is everything to the left of the final ā
within the analyzed root. The lexical tag identifies the root
before replacement of its original e or o by ā. -/
def obligatory (x : TSite) :=
  if takit x && (match x.root with
    | .dyati => !x.intensive && x.onset == "d"
    | .syati => !x.intensive && x.onset == "s"
    | .ma | .mang | .meng => x.onset == "m"
    | .stand => x.onset == "sth"
    | _ => false)
  then [x.onset.push 'i'] else []

def Obligatory (q : TTest) := Takit q.site ∧
  ((q.site.root = .dyati ∧ q.site.intensive = false ∧ q.site.onset = "d" ∧ q.out = "di") ∨
   (q.site.root = .syati ∧ q.site.intensive = false ∧ q.site.onset = "s" ∧ q.out = "si") ∨
   ((q.site.root = .ma ∨ q.site.root = .mang ∨ q.site.root = .meng) ∧
      q.site.onset = "m" ∧ q.out = "mi") ∨
   (q.site.root = .stand ∧ q.site.onset = "sth" ∧ q.out = "sthi"))

-- coverage: 7.4.40 | exactShortI | Replace ā by short i on the six identified roots before a t-initial kit suffix, excluding yaṅ-luk for dyati and syati.
-- reading: 7.4.40 | exactShortI | Nyāsa on the two present-stem designations and on mā, māṅ and meṅ. All registers. | Lexical identity, ā-final radical, intensive history, suffix and its marker, proposed stem. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.40.htm
theorem exactShortI : RuleExact "7.4.40" (check obligatory) Obligatory := by
  refine ⟨?_,⟨⟨{root := .meng, onset := "m",right := .kta},"mi"⟩,rfl⟩,
    ⟨⟨{root := .dyati, onset := "d",right := .kta,intensive := true},"di"⟩,rfl⟩⟩
  intro q
  cases h : q.site.root <;>
    simp [check_iff,obligatory,Obligatory,h,takit_iff,List.mem_ite_nil_right,and_assoc] <;>
    intros <;> simp_all <;> try rfl

def options (x : TSite) :=
  if takit x && ((x.root == .sha && x.onset == "ś") || (x.root == .cha && x.onset == "ch"))
  then x.onset.push 'i' :: (if x.root == .sha && x.vow then [] else [x.onset.push 'ā'])
  else []

def Options (q : TTest) := Takit q.site ∧
  ((q.site.root = .sha ∧ q.site.onset = "ś" ∧ (q.out = "śi" ∨ (q.site.vow = false ∧ q.out = "śā"))) ∨
   (q.site.root = .cha ∧ q.site.onset = "ch" ∧ (q.out = "chi" ∨ q.out = "chā")))

-- coverage: 7.4.41 | exactVow | Before t-initial kit, allow i or unchanged ā in śā and chā but require i for śā in the sense of a vow.
-- reading: 7.4.41 | exactVow | Kāśikā regulated option with the Nyāsa treating the vow restriction as contextual, without requiring a word vrata in the input. | Lexical identity, ā-final radical, meaning, affix onset and marker, proposed result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.41.htm
theorem exactVow : RuleExact "7.4.41" (check options) Options := by
  refine ⟨?_,⟨⟨{root := .sha, onset := "ś",right := .kta},"śā"⟩,rfl⟩,
    ⟨⟨{root := .sha, onset := "ś",right := .kta,vow := true},"śā"⟩,rfl⟩⟩
  intro q
  cases h : q.site.root <;>
    simp [check_iff,options,Options,h,takit_iff,List.mem_ite_nil_right,List.mem_ite_nil_left,
      and_assoc] <;> intros <;> simp_all <;> try rfl

def placeHi (x : TSite) :=
  if takit x && !x.intensive && x.root == .place && x.onset == "dh"
  then ["hi"] else []

-- coverage: 7.4.42 | exactPlace | Put hi in place of dhā before any t-initial kit suffix, excluding the yaṅ-luk intensive.
-- reading: 7.4.42 | exactPlace | Nyāsa on the specific designation dadhāti and inherited t-initial kit condition before Vedic stipulations. | Root analysis, ā-final radical, intensive history, suffix sounds and marker, proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.42.htm
theorem exactPlace : RuleExact "7.4.42" (check placeHi)
    (fun q => Takit q.site ∧ q.site.intensive = false ∧ q.site.root = .place ∧
      q.site.onset = "dh" ∧ q.out = "hi") := by
  refine ⟨?_,⟨⟨{root := .place, onset := "dh",right := .ktva},"hi"⟩,rfl⟩,
    ⟨⟨{root := .place, onset := "dh",right := .other ["t","ṛ"] false},"hi"⟩,rfl⟩⟩
  intro q
  simp [check_iff,placeHi,takit_iff,List.mem_ite_nil_right,and_assoc]


def abandon (chant : Bool) (x : TSite) :=
  if !x.intensive && x.root == .abandon && x.onset == "h" && x.right == .ktva &&
      vedic x.register == chant
  then if chant then ["hi",x.onset.push 'ā'] else ["hi"] else []

def Abandon (x : TSite) :=
  x.intensive = false ∧ x.root = .abandon ∧ x.onset = "h" ∧ x.right = .ktva

private def ha (r : Radical) (v : Register) : TSite :=
  {root := r,onset := "h",right := .ktva,register := v}

-- coverage: 7.4.43 | exactAbandon | Give hi before ktvā for jahāti, leaving the other hā outside this rule and the Vedic choice to 44.
-- reading: 7.4.43 | exactAbandon | Kāśikā mandatory result in ordinary speech, distinguishing the two homonyms and following Nyāsa on excluding yaṅ-luk. | Lexical hā analysis and intensive history, suffix, register and proposed stem. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.4.43.htm
theorem exactAbandon : RuleExact "7.4.43" (check (abandon false))
    (fun q => Abandon q.site ∧ q.site.register = .speech ∧ q.out = "hi") := by
  refine ⟨?_,⟨⟨ha .abandon .speech,"hi"⟩,rfl⟩,⟨⟨ha .depart .speech,"hi"⟩,rfl⟩⟩
  intro q
  simp [check_iff,abandon,vedic,Abandon,List.mem_ite_nil_right,and_assoc]

-- coverage: 7.4.44 | exactVedicChoice | Allow both hi and unchanged hā of jahāti before ktvā in Vedic usage.
-- reading: 7.4.44 | exactVedicChoice | Kāśikā restricting the change from obligatory to optional to the ktvā environment of 43 including its exclusion of yaṅ-luk. | Lexical hā analysis and intensive history, suffix, register and proposed stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
theorem exactVedicChoice : RuleExact "7.4.44" (check (abandon true))
    (fun q => Abandon q.site ∧ q.site.register ≠ .speech ∧ (q.out = "hi" ∨ q.out = "hā")) := by
  refine ⟨?_,⟨⟨ha .abandon .verse,"hā"⟩,rfl⟩,⟨⟨ha .abandon .speech,"hā"⟩,rfl⟩⟩
  intro q
  by_cases h : q.site.onset = "h" <;>
    simp [check_iff,abandon,vedic,Abandon,List.mem_ite_nil_right,and_assoc,h]
  intro _ _ _ _
  rfl


/-- Nyāsa cites jāhātvā. Changing the register does not remove the
restriction on the root named through its present form. -/
theorem intensiveHa (r : Register) (chant : Bool) :
    abandon chant {(ha .abandon r) with intensive := true} = [] := by
  rfl

inductive Formation where
  | ktaAfter (left : String)
  | imperativeMiddleSecondSingular
  | benedictiveMiddleFirstSingular
  | other
  deriving DecidableEq

structure Citation where
  root : Radical
  register : Register
  formation : Formation

def cited (x : Citation) : List String :=
  if x.root == .place && vedic x.register then
    match x.formation with
    | .ktaAfter p => if ["su","vasu","nema"].contains p then [p ++ "dhi" ++ "ta"] else []
    | .imperativeMiddleSecondSingular => ["dhi" ++ "ṣva"]
    | .benedictiveMiddleFirstSingular => ["dhi" ++ "ṣīya"]
    | .other => []
  else []

def Cited (q : Query Citation String) :=
  q.site.root = .place ∧ q.site.register ≠ .speech ∧
  ((q.site.formation = .ktaAfter "su" ∧ q.out = "sudhita") ∨
   (q.site.formation = .ktaAfter "vasu" ∧ q.out = "vasudhita") ∨
   (q.site.formation = .ktaAfter "nema" ∧ q.out = "nemadhita") ∨
   (q.site.formation = .imperativeMiddleSecondSingular ∧ q.out = "dhiṣva") ∨
   (q.site.formation = .benedictiveMiddleFirstSingular ∧ q.out = "dhiṣīya"))

-- coverage: 7.4.45 | exactCitations | Produce the three Vedic dhita compounds, dhiṣva and dhiṣīya in their respective constructions.
-- reading: 7.4.45 | exactCitations | Kāśikā taking short i as substitution. The imperative has no reduplication. These five stipulated shapes include the following suffix. | Lexical root, register, formation with prior compound member or full finite ending analysis, proposed cited form. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.45.htm
theorem exactCitations : RuleExact "7.4.45" (check cited) Cited := by
  refine ⟨?_,⟨⟨⟨.place,.verse,.ktaAfter "vasu"⟩,"vasudhita"⟩,rfl⟩,
    ⟨⟨⟨.place,.verse,.imperativeMiddleSecondSingular⟩,"dhiṣīya"⟩,rfl⟩⟩
  intro q
  cases hf : q.site.formation with
  | ktaAfter p =>
    by_cases a : p = "su" <;> by_cases b : p = "vasu" <;> by_cases c : p = "nema" <;>
      simp_all [check_iff,cited,vedic,Cited,List.mem_ite_nil_right,and_assoc] <;> intros <;> rfl
  | _ =>
    simp [check_iff,cited,hf,vedic,Cited,List.mem_ite_nil_right,and_assoc] <;> intros <;> rfl


/-! For dā the grammatical label ghu is supplied independently of
the spelling. For example, dāp and daip can have the same current
shape without having that designation. The preverb must be attached
to this root. The special reading of 47 replaces ā by t. The initial
d has not yet changed by assimilation.
-/

inductive Boundary where
  | absent
  | otherWord (text : String)
  | preverb (text : String) (final : String)
  deriving DecidableEq

structure WithLeft where
  base : TSite
  ghu : Bool
  left : Boundary

def afterVowel : Boundary → Bool
  | .preverb _ c => ["a","ā","i","ī","u","ū","ṛ","ṝ","ḷ","e","o","ai","au"].contains c
  | _ => false

def Prefix (x : WithLeft) :=
  ∃ p c, x.left = .preverb p c ∧ c ∈ ["a","ā","i","ī","u","ū","ṛ","ṝ","ḷ","e","o","ai","au"]

def da (s : WithLeft) :=
  s.ghu && s.base.onset == "d" && takit s.base

def DaSite (x : WithLeft) :=
  x.ghu = true ∧ x.base.onset = "d" ∧ Takit x.base

theorem da_iff (s : WithLeft) : da s = true ↔ DaSite s := by
  simp [da,DaSite,takit_iff,and_assoc]

def basicDa (s : WithLeft) :=
  if da s then [s.base.onset ++ "ath"] else []

def prefixedDa (s : WithLeft) :=
  if da s && afterVowel s.left then [s.base.onset.push 't'] else []

def give (p : Boundary) (ghu := true) : WithLeft :=
  ⟨{root := .give,onset := "d",right := .kta},ghu,p⟩

-- coverage: 7.4.46 | exactDa | Propose dath for ghu dā before t-initial kit, excluding non-ghu roots of identical shape.
-- reading: 7.4.46 | exactDa | Kāśikā and Bālamanoramā interpretation with final aspirated th before assimilation. General rule before 47 and before resolution of competing 40. | Root segmented before final ā, technical designation ghu, suffix onset and k marker, proposed changed radical. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.46.htm
theorem exactDa : RuleExact "7.4.46" (check basicDa)
    (fun q => DaSite q.site ∧ q.out = "dath") := by
  refine ⟨?_,⟨⟨give .absent,"dath"⟩,rfl⟩,⟨⟨give .absent false,"dath"⟩,rfl⟩⟩
  intro q
  by_cases h : q.site.base.onset = "d" <;>
    simp [check_iff,basicDa,List.mem_ite_nil_right,da_iff,DaSite,h,and_assoc]

-- coverage: 7.4.47 | exactDaPrefix | Replace ā by t in ghu dā after its own vowel-final preverb before t-initial kit.
-- reading: 7.4.47 | exactDaPrefix | Kāśikā double reading of acaḥ targeting ā, giving dt before assimilation. The alternative whole replacement and supplementary forms are separate analyses. | Root segmented before ā, ghu status, preverb identity and final vowel, suffix class and proposed radical. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.47.htm
theorem exactDaPrefix : RuleExact "7.4.47" (check prefixedDa)
    (fun q => DaSite q.site ∧ Prefix q.site ∧ q.out = "dt") := by
  refine ⟨?_,⟨⟨give (.preverb "pr" "a"),"dt"⟩,rfl⟩,
    ⟨⟨give (.otherWord "dadhi"),"dt"⟩,rfl⟩⟩
  intro q
  have hp : afterVowel q.site.left = true ↔ Prefix q.site := by
    cases h : q.site.left <;> simp [Prefix,h,afterVowel,and_assoc]
  by_cases h : q.site.base.onset = "d" <;>
    simp [check_iff,prefixedDa,List.mem_ite_nil_right,da_iff,hp,DaSite,h,and_assoc]
  intro _ _ _
  rfl

structure Water where
  stem : Sounds
  right : Option Sounds

def changeP (x : Water) : List Sounds :=
  if x.stem == ["a","p"] && x.right.bind List.head? == some "bh"
  then [x.stem.dropLast ++ ["t"]] else []

def WaterT (q : Query Water Sounds) :=
  q.site.stem = ["a","p"] ∧ (∃ r, q.site.right = some ("bh" :: r)) ∧ q.out = ["a","t"]

-- coverage: 7.4.48 | exactWater | Replace the p of ap by t before a bh-initial suffix, producing at before subsequent voicing.
-- reading: 7.4.48 | exactWater | Kāśikā single t reading and Nyāsa separating four supplementary Vedic stems under another provision. | Stem sounds, optional following affix with full sound sequence and proposed pre-voicing result. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.48.htm
theorem exactWater : RuleExact "7.4.48" (check changeP) WaterT := by
  refine ⟨?_,⟨⟨⟨["a","p"],some ["bh","i","s"]⟩,["a","t"]⟩,rfl⟩,
    ⟨⟨⟨["a","p"],some ["s","u"]⟩,["a","t"]⟩,rfl⟩⟩
  intro q
  by_cases hs : q.site.stem = ["a","p"] <;> cases hr : q.site.right <;>
    simp [check_iff,changeP,WaterT,List.mem_ite_nil_right,hs,hr,List.head?_eq_some_iff]

end Panini.Certified.EchoVowels
