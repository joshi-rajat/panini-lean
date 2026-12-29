import Panini.RuleExact
import Panini.Certified.Reduplication

/-!
# Exceptional participles and two classes of root vocalisation

The common reference is the Kāśikā in the Puṣpā edition linked at
each theorem. We match by wording where editions differ in numbering.
Input identities denote particular grammatical entries, not ambiguous
spellings. Each prescription proposes a *local* result. A further
veto or a more specific prescription can change the surface form.

## The participial exceptions

The singular ending of the citation is immaterial. We supply the
participial stem *before* any declensional processing, in both registers.
The operation fixes a single occurrence of the base, absence of iṭ, the
root vowel, the final of mih, and parasmaipada (exceptionally for sah).
The suffix identity is prospective. This lets the exception apply to
sah without presupposing a parasmaipada decision. The separate vārttikas
on other kṛt formations are outside 12.
-/

namespace Panini.Certified.RootReplacements

open Batch.B123
open Reduplication (paired hve hu shvi shu)

inductive Affix where
  | kvasu | lit | yang | nang | lyap | other
  deriving DecidableEq

inductive Register where | vedic | ordinary
  deriving DecidableEq

inductive Voice where | parasmai | atmane
  deriving DecidableEq

inductive Source where | dashGive | sahBear | mihSprinkle | other
  deriving DecidableEq

structure Participle where
  voice : Voice
  stem : Text
  deriving DecidableEq

structure PartSite where
  register : Register
  root : Source
  following : List Affix
  result : Participle

def cite : Source → Option Block
  | .dashGive => some daash
  | .sahBear => some sah
  | .mihSprinkle => some mih
  | .other => none

def perfectPart (q : PartSite) :=
  q.following.head? == some .kvasu && (cite q.root).any fun b =>
    let surface := (kvasuBase b).text ++ [.con .v,.vow .a,.con .s]
    q.result == ⟨.parasmai,surface⟩

def PartLaw (q : PartSite) :=
  (∃ more, q.following = .kvasu :: more) ∧ q.result.voice = .parasmai ∧
  ((q.root = .dashGive ∧ q.result.stem =
    [.con .d,.vow .aa,.con .sh,.con .v,.vow .a,.con .s]) ∨
   (q.root = .sahBear ∧ q.result.stem =
    [.con .s,.vow .aa,.con .h,.con .v,.vow .a,.con .s]) ∨
   (q.root = .mihSprinkle ∧ q.result.stem =
    [.con .m,.vow .ii,.con .ddh,.con .v,.vow .a,.con .s]))

private def cloud : PartSite :=
  ⟨.ordinary,.sahBear,[.kvasu],⟨.parasmai,[.con .s,.vow .aa,.con .h,.con .v,.vow .a,.con .s]⟩⟩

-- coverage: 6.1.12 | exactParticiple | Derive the three unreduplicated aniṭ stems in vas with parasmaipada, including lengthening and the ḍh of mīḍhvas.
-- reading: 6.1.12 | exactParticiple | Kāśikā on dāś, sah and mih in both registers. Singular citation imposes no number restriction. | Lexical source, suffix chain starting at the root and proposed voice and stem before declension. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactParticiple : RuleExact "6.1.12" perfectPart PartLaw := by
  refine ⟨?_,⟨cloud,by decide⟩,⟨{cloud with result := {cloud.result with voice := .atmane}},by decide⟩⟩
  rintro ⟨reg,root,fs,p,z⟩
  have hd : (kvasuBase daash).text = [.con .d,.vow .aa,.con .sh] := rfl
  have hs : (kvasuBase sah).text = [.con .s,.vow .aa,.con .h] := rfl
  have hm : (kvasuBase mih).text = [.con .m,.vow .ii,.con .ddh] := rfl
  cases fs <;> cases root <;> simp [perfectPart,PartLaw,cite,hd,hs,hm]


/-!
## Root and copy

The lexical input distinguishes original vac from its homophone
substituted for brū and the perfect substitute vay from the motion root.
The nine yajādi extend through śvi. In the second set jyā denotes ageing,
vaś desire, vyac the entry cited as vicati and bhrasj cooking. We use
the verbal entries of the Kāśikā, with the explicit mnemonic listing
the nine in Bālamanoramā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.17.htm .

The input marks are the effective anubandhas, including kit and ṅit
conferred by rule. Attachment is to this very root. This excludes outer
affixes e.g. in vācika. The special praśna with naṅ is isolated by its
lexical formation, as in the Kāśikā on 16. Vay from 2.4.41 arises only
in the perfect and never has merely ṅit there. Its final y is barred
from vocalisation by 38. We give the stage before 39's optional v.
For adjacent glides 37 leaves the earlier one unchanged.

The executable uses root shapes, the ordinary rightmost-onset operation
and immediate contraction (6.1.108). The reference uses the individual
contracted forms, before subsequent length or consonant changes. Thus
e.g. prach has the original ch at this step.
-/

inductive Root where
  | vac | fromBru | svap | yaj | vap | vah | vas | ve | vye | hve | vad | shvi
  | grah | jya | fromVe | vyadh | vash | vyac | vrashc | prach | bhrasj
  | moveVay | other
  deriving DecidableEq

inductive Class where | first | second
  deriving DecidableEq

def veRoot : Block := ⟨[.v],.e,[]⟩
def vyeRoot : Block := ⟨[.v,.y],.e,[]⟩
def vayRoot : Block := ⟨[.v],.a,[.y]⟩

def entry : Root → Option (Class × Block)
  | .vac | .fromBru => some (.first,vac)
  | .svap => some (.first,svap)
  | .yaj => some (.first,yaj)
  | .vap => some (.first,vap)
  | .vah => some (.first,vah)
  | .vas => some (.first,vas)
  | .ve => some (.first,veRoot)
  | .vye => some (.first,vyeRoot)
  | .hve => some (.first,hve)
  | .vad => some (.first,vad)
  | .shvi => some (.first,shvi)
  | .grah => some (.second,grah)
  | .jya => some (.second,jyaa)
  | .fromVe => some (.second,vayRoot)
  | .vyadh => some (.second,vyadh)
  | .vash => some (.second,vash)
  | .vyac => some (.second,vyac)
  | .vrashc => some (.second,vrashc)
  | .prach => some (.second,prach)
  | .bhrasj => some (.second,bhrasj)
  | .moveVay | .other => none

structure Reading where
  group : Class
  full : Block
  reduced : Block
  deriving DecidableEq

def analyse (r : Root) :=
  (entry r).map fun p => Reading.mk p.1 p.2 (vocalise p.2)

def reading : Root → Option Reading
  | .vac | .fromBru => some ⟨.first,vac,⟨[],.u,[.c]⟩⟩
  | .svap => some ⟨.first,svap,⟨[.s],.u,[.p]⟩⟩
  | .yaj => some ⟨.first,yaj,⟨[],.i,[.j]⟩⟩
  | .vap => some ⟨.first,vap,⟨[],.u,[.p]⟩⟩
  | .vah => some ⟨.first,vah,⟨[],.u,[.h]⟩⟩
  | .vas => some ⟨.first,vas,⟨[],.u,[.s]⟩⟩
  | .ve => some ⟨.first,veRoot,⟨[],.u,[]⟩⟩
  | .vye => some ⟨.first,vyeRoot,⟨[.v],.i,[]⟩⟩
  | .hve => some ⟨.first,hve,⟨[.h],.u,[]⟩⟩
  | .vad => some ⟨.first,vad,⟨[],.u,[.d]⟩⟩
  | .shvi => some ⟨.first,shvi,⟨[.sh],.u,[]⟩⟩
  | .grah => some ⟨.second,grah,⟨[.g],.rv,[.h]⟩⟩
  | .jya => some ⟨.second,jyaa,⟨[.j],.i,[]⟩⟩
  | .fromVe => some ⟨.second,vayRoot,⟨[],.u,[.y]⟩⟩
  | .vyadh => some ⟨.second,vyadh,⟨[.v],.i,[.dh]⟩⟩
  | .vash => some ⟨.second,vash,⟨[],.u,[.sh]⟩⟩
  | .vyac => some ⟨.second,vyac,⟨[.v],.i,[.c]⟩⟩
  | .vrashc => some ⟨.second,vrashc,⟨[.v],.rv,[.sh,.c]⟩⟩
  | .prach => some ⟨.second,prach,⟨[.p],.rv,[.ch]⟩⟩
  | .bhrasj => some ⟨.second,bhrasj,⟨[.bh],.rv,[.s,.j]⟩⟩
  | .moveVay | .other => none

theorem forms (r : Root) : analyse r = reading r := by cases r <;> rfl

inductive Level where | direct | outer
  deriving DecidableEq

structure Environment where
  root : Root
  suffix : Affix
  it : List C
  level : Level := .direct

structure Site where
  facts : Environment
  out : Block

def attach (e : Environment) := e.level == .direct
def kit (e : Environment) := e.it.contains .k
def perfect (e : Environment) := [Affix.lit,.kvasu].contains e.suffix
def Perfect (e : Environment) := e.suffix = .lit ∨ e.suffix = .kvasu

theorem perfect_iff (e : Environment) : perfect e = true ↔ Perfect e := by
  simp [perfect,Perfect,List.contains_iff_mem]

def firstTrigger (e : Environment) := attach e && kit e

def secondTrigger (e : Environment) :=
  attach e && (kit e || e.it.contains .ng) &&
    (e.root != .fromVe || perfect e && kit e) &&
    !(e.root == .prach && e.suffix == .nang)

def applyRoot (c : Class) (test : Environment → Bool) (q : Site) :=
  test q.facts && (analyse q.facts.root).any fun r =>
    r.group == c && q.out == r.reduced

def Result (c : Class) (q : Site) :=
  ∃ r, reading q.facts.root = some r ∧ r.group = c ∧ q.out = r.reduced

theorem apply_iff (c : Class) (test : Environment → Bool) (q : Site) :
    applyRoot c test q = true ↔ test q.facts = true ∧ Result c q := by
  unfold applyRoot Result
  rw [forms]
  cases reading q.facts.root <;> simp

def FirstLaw (q : Site) :=
  q.facts.level = .direct ∧ C.k ∈ q.facts.it ∧ Result .first q

def SecondLaw (q : Site) :=
  q.facts.level = .direct ∧ (C.k ∈ q.facts.it ∨ C.ng ∈ q.facts.it) ∧
  (q.facts.root = .fromVe → Perfect q.facts ∧ C.k ∈ q.facts.it) ∧
  (q.facts.root = .prach → q.facts.suffix ≠ .nang) ∧ Result .second q


/-- These two are the affirmative root proposals. Later particular
rules such as 20 (vaś before yaṅ) and 40–44 (perfect and lyap
prohibitions) are not consequences of the marker test. The joint
perfect computation below includes the pertinent perfect overrides. -/
private def said : Site := ⟨{root := .vac,suffix := .other,it := [.k]},⟨[],.u,[.c]⟩⟩

-- coverage: 6.1.15 | exactFirst | Vocalise the two sources of vac, svap and all nine yajādi at their own kit affix, including immediate contraction.
-- reading: 6.1.15 | exactFirst | Kāśikā takes ādi only with yaj and distinguishes the direct affix from a later formation. Positive step before particular prohibitions. | Dhātupāṭha or substitute identity, attachment level, effective it markers and proposed contracted root. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFirst : RuleExact "6.1.15" (applyRoot .first firstTrigger) FirstLaw := by
  refine ⟨?_,⟨said,by decide⟩,⟨{said with facts := {said.facts with level := .outer}},by decide⟩⟩
  intro q
  simp [apply_iff,FirstLaw,firstTrigger,attach,kit,List.contains_iff_mem,and_assoc]

private def piercing : Site :=
  ⟨{root := .vyadh,suffix := .other,it := [.ng]},⟨[.v],.i,[.dh]⟩⟩

-- coverage: 6.1.16 | exactSecond | For the nine grah group entries extend contraction to both ṅit and kit, distinguishing perfect vay and excluding praśna in naṅ.
-- reading: 6.1.16 | exactSecond | Kāśikā with ca retaining kit. The perfect substitute occurs here only as kit, with y retained per 38. Before separate intensive prohibitions. | Lexical identity and substitution history, attachment level, suffix including special naṅ, effective markers and output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSecond : RuleExact "6.1.16" (applyRoot .second secondTrigger) SecondLaw := by
  refine ⟨?_,⟨piercing,by decide⟩,
    ⟨⟨{root := .prach,suffix := .nang,it := [.ng]},⟨[.p],.rv,[.ch]⟩⟩,by decide⟩⟩
  intro q
  simp [apply_iff,SecondLaw,secondTrigger,attach,kit,perfect_iff,
    List.contains_iff_mem,and_assoc]
  by_cases f : q.facts.root = .fromVe <;> by_cases b : q.facts.root = .prach <;> simp [f,b]

example : applyRoot .first firstTrigger {said with facts := {said.facts with root := .fromBru}} ∧
    ¬applyRoot .first firstTrigger {said with facts := {said.facts with it := [.ng]}} ∧
    ¬applyRoot .second secondTrigger
      ⟨{root := .moveVay,suffix := .lit,it := [.k]},⟨[],.u,[.y]⟩⟩ := by decide

/-! The copy step precedes halādiśeṣa. For an ordinary non-kit perfect,
17 changes only the abhyāsa. Where the root has already been vocalised,
copying it gives two reduced occurrences, not a further change of the
first. The perfect includes kvasu standing for liṭ. Both entries and
effective kit or ṅit status are taken at this step.

Three other prescriptions can determine the pair directly. Śvi has
the joint choice of 30, hve must change before doubling under 33 and
original veñ is protected by 40. The latter does not affect its
substitute vay. Neither 39's v nor subsequent grade is performed here.
-/

structure CopySite where
  facts : Environment
  out : Block × Block

def doubleChange (e : Environment) (r : Reading) :=
  match e.root with
  | .shvi => [paired r.full,paired r.reduced]
  | .hve => [paired r.reduced]
  | .ve => [paired r.full]
  | _ =>
    let changed := match r.group with
      | .first => firstTrigger e
      | .second => secondTrigger e
    if changed then [paired r.reduced]
    else
      let d := (double (.one r.full)).onAbhyaasa vocalise
      [(d.first,d.second)]

def copies (q : CopySite) :=
  attach q.facts && perfect q.facts &&
  (analyse q.facts.root).any (fun r => (doubleChange q.facts r).contains q.out)

def RootChanged (e : Environment) (r : Reading) :=
  C.k ∈ e.it ∨ (r.group = .second ∧ e.root ≠ .fromVe ∧ C.ng ∈ e.it)

def PairLaw (e : Environment) (r : Reading) (p : Block × Block) :=
  match e.root with
  | .shvi => p = (shvi,shvi) ∨ p = (shu,shu)
  | .hve => p = (hu,hu)
  | .ve => p = (veRoot,veRoot)
  | _ => p.1 = r.reduced ∧
      ((RootChanged e r ∧ p.2 = r.reduced) ∨ (¬RootChanged e r ∧ p.2 = r.full))

def CopyLaw (q : CopySite) :=
  q.facts.level = .direct ∧ Perfect q.facts ∧
  ∃ r, reading q.facts.root = some r ∧ PairLaw q.facts r q.out

theorem pairs_aux (e : Environment) (r : Reading) (p : Block × Block)
    (h : reading e.root = some r) (d : e.level = .direct) (l : Perfect e) :
    (doubleChange e r).contains p = true ↔ PairLaw e r p := by
  have noN : e.suffix ≠ .nang := by rcases l with f|f <;> simp [f]
  have hv : perfect e = true := (perfect_iff e).mpr l
  have pair (z : Block) : paired z = (z,z) := rfl
  have copy (z : Block) :
      (((double (.one z)).onAbhyaasa vocalise).first,
       ((double (.one z)).onAbhyaasa vocalise).second) = (vocalise z,z) := rfl
  have u : vocalise r.full = r.reduced := by
    rw [← forms,analyse] at h
    simp at h
    obtain ⟨_,_,_,rfl⟩ := h
    rfl
  obtain ⟨x,y⟩ := p
  cases f : e.root <;> simp [f,reading] at h
  all_goals subst r
  all_goals simp only [doubleChange,PairLaw,f,pair,copy,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,firstTrigger,secondTrigger,attach,kit,Bool.and_eq_true,Bool.or_eq_true,
    List.contains_iff_mem,hv,noN,d,RootChanged]
  all_goals simp [veRoot,shvi,shu,hu]
  all_goals split <;> simp_all [and_assoc]
  all_goals by_cases k : C.k ∈ e.it <;> simp_all


private def uvaca : CopySite := ⟨{root := .vac,suffix := .lit,it := []},(⟨[],.u,[.c]⟩,vac)⟩

-- coverage: 6.1.17 | exactCopies | Compute the two occurrences for the perfect of both groups, separating independent abhyāsa vocalisation from prior change of the root.
-- reading: 6.1.17 | exactCopies | Kāśikā before halādiśeṣa with effective markers, including the prior joint treatments of śvi and hve and the original veñ veto. Before 39. | Entry after root substitution, direct liṭ or kvasu, effective it letters and proposed pair before grading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCopies : RuleExact "6.1.17" copies CopyLaw := by
  refine ⟨?_,⟨uvaca,by decide⟩,⟨{uvaca with facts := {uvaca.facts with it := [.k]}},by decide⟩⟩
  intro q
  simp only [copies,CopyLaw,attach,Bool.and_eq_true,beq_iff_eq,perfect_iff,forms,and_assoc]
  refine and_congr_right fun d => and_congr_right fun l => ?_
  cases h : reading q.facts.root with
  | none => simp
  | some r => simpa using pairs_aux q.facts r q.out h d l

example : copies ⟨{root := .shvi,suffix := .lit,it := []},(shvi,shvi)⟩ ∧
    copies ⟨{root := .shvi,suffix := .lit,it := []},(shu,shu)⟩ ∧
    ¬copies ⟨{root := .shvi,suffix := .lit,it := []},(shu,shvi)⟩ ∧
    copies ⟨{root := .hve,suffix := .lit,it := []},(hu,hu)⟩ ∧
    copies ⟨{root := .ve,suffix := .lit,it := [.k]},(veRoot,veRoot)⟩ ∧
    copies ⟨{root := .fromVe,suffix := .lit,it := []},(⟨[],.u,[.y]⟩,vayRoot)⟩ := by decide



/-!
## The Vedic clause and the fixed irregularities

35 inherits bahulam. The Vedic evidence concerns usage in particular
occurrences. The Kāśikā's perfect in us differs from nicāyya with
lyap. The Nyāsa adds cikīvān with kvasu as evidence for long ī and
explains the glide before us by 6.4.82. The printed numbers on the
Sanskrit Documents page differ. We use the lemma after the Vedic
heading, not the separate yaṅ prescription of 6.1.21.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.35.htm
* https://sanskritvidya.com/panini/6/1/35
* https://rigveda.sanatana.in/describe/rikMandala/001.164.038

The input is a register, an identified occurrence and an independent
collection of analysed citations. Each record supplies an entire word
in sounds and its two flanks, with the site located by the morphological
analysis. The record contains no replacement label. We calculate the
proposed replacement from the lexical entry and test both candidates
against the same evidence.

As for other lexical evidence, the caller must supply reliable analyses.
The general comparison is at a morphologically segmented reading of the
word, before further changes to the focused root. The flanks can show
independent changes to the copy, prefix and ending. For liṭ in us we
also read the attested word directly with the Nyāsa's yaṇ, representing
final visarga by its underlying s. In particular we do not store a kī
stem in the record for cikyuḥ. Neither continuation is caller-defined.
The two readings always differ at least in the initial consonant at the
aligned position.

Records are keyed by citation and grammatical context. The corpus may
include any number of occurrences and analyses. A transcript without a
disambiguating analysis is insufficient. If competing analyses at one
occurrence support both candidates, neither is selected. Coverage of
the evidence assumes all relevant analyses have been supplied together.
An empty result reports no determinate evidence here. It does not
establish a prohibition. Different occurrences can support opposite
outcomes. The examples below do not form a closed list of verbal uses.
-/

def cay : Block := ⟨[.c],.aa,[.y]⟩
def ki : Block := ⟨[.k],.ii,[]⟩

/-- The occurrence identifies the passage, the one-based token position and
the grammatical entry. The description distinguishes forms inside a
suffix class, including the particular affix when classed as other. -/
structure Occurrence where
  passage : String
  token : Nat
  entryName : String
  preverbs : List String
  suffix : Affix
  description : String
  deriving DecidableEq

/-- The two comparison stages are available independently of whether
the root actually undergoes any change. In particular, before us the
same affix environment can be tested with either candidate. -/
inductive StageOfWord where
  | segmented | perfectUs
  deriving DecidableEq

structure Record where
  register : Register
  atWord : Occurrence
  stage : StageOfWord
  left : Text
  right : Text
  word : Text

structure Variation where
  register : Register
  atWord : Occurrence
  stem : Block
  evidence : List Record
  proposal : Block

def us : Text := [.vow .u,.con .s]

def usable (r : Record) : Bool :=
  match r.stage with
  | .segmented => true
  | .perfectUs => r.atWord.suffix == .lit && r.atWord.description == "us" &&
      r.right == us && !(nuclei r.left).isEmpty

def Usable (r : Record) :=
  r.stage = .segmented ∨ (r.stage = .perfectUs ∧
    r.atWord.suffix = .lit ∧ r.atWord.description = "us" ∧
    r.right = [.vow .u,.con .s] ∧ nuclei r.left ≠ [])

theorem usable_iff (r : Record) : usable r = true ↔ Usable r := by
  cases h : r.stage <;> simp [usable,Usable,h,us,and_assoc]

def citation (r : Record) (b : Block) : Text :=
  let body := if r.stage == .perfectUs && b.vowel == .ii && b.coda.isEmpty then
      consonants b.onset ++ [.con .y]
    else b.text
  r.left ++ body ++ r.right

/-- No analysis here erases the difference. In particular a shared
surface y cannot by itself be a diagnostic for either reading. -/
theorem distinguish (r : Record) : citation r ki ≠ citation r cay := by
  cases h : r.stage <;>
    simp [citation,h,ki,cay,Block.text,consonants,List.append_assoc]

def found (q : Variation) (b : Block) :=
  q.evidence.any fun r =>
    r.register == q.register && r.atWord == q.atWord && usable r && citation r b == r.word

/-- Sound patterns in the independent records. Both use the *whole*
word and the same alignment, down to the beginning of the ending. -/
def HasReading (q : Variation) (middle : StageOfWord → Text) :=
  ∃ r ∈ q.evidence, r.register = q.register ∧ r.atWord = q.atWord ∧ Usable r ∧
    r.word = r.left ++ (middle r.stage ++ r.right)

def Substituted (q : Variation) := HasReading q fun stage =>
  match stage with
  | .perfectUs => [.con .k,.con .y]
  | .segmented => [.con .k,.vow .ii]

def Retained (q : Variation) :=
  HasReading q fun _ => [.con .c,.vow .aa,.con .y]

theorem found_ki (q : Variation) : found q ki = true ↔ Substituted q := by
  simp only [found,List.any_eq_true,Substituted,HasReading]
  apply exists_congr
  intro r
  cases h : r.stage <;> simp [citation,h,usable_iff,ki,Block.text,consonants,
    List.append_assoc,and_assoc,eq_comm (b := r.word)]

theorem found_cay (q : Variation) : found q cay = true ↔ Retained q := by
  simp only [found,List.any_eq_true,Retained,HasReading]
  apply exists_congr
  intro r
  simp [citation,usable_iff,cay,Block.text,consonants,
    List.append_assoc,and_assoc,eq_comm (b := r.word)]

def domain (q : Variation) :=
  q.register == .vedic && q.atWord.entryName == "cāy" &&
    q.stem == cay && q.atWord.suffix != .yang

def Domain (q : Variation) :=
  q.register = .vedic ∧ q.atWord.entryName = "cāy" ∧
    q.stem = cay ∧ q.atWord.suffix ≠ .yang

theorem domain_iff (q : Variation) : domain q = true ↔ Domain q := by
  simp [domain,Domain,and_assoc]

def compatible (q : Variation) : List Block :=
  if domain q then
    let substitute : Block := ⟨[.k],lengthen .i,[]⟩
    let updated := found q substitute
    let original := found q q.stem
    if updated == original then []
    else if updated then [substitute] else [q.stem]
  else []

def variableKi (q : Variation) := (compatible q).contains q.proposal

def VariableSpec (q : Variation) :=
  Domain q ∧
    ((Substituted q ∧ ¬ Retained q ∧ q.proposal = ki) ∨
     (Retained q ∧ ¬ Substituted q ∧ q.proposal = cay))

/-- The commentary records name forms of cāy by their analysis,
using the occurrence of cikyuḥ in the final half of ṚV 1.164.38
and the separate kvasu and lyap citations of the Nyāsa. -/
def verse : Record :=
  ⟨.vedic,⟨"ṚV 1.164.38, second half",7,"cāy",["ni"],.lit,"us"⟩,
   .perfectUs,[.con .c,.vow .i],[.vow .u,.con .s],
   [.con .c,.vow .i,.con .k,.con .y,.vow .u,.con .s]⟩

def participle : Record :=
  ⟨.vedic,⟨"Nyāsa on 6.1.35, kvasu citation",1,"cāy",[],.kvasu,"nom. sg. m."⟩,
   .segmented,[.con .c,.vow .i],[.con .v,.vow .aa,.con .n],
   [.con .c,.vow .i,.con .k,.vow .ii,.con .v,.vow .aa,.con .n]⟩

def absolutive : Record :=
  ⟨.vedic,⟨"Kāśikā on 6.1.35, lyap citation",1,"cāy",["ni"],.lyap,"lyap"⟩,
   .segmented,[.con .n,.vow .i],[.con .y,.vow .a],
   [.con .n,.vow .i,.con .c,.vow .aa,.con .y,.con .y,.vow .a]⟩

def corpus : List Record := [verse,participle,absolutive]
private def perfectUs : Variation := ⟨.vedic,verse.atWord,cay,corpus,ki⟩
private def participleKi : Variation := ⟨.vedic,participle.atWord,cay,corpus,ki⟩
private def retained : Variation := ⟨.vedic,absolutive.atWord,cay,corpus,cay⟩

-- coverage: 6.1.35 | exactVariation | Authorize kī or retention of cāy when the complete aligned Vedic citation supports that reading alone, accounting for yaṇ in the perfect in us.
-- reading: 6.1.35 | exactVariation | Kāśikā and Nyāsa on bahulam, long ī in kvasu and retention with lyap. Select only positively distinguished usage at this occurrence, outside 6.1.21. | Verbal source and suffix context, occurrence identity and complete independently analysed word records at the comparison stage. Absence or conflicting evidence is inconclusive. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.35.htm
theorem exactVariation : RuleExact "6.1.35" variableKi VariableSpec := by
  refine ⟨?_,⟨perfectUs,by decide⟩,⟨{retained with proposal := ki},by decide⟩⟩
  intro q
  simp only [variableKi,compatible,VariableSpec,← found_ki,← found_cay]
  by_cases hd : domain q = true
  · have hh := (domain_iff q).mp hd
    have he : (⟨[.k],lengthen .i,[]⟩ : Block) = ki := rfl
    rw [if_pos hd]
    cases hu : found q ki <;> cases hv : found q cay <;>
      simp [hh,hh.2.2.1,he,hu,hv]
  · simp [hd,← domain_iff]

theorem citations : compatible perfectUs = [ki] ∧
    compatible participleKi = [ki] ∧ compatible retained = [cay] ∧
    compatible {perfectUs with register := .ordinary} = [] := by decide

/-- Nothing in the evidence search depends on the proposed answer. -/
theorem independent (q : Variation) (b : Block) :
    compatible {q with proposal := b} = compatible q := rfl

/-- Even distinct analyses that happen to support opposite readings at
one occurrence cannot be used to authorize a free choice. This includes
the case in which neutralization was resolved in two different ways. -/
theorem inconclusive (q : Variation) :
    compatible q = [] ↔ ¬Domain q ∨ (Substituted q ↔ Retained q) := by
  simp only [compatible,← found_ki,← found_cay]
  by_cases hd : domain q = true
  · have hh := (domain_iff q).mp hd
    have he : (⟨[.k],lengthen .i,[]⟩ : Block) = ki := rfl
    rw [if_pos hd]
    cases hu : found q ki <;> cases hv : found q cay <;>
      simp [hh,hh.2.2.1,he,hu,hv]
  · simp [hd,← domain_iff]

theorem noAmbiguousLicense (q : Variation)
    (changed : Substituted q) (original : Retained q) (b : Block) :
    variableKi {q with proposal := b} = false := by
  have h := (inconclusive q).mpr (.inr ⟨fun _ => original,fun _ => changed⟩)
  simp [variableKi,independent,h]

theorem atMostOne (q : Variation) : (compatible q).length ≤ 1 := by
  unfold compatible
  split
  · dsimp only
    split
    · decide
    · split <;> exact Nat.le_refl 1
  · decide

theorem unknown (q : Variation) : compatible {q with evidence := []} = [] := by
  simp [compatible,found]

/-- Controls with the same sounds but wrong occurrence, register
or morphological analysis, and with no diagnostic in the word. -/
theorem controls :
    variableKi retained = true ∧
    variableKi {perfectUs with proposal := cay} = false ∧
    variableKi {participleKi with proposal := ⟨[.k],.i,[]⟩} = false ∧
    compatible {perfectUs with atWord := {verse.atWord with token := 5}} = [] ∧
    compatible {perfectUs with evidence := [{verse with register := .ordinary}]} = [] ∧
    compatible {perfectUs with evidence :=
      [{verse with atWord := {verse.atWord with suffix := .lyap}}]} = [] ∧
    compatible {perfectUs with evidence := [{verse with word := [.con .c,.vow .i]}]} = [] ∧
    compatible {perfectUs with evidence := [{verse with stage := .segmented}]} = [] ∧
    compatible {perfectUs with stem := ki} = [] := by decide

/-!
For 36 we take the first explanation of spardh, with reduplication
rather than a required apa. For śrīñ in cooking we take specifically
the reported **distributional interpretation** of the two stems:
śrā for plural Soma, śri elsewhere. The discussion of an additional
singular śrā at ṚV 10.179.1 broadens this interpretation. We make
no claim about all Vedic usage. The special rule with āṅ gives śīr
before kvip and niṣṭhā, with retention of t in the latter.

The outputs are local. The first four corrections are given through
their specified verbal ending (prior to external treatment of final s).
For tyaj the prescription is on the copy in liṭ and applies before
any independently graded remainder, so tityāja is not hard-coded.
For śrī the output is the stem up to the end of niṣṭhā or kvip, before
case endings. The masculine plural of the quotation is not imposed
on āśīrta. Pinned t doubling may be applied later.
-/

inductive VRoot where | spardh | arc | arh | cyu | tyaj | shriCook | other
  deriving DecidableEq

inductive Slot where
  | imperfectAtham | perfectUs | perfectSe | perfectRest | kvip | kta | ktavatu | other
  deriving DecidableEq

structure VedicSite where
  root : VRoot
  slot : Slot
  register : Register := .vedic
  nearest : Option String := none
  soma : Bool := false
  number : Fin 3 := 0
  remainder : String := ""
  out : String

def shriForms (q : VedicSite) : Option String :=
  let pref := q.nearest == some "āṅ"
  let base := if pref then "āśīr" else if q.soma && q.number == 2 then "śrā" else "śri"
  match q.slot with
  | .kvip => if pref then some base else none
  | .kta => some (base ++ "ta")
  | .ktavatu => some (base ++ "tavat")
  | _ => none

def prescribed (q : VedicSite) : Option String :=
  match q.root,q.slot with
  | .spardh,.imperfectAtham => some ("a" ++ "pa" ++ "spṛdh" ++ "ethām")
  | .arc,.perfectUs => some ("ān" ++ "ṛc" ++ "us")
  | .arh,.perfectUs => some ("ān" ++ "ṛh" ++ "us")
  | .cyu,.perfectSe => some ("ci" ++ "cyu" ++ "ṣe")
  | .tyaj,.perfectUs | .tyaj,.perfectSe | .tyaj,.perfectRest => some ("ti" ++ q.remainder)
  | .shriCook,_ => shriForms q
  | _,_ => none

def irregular (q : VedicSite) :=
  q.register == .vedic && prescribed q == some q.out

def Participles (q : VedicSite) (kta ktavatu : String) :=
  (q.slot = .kta ∧ q.out = kta) ∨ (q.slot = .ktavatu ∧ q.out = ktavatu)

def CookingLaw (q : VedicSite) :=
  (q.nearest = some "āṅ" ∧ ((q.slot = .kvip ∧ q.out = "āśīr") ∨
    Participles q "āśīrta" "āśīrtavat")) ∨
  (q.nearest ≠ some "āṅ" ∧
    (((q.soma = true ∧ q.number = 2) ∧ Participles q "śrāta" "śrātavat") ∨
     (¬(q.soma = true ∧ q.number = 2) ∧ Participles q "śrita" "śritavat")))

def IrregularLaw (q : VedicSite) :=
  q.register = .vedic ∧
   ((q.root = .spardh ∧ q.slot = .imperfectAtham ∧ q.out = "apaspṛdhethām") ∨
    (q.root = .arc ∧ q.slot = .perfectUs ∧ q.out = "ānṛcus") ∨
    (q.root = .arh ∧ q.slot = .perfectUs ∧ q.out = "ānṛhus") ∨
    (q.root = .cyu ∧ q.slot = .perfectSe ∧ q.out = "cicyuṣe") ∨
    (q.root = .tyaj ∧ (q.slot = .perfectUs ∨ q.slot = .perfectSe ∨ q.slot = .perfectRest) ∧
      q.out = "ti" ++ q.remainder) ∨
    (q.root = .shriCook ∧ CookingLaw q))

theorem shri_iff (q : VedicSite) : shriForms q = some q.out ↔ CookingLaw q := by
  by_cases a : q.nearest = some "āṅ" <;>
    by_cases b : q.soma = true ∧ q.number = 2 <;> cases h : q.slot <;>
      simp [shriForms,CookingLaw,Participles,a,b,h,eq_comm (b := q.out)]

private def abandoned : VedicSite :=
  {root := .tyaj,slot := .perfectRest,remainder := "tyāja",out := "tityāja"}

-- coverage: 6.1.36 | exactIrregular | Compute the nine Vedic irregularities from the lexical, inflectional, prefix and referential conditions on each operation.
-- reading: 6.1.36 | exactIrregular | Kāśikā first derivation of apaspṛdhethām and the reported śrā for plural Soma, śri elsewhere interpretation, before the additional singular usage. | Register, root and immediate slot, nearest preverb, Soma and grammatical number, independently formed remainder for tyaj, proposed local output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactIrregular : RuleExact "6.1.36" irregular IrregularLaw := by
  refine ⟨?_,⟨abandoned,by decide⟩,⟨{abandoned with register := .ordinary},by decide⟩⟩
  intro q
  cases h : q.root
  all_goals first
    | solve | simp [irregular,IrregularLaw,prescribed,h,shri_iff]
    | cases k : q.slot <;> simp [irregular,IrregularLaw,prescribed,h,k,eq_comm (b := q.out)]

example : irregular {root := .shriCook,slot := .kta,soma := true,number := 2,out := "śrāta"} ∧
    irregular {root := .shriCook,slot := .kta,soma := true,out := "śrita"} ∧
    irregular {root := .shriCook,slot := .kta,nearest := some "āṅ",out := "āśīrta"} := by decide

end Panini.Certified.RootReplacements
