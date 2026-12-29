import Panini.RuleExact
import Panini.Certified.EndingChanges

/-!
# Vedic use of alternatives in 7.1

In bahulam a particular construction can exhibit both branches, only
one, or no observed result. We test for positive evidence of a use.
Failure to find a reading in a supplied corpus is not a ban. Outside
the Vedic register these rules issue no instructions. The underlying
rules of the ordinary grammar are independently available.

The evidence is a collection of complete words with independent
morphological analyses of their construction. The analysis key must
distinguish lexical identities and the relevant source environment
(e.g. tense, person and number in a finite verb). It must not contain
the variable realization under investigation. Sounds are SLP1 with
accent abstracted away, in isolation before external sandhi. Internal
junctions are normalized to their grammatical boundaries. We also
recognize the specific fused forms described below. The completeness
claim is relative to this evidence and upstream analysis. This file
does not attempt a census of Vedic texts.
-/
namespace Panini.Certified.EndingUsage
open EndingChanges
open Batch.B161 (Sup)
abbrev Text := List Char
abbrev w := String.toList

/-- Flanks are material in the cited word outside the piece under test. -/
structure Archive where
  analysis : String
  left : Text
  right : Text
  tokens : List (String × Text)

def found (e : Archive) (b : Text) :=
  e.tokens.contains (e.analysis,e.left ++ b ++ e.right)

def Seen (e : Archive) (b : Text) :=
  ∃ r ∈ e.tokens, r.1 = e.analysis ∧ r.2 = e.left ++ (b ++ e.right)

theorem found_iff (e : Archive) (b : Text) : found e b = true ↔ Seen e b := by
  simp only [found,Seen,List.contains_iff,List.append_assoc]
  constructor
  · exact fun h => ⟨_,h,rfl,rfl⟩
  · rintro ⟨⟨i,t⟩,h,rfl,rfl⟩
    exact h

/-! ## 7.1.8

The ordinary site is an actual at substitute of jh, including the
remaining ending. We validate the preceding 7.1.4 or 7.1.5 step.
For a middle ending we recognize the attested loss of t and fusion of
the two short a's alongside a fully segmented citation, following the
[Nyāsa on 7.1.41](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.41.htm).
The output here still precedes that loss.

The Kāśikā's anyatrāpi extends ruṭ outside that site. A separate
constructor supplies a different live affix with its own full sounds,
never a failed jh analysis. For dṛś plus aṅ in particular we take the
ungraded root as specified in the vṛtti and form dṛś-ra. The remaining
verbal inflection in adṛśram belongs to the surrounding analysis, as in
[Sāyaṇa on Ṛgveda 1.50.3](https://indike.org/pramana/in.veda.samhita.rg%21sayana.1.50).
We do not license general absence of guṇa for other verbs.
-/

inductive RutInput where
  | fromJh (q : Jh)
  | drsAn (prior : Text)
  | otherAffix (host affix : Text)
  | notAffix

structure RutQuery where
  vedic : Bool
  site : RutInput
  usage : Archive
  result : Text

def inMiddle (e : Archive) (j : Jh) (r : Text) :=
  found e (j.host ++ r ++ j.output) ||
    (j.domain == .middle && (j.after == ['a'] && found e (j.host ++ r ++ ['a'])))

def rutResults (e : Archive) : RutInput → List Text
  | .fromJh j =>
    if doubleRun j || middleRun j then
      ([[],['r']].filter (inMiddle e j)).map fun r => j.host ++ r ++ j.output
    else []
  | .drsAn prior =>
    let form := prior ++ w "dfSra"
    if found e form then [form] else []
  | .otherAffix host aff =>
    let form := host ++ 'r' :: aff
    if !aff.isEmpty && found e form then [form] else []
  | .notAffix => []

def rutRun (x : RutQuery) :=
  x.vedic && (rutResults x.usage x.site).contains x.result

def JhReading (x : RutQuery) (j : Jh) (onset : Text) :=
  x.result = j.host ++ onset ++ ['a','t'] ++ j.after ∧
  (Seen x.usage x.result ∨
   (j.domain = .middle ∧ j.after = ['a'] ∧ Seen x.usage (j.host ++ onset ++ ['a'])))

def Rut (x : RutQuery) :=
  x.vedic = true ∧
    match x.site with
    | .fromJh j =>
      (DoubleAt j ∨ MiddleAt j) ∧ (JhReading x j [] ∨ JhReading x j ['r'])
    | .drsAn prior => x.result = prior ++ ['d','f','S','r','a'] ∧ Seen x.usage x.result
    | .otherAffix host aff => aff ≠ [] ∧ x.result = host ++ ['r'] ++ aff ∧ Seen x.usage x.result
    | .notAffix => False

private def milk : Jh :=
  {domain := .middle,host := w "aduh",after := ['a'],output := w "ata"}

def imperfect : RutQuery :=
  ⟨true,.fromJh milk,⟨"duh.laN.3pl.middle",[],[],
    [("duh.laN.3pl.middle",w "aduhra"),("duh.laN.3pl.middle",w "aduhata")]⟩,w "aduhrata"⟩

-- coverage: 7.1.8 | exactRut | Compute attested Vedic ruṭ and non-insertion at substituted at, also ruṭ in other attested positions including ungraded dṛś with aṅ.
-- reading: 7.1.8 | exactRut | Kāśikā on both duh forms and anyatrāpi, with the exceptional suspension of 7.4.16 in adṛśram | Register, preceding jh step or other independently identified affix, corpus words keyed to the construction and proposed full local result | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.8.htm
theorem exactRut : RuleExact "7.1.8" rutRun Rut := by
  refine ⟨?_,⟨imperfect,by decide⟩,⟨{imperfect with result := w "aduhra"},by decide⟩⟩
  intro x
  cases h : x.site with
  | notAffix => simp [rutRun,Rut,h,rutResults]
  | drsAn p =>
    by_cases he : x.result = p ++ ['d','f','S','r','a'] <;>
      simp [rutRun,Rut,h,rutResults,List.mem_ite_nil_right,found_iff,he,w,String.toList,and_comm]
  | otherAffix host aff =>
    by_cases he : x.result = host ++ 'r' :: aff <;>
      simp [rutRun,Rut,h,rutResults,List.mem_ite_nil_right,found_iff,he,and_comm,and_assoc,and_left_comm]
  | fromJh j =>
    by_cases hz : DoubleAt j ∨ MiddleAt j
    · have hj : j.output = 'a' :: 't' :: j.after := hz.elim (·.2.2) (·.2.2)
      simp only [rutRun,Rut,h,rutResults,Bool.and_eq_true,List.contains_iff,
        Bool.or_eq_true,exactDouble.iff_spec,exactMiddle.iff_spec,hz,if_true,true_and,
        List.mem_map,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false]
      simp only [JhReading,inMiddle,Bool.or_eq_true,Bool.and_eq_true,found_iff,
        beq_iff_eq,hj,List.append_assoc,List.cons_append,List.nil_append]
      constructor
      · rintro ⟨hv,r,⟨hr,hc⟩,he⟩
        refine ⟨hv,?_⟩
        rcases hr with rfl|rfl
        · left; rw [← he]; exact ⟨rfl,hc⟩
        · right; rw [← he]; exact ⟨rfl,hc⟩
      · rintro ⟨hv,hc⟩
        refine ⟨hv,?_⟩
        rcases hc with ⟨he,hc⟩|⟨he,hc⟩ <;> rw [he] at hc
        · exact ⟨[],⟨Or.inl rfl,hc⟩,he.symm⟩
        · exact ⟨['r'],⟨Or.inr rfl,hc⟩,he.symm⟩
    · simp [rutRun,Rut,h,rutResults,exactDouble.iff_spec,exactMiddle.iff_spec,hz]


example :
    let seer : RutQuery :=
      ⟨true,.drsAn ['a'],⟨"dfS.luN.aN",[],['m'],[("dfS.luN.aN",w "adfSram")]⟩,w "adfSra"⟩
    rutRun {imperfect with result := w "aduhata"} ∧
    ¬rutRun {imperfect with site := .fromJh {milk with focus := 'j'}} ∧
    ¬rutRun {imperfect with usage := {imperfect.usage with tokens := []}} ∧
    rutRun seer ∧ ¬rutRun {seer with result := w "adarSra"} ∧
    ¬rutRun {seer with vedic := false} := by decide

/-! ## 7.1.10

The Vedic distribution of bhis and ais is resolved from usage, not
guessed from the final vowel. Keep the separate restriction of 11 on
unmodified idam and adas. Precision here concerns the reading with
positive evidence, not default licensing by 9 or the ordinary sup
paradigm. Besides normalized concatenations the recognizer handles
e before surviving bhis, a coalescing with ai and long ī gliding
before ai. The local affix output is still pre-junction.
-/

structure Instrument where
  vedic : Bool
  site : Instrumental
  usage : Archive

def combine (c : Char) (s : Text) :=
  (s.getLast? == some c)

def useAis (e : Archive) (s : Text) :=
  found e (s ++ ['E','s']) ||
    (combine 'a' s && found e (s.dropLast ++ ['E','s'])) ||
    (combine 'I' s && found e (s.dropLast ++ ['y','E','s']))

def useBhis (e : Archive) (s : Text) :=
  found e (s ++ ['B','i','s']) ||
    (combine 'a' s && found e (s.dropLast ++ ['e','B','i','s']))

def instrumental (x : Instrument) :=
  let q := x.site
  x.vedic && q.ending == .bhis &&
    ((if !(kind q).blocksAis && useAis x.usage q.stem then [['E','s']] else []) ++
     (if useBhis x.usage q.stem then [['B','i','s']] else [])).contains q.output

def AisUse (e : Archive) (s : Text) :=
  Seen e (s ++ ['E','s']) ∨
    (∃ l, s = l ++ ['a'] ∧ Seen e (l ++ ['E','s'])) ∨
    (∃ l, s = l ++ ['I'] ∧ Seen e (l ++ ['y','E','s']))

def Retained (e : Archive) (s : Text) :=
  Seen e (s ++ ['B','i','s']) ∨
    ∃ l, s = l ++ ['a'] ∧ Seen e (l ++ ['e','B','i','s'])

def InstrumentSpec (x : Instrument) :=
  let q := x.site
  x.vedic = true ∧ q.ending = .bhis ∧
    ((¬Plain q ∧ AisUse x.usage q.stem ∧ q.output = ['E','s']) ∨
     (Retained x.usage q.stem ∧ q.output = ['B','i','s']))

theorem flank (e : Archive) (s tail : Text) (c : Char) :
    (combine c s = true ∧ Seen e (s.dropLast ++ tail)) ↔
      ∃ l, s = l ++ [c] ∧ Seen e (l ++ tail) := by
  simp only [combine,beq_iff_eq,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨⟨l,rfl⟩,he⟩
    exact ⟨l,rfl,by simpa using he⟩
  · rintro ⟨l,rfl,he⟩
    exact ⟨⟨l,rfl⟩,by simpa using he⟩

def river : Instrument :=
  ⟨true,⟨w "nadI",.bhis,none,[],w "Es"⟩,⟨"nadI.ins.pl",[],[],[("nadI.ins.pl",w "nadyEs")]⟩⟩

-- coverage: 7.1.10 | exactInstrument | Resolve Vedic ais and retained bhis by usage, including non-a extension and short-a retention, respecting plain idam and adas.
-- reading: 7.1.10 | exactInstrument | Kāśikā on nadyaiḥ versus devebhiḥ and sarvebhiḥ, together with the following prohibition | Register, current stem, deictic history, live ending, proposed affix and corpus evidence in the same instrumental plural use | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.10.htm
theorem exactInstrument : RuleExact "7.1.10" instrumental InstrumentSpec := by
  refine ⟨?_,⟨river,by decide⟩,⟨{river with vedic := false},by decide⟩⟩
  intro x
  have hb : (kind x.site).blocksAis = true ↔ Plain x.site := by
    unfold Plain
    rw [← List.contains_iff_mem]
    rcases h : x.site.deictic with _|(_|_) <;>
      cases hi : x.site.inserts.contains 'k' <;> simp only [kind,h,hi] <;> decide
  simp only [instrumental,InstrumentSpec,List.contains_iff,List.mem_append,
    List.mem_ite_nil_right,List.mem_singleton,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,hb,beq_iff_eq,useAis,useBhis,Bool.or_eq_true,found_iff,
    AisUse,Retained,flank,and_assoc,or_assoc]

example :
    let god : Instrument := ⟨true,⟨w "deva",.bhis,none,[],w "Bis"⟩,
      ⟨"deva.ins.pl",[],[],[("deva.ins.pl",w "deveBis")]⟩⟩
    let all : Instrument := ⟨true,⟨w "sarva",.bhis,none,[],w "Bis"⟩,
      ⟨"sarva.ins.pl",[],[],[("sarva.ins.pl",w "sarveBis")]⟩⟩
    instrumental god ∧ instrumental all ∧
    ¬ instrumental {god with site := {god.site with output := w "Es"}} ∧
    ¬ instrumental {river with site := {river.site with ending := .jas}} ∧
    ¬ instrumental {river with usage := {river.usage with analysis := "nadI.dat.sg"}} := by decide


/-! ## 7.1.103

The focus is the final ṝ of the verbal aṅga at the same stage as
7.1.102. We require that no prior guṇa or vṛddhi intervention
preempt the operation. The u substitute comes with r (1.1.51).
The distribution can cross the ordinary labial boundary in both
directions. A suspension of the labial instruction leaves ṝ at this
step. It does not by itself prescribe ir. In particular the Nyāsa's
ki/kin derivations of papritamam and vavritamam exhibit the glide r
before i. For this test the archive can include the independently
analyzed copy on the left and inflection after the derivative. At
a nonlabial site the ordinary ir has its own rule. We count the
observed extension there, not ordinary failure of the labial rule.
-/

structure RQuery where
  vedic : Bool
  site : Liquid
  usage : Archive

def vowelList := w "aAiIuUfFxeEoO"

def noU (e : Archive) (b : Text) :=
  found e (b ++ ['F']) ||
    (e.right.head?.any (vowelList.contains ·) && found e (b ++ ['r']))

def uResults (e : Archive) (q : Liquid) :=
  let b := q.outside ++ q.before
  (if found e (b ++ ['u','r']) then [b ++ ['u','r']] else []) ++
  (if rounded q && noU e b then [b ++ ['F']] else [])

def uRun (x : RQuery) :=
  x.vedic && rr x.site && x.site.after.isEmpty &&
    (uResults x.usage x.site).contains x.site.result

def Untouched (e : Archive) (b : Text) :=
  Seen e (b ++ ['F']) ∨
  ((∃ v ∈ vowelList, ∃ rest, e.right = v :: rest) ∧ Seen e (b ++ ['r']))

def VedicU (x : RQuery) :=
  let q := x.site
  let b := q.outside ++ q.before
  x.vedic = true ∧ RootR q ∧ q.after = [] ∧
    ((Seen x.usage (b ++ ['u','r']) ∧ q.result = b ++ ['u','r']) ∨
      (Labial q ∧ Untouched x.usage b ∧ q.result = b ++ ['F']))

theorem vowelHead (s : Text) : s.head?.any (vowelList.contains ·) = true ↔
    ∃ v ∈ vowelList, ∃ rest, s = v :: rest := by
  cases s <;> simp

theorem rounded_iff (q : Liquid) : rounded q = true ↔ Labial q := by
  have aux (v : Option Char) : v.any Batch.B164.labial = true ↔
      ∃ c, v = some c ∧ Batch.B164.labial c = true := by cases v <;> simp
  simp only [rounded,Labial,aux,List.head?_reverse,List.getLast?_eq_some_iff]
  constructor
  · rintro ⟨c,⟨xs,he⟩,hc⟩
    exact ⟨xs,c,he,by simpa [Batch.B164.labial] using hc⟩
  · rintro ⟨xs,c,he,hc⟩
    exact ⟨c,⟨xs,he⟩,by simpa [Batch.B164.labial] using hc⟩

def ki (onset : Char) (copy rest token stem : String) : RQuery :=
  ⟨true,{kind := .root,before := [onset],focus := 'F',result := w stem},
    ⟨"ki-kin",w copy,w rest,[("ki-kin",w token)]⟩⟩

-- coverage: 7.1.103 | exactVedicU | Realize attested ur for verbal final ṝ beyond as well as after labials, including attested suspension at ordinary labial sites.
-- reading: 7.1.103 | exactVedicU | Kāśikā on both departures from 102 and ordinary papuri, Nyāsa on ki or kin. Suspension precedes independent glide formation | Vedic register, actual root segments, outside material, grade competition and evidence including flanking sounds | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
theorem exactVedicU : RuleExact "7.1.103" uRun VedicU := by
  let q := ki 't' "ta" "im" "taturim" "tur"
  refine ⟨?_,⟨q,by decide⟩,⟨{q with site := {q.site with grade := some .guna}},by decide⟩⟩
  intro x
  have hr : rr x.site = true ↔ RootR x.site := by
    cases h : x.site.grade <;> simp [rr,RootR,h,and_assoc]
  simp only [uRun,VedicU,uResults,List.contains_iff,List.mem_append,
    List.mem_ite_nil_right,List.mem_singleton,Bool.and_eq_true,Bool.or_eq_true,
    List.isEmpty_iff,hr,rounded_iff,noU,Untouched,vowelHead,found_iff,and_assoc]

example :
    uRun (ki 'g' "ja" "is" "jaguris" "gur") ∧
    uRun (ki 'p' "pa" "is" "papuris" "pur") ∧
    uRun (ki 'p' "pa" "itamam" "papritamam" "pF") ∧
    uRun (ki 'v' "va" "itamam" "vavritamam" "vF") ∧
    ¬uRun (ki 'v' "va" "itamam" "vavritamam" "vur") ∧
    ¬uRun (ki 'g' "ja" "is" "jagiris" "gur") := by decide


/-! ## 7.1.39

Take the eleven substitutes of the sūtra. We follow the distribution
of su and śe for nominative plural given by
[Vasu](https://brijs.github.io/ashtadhyayi-explorer/sutra/7.1.39/).
For pūrvasavarṇa we follow the Nyāsa: the substituted vowel agrees
with the preceding vowel, followed by coalescence as in dhīti + i.
The recognized short and long member of each simple vowel class are
represented at the boundary by the short correspondent. Long vowels
that have no short correspondent retain their own quality.

We retain the technical identities, so luk differs from a phonological
loss and śe remains identifiable as śit. For ḍā and ḍyā we compute
the deletion of ṭi. The accent here is a one-based vowel position
before junction. The independently determined ordinary pitch applies
unless the substitute prescribes one. A cit replacement bears udātta
on its last vowel and lit assigns udātta before the affix. The
[Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.39.htm) explains how these distinguish yāc and āl.

The six further substitutes and exchanges within suP and within tiṄ
are vārttika extensions, distinguished from the sūtra list below.
-/

def isVowel (c : Char) := vowelList.contains c

/-- Scan right to left until the first vowel, discarding that vowel too. -/
def strip : Text → Option Text
  | [] => none
  | c :: cs => if isVowel c then some cs.reverse else strip cs

def WithoutTi (s b : Text) :=
  ∃ v ∈ vowelList, ∃ tail : Text, (∀ c ∈ tail, c ∉ vowelList) ∧ s = b ++ v :: tail

theorem strip_iff (cs b : Text) : strip cs = some b ↔ WithoutTi cs.reverse b := by
  induction cs with
  | nil =>
    simp [strip,WithoutTi]
  | cons c cs ih =>
    constructor
    · simp only [strip]
      split
      · rename_i h
        intro e
        have := Option.some.inj e
        exact ⟨c,List.contains_iff.mp h,[],by simp,by simp [this]⟩
      · rename_i h
        intro e
        obtain ⟨v,hv,tail,ht,he⟩ := ih.mp e
        refine ⟨v,hv,tail ++ [c],?_,by simp [he]⟩
        simp [isVowel] at h
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact ht z hz
        · exact (List.mem_singleton.mp hz).symm ▸ h
    · rintro ⟨v,hv,tail,ht,he⟩
      have e := congrArg List.reverse he
      cases hrev : tail.reverse with
      | nil =>
        simp [hrev] at e
        obtain ⟨rfl,rfl⟩ := e
        simp [strip,isVowel,hv]
      | cons d xs =>
        simp [hrev] at e
        obtain ⟨rfl,rfl⟩ := e
        have ht' : ∀ z ∈ xs.reverse ++ [c], z ∉ vowelList := by
          rw [← List.reverse_cons,← hrev,List.reverse_reverse]
          exact ht
        have h := ht' c (by simp)
        simp only [strip,show isVowel c = false by simpa [isVowel] using h, Bool.false_eq_true,if_false]
        exact ih.mpr ⟨v,hv,xs.reverse,fun z hz => ht' z (by simp [hz]),by simp⟩

theorem remove_iff (s b : Text) : strip s.reverse = some b ↔ WithoutTi s b := by
  simpa using strip_iff s.reverse b

inductive Replace where
  | su | luk | echo | aa | aat | she | yaa | daa | dyaa | yaac | aal
  | iyaa | diyaac | ii | aang | ayaac | ayaar
  deriving DecidableEq

def principal : List Replace :=
  [.su,.luk,.echo,.aa,.aat,.she,.yaa,.daa,.dyaa,.yaac,.aal]

def supplement : List Replace := [.iyaa,.diyaac,.ii,.aang,.ayaac,.ayaar]

def nucleus (s : Text) := (s.filter isVowel).length

def sound : Char → Char
  | 'A' => 'a' | 'I' => 'i' | 'U' => 'u' | 'F' => 'f' | c => c

structure Word where
  stem : Text
  ending : Text
  high : Option Nat
  deriving DecidableEq

/-- Text and measured pitch of a cited token. No target names occur
in the corpus. Distinct technical readings with indistinguishable
effects can consequently have a common witness. -/
structure Observation where
  lexeme : String
  source : Sup
  word : Text
  high : Option Nat
  deriving DecidableEq

structure SupQuery where
  vedic : Bool
  lexeme : String
  source : Option Sup
  stem : Text
  ordinaryHigh : Option Nat
  records : List Observation
  replacement : Replace
  result : Word


def restore (s : Text) (v : Text) (high : Option Nat) : Word := ⟨s,v,high⟩

def prepared (x : SupQuery) (src : Sup) : Option Word :=
  let s := x.stem
  let keep := fun z => some (restore s z x.ordinaryHigh)
  let cut := fun z => (strip s.reverse).map (fun b => restore b z x.ordinaryHigh)
  match x.replacement with
  | .su => if src == .jas then keep ['s'] else none
  | .luk => keep []
  | .echo => (s.getLast?.filter isVowel).map fun c => restore s [sound c] x.ordinaryHigh
  | .aa => keep ['A']
  | .aat => keep ['A','t']
  | .she => if src == .jas then keep ['e'] else none
  | .yaa => keep ['y','A']
  | .daa => cut ['A']
  | .dyaa => cut ['y','A']
  | .yaac => some (restore s ['y','A'] (some (nucleus s + 1)))
  | .aal => some (restore s ['A'] (some (nucleus s)))
  | .iyaa => keep ['i','y','A']
  | .diyaac => (strip s.reverse).map fun b => restore b ['i','y','A'] (some (nucleus b + 2))
  | .ii => keep ['I']
  | .aang => keep ['A']
  | .ayaac => some (restore s ['a','y','A'] (some (nucleus s + 2)))
  | .ayaar => some (restore s ['a','y','A'] (some (nucleus s + 1)))

def Kin (v c : Char) :=
  (v = 'A' ∧ c = 'a') ∨ (v = 'I' ∧ c = 'i') ∨
  (v = 'U' ∧ c = 'u') ∨ (v = 'F' ∧ c = 'f') ∨
  (v ∉ ['A','I','U','F'] ∧ c = v)

theorem kin_iff (v c : Char) : Kin v c ↔ c = sound v := by
  unfold sound
  split <;> simp_all [Kin]

def AsIs (x : SupQuery) (z : Text) :=
  x.result.stem = x.stem ∧ x.result.ending = z ∧ x.result.high = x.ordinaryHigh

def Marked (x : SupQuery) (z : Text) (r : Nat) :=
  x.result.stem = x.stem ∧ x.result.ending = z ∧
    x.result.high = some (nucleus x.stem + r)

def Reduced (x : SupQuery) (z : Text) :=
  WithoutTi x.stem x.result.stem ∧ x.result.ending = z ∧ x.result.high = x.ordinaryHigh

def Affix (x : SupQuery) (src : Sup) : Prop :=
  match x.replacement with
  | .su => src = .jas ∧ AsIs x ['s']
  | .luk => AsIs x []
  | .echo =>
    ∃ v ∈ vowelList, (∃ p, x.stem = p ++ [v]) ∧ ∃ c, Kin v c ∧ AsIs x [c]
  | .aa => AsIs x ['A']
  | .aat => AsIs x ['A','t']
  | .she => src = .jas ∧ AsIs x ['e']
  | .yaa => AsIs x ['y','A']
  | .daa => Reduced x ['A']
  | .dyaa => Reduced x ['y','A']
  | .yaac => Marked x ['y','A'] 1
  | .aal => Marked x ['A'] 0
  | .iyaa => AsIs x ['i','y','A']
  | .diyaac => WithoutTi x.stem x.result.stem ∧ x.result.ending = ['i','y','A'] ∧
      x.result.high = some (nucleus x.result.stem + 2)
  | .ii => AsIs x ['I']
  | .aang => AsIs x ['A']
  | .ayaac => Marked x ['a','y','A'] 2
  | .ayaar => Marked x ['a','y','A'] 1

theorem matches_iff (s b : Text) (h : Option Nat) (out : Word) :
    restore s b h = out ↔ out.stem = s ∧ out.ending = b ∧ out.high = h := by
  cases out
  simp [restore,eq_comm]

theorem properEcho (s : Text) (v : Char) :
    s.getLast?.filter isVowel = some v ↔ v ∈ vowelList ∧ ∃ p, s = p ++ [v] := by
  rw [← List.getLast?_eq_some_iff]
  cases h : s.getLast? with
  | none => simp
  | some c =>
    by_cases hc : c = v
    · subst c
      simp [Option.filter,isVowel]
    · simp [Option.filter,isVowel,hc]

theorem prepared_iff (x : SupQuery) (s : Sup) :
    prepared x s = some x.result ↔ Affix x s := by
  cases h : x.replacement <;>
    simp [prepared,Affix,h,AsIs,Marked,Reduced,
      matches_iff,properEcho,kin_iff,remove_iff,and_assoc]
  · simp [List.getLast?_eq_some_iff,isVowel,and_left_comm]
  all_goals
    constructor
    · rintro ⟨a,ha,e,hk⟩
      subst a
      exact ⟨ha,hk⟩
    · exact fun h => ⟨_,h.1,rfl,h.2⟩


/-! Record the measured pitch at the pre-junction cut. Record sounds
in normalized form, or directly in any of the following recognizable
fusions. A word can have several readings. In particular these tests
do not force a unique analysis from a homophonous realization. The
special spellings are extra ways to read evidence, not conditions
restricting the rule to an example vocabulary. -/

def joined (k : Replace) (o : Word) : List Text :=
  let b := o.stem
  let p := b.dropLast
  match k with
  | .su => if b == w "paTin" then [w "panTAs"] else []
  | .she => if b == w "yuzmad" then [w "yuzme"] else
            if b == w "asmad" then [w "asme"] else []
  | .echo =>
    match b.getLast? with
    | some 'a' | some 'A' => [p ++ ['A']]
    | some 'i' | some 'I' => [p ++ ['I']]
    | some 'u' | some 'U' => [p ++ ['U']]
    | some 'f' | some 'F' => [p ++ ['F']]
    | _ => []
  | .aa | .aat | .aal | .ayaac =>
      if combine 'a' b then [p ++ o.ending] else []
  | .iyaa => if combine 'u' b then [p ++ 'v' :: o.ending] else []
  | .aang => if combine 'u' b then [p ++ w "avA"] else []
  | .ayaar => if combine 'O' b then [p ++ w "AvayA"] else []
  | _ => []

def witnessed (x : SupQuery) (s : Sup) (o : Word) :=
  ((o.stem ++ o.ending) :: joined x.replacement o).any fun t =>
    x.records.contains ⟨x.lexeme,s,t,o.high⟩

def Attested (x : SupQuery) (s : Sup) :=
  ∃ e ∈ x.records, e.lexeme = x.lexeme ∧ e.source = s ∧ e.high = x.result.high ∧
    (e.word = x.result.stem ++ x.result.ending ∨ e.word ∈ joined x.replacement x.result)

theorem witnessed_iff (x : SupQuery) (s : Sup) :
    witnessed x s x.result = true ↔ Attested x s := by
  simp only [witnessed,Attested,List.any_eq_true,List.mem_cons,List.contains_iff]
  constructor
  · rintro ⟨t,ht,he⟩
    exact ⟨_,he,rfl,rfl,rfl,ht⟩
  · rintro ⟨⟨id,k,t,h⟩,he,rfl,rfl,rfl,ht⟩
    exact ⟨t,ht,he⟩

def suP (x : SupQuery) :=
  x.vedic && x.source.any fun s =>
    (prepared x s).any fun o => o == x.result && witnessed x s o

def SuP (x : SupQuery) :=
  x.vedic = true ∧ ∃ s, x.source = some s ∧ Affix x s ∧ Attested x s

theorem sup_iff (x : SupQuery) : suP x = true ↔ SuP x := by
  cases h : x.source with
  | none => simp [suP,SuP,h]
  | some s =>
    simp only [suP,SuP,h,Option.any_some,Option.some.injEq,exists_eq_left,
      Bool.and_eq_true,← prepared_iff]
    cases hp : prepared x s with
    | none => simp [hp]
    | some o =>
      by_cases he : o = x.result <;> simp [hp,he,witnessed_iff]

def Primary : Replace → Prop
  | .su | .luk | .echo | .aa | .aat | .she | .yaa | .daa | .dyaa | .yaac | .aal => True
  | _ => False

theorem lists (r : Replace) :
    (principal.contains r = true ↔ Primary r) ∧ (supplement.contains r = true ↔ ¬ Primary r) := by
  cases r <;> simp [principal,supplement,Primary]


/-! ### The two exchange provisions

The Nyāsa explicitly invokes the preceding api for these further
provisions. The technical ending must change within its own series.
For example, dative and ablative dual share bhyām. Even distinct
endings can yield one form, as with nominative and accusative dual
devau. The evidence must rule out an ordinary reading of the source.
The paradigm supplies all ordinary realizations of the syntactically
required slot and the proposed destinations, including other
morphophonemic changes. We demand at least one source record, and no
ordinary source realization may explain the citation. Two destinations
may still coincide. Thus either ablative or genitive singular can
account for dakṣiṇāyāḥ in place of locative dakṣiṇāyām. Corpus records
supply the syntactically required slot independently of the form.
The key includes all features held fixed in the comparison, e.g.
lexeme and tense. The output carries both the new slot and whole form.
-/

inductive Person where
  | first | second | third
  deriving DecidableEq

inductive Inflection where
  | sup (gramCase : Batch.B161.Case) (number : Batch.B161.Count)
  | tin (middle : Bool) (person : Person) (number : Batch.B161.Count)
  | other
  deriving DecidableEq

structure Instance where
  key : String
  slot : Inflection
  form : Text
  deriving DecidableEq

structure Exchange where
  vedic : Bool
  key : String
  original : Inflection
  paradigm : List Instance
  usage : List Instance
  result : Inflection × Text

def sameSeries : Inflection → Inflection → Bool
  | .sup .., .sup .. | .tin .., .tin .. => true
  | _, _ => false

def Related (a b : Inflection) :=
  ((∃ c n, a = .sup c n) ∧ (∃ c n, b = .sup c n)) ∨
  ((∃ p r n, a = .tin p r n) ∧ (∃ p r n, b = .tin p r n))

theorem series_iff (a b : Inflection) : sameSeries a b = true ↔ Related a b := by
  cases a <;> cases b <;> simp [sameSeries,Related]

def distinctEnding (a b : Inflection) :=
  a != b && match a,b with
    | .sup c n, .sup d m => Batch.B161.source c n != Batch.B161.source d m
    | _, _ => true

def Different (a b : Inflection) :=
  a ≠ b ∧ ∀ c n d m, a = .sup c n → b = .sup d m →
    Batch.B161.source c n ≠ Batch.B161.source d m

theorem distinctEnding_iff (a b : Inflection) : distinctEnding a b ↔ Different a b := by
  cases a <;> cases b <;> simp [distinctEnding,Different]
  intro _
  constructor
  · rintro h _ _ _ _ rfl rfl rfl rfl
    exact h
  · exact fun h => h _ _ _ _ rfl rfl rfl rfl

def ordinarySource (x : Exchange) :=
  (x.paradigm.filter fun r => r.key == x.key && r.slot == x.original).map Instance.form

def contrast (x : Exchange) (token : Text) :=
  !(ordinarySource x).isEmpty && !(ordinarySource x).contains token

def Contrast (x : Exchange) (token : Text) :=
  (∃ r ∈ x.paradigm, r.key = x.key ∧ r.slot = x.original) ∧
   ∀ s ∈ x.paradigm, s.key = x.key → s.slot = x.original → s.form ≠ token

theorem contrast_iff (x : Exchange) (token : Text) : contrast x token ↔ Contrast x token := by
  have ordinary (y : Text) :
      y ∈ ordinarySource x ↔ ∃ r ∈ x.paradigm, r.key = x.key ∧ r.slot = x.original ∧ r.form = y := by
    simp [ordinarySource,List.mem_map,and_assoc]
  have nonempty (l : List Text) : (!l.isEmpty) = true ↔ ∃ y, y ∈ l := by
    cases l <;> simp
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [contrast,Contrast,Bool.and_eq_true,nonempty,neg,List.contains_iff,ordinary]
  constructor
  · rintro ⟨⟨t,r,hr,key,src,_⟩,h⟩
    exact ⟨⟨r,hr,key,src⟩,fun s hs k z e => h ⟨s,hs,k,z,e⟩⟩
  · rintro ⟨⟨r,hr,key,src⟩,h⟩
    refine ⟨⟨r.form,r,hr,key,src,rfl⟩,?_⟩
    rintro ⟨s,hs,k,z,e⟩
    exact h s hs k z e

def transfers (x : Exchange) :=
  ((x.paradigm.filter fun r =>
    r.key == x.key && distinctEnding r.slot x.original && sameSeries r.slot x.original &&
    contrast x r.form && x.usage.contains ⟨x.key,x.original,r.form⟩).map fun r => (r.slot,r.form))

def exchange (x : Exchange) := x.vedic && (transfers x).contains x.result

def ExchangeSpec (x : Exchange) :=
  x.vedic = true ∧ Different x.result.1 x.original ∧ Related x.result.1 x.original ∧
  Contrast x x.result.2 ∧
  (∃ r ∈ x.paradigm, r.key = x.key ∧ r.slot = x.result.1 ∧ r.form = x.result.2) ∧
  ∃ t ∈ x.usage, t.key = x.key ∧ t.slot = x.original ∧ t.form = x.result.2

theorem exchange_iff (x : Exchange) : exchange x = true ↔ ExchangeSpec x := by
  simp only [exchange,transfers,ExchangeSpec,List.contains_iff,List.mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq,distinctEnding_iff,series_iff,contrast_iff]
  constructor
  · rintro ⟨hv,r,⟨hr,⟨⟨⟨hk,hne⟩,hs⟩,hc⟩,hu⟩,he⟩
    have e := congrArg Prod.fst he
    have f := congrArg Prod.snd he
    change r.slot = x.result.1 at e
    change r.form = x.result.2 at f
    exact ⟨hv,e ▸ hne,e ▸ hs,f ▸ hc,⟨r,hr,hk,e,f⟩,⟨_,hu,rfl,rfl,f⟩⟩
  · rintro ⟨hv,hne,hs,hc,⟨r,hr,hk,e,f⟩,⟨⟨a,b,c⟩,hu,rfl,rfl,rfl⟩⟩
    refine ⟨hv,r,⟨hr,?_⟩,?_⟩ <;> simp [hk,e,f,hne,hs,hc,hu]


theorem syncretism (x : Exchange)
    (ordinary : Instance.mk x.key x.original x.result.2 ∈ x.paradigm) :
    exchange x = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have contrast := ((exchange_iff x).mp accepted).2.2.2.1
  exact contrast.2 _ ordinary rfl rfl rfl

inductive Reading where
  | sutra (q : SupQuery)
  | added (q : SupQuery)
  | exchanged (q : Exchange)

def consider : Reading → Bool
  | .sutra q => principal.contains q.replacement && suP q
  | .added q => supplement.contains q.replacement && suP q
  | .exchanged q => exchange q

def Allows : Reading → Prop
  | .sutra q => Primary q.replacement ∧ SuP q
  | .added q => ¬Primary q.replacement ∧ SuP q
  | .exchanged q => ExchangeSpec q

def singular : SupQuery :=
  ⟨true,"paTin",some .jas,w "paTin",none,[⟨"paTin",.jas,w "panTAs",none⟩],
    .su,⟨w "paTin",['s'],none⟩⟩

-- coverage: 7.1.39 | exactSup | Test the eleven Vedic suP replacements with their live affix, stem and pitch effects, separately identifying the six additions and two within-series exchanges.
-- reading: 7.1.39 | exactSup | Kāśikā with Nyāsa on api for supplements. Vasu restricts su and śe to nominative plural. Replace the ending before further sandhi, preserving technical markers and resolving ṭi loss | Vedic register, live suP, current base, independently assigned ordinary pitch, normalized corpus words and pitches. Exchanges require syntactic slots and a contrast against complete ordinary source forms | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.39.htm
theorem exactSup : RuleExact "7.1.39" consider Allows := by
  refine ⟨?_,⟨.sutra singular,by decide⟩,⟨.sutra {singular with source := some .am},by decide⟩⟩
  intro r
  cases r with
  | sutra x => simp only [consider,Allows,Bool.and_eq_true,(lists x.replacement).1,sup_iff]
  | added x => simp only [consider,Allows,Bool.and_eq_true,(lists x.replacement).2,sup_iff]
  | exchanged x => exact exchange_iff x

/-! Positive and negative controls on readings, including actual
pre-coalescence pitch distinctions. None in an unmarked example
abstracts from pitch, with no special placement proposed. -/

private def test (s : Sup) (k : Replace) (base left e token : String)
    (p : Option Nat := none) : SupQuery :=
  ⟨true,base,some s,w base,none,[⟨base,s,w token,p⟩],k,⟨w left,w e,p⟩⟩

example :
    consider (.sutra (test .ngi .luk "carman" "carman" "" "carman")) ∧
    consider (.sutra (test .TA .echo "DIti" "DIti" "i" "DItI")) ∧
    consider (.sutra (test .au .aa "dva" "dva" "A" "dvA")) ∧
    consider (.sutra (test .shas .aat "brAhmaRa" "brAhmaRa" "At" "brAhmaRAt")) ∧
    consider (.sutra (test .jas .she "asmad" "asmad" "e" "asme")) ∧
    consider (.sutra (test .TA .yaa "uru" "uru" "yA" "uruyA")) := by decide

example :
    consider (.sutra (test .ngi .daa "nABi" "nAB" "A" "nABA")) ∧
    consider (.sutra (test .TA .dyaa "anuzwuB" "anuzw" "yA" "anuzwyA")) ∧
    consider (.sutra (test .su .yaac "sADu" "sADu" "yA" "sADuyA" (some 3))) ∧
    consider (.sutra (test .ngi .aal "vasanta" "vasanta" "A" "vasantA" (some 3))) ∧
    ¬consider (.sutra (test .su .yaac "sADu" "sADu" "yA" "sADuyA" (some 2))) ∧
    ¬consider (.sutra (test .TA .dyaa "anuzwuB" "anuzwu" "yA" "anuzwuyA")) ∧
    ¬consider (.sutra {singular with records := []}) ∧
    ¬consider (.sutra {singular with vedic := false}) := by decide

example :
    consider (.added (test .TA .iyaa "uru" "uru" "iyA" "urviyA")) ∧
    consider (.added (test .TA .diyaac "sukzetrin" "sukzetr" "iyA" "sukzetriyA" (some 4))) ∧
    consider (.added (test .ngi .ii "saras" "saras" "I" "sarasI")) ∧
    consider (.added (test .TA .aang "prabAhu" "prabAhu" "A" "prabAhavA")) ∧
    consider (.added (test .TA .ayaac "svapna" "svapna" "ayA" "svapnayA" (some 4))) ∧
    consider (.added (test .TA .ayaar "nO" "nO" "ayA" "nAvayA" (some 2))) ∧
    ¬consider (.sutra (test .TA .iyaa "uru" "uru" "iyA" "urviyA")) := by decide

example :
    let ts := Inflection.tin false .third .sg
    let tp := Inflection.tin false .third .pl
    let verb : Exchange := ⟨true,"takz.lat",tp,[⟨"takz.lat",ts,w "takzati"⟩,⟨"takz.lat",tp,w "takzanti"⟩],
      [⟨"takz.lat",tp,w "takzati"⟩],(ts,w "takzati")⟩
    let loc := Inflection.sup .loc .sg
    let abl := Inflection.sup .abl .sg
    let gen := Inflection.sup .gen .sg
    let noun : Exchange := ⟨true,"dakziRA",loc,[⟨"dakziRA",abl,w "dakziRAyAs"⟩,
      ⟨"dakziRA",gen,w "dakziRAyAs"⟩,⟨"dakziRA",loc,w "dakziRAyAm"⟩],
      [⟨"dakziRA",loc,w "dakziRAyAs"⟩],(abl,w "dakziRAyAs")⟩
    consider (.exchanged verb) ∧ consider (.exchanged noun) ∧
    consider (.exchanged {noun with result := (gen,w "dakziRAyAs")}) ∧
    ¬consider (.exchanged {noun with paradigm := [⟨"dakziRA",abl,w "dakziRAyAs"⟩]}) ∧
    ¬consider (.exchanged {verb with paradigm := ⟨"takz.lat",tp,w "takzati"⟩ :: verb.paradigm}) ∧
    ¬consider (.exchanged {verb with original := ts}) ∧
    ¬consider (.exchanged {noun with original := tp, usage := [⟨"dakziRA",tp,w "dakziRAyAs"⟩]}) ∧
    ¬consider (.exchanged {noun with paradigm := []}) := by decide


/-- A matching word alone cannot defeat a grammatical restriction.
The technical difference between imaka and plain idam is independent
of the reported citation. -/
example :
    let plain : Instrument :=
      ⟨true,⟨w "a",.bhis,some .idam,[],w "Es"⟩,⟨"idam",[],[],[("idam",w "Es")]⟩⟩
    let withK : Instrument :=
      ⟨true,⟨w "imaka",.bhis,some .idam,['k','a'],w "Es"⟩,
        ⟨"imaka",[],[],[("imaka",w "imakEs")]⟩⟩
    ¬instrumental plain ∧ instrumental withK ∧
    ¬consider (.sutra (test .su .she "asmad" "asmad" "e" "asme")) ∧
    ¬consider (.sutra (test .TA .echo "mati" "mati" "i" "matyA")) := by decide

private def dualTest (s t : Batch.B161.Case) (form : String) : Exchange :=
  ⟨true,"deva",.sup s .du,
    [⟨"deva",.sup s .du,w form⟩,⟨"deva",.sup t .du,w form⟩],
    [⟨"deva",.sup s .du,w form⟩],(.sup t .du,w form)⟩

example :
    distinctEnding (.sup .nom .du) (.sup .acc .du) ∧
    ¬ consider (.exchanged (dualTest .nom .acc "devO")) ∧
    ¬ distinctEnding (.sup .dat .du) (.sup .abl .du) ∧
    ¬ consider (.exchanged (dualTest .dat .abl "devAByAm")) := by decide

end Panini.Certified.EndingUsage
