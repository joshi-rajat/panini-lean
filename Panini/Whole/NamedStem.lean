import Panini.Certified.FeminineDerivations
import Panini.Certified.Bases
import Panini.Certified.StemEndings
import Panini.Certified.Sandhi
import Panini.Whole.Pass

/-!
# Human class names in iñ, from competition to the feminine stem

The input is a single analysed principal prātipadika, with the current
IAST spelling after grading and an overt, regular iñ. We test the human
class, descent (immediate or gotra), suffix identity, short i, feminine
use and non-subordination. The lexicon supplies the true analysis of the
source, its clan designation, ṛṣi status and the scan of the derivative.
The scan is the ordered list of vowel nuclei and counts of intervening
Sanskrit consonants. For a simple unsplit entry the spelling is also the
citation. The prefix before the final i is stable in this fragment.

4.1.78–79 replace iñ. In the suffix reading of 4.1.80 an i-final
krauḍyādi entry takes a *new* taddhita. Both histories can be retained
for coincident grounds, giving one spelling. The four names in 4.1.81
get a choice even if the ordinary replacement was compulsory. In the
other branch 4.1.65 must still apply to the unchanged stem. The śāstra
does not require reapplying the gotra condition of 4.1.78 to 4.1.81.

Kāśikā and Nyāsa on these readings and examples, following the local
certificates' Puṣpā list and the pinned kāṇṭheviddhi spelling.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

Scope excludes the remaining 4.1.62–81 families (including aṇ, ñyaṅ
and non-i krauḍyādi), non-jāti supplements, further lexical overrides,
accent, case inflection and generation of the input analysis. Exposed ya,
ī and ā are the regular marker-free realizations. The two acyclic passes
inspect three possible histories once each and produce at most one
feminine stem per history. All scans are structural operations on finite
lists. No recursive grammar search or truncation is used.
-/

namespace Panini.Whole.NamedStem

open Certified FeminineAffixes FeminineDerivations

/-! ## Evidence before realization -/

def Scope (s : Stem) : Prop :=
  Principal s ∧ s.kind = .humanKind ∧ Ends s 'i' ∧ s.ending = some .iNj ∧
    (s.descent = .gotra ∨ s.descent = .immediate)

def Ordinary (s : Stem) : Prop :=
  s.descent = .gotra ∧
    ((s.sage = false ∧ ∃ last pen ante rest,
       s.scan.reverse = last :: pen :: ante :: rest ∧
       (pen.long ∨ 2 ≤ pen.following)) ∨ .gotraSubdivision ∈ s.classes)

def Four (s : Stem) : Prop :=
  s.word = "daivayajñi" ∨ s.word = "śaucivṛkṣi" ∨ s.word = "sātyamugri" ∨
    s.word = "kāṇṭheviddhi"

def Listed (s : Stem) : Prop := s.word ∈ ClassTerms.kraudi

inductive History where
  | replace | introduce | keep
  deriving DecidableEq, Repr

/-- Multiple grounds for substitution yield one actual replacement.
A blocked ṅīṣ is restored precisely by the lexical option. -/
def Licensed (s : Stem) : History → Prop
  | .replace => Ordinary s ∨ Four s
  | .introduce => Listed s
  | .keep => Four s ∨ ¬ (Ordinary s ∨ Listed s)

def domain (s : Stem) :=
  check humanI ⟨s,.attach s.word .ngis⟩ && s.ending == some .iNj &&
    s.descent != .unrelated

def swapQuery (s : Stem) : Query := ⟨s,.replaceAffix s.original .iNj .ShyaNg⟩

def must (s : Stem) := check heavy (swapQuery s) || check clan (swapQuery s)

def option (s : Stem) := check alternants (swapQuery s)

/-- The two conditional a-final entries of 4.1.80 are outside this
family. Preserve the same word, basis, gender and head analysis. -/
def fresh (s : Stem) :=
  ClassTerms.group
    ⟨{word := s.word, citation := s.word, subordinate := s.dependent,
      basis := if s.basis == .pratipadika then .stem else .other,
      gender := if s.feminine then .feminine else .masculine},
      .other,s.word,.ShyaNg⟩

theorem domain_iff (s : Stem) : domain s ↔ Scope s := by
  cases e : s.descent <;>
    simp [domain,Scope,exactHumanI.iff_spec,humanISpec,Appends,e,and_assoc]

theorem must_iff {s : Stem} (h : Scope s) : must s ↔ Ordinary s := by
  simp only [must,Bool.or_eq_true,exactHeavy.iff_spec,exactClan.iff_spec,
    heavySpec,clanSpec,Replaces,swapQuery,h.1,h.2.2.2.1]
  simp [Ordinary,and_or_left]

theorem option_iff {s : Stem} (h : Scope s) : option s ↔ Four s := by
  simp [option,exactAlternation.iff_spec,alternantsSpec,swapQuery,
    h.1,h.2.2.2.1,h.2.2.2.2,Four]

theorem fresh_iff {s : Stem} (h : Scope s) : fresh s ↔ Listed s := by
  simp [fresh,ClassTerms.exactKraudi.iff_spec,ClassTerms.groupSpec,
    Feminines.Principal,Feminines.Feminine,h.1.1,h.1.2.1,h.1.2.2,Listed]

def choose (s : Stem) : History → Bool
  | .replace => must s || option s
  | .introduce => fresh s
  | .keep => option s || !(must s || fresh s)

theorem choose_iff {s : Stem} (h : Scope s) (r : History) :
    choose s r ↔ Licensed s r := by
  cases r <;> simp [choose,Licensed,← Bool.not_eq_true,must_iff h,option_iff h,fresh_iff h]

/-! ## The two insertions

The suffix is inspected twice. Its exposed onset triggers bha, while
its place of introduction decides taddhita status. These facts determine
i-loss before the new ṣyaṅ or before ṅīṣ. Replacement of iñ itself does
not require a new taddhita grant. At this boundary short i is the same
character in IAST and SLP1. The uninspected prefix is copied verbatim. -/

inductive Addition where
  | shyang | ngish

def designation : Addition → Domain.Context
  | .shyang => ⟨41080,.grant "ṣyaṅ","ṣyaṅ",.taddhita⟩
  | .ngish => ⟨41065,.grant "ṅīṣ","ṅīṣ",.taddhita⟩

def edge : Addition → Bases.Suffix
  | .shyang => {family := .afterSupThroughKap "ṣyaṅ", onset := .y, markers := [.«ṣ»,.«ṅ»]}
  | .ngish => {family := .afterSupThroughKap "ṅīṣ", onset := .i, markers := [.«ṅ»,.«ṣ»]}

def asBha (a : Addition) :=
  Bases.classify Bases.bha ⟨[.i],some (edge a),.bha⟩

def next (a : Addition) : StemEndings.Next :=
  {tag := match a with | .shyang => .any | .ngish => .feminineNi
   taddhita := Domain.classify (designation a)
   exposed := match a with | .shyang => ['y','a'] | .ngish => ['I']}

def elide (a : Addition) (xs : List Char) :=
  if StemEndings.elideAI
      ⟨asBha a,xs.dropLast,xs.getLast?.getD ' ',next a,xs.dropLast⟩
    then xs.dropLast else xs

theorem hasBha (a : Addition) : asBha a := by
  apply (Bases.exactBha.iff_spec _).mpr
  refine ⟨edge a,rfl,⟨Or.inr ?_,by cases a <;> rfl⟩,?_,?_,rfl⟩
  · cases a <;> exact ⟨_,rfl⟩
  · cases a <;> decide
  · cases a
    · exact Or.inl rfl
    · exact Or.inr (by decide)

theorem elide_i (p : List Char) (a : Addition) :
    elide a (p ++ ['i']) = p := by
  unfold elide
  rw [if_pos]
  · simp
  · apply (StemEndings.exactAI.iff_spec _).mpr
    refine ⟨?_,hasBha a,Or.inr (Or.inr (Or.inl ?_)),rfl⟩
    · cases a
      · right
        apply (Domain.exactHeading.iff_spec (designation .shyang)).mpr
        exact ⟨by decide,by decide,"ṣyaṅ",Or.inl rfl,rfl,rfl⟩
      · exact Or.inl ⟨rfl,fun e => by cases e⟩
    · simp

/-! ## Pass 1. Preserve each licensed history and its actual new stem -/

def withYa (s : Stem) (p : List Char) : Stem :=
  {s with word := String.mk (p ++ ['y','a']), ending := some .ShyaNg}

def prepare (s : Stem) : History → Stem
  | .replace => withYa s s.word.toList.dropLast
  | .introduce => withYa s (elide .shyang s.word.toList)
  | .keep => s

def carried (s : Stem) (p : List Char) : History → Stem
  | .replace | .introduce => withYa s p
  | .keep => s

theorem regular (s : Stem) {p : List Char} (hp : s.word.toList = p ++ ['i']) (r : History) :
    prepare s r = carried s p r := by
  cases r <;> simp only [prepare,carried,hp,elide_i,List.dropLast_concat]

def Handoff (s : Stem) (r : History) (m : Stem) : Prop :=
  Scope s ∧ Licensed s r ∧ ∃ p, s.word.toList = p ++ ['i'] ∧ m = carried s p r

def candidates (s : Stem) :=
  if domain s then
    ([History.replace,.introduce,.keep].filter (choose s)).map fun r => (r,prepare s r)
  else []

theorem candidates_iff (s : Stem) (r : History) (m : Stem) :
    (r,m) ∈ candidates s ↔ Handoff s r m := by
  by_cases h : Scope s
  · have hr : r ∈ [History.replace,.introduce,.keep] := by cases r <;> simp
    simp only [candidates,(domain_iff s).mpr h,if_true,List.mem_map,
      List.mem_filter,Prod.mk.injEq]
    constructor
    · rintro ⟨a,⟨_,ha⟩,rfl,rfl⟩
      obtain ⟨p,hp,_⟩ := h.2.2.1
      exact ⟨h,(choose_iff h a).mp ha,p,hp,regular s hp a⟩
    · rintro ⟨_,k,p,hp,rfl⟩
      exact ⟨r,⟨hr,(choose_iff h r).mpr k⟩,rfl,regular s hp r⟩
  · simp [candidates,domain_iff,h,Handoff]

def selection : Pass Stem History Stem where
  accepts := Scope
  allows := Handoff
  run := candidates
  checked := candidates_iff
  progress := by
    intro s
    constructor
    · intro h
      obtain ⟨p,hp,_⟩ := h.2.2.1
      by_cases a : Ordinary s
      · exact ⟨.replace,_,h,Or.inl a,p,hp,rfl⟩
      by_cases b : Listed s
      · exact ⟨.introduce,_,h,b,p,hp,rfl⟩
      exact ⟨.keep,_,h,Or.inr (fun k => k.elim a b),p,hp,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-! ## Pass 2. Recheck the terminal affix on the resulting stem -/

def IStem (s : Stem) :=
  Principal s ∧ s.kind = .humanKind ∧ Ends s 'i' ∧ s.ending = some .iNj

def YaStem (s : Stem) :=
  Principal s ∧ s.ending = some .ShyaNg ∧ Ends s 'a'

def useI (s : Stem) :=
  check humanI ⟨s,.attach s.word .ngis⟩ && s.ending == some .iNj

def useYa (s : Stem) :=
  check cap ⟨s,.attach s.word .cap⟩ && s.ending == some .ShyaNg && FeminineAffixes.ends s 'a'

theorem useI_iff (s : Stem) : useI s ↔ IStem s := by
  simp [useI,exactHumanI.iff_spec,humanISpec,Appends,IStem,and_assoc]

theorem useYa_iff (s : Stem) : useYa s ↔ YaStem s := by
  by_cases h : s.ending = some .ShyaNg <;>
    simp [useYa,exactCap.iff_spec,capSpec,Appends,YaStem,h,ends_iff]

/-- After the a-final test the two exposed vowels are short a and
the ā of cāp in internal saṃhitā. -/
def contract (xs : List Char) :=
  if Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.aa,true,[Sandhi.aa]⟩
  then xs.dropLast ++ ['ā'] else xs ++ ['ā']

theorem contract_a (p : List Char) :
    contract (p ++ ['a']) = p ++ ['ā'] := by
  unfold contract
  rw [if_pos]
  · simp
  · apply (Sandhi.exactHomogeneous.iff_spec _).mpr
    exact ⟨rfl,Sandhi.aa,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,rfl⟩

def finish (s : Stem) : List (Mark × List Char) :=
  (if useI s then [(.ngis,elide .ngish s.word.toList ++ ['ī'])] else []) ++
  (if useYa s then [(.cap,contract s.word.toList)] else [])

def Spells (s : Stem) (t : Mark) (o : List Char) :=
  (IStem s ∧ t = .ngis ∧ ∃ p, s.word.toList = p ++ ['i'] ∧ o = p ++ ['ī']) ∨
  (YaStem s ∧ t = .cap ∧ ∃ p, s.word.toList = p ++ ['a'] ∧ o = p ++ ['ā'])

theorem finish_iff (s : Stem) (t : Mark) (o : List Char) :
    (t,o) ∈ finish s ↔ Spells s t o := by
  simp only [finish,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    Prod.mk.injEq,useI_iff,useYa_iff]
  constructor
  · rintro (⟨h,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)
    · obtain ⟨p,hp,_⟩ := h.2.2.1
      exact Or.inl ⟨h,rfl,p,hp,by rw [hp,elide_i]⟩
    · obtain ⟨p,hp⟩ := h.2.2
      exact Or.inr ⟨h,rfl,p,hp,by rw [hp,contract_a]⟩
  · rintro (⟨h,rfl,p,hp,rfl⟩ | ⟨h,rfl,p,hp,rfl⟩)
    · exact Or.inl ⟨h,rfl,by rw [hp,elide_i]⟩
    · exact Or.inr ⟨h,rfl,by rw [hp,contract_a]⟩

def spelling : Pass Stem Mark (List Char) where
  accepts s := IStem s ∨ YaStem s
  allows := Spells
  run := finish
  checked := finish_iff
  progress := by
    intro s
    constructor
    · rintro (h | h)
      · obtain ⟨p,hp,_⟩ := h.2.2.1
        exact ⟨.ngis,_,Or.inl ⟨h,rfl,p,hp,rfl⟩⟩
      · obtain ⟨p,hp⟩ := h.2.2
        exact ⟨.cap,_,Or.inr ⟨h,rfl,p,hp,rfl⟩⟩
    · rintro ⟨_,_,⟨h,_⟩ | ⟨h,_⟩⟩
      · exact Or.inl h
      · exact Or.inr h

theorem yaShape (s : Stem) (p : List Char) (h : Principal s) :
    YaStem (withYa s p) := by
  exact ⟨h,rfl,p ++ ['y'],by simp [withYa]⟩

theorem feeds : selection.Feeds spelling := by
  rintro s r m ⟨h,_,p,_,rfl⟩
  cases r with
  | replace | introduce => exact Or.inr (yaShape s p h.1)
  | keep => exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

def derive := selection.chain spelling feeds

def result (p : List Char) : History → Mark × List Char
  | .replace | .introduce => (.cap,p ++ ['y','ā'])
  | .keep => (.ngis,p ++ ['ī'])

theorem one_finish {s : Stem} (h : Scope s) {p : List Char}
    (hp : s.word.toList = p ++ ['i']) (r : History) :
    finish (carried s p r) = [result p r] := by
  have hi : IStem s := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hn : ¬ YaStem s := by simp [YaStem,h.2.2.2.1]
  have hu : ¬ IStem (withYa s p) := by simp [IStem,withYa]
  have hw : (withYa s p).word.toList = (p ++ ['y']) ++ ['a'] := by simp [withYa]
  cases r <;> simp only [carried,finish,useI_iff,useYa_iff,hi,hu,hn,yaShape s p h.1,
    if_true,if_false,hp,hw,elide_i,contract_a,result] <;> simp

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.FeminineAffixes | trace_iff | Reconcile the new ṣyaṅ grant with compulsory and optional replacement and recover the actual feminine suffix on the resulting stem.
theorem trace_iff (s : Stem) (r : History) (m : Stem) (t : Mark) (o : List Char) :
    ((r,m,t),o) ∈ derive.run s ↔ Scope s ∧ Licensed s r ∧
      ∃ p, s.word.toList = p ++ ['i'] ∧ m = carried s p r ∧ (t,o) = result p r := by
  rw [derive.checked]
  change Handoff s r m ∧ Spells m t o ↔ _
  rw [← finish_iff]
  constructor
  · rintro ⟨⟨h,k,p,hp,rfl⟩,a⟩
    rw [one_finish h hp,List.mem_singleton] at a
    exact ⟨h,k,p,hp,rfl,a⟩
  · rintro ⟨h,k,p,hp,rfl,a⟩
    exact ⟨⟨h,k,p,hp,rfl⟩,by rw [one_finish h hp,List.mem_singleton,a]⟩

/-- A specification of *spellings*, independent of the intermediate
derivation or of which coincident history produced the same yā. -/
def Reading (s : Stem) (o : List Char) :=
  Scope s ∧ ∃ p, s.word.toList = p ++ ['i'] ∧
    (((Ordinary s ∨ Listed s ∨ Four s) ∧ o = p ++ ['y','ā']) ∨
     ((Four s ∨ ¬ (Ordinary s ∨ Listed s)) ∧ o = p ++ ['ī']))

-- connects: Panini.Certified.StemEndings | Panini.Certified.Sandhi | complete | Resolve the competing patronymic histories through bha and vowel loss or cāp contraction to exactly the surviving IAST stem spellings.
theorem complete (s : Stem) (o : List Char) : o ∈ derive.outputs s ↔ Reading s o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨r,m,t⟩,a⟩
    obtain ⟨h,k,p,hp,_,e⟩ := (trace_iff s r m t o).mp ((derive.checked _ _ _).mpr a)
    refine ⟨h,p,hp,?_⟩
    cases r with
    | replace =>
      exact Or.inl ⟨k.imp id Or.inr,congrArg Prod.snd e⟩
    | introduce =>
      exact Or.inl ⟨Or.inr (Or.inl k),congrArg Prod.snd e⟩
    | keep => exact Or.inr ⟨k,congrArg Prod.snd e⟩
  · rintro ⟨h,p,hp,a⟩
    have make (r : History) (k : Licensed s r) (e : o = (result p r).2) :
        ∃ t, derive.allows s t o := by
      refine ⟨(r,carried s p r,(result p r).1),(derive.checked _ _ _).mp ?_⟩
      exact (trace_iff ..).mpr ⟨h,k,p,hp,rfl,by rw [e]⟩
    rcases a with ⟨a|a|a,e⟩ | ⟨a,e⟩
    · exact make .replace (Or.inl a) e
    · exact make .introduce a e
    · exact make .replace (Or.inr a) e
    · exact make .keep a e

/-- Distinct technical routes need not give distinct surfaces. In
particular the heavy-penult condition cannot destroy this ambiguity. -/
theorem ambiguity (s : Stem) :
    (∃ x ∈ derive.outputs s, ∃ y ∈ derive.outputs s, x ≠ y) ↔ Scope s ∧ Four s := by
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩
    obtain ⟨h,p,hp,a⟩ := (complete s x).mp hx
    obtain ⟨_,q,hq,b⟩ := (complete s y).mp hy
    have pq := List.append_cancel_right (hp.symm.trans hq)
    subst q
    refine ⟨h,?_⟩
    apply Classical.byContradiction
    intro hf
    by_cases k : Ordinary s ∨ Listed s
    · have g : Ordinary s ∨ Listed s ∨ Four s := k.imp id Or.inl
      simp [hf,k,g] at a b
      exact ne (a.trans b.symm)
    · have ko : ¬ Ordinary s := fun u => k (Or.inl u)
      have kl : ¬ Listed s := fun u => k (Or.inr u)
      simp [hf,ko,kl] at a b
      exact ne (a.trans b.symm)
  · rintro ⟨h,k⟩
    obtain ⟨p,hp,_⟩ := h.2.2.1
    refine ⟨p ++ ['y','ā'],(complete ..).mpr ⟨h,p,hp,Or.inl ⟨Or.inr (Or.inr k),rfl⟩⟩,
      p ++ ['ī'],(complete ..).mpr ⟨h,p,hp,Or.inr ⟨Or.inl k,rfl⟩⟩,?_⟩
    simp

theorem bound (s : Stem) : (derive.outputs s).length ≤ 3 := by
  rw [derive,Pass.outputs_chain]
  have short (xs : List Stem) : (xs.flatMap spelling.outputs).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have small : (spelling.outputs x).length ≤ 1 := by
        simp only [Pass.outputs,List.length_map]
        change (finish x).length ≤ 1
        by_cases h : IStem x
        · have hn : ¬ YaStem x := by simp [YaStem,h.2.2.2]
          simp [finish,useI_iff,useYa_iff,h,hn]
        · by_cases k : YaStem x <;> simp [finish,useI_iff,useYa_iff,h,k]
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  apply Nat.le_trans (short _)
  simp only [Pass.outputs,List.length_map]
  change (candidates s).length ≤ 3
  unfold candidates
  split
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · simp

/-! ## Controls. Observe the route as well as the spelling. -/

def forms (s : Stem) := (derive.outputs s).map String.mk

private def exampleStem : Stem :=
  {word := "daivayajñi",original := "devayajña",kind := .humanKind,ending := some .iNj,
   descent := .gotra,scan := [⟨true,1⟩,⟨false,2⟩,⟨false,0⟩]}

example : must exampleStem = true ∧
    forms exampleStem = ["daivayajñyā","daivayajñī"] ∧
    must {exampleStem with descent := .immediate} = false ∧
    forms {exampleStem with descent := .immediate} = ["daivayajñyā","daivayajñī"] := by decide

private def boar : Stem :=
  {exampleStem with
    word := "vārāhi",original := "varāha",
    scan := [⟨true,1⟩,⟨true,1⟩,⟨false,0⟩]}

example : useI boar = true ∧ useYa boar = false ∧ forms boar = ["vārāhyā"] ∧
    forms {boar with sage := true} = ["vārāhī"] := by decide

private def clanStem : Stem :=
  {exampleStem with
    word := "pauṇiki",original := "puṇika",
    classes := [.gotraSubdivision],scan := [⟨true,1⟩,⟨false,1⟩,⟨false,0⟩]}

example : forms clanStem = ["pauṇikyā"] ∧
    forms {clanStem with descent := .immediate} = ["pauṇikī"] := by decide

private def nameStem : Stem :=
  {exampleStem with word := "krauḍi",original := "kroḍa",scan := [⟨true,1⟩,⟨false,0⟩]}

example : (candidates nameStem).map Prod.fst = [.introduce] ∧
    forms nameStem = ["krauḍyā"] := by decide

example : forms {exampleStem with dependent := true} = [] ∧
    forms {exampleStem with descent := .unrelated} = [] ∧
    forms {exampleStem with ending := some .aNj} = [] ∧
    forms {exampleStem with kind := .individual} = [] ∧
    forms {exampleStem with feminine := false} = [] ∧
    forms {exampleStem with word := "daivayajñī"} = [] := by decide

end Panini.Whole.NamedStem
