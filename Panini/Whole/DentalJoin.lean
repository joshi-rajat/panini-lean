import Panini.Whole.Nominal
import Panini.Certified.PronounScope
import Panini.Certified.Technical
import Panini.Certified.Declension
import Panini.Certified.Augments
import Panini.Certified.ConsonantChoice

/-!
# Whose n follows ṣaṣ?

One ordinary cardinal, six, in saṃhitā. Compare the genitive plural of
the numeral itself with its direct plural before an agreeing n-initial
common noun. The latter comes from the existing short-a grammar, including
its own treatment of the final syllable at pause. The user supplies the
lexical analysis, gender, case and intended count. The parser checks the
alphabet and ending of that noun. No claim about lexical existence or
semantic compatibility of arbitrary strings.

Derive the pada edge in two ways. After luk use the identity of the lost
suP for the word designation, without recovering its sounds. With ām, use
the onset AFTER nuṭ to distinguish pada from bha. At either edge the ṣ
becomes ḍ. The n of nām escapes the prohibition of 8.4.42 and becomes ṇ.
The n of an ordinary separate noun remains dental. Only at the latter
seam can the preceding stop remain oral in ordinary speech.

Scope ends at 8.4.45 for this seam. No optional copying, accents,
compounds, navati or nagarī extensions, Vedic recitation, or other
numerals or contacts. The designation of genitive plural ām as outside
sarvanāmasthāna is assumed. The two sounded forms of the direct suP
before luk are represented after marker removal. Word division is not
printed.

Kāśikā on affix evidence and pada after loss (1.1.62–63)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/
Kāśikā on the principal numeral in 7.1.22 and 7.1.55, including ṣaṇṇām
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.22.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
Nyāsa and Bālamanoramā on 8.4.42 for the augmented ending, svādi edge
and jaś. Kāśikā on 8.4.45 for free choice at an external nasal and the
ordinary-language suffix supplement. Numbering follows the headings.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.45.htm
-/

namespace Panini.Whole.DentalJoin
open Batch Certified
open B063 (Case)
open Grammar.Paradigm (Gender)
open Integration

structure Noun where
  stem : String
  gender : Gender

structure Request where
  cas : Case
  noun : Option Noun := none
  count : Nat := 6
  joined : Bool := true
  subordinate : Bool := false

inductive Owner where
  | suffix | separate
  deriving DecidableEq

/-- The typed window guarantees a dental n at the right edge of the cut.
Its tail is everything after n, including the generated inflection. -/
structure Window where
  owner : Owner
  tail : List Char
  deriving DecidableEq

def Direct (c : Case) := c = .nom ∨ c = .acc

def Initial (a : Noun) (b : String) (t : List Char) :=
  Nominal.BaseOf a.stem b ∧ b.data = 'n' :: t

def Domain (x : Request) :=
  x.count = 6 ∧ x.joined = true ∧ x.subordinate = false ∧
    match x.noun with
    | none => x.cas = .gen
    | some a => Direct x.cas ∧ ∃ b t, Initial a b t

/-- Closed form for the right ending in the two admitted rows. -/
def ending (c : Case) (g : Gender) (b : String) : String :=
  match g with
  | .masc => if c = .nom then "āḥ" else "ān"
  | .neuter => if Retroflex.nasalAfter b = 'R' then "āṇi" else "āni"

def Forms (x : Request) (j : Window) :=
  x.count = 6 ∧ x.joined = true ∧ x.subordinate = false ∧
    match x.noun with
    | none => x.cas = .gen ∧ j = ⟨.suffix,['ā','m']⟩
    | some a => Direct x.cas ∧ ∃ b t, Initial a b t ∧
        j = ⟨.separate,t ++ (ending x.cas a.gender b).data⟩

def readN (o : Owner) : List Char → Option Window
  | 'n' :: tail => some ⟨o,tail⟩
  | _ => none

def nextWord (c : Case) (a : Noun) (k : Nat) :=
  ((Nominal.grammar false).outputs ⟨a.stem,a.gender,c,k⟩).head?.bind
    fun word => readN .separate word.data

theorem direct_form (c : Case) (g : Gender) (b : String) (d : Direct c) :
    Grammar.Paradigm.forms b g c .pl = [b ++ ending c g b] := by
  have ht : (Retroflex.nasalAfter b == 'R') = decide (Retroflex.nasalAfter b = 'R') := by
    by_cases h : Retroflex.nasalAfter b = 'R' <;> simp [h]
  rcases d with rfl|rfl <;> cases g <;>
    by_cases h : Retroflex.nasalAfter b = 'R' <;>
    simp [Grammar.Paradigm.forms,ending,ht,h] <;> exact ⟨_,rfl,rfl⟩

/-- Nominative and accusative plural each have a single output. Its
onset can be read back on the nonempty base of the input noun. -/
theorem next_iff (c : Case) (a : Noun) (d : Direct c) (j : Window) :
    nextWord c a 6 = some j ↔ ∃ b t, Initial a b t ∧
      j = ⟨.separate,t ++ (ending c a.gender b).data⟩ := by
  rw [nextWord,Nominal.agreement]
  simp only [Initial,← Nominal.parse_iff]
  cases h : Retroflex.base? a.stem with
  | none => simp [Grammar.Paradigm.derive?,h]
  | some b =>
    have hn := ((Nominal.parse_iff ..).mp h).2.1
    rw [Grammar.Paradigm.count_forms h]
    have eliminate (F : String → List Char → Prop) :
        (∃ base tail, (b = base ∧ base.data = 'n' :: tail) ∧ F base tail) ↔
        ∃ tail, b.data = 'n' :: tail ∧ F b tail := by
      constructor
      · rintro ⟨_,tail,⟨rfl,he⟩,hf⟩
        exact ⟨tail,he,hf⟩
      · rintro ⟨tail,he,hf⟩
        exact ⟨_,tail,⟨rfl,he⟩,hf⟩
    simp only [direct_form c a.gender b d,Option.some.injEq]
    rw [eliminate (fun base tail => j = ⟨.separate,tail ++ (ending c a.gender base).data⟩)]
    cases hb : b.data with
    | nil => exact (hn hb).elim
    | cons s t =>
      by_cases hs : s = 'n'
      · subst s
        simp [String.data_append,hb,readN,eq_comm]
      · simp [String.data_append,hb,readN,hs]

def row : Case → B161.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def six : Labels.Stem := .ordinaryNumeral .«ṣ» [.a,.«ṣ»]

theorem designation : Labels.from24 six = true :=
  (PronounScope.exactFinalSat.iff_spec _).mpr
    ⟨.inl ⟨.«ṣ»,[.a,.«ṣ»],rfl⟩,[.«ṣ»,.a],.«ṣ»,rfl,.inl rfl⟩

def proposal (x : Request) (a : Noun) : Declension.Request Declension.Plural :=
  let g := if a.gender = .masc then Declension.Gender.masculine else .neuter
  let role := if x.subordinate then Declension.FunctionInWord.subordinate else .independent
  ⟨⟨"ṣaṣ".data,.numeral "ṣaṣ".data role,g⟩,row x.cas,.pl,.luk⟩

def lost (x : Request) (a : Noun) :=
  Declension.run (.both .pl) Declension.drop (proposal x a)

theorem lost_iff (x : Request) (a : Noun) :
    lost x a = true ↔ x.subordinate = false ∧ Direct x.cas := by
  rw [lost,Declension.satLuk.iff_spec]
  have e : (row x.cas = .nom ∨ row x.cas = .acc) ↔ Direct x.cas := by
    unfold Direct
    cases x.cas <;> simp [row]
  have sixEnds : ∃ p, "ṣaṣ".data = p ++ ['ṣ'] := ⟨['ṣ','a'],rfl⟩
  have diff : "ṣaṣ".data ≠ "aṣṭā".data := by decide
  cases h : x.subordinate <;>
    simp [Declension.dropSpec,Declension.Slot,proposal,h,e,Declension.SixClass,
      Declension.Eight,sixEnds,diff]

def missing (c : Case) : Technical.Test :=
  let i := Nominal.cellIndex c .pl
  ⟨⟨some (.affix i.val [] [],⟨.a,[.s]⟩),[],.named .luk⟩,
    .suffix [i.val],.other,i.val⟩

def afterLoss (c : Case) :=
  Technical.retain (missing c) &&
  Bases.word [.material "ṣaṣ",.affix (.sup (Nominal.cellIndex c .pl))]

-- connects: Panini.Certified.Technical | Panini.Certified.Bases | preserved | Recover suP evidence for the pada designation while the elided material supplies no adjacent vowel.
theorem preserved (c : Case) : afterLoss c = true ∧
    Technical.retain {(missing c) with need := .phonetic .a} = false := by
  rw [afterLoss,Bool.and_eq_true,Technical.exactRetention.iff_spec,Bases.exactWord.iff_spec]
  refine ⟨⟨⟨⟨⟨⟨⟨.a,[.s]⟩,rfl⟩,?_⟩,_,rfl,.head _⟩,?_⟩,
    .inl ⟨[.material "ṣaṣ"],_,rfl⟩⟩,rfl⟩
  · simp [Technical.unheard,missing]
  · simp [Technical.forbidden,missing]

def attached (x : Request) : Augments.Nominal :=
  {slot := some (row x.cas,.pl)
   body := (Labels.original six).map B163.Phone.listed
   sat := Labels.from24 six
   subordinate := x.subordinate
   result := [.listed .n,.aa,.listed .m]}

def edge (firstSound : Sound) (t : Bases.Title) : Bases.Edge :=
  ⟨Labels.original six,some {family := .sup (Nominal.cellIndex .gen .pl),onset := firstSound},t⟩

def atEnding (firstSound : Sound) :=
  Bases.classify Bases.svadi (edge firstSound .pada) && !Bases.classify Bases.bha (edge firstSound .bha)

theorem changed_edge : atEnding .n = true ∧ atEnding .a = false := by
  have test (firstSound : Sound) : atEnding firstSound = true ↔ firstSound ≠ .y ∧ firstSound ∈ decode .h 14 := by
    simp [atEnding,Bases.exactSvadi.iff_spec,← Bool.not_eq_true,Bases.exactBha.iff_spec,
      Bases.svadiSpec,Bases.bhaSpec,edge,Bases.normal]
  exact ⟨(test _).mpr (by decide),Bool.eq_false_iff.mpr (mt (test _).mp (by decide))⟩

def fromAm (q : Augments.Nominal) : Option Window :=
  if Augments.numeralRun q then
    match q.result with
    | .listed firstSound :: [.aa,.listed .m] =>
      if atEnding firstSound && firstSound == .n then some ⟨.suffix,['ā','m']⟩ else none
    | _ => none
  else none

-- connects: Panini.Certified.Augments | Panini.Certified.Bases | genitive_iff | The n introduced on ām displaces its vowel from the bha test and establishes the edge needed for final voicing.
theorem genitive_iff (x : Request) (j : Window) : fromAm (attached x) = some j ↔
    x.subordinate = false ∧ x.cas = .gen ∧ j = ⟨.suffix,['ā','m']⟩ := by
  have e : row x.cas = .gen ↔ x.cas = .gen := by cases x.cas <;> simp [row]
  have h : Augments.numeralRun (attached x) = true ↔ x.cas = .gen ∧ x.subordinate = false := by
    rw [Augments.exactNumeralNut.iff_spec]
    simp [Augments.NumeralNut,Augments.GenPl,attached,designation,e]
  rw [fromAm]
  split
  · rename_i ok
    obtain ⟨hg,hs⟩ := h.mp ok
    change (if atEnding .n && Sound.n == .n then some (Window.mk .suffix ['ā','m']) else none) =
      some j ↔ _
    simp [changed_edge.1,hg,hs,eq_comm]
  · rename_i no
    exact iff_of_false (by simp) (fun ⟨hs,hg,_⟩ => no (h.mpr ⟨hg,hs⟩))

def prepare (x : Request) : Option Window :=
  if x.count == 6 && x.joined && Nominal.acceptsNumber x.cas x.count .pl then
    match x.noun with
    | none => fromAm (attached x)
    | some a =>
      if lost x a && afterLoss x.cas then nextWord x.cas a x.count else none
  else none

-- connects: Panini.Certified.Declension | Panini.Whole.Nominal | prepare_iff | Luk on the numeral exposes the onset of the agreeing inflected noun in the same case and number.
theorem prepare_iff (x : Request) (j : Window) : prepare x = some j ↔ Forms x j := by
  by_cases k : x.count = 6
  · cases s : x.joined
    · simp [prepare,Forms,s]
    cases en : x.noun with
    | none =>
      simp [prepare,Forms,k,s,Nominal.number_iff,Nominal.Numbered,en,genitive_iff]
    | some a =>
      by_cases d : Direct x.cas
      · simp [prepare,Forms,k,s,Nominal.number_iff,Nominal.Numbered,en,lost_iff,
          (preserved x.cas).1,d,next_iff x.cas a d]
      · simp [prepare,Forms,k,s,Nominal.number_iff,Nominal.Numbered,en,lost_iff,d]
  · simp [prepare,Forms,k]

theorem formation (x : Request) : Domain x ↔ ∃ j, Forms x j := by
  unfold Domain Forms
  cases x.noun with
  | none =>
    exact ⟨fun ⟨k,t,s,c⟩ => ⟨_,k,t,s,c,rfl⟩,fun ⟨_,k,t,s,c,_⟩ => ⟨k,t,s,c⟩⟩
  | some a =>
    exact ⟨fun ⟨k,t,s,c,b,r,i⟩ => ⟨_,k,t,s,c,b,r,i,rfl⟩,
      fun ⟨_,k,t,s,c,b,r,i,_⟩ => ⟨k,t,s,c,b,r,i⟩⟩

def inflection : Pass Request Unit Window where
  accepts := Domain
  allows x _ := Forms x
  run x := (prepare x).toList.map fun j => ((),j)
  checked := by
    rintro x ⟨⟩ j
    simp [Option.mem_def,prepare_iff]
  progress x := by simpa using formation x

/-! ## Apply the rules to the window, preserving both sides of the edit. -/

def finalSound := (Labels.original six).getLast?.getD .a

def voiced :=
  if ConsonantChoice.finalVoiced {x := finalSound,right := [.n],out := .«ḍ»}
  then Sound.«ḍ» else finalSound

theorem voice_eq : voiced = .«ḍ» := by
  have v : finalSound = .«ṣ» := rfl
  simp [voiced,v,ConsonantChoice.exactFinalVoiced.iff_spec,
    ConsonantChoice.FinalVoicedSpec,ConsonantChoice.Voice]

def dental (o : Owner) (z dest : Sound) : Consonants.Contact :=
  ⟨.n,z,true,.pada (if o = .suffix then .nam else .other),false,dest⟩

def right (o : Owner) (z : Sound) : Option Sound :=
  if Consonants.runRetro (dental o z .«ṇ») then some .«ṇ»
  else if Consonants.keepContact Consonants.blocks42 (dental o z .n) then some .n
  else none

/-- At the separate word the identity comes from the prohibition. Using
the unvoiced lexical ṣ too early would incorrectly bypass it. -/
-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Consonants | right_eq | The ḍ generated by final voicing triggers the directional veto except before the augmented ending.
theorem right_eq (o : Owner) :
    right o voiced = some (if o = .suffix then .«ṇ» else .n) := by
  rw [voice_eq]
  cases o <;>
    simp [right,Consonants.exactRetroflex.iff_spec,Consonants.exactFinalTu.iff_spec,
      Consonants.retroSpec,Consonants.retained,Consonants.veto42,Consonants.veto43,
      dental,Consonants.matchesRow,List.zip]

def choice (o : Owner) (z dest out : Sound) : ConsonantChoice.Nasalization :=
  {input := .bare z,next := .plain dest,lexeme := "ṣaṣ"
   suffix := if o = .suffix then some "ām" else none
   out := .bare out}

structure Trace where
  jas : Sound
  onset : Sound
  last : Sound
  deriving DecidableEq

def tryLast (o : Owner) (z dest out : Sound) : List Trace :=
  if ConsonantChoice.assimilate (choice o z dest out) then [⟨z,dest,out⟩] else []

def paths (o : Owner) : List Trace :=
  let z := voiced
  (right o z).toList.flatMap fun dest => tryLast o z dest .«ṇ» ++ tryLast o z dest z

/-- An independent description of both realized sounds, including the
oral stop that was available at the intervening stage. -/
def Reads (o : Owner) (r : Trace) :=
  r.jas = .«ḍ» ∧
    match o with
    | .suffix => r.onset = .«ṇ» ∧ r.last = .«ṇ»
    | .separate => r.onset = .n ∧ (r.last = .«ṇ» ∨ r.last = .«ḍ»)

def nasalEnding : Trace := ⟨.«ḍ»,.«ṇ»,.«ṇ»⟩
def nasalWord : Trace := ⟨.«ḍ»,.n,.«ṇ»⟩
def oralWord : Trace := ⟨.«ḍ»,.n,.«ḍ»⟩

-- connects: Panini.Certified.Consonants | Panini.Certified.ConsonantChoice | paths_eq | Check the oral and nasal outcomes against the surviving right sound and the source of that sound.
theorem paths_eq (o : Owner) :
    paths o = if o = .suffix then [nasalEnding] else [nasalWord,oralWord] := by
  unfold paths
  simp only [right_eq]
  simp only [voice_eq]
  cases o <;>
    simp [tryLast,ConsonantChoice.exactNasal.iff_spec,ConsonantChoice.AssimilateSpec,
      choice,ConsonantChoice.Nasal,ConsonantChoice.Partner,Consonants.NasalPartner,
      nasalEnding,nasalWord,oralWord]

theorem paths_iff (o : Owner) (r : Trace) : r ∈ paths o ↔ Reads o r := by
  obtain ⟨z,dest,out⟩ := r
  cases o <;> simp [paths_eq,Reads,nasalEnding,nasalWord,oralWord,and_or_left]

/-- Only three contact letters are reachable. -/
def glyph : Sound → Char
  | .«ḍ» => 'ḍ' | .«ṇ» => 'ṇ' | .n => 'n' | _ => '?'

def spell (j : Window) (r : Trace) : String :=
  ⟨'ṣ' :: 'a' :: glyph r.last :: glyph r.onset :: j.tail⟩

def contact : Pass Window Trace String where
  accepts _ := True
  allows j r w := Reads j.owner r ∧ w = spell j r
  run j := (paths j.owner).map fun r => (r,spell j r)
  checked := by
    intro j r w
    simp only [List.mem_map,paths_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl,rfl⟩
  progress := by
    rintro ⟨o,t⟩
    cases o
    · exact iff_of_true trivial ⟨nasalEnding,_,⟨rfl,rfl,rfl⟩,rfl⟩
    · exact iff_of_true trivial ⟨nasalWord,_,⟨rfl,rfl,.inl rfl⟩,rfl⟩

def grammar := inflection.chain contact (by intro _ _ _ _; trivial)

theorem history_iff (x : Request) (j : Window) (r : Trace) (w : String) :
    (((),j,r),w) ∈ grammar.run x ↔ Forms x j ∧ Reads j.owner r ∧ w = spell j r :=
  grammar.checked x ((),j,r) w

def Surface (j : Window) (w : String) : Prop :=
  match j.owner with
  | .suffix => w.data = 'ṣ' :: 'a' :: 'ṇ' :: 'ṇ' :: j.tail
  | .separate => w.data = 'ṣ' :: 'a' :: 'ṇ' :: 'n' :: j.tail ∨
                 w.data = 'ṣ' :: 'a' :: 'ḍ' :: 'n' :: j.tail

theorem contact_iff (j : Window) (w : String) :
    w ∈ contact.outputs j ↔ Surface j w := by
  have same (xs : List Char) : w = String.mk xs ↔ w.data = xs :=
    ⟨fun h => congrArg String.data h,fun h => String.ext h⟩
  obtain ⟨o,t⟩ := j
  cases o <;> simp [Pass.outputs,contact,paths_eq,spell,Surface,nasalEnding,nasalWord,
    oralWord,glyph,same]

/-- Evidence involves just the input, the parsed base and the spelling
at the window. It contains no tests on local proposals or list membership
in any of the generators. -/
def Derives (x : Request) (w : String) := ∃ j, Forms x j ∧ Surface j w

-- connects: Panini.Certified.Augments | Panini.Certified.ConsonantChoice | complete | Augmented ām contributes the only reading with a compulsory left nasal. At the independent generated noun both left choices survive.
theorem complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Derives x w := by
  rw [grammar,Pass.outputs_chain,List.mem_flatMap]
  simp only [contact_iff,inflection.realizes,Derives]
  simp [inflection]

theorem progress (x : Request) : Domain x ↔ grammar.outputs x ≠ [] := by
  change grammar.accepts x ↔ _
  rw [grammar.productive,Pass.outputs]
  simp

def nasalRoute (j : Window) := if j.owner = .suffix then nasalEnding else nasalWord

/-- A uniform witness also for the obligatory branch. -/
theorem witness (x : Request) (h : Domain x) :
    ∃ j, Forms x j ∧ (((),j,nasalRoute j),spell j (nasalRoute j)) ∈ grammar.run x := by
  obtain ⟨j,f⟩ := (formation x).mp h
  refine ⟨j,f,(history_iff ..).mpr ⟨f,?_,rfl⟩⟩
  cases e : j.owner <;> simp [nasalRoute,e,Reads,nasalEnding,nasalWord]

/-- Two total passes. The stem parser and inflector traverse finite
lists. There is one optional intermediate and at most two final traces,
with no recursive reapplication to a new contact. -/
theorem bounded (x : Request) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change (((prepare x).toList.map fun j => ((),j)).map Prod.snd |>.flatMap contact.outputs).length ≤ 2
  cases h : prepare x with
  | none => decide
  | some j =>
    cases e : j.owner <;> simp [Pass.outputs,contact,paths_eq,e]

/-- The two choices are actually different strings. -/
theorem alternatives (x : Request) :
    (∃ w ∈ grammar.outputs x, ∃ v ∈ grammar.outputs x, w ≠ v) ↔
      Domain x ∧ x.noun ≠ none := by
  constructor
  · rintro ⟨w,hw,v,hv,ne⟩
    refine ⟨(progress x).mpr (List.ne_nil_of_mem hw),?_⟩
    intro h
    obtain ⟨j,f,p⟩ := (complete x w).mp hw
    obtain ⟨k,g,q⟩ := (complete x v).mp hv
    simp [Forms,h] at f g
    rw [f.2.2.2.2] at p
    rw [g.2.2.2.2] at q
    exact ne (String.ext (p.trans q.symm))
  · rintro ⟨d,h⟩
    obtain ⟨j,f⟩ := (formation x).mp d
    have e : j.owner = .separate := by
      obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
      rw [Forms,ha] at f
      obtain ⟨_,_,_,_,_,_,_,rfl⟩ := f
      rfl
    have one : Surface j (spell j nasalWord) := by
      rw [Surface,e]
      exact .inl rfl
    have two : Surface j (spell j oralWord) := by
      rw [Surface,e]
      exact .inr rfl
    refine ⟨_,(complete ..).mpr ⟨j,f,one⟩,_,(complete ..).mpr ⟨j,f,two⟩,?_⟩
    intro eq
    have bad := congrArg String.data eq
    simp [spell,nasalWord,oralWord,glyph] at bad

def ofSix : Request := {cas := .gen}
def men : Request := {cas := .nom,noun := some ⟨"nara",.masc⟩}
def towns : Request := {cas := .nom,noun := some ⟨"nagara",.neuter⟩}

theorem samples :
    grammar.outputs ofSix = ["ṣaṇṇām"] ∧
    grammar.outputs men = ["ṣaṇnarāḥ","ṣaḍnarāḥ"] ∧
    grammar.outputs {men with cas := .acc} = ["ṣaṇnarān","ṣaḍnarān"] ∧
    grammar.outputs towns = ["ṣaṇnagarāṇi","ṣaḍnagarāṇi"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {men with joined := false} = [] ∧
    grammar.outputs {men with noun := some ⟨"gaja",.masc⟩} = [] ∧
    grammar.outputs {men with cas := .gen} = [] ∧
    grammar.outputs {men with count := 5} = [] ∧
    grammar.outputs {ofSix with subordinate := true} = [] ∧
    grammar.outputs {ofSix with cas := .nom} = [] ∧
    right .separate .«ṣ» = some .«ṇ» ∧ right .separate voiced = some .n ∧
    ¬Derives ofSix "ṣaḍṇām" ∧ ¬Derives ofSix "ṣaṇnām" ∧ ¬Derives men "ṣaṇṇarāḥ" := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [← complete,← complete,← complete,samples.1,samples.2.1]
  decide

end Panini.Whole.DentalJoin
