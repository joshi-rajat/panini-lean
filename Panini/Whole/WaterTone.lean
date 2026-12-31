import Panini.Whole.FirstTone
import Panini.Certified.FurtherPitch
import Panini.Certified.Sandhi
import Panini.Certified.WordEndings

/-!
# The two readings of the o of guḍodaka

Kāśikā 6.2.96 gives guḍodakam and tilodakam twice, explicitly citing
8.2.6 after accent and contraction. It contrasts śītodakam and uṣṇodakam.
Nyāsa expands guḍa-miśram udakam and invokes the śākapārthivādi
ellipsis. In śīta-udaka the two predicates concern one substance.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.96.htm

The instrumental pairs guḍa-miśra and tila-miśra both occur under 2.1.31.
Use that analysis for the inner adjective. Apply the ellipsis reading also
to tila, by analogy with the first example. Assume the ellipsis license
only for these two items in this use. The outer attribution is tested on
the expanded reading. Usage citations are normalized to the two underlying
supports, recovering the omitted miśra. The control uses direct attribution.
Kāśikā 2.1.31 and 2.1.57, whose page numbers are one lower
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.56.htm

Compete with compound-final high after ellipsis, before a + u becomes o.
Use the surviving first member's final vowel in the special reading.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.6.htm

Scope is the joined reading of these four water compounds. Assume ordinary
suP loss, the lexical senses indicated, and a pada-initial u as in the
Kāśikā. Both outer supports are nominative singular. The contextual classes,
references, citations and inner dependencies come from the analysis.
No derivation of free phrases, overt miśra accent, alternative samāsas,
external inflection, other specific accents or dependent recitation tones.
Return IAST stems with one primary tone slot per vowel. Low means unmarked
here. FirstTone supplies formation and the general competitor. Unlike the
two low vowels in EarlyPitch, this contact can actually take svarita.

The control flow is acyclic. Only finite list scans over the evidence and
fixed stems are needed. One pre-junction contour yields at most two outputs.
-/

namespace Panini.Whole.WaterTone

open Certified Batch
open B132 (Tone Pattern)
open Integration.Nasal (spell)
open B163 (Stem Phone)

inductive Key where
  | sugar | sesame | cold | hot
  deriving DecidableEq

def front : Key → Stem
  | .sugar => [.listed .g,.listed .u,.listed .«ḍ»]
  | .sesame => [.listed .t,.listed .i,.listed .l]
  | .cold => [.listed .«ś»,.ii,.listed .t]
  | .hot => [.listed .u,.listed .«ṣ»,.listed .«ṇ»]

def lastA := Phone.listed .a
def onsetU := Phone.listed .u
def common := Phone.listed .o
def stem (k : Key) := front k ++ [lastA]
def rest : Stem := [.listed .d,.listed .a,.listed .k,.listed .a]
def water := onsetU :: rest
def middle : Stem := [.listed .m,.listed .i,.listed .«ś»,.listed .r,.listed .a]

/-- Evidence for an inner expression with miśra. Token 1 is the
substance and 2 is miśra. The case has to be read from the actual slot. -/
structure Support where
  slot : B018.Sup
  links : B018.Dependencies

structure Input where
  key : Key
  inner : Option Support
  qualifier : Nat
  head : Nat
  qualifiers : List Nat
  waters : List Nat
  citations : List AttributeUsage.Citation
  connected : Bool := true

def analysis (k : Key) (s : Support) : CompoundClass.Analysis :=
  { x := ⟨1,spell (stem k),.sup s.slot⟩, y := ⟨2,spell middle,.sup 0⟩,
    links := s.links }

def compound (k : Key) (s : Support) :=
  let a := analysis k s
  CompoundClass.run .freeTat CompoundClass.comparison ⟨a,.joined .tatpurusa a.x a.y⟩

def Instrument (s : Support) :=
  ((2,1) ∈ s.links ∨ (1,2) ∈ s.links) ∧ 6 ≤ s.slot.val ∧ s.slot.val < 9

theorem compound_iff (k : Key) (s : Support) : compound k s = true ↔ Instrument s := by
  have m : spell middle = "miśra" := by decide
  simp [compound,CompoundClass.exactComparison.iff_spec,CompoundClass.spec,
    CompoundClass.supported,CompoundClass.comparisonSpec,CompoundClass.triplet,
    CompoundClass.outcome,analysis,m,Instrument,and_assoc]

def Addition (k : Key) := k = .sugar ∨ k = .sesame

def supplement (i : Input) :=
  let listed := [Key.sugar,.sesame].contains i.key
  match i.inner with
  | some s => listed && compound i.key s
  | none => !listed

def Source (i : Input) :=
  (Addition i.key ∧ ∃ s, i.inner = some s ∧ Instrument s) ∨
  (¬ Addition i.key ∧ i.inner = none)

theorem supplement_iff (i : Input) : supplement i = true ↔ Source i := by
  cases h : i.inner <;> simp [supplement,Source,h,compound_iff,Addition]

/-- The semantic source of the first predicate includes the inner
head when present. No contour is passed in as a premise of formation. -/
def expanded (i : Input) :=
  stem i.key ++ if i.inner.isSome then middle else []

def outer (i : Input) : FirstTone.Input :=
  { a := {id := 3, stem := expanded i, sup := 0, tones := [], ref := i.qualifier,
          ground := 1, sense := "attribute", possible := i.qualifiers}
    b := {id := 4, stem := water, sup := 0, tones := [], ref := i.head,
          ground := 2, sense := "water", possible := i.waters}
    citations := i.citations }

def Formed (i : Input) := Source i ∧ FirstTone.Formation (outer i) .modifier

def assemble (i : Input) := supplement i && FirstTone.join (outer i) .modifier

-- connects: Panini.Certified.CompoundClass | Panini.Whole.FirstTone | assemble_iff | The optional inner instrumental must support the expanded modifier of the very same water attribution.
theorem assemble_iff (i : Input) : assemble i = true ↔ Formed i := by
  rw [assemble,Bool.and_eq_true,supplement_iff,FirstTone.join_iff,Formed]

theorem recovered (i : Input) (h : Formed i) :
    i.inner.isSome = true ↔ Addition i.key := by
  rcases h.1 with ⟨a,s,e,_⟩ | ⟨a,e⟩ <;> simp [e,a]

/-- After the licensed loss, both sorts expose a two-vowel first stem.
Use the same phoneme lists for the default, the special key, and sandhi. -/
def surviving (k : Key) : FirstTone.Input :=
  { a := {id := 3, stem := stem k, sup := 0, tones := [none,none]}
    b := {id := 4, stem := water, sup := 0, tones := [none,none,none]} }

def ordinary (k : Key) :=
  FirstTone.general (surviving k) (FirstTone.normal (surviving k))

def normal : Pattern := [.low,.low,.low,.low,.udatta]
def shifted : Pattern := [.low,.udatta,.low,.low,.low]

theorem default_ok (k : Key) :
    AccentRemainders.compound (ordinary k) = true ∧ (ordinary k).q.out = normal := by
  have h : FirstTone.Ready (surviving k) := by
    cases k <;> exact ⟨⟨by decide,rfl,by decide⟩,⟨by decide,rfl,by decide⟩⟩
  constructor
  · rw [ordinary,FirstTone.general_iff _ h,FirstTone.last_iff _ h]
  · cases k <;> rfl

def inherits (d : FurtherPitch.Direction) :=
  FurtherPitch.send FurtherPitch.initialHigh {toRule := 96, result := [.udatta]} &&
  FurtherPitch.send FurtherPitch.lastMemberVowel
    {toRule := 96, given := [.udatta], result := [.udatta,d]}

theorem inherits_iff (d : FurtherPitch.Direction) : inherits d = true ↔ d = .final := by
  simp [inherits,FurtherPitch.exactInitialHigh.iff_spec,FurtherPitch.InitialHigh,
    FurtherPitch.exactLastMemberVowel.iff_spec,FurtherPitch.LastMemberVowel]

def quiet : CompoundPitch.Beat := ⟨.low,.low⟩

def boundary (i : Input) : CompoundPitch.Boundary :=
  { x := ⟨(surviving i.key).a.key,quiet,[quiet]⟩
    y := ⟨(surviving i.key).b.key,quiet,[quiet,⟨.low,.high⟩]⟩
    form := .karmadharaya
    sense := if i.inner.isSome then .mixture else .quality }

def proposal (i : Input) := CompoundPitch.score (boundary i) .final

def move (i : Input) :=
  inherits .final && CompoundPitch.applyPitch .final false CompoundPitch.mixed
    ⟨boundary i,proposal i⟩

-- connects: Panini.Certified.FurtherPitch | Panini.Certified.CompoundPitch | move_iff | The inherited final position applies only to water whose licensed modifier contains the suppressed inner predicate.
theorem move_iff (i : Input) (h : Formed i) : move i = true ↔ Addition i.key := by
  have test : (boundary i).y.key = "udaka" := rfl
  have sense : (boundary i).sense = .mixture ↔ Addition i.key := by
    simp [boundary,recovered i h]
  simp only [move,Bool.and_eq_true,inherits_iff,CompoundPitch.exactWater.iff_spec,
    CompoundPitch.Assign,test,sense,CompoundPitch.realizes_iff,proposal,
    true_and,eq_self,and_true]

def tone : CompoundPitch.Pitch → Tone
  | .high => .udatta
  | .low => .low
  | .svarita => .svarita

def winner (i : Input) :=
  if move i then (proposal i).map tone else (ordinary i.key).q.out

-- connects: Panini.Whole.FirstTone | Panini.Certified.CompoundPitch | priority | Of the two licensed positions only the special one survives on a mixed reading.
theorem priority (i : Input) (h : Formed i) :
    (Addition i.key → winner i = shifted) ∧ (¬ Addition i.key → winner i = normal) := by
  have e : (proposal i).map tone = shifted := rfl
  by_cases a : Addition i.key <;> simp [winner,move_iff i h,a,e,(default_ok i.key).2]

def window (i : Input) : Sandhi.Window :=
  ⟨Sandhi.basic lastA.base,Sandhi.basic onsetU.base,i.connected,[Sandhi.basic common.base]⟩

def ready (i : Input) :=
  assemble i && AccentRemainders.compound (ordinary i.key) && Sandhi.basicGuna (window i)

def Domain (i : Input) := Formed i ∧ i.connected = true

-- connects: Panini.Whole.FirstTone | Panini.Certified.Sandhi | ready_iff | Both competing pitch sites precede the same a plus u contact in the joined reading.
theorem ready_iff (i : Input) : ready i = true ↔ Domain i := by
  have g : Sandhi.basicGuna (window i) = true ↔ i.connected = true := by
    rw [Sandhi.exactGuna.iff_spec,Sandhi.Guna]
    refine and_iff_left ⟨rfl,.intro .u ⟨rfl,?_⟩⟩
    change (Sound.u,[Sandhi.basic .o]) ∈ Sandhi.gunaRows
    decide
  simp only [ready,Bool.and_eq_true,assemble_iff,(default_ok i.key).1,g,and_true,Domain]

def read : Option Tone → WordEndings.Tone
  | some .udatta => .high
  | some .low => .low
  | _ => .svarita

def junction (p : Pattern) (t : WordEndings.Tone) : WordEndings.Union :=
  ⟨read p[1]?,read p[2]?,true,true,⟨.o,.low,false⟩,⟨.o,t,false⟩⟩

/-- Preserve a low-low contact. On a mixed contact test ordinary high
and the possible svarita separately, without repeating the high. -/
def choices (p : Pattern) : Pattern :=
  if WordEndings.highUnion (junction p .high) then
    .udatta :: if WordEndings.initialUnion (junction p .svarita) then [.svarita] else []
  else if p[1]? == some .low && p[2]? == some .low then [.low] else []

theorem choices_shifted : choices shifted = [.udatta,.svarita] := by
  have high : WordEndings.highUnion (junction shifted .high) = true :=
    WordEndings.exactHighUnion.iff_spec _ |>.mpr ⟨⟨rfl,.inl ⟨rfl,rfl⟩⟩,rfl⟩
  have fall : WordEndings.initialUnion (junction shifted .svarita) = true :=
    WordEndings.exactInitialUnion.iff_spec _ |>.mpr ⟨rfl,rfl,rfl,rfl,.inl rfl⟩
  simp [choices,high,fall]

theorem choices_normal : choices normal = [.low] := by
  have nh : WordEndings.highUnion (junction normal .high) ≠ true := by
    rw [ne_eq,WordEndings.exactHighUnion.iff_spec]
    simp [WordEndings.HighUnionSpec,WordEndings.MixedSpec,junction,read,normal]
  rw [choices,if_neg nh]
  rfl

/-- This endpoint is sensitive to the actual two slots, with the rest
of the contour preserved around the single new nucleus. -/
def merge (p : Pattern) (t : Tone) : Pattern := p.take 1 ++ t :: p.drop 3

def spelling (k : Key) := spell (front k ++ common :: rest)
def name (k : Key) := spell (front k) ++ "odaka"

theorem spell_eq (k : Key) : spelling k = name k := by cases k <;> decide

abbrev Result := String × Pattern

def run (i : Input) : List (Pattern × Result) :=
  if ready i then
    let p := winner i
    (choices p).map fun t => (p,spelling i.key,merge p t)
  else []

def highO : Pattern := [.low,.udatta,.low,.low]
def fallingO : Pattern := [.low,.svarita,.low,.low]
def finalA : Pattern := [.low,.low,.low,.udatta]

def Reading (i : Input) (p : Pattern) (o : Result) :=
  Domain i ∧
    ((Addition i.key ∧ p = shifted ∧
        (o = (name i.key,highO) ∨ o = (name i.key,fallingO))) ∨
     (¬ Addition i.key ∧ p = normal ∧ o = (name i.key,finalA)))

-- connects: Panini.Certified.CompoundPitch | Panini.Certified.WordEndings | two | The high on the first member makes both high and independent svarita possible on the fused o.
theorem two (i : Input) (h : Domain i) (a : Addition i.key) :
    run i = [(shifted,name i.key,highO),(shifted,name i.key,fallingO)] := by
  simp only [run,if_pos ((ready_iff i).mpr h),(priority i h.1).1 a,choices_shifted,spell_eq]
  rfl

theorem one (i : Input) (h : Domain i) (a : ¬ Addition i.key) :
    run i = [(normal,name i.key,finalA)] := by
  simp only [run,if_pos ((ready_iff i).mpr h),(priority i h.1).2 a,choices_normal,spell_eq]
  rfl

-- connects: Panini.Certified.CompoundClass | Panini.Certified.WordEndings | run_iff | Linked instrumental evidence can license two tones at the contracted vowel, while a temperature quality leaves the last a high.
theorem run_iff (i : Input) (p : Pattern) (o : Result) :
    (p,o) ∈ run i ↔ Reading i p o := by
  by_cases h : Domain i
  · by_cases a : Addition i.key
    · rw [two i h a]
      simp [Reading,h,a,and_or_left]
    · rw [one i h a]
      simp [Reading,h,a]
  · simp [run,ready_iff,h,Reading]

theorem witnesses (i : Input) : Domain i ↔ ∃ p o, Reading i p o := by
  constructor
  · intro h
    by_cases a : Addition i.key
    · exact ⟨_,_,h,.inl ⟨a,rfl,.inl rfl⟩⟩
    · exact ⟨_,_,h,.inr ⟨a,rfl,rfl⟩⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def derive : Pass Input Pattern Result where
  accepts := Domain
  allows := Reading
  run := run
  checked := run_iff
  progress := witnesses

theorem progress (i : Input) : Domain i ↔ ∃ o, o ∈ derive.outputs i := by
  simp only [Pass.realizes]
  rw [exists_comm]
  exact witnesses i

-- connects: Panini.Certified.Sandhi | Panini.Certified.WordEndings | complete | Exactly the spelled, contracted water stems and their admissible primary contours.
theorem complete (i : Input) (o : Result) :
    o ∈ derive.outputs i ↔ Domain i ∧
      ((Addition i.key ∧ (o = (name i.key,highO) ∨ o = (name i.key,fallingO))) ∨
       (¬ Addition i.key ∧ o = (name i.key,finalA))) := by
  rw [Pass.realizes]
  change (∃ p, Reading i p o) ↔ _
  constructor
  · rintro ⟨_,h,(⟨a,_,e⟩|⟨a,_,e⟩)⟩
    · exact ⟨h,.inl ⟨a,e⟩⟩
    · exact ⟨h,.inr ⟨a,e⟩⟩
  · rintro ⟨h,(⟨a,e⟩|⟨a,e⟩)⟩
    · exact ⟨_,h,.inl ⟨a,rfl,e⟩⟩
    · exact ⟨_,h,.inr ⟨a,rfl,e⟩⟩

theorem bounded (i : Input) : (derive.outputs i).length ≤ 2 := by
  change ((run i).map Prod.snd).length ≤ 2
  rw [List.length_map]
  by_cases h : Domain i
  · by_cases a : Addition i.key
    · simp [two i h a]
    · simp [one i h a]
  · simp [run,ready_iff,h]

/-- Even after forgetting the derivation, the falling tone witnesses a
linked instrumental in the underlying first predicate. -/
theorem recover_instrument (i : Input) :
    (name i.key,fallingO) ∈ derive.outputs i ↔
      Domain i ∧ ∃ s, i.inner = some s ∧ Instrument s := by
  rw [complete]
  constructor
  · rintro ⟨h,(⟨a,_⟩|⟨_,e⟩)⟩
    · rcases h.1.1 with ⟨_,w⟩ | ⟨n,_⟩
      · exact ⟨h,w⟩
      · exact False.elim (n a)
    · exact False.elim ((by decide : fallingO ≠ finalA) (congrArg Prod.snd e))
  · rintro ⟨h,s,e,_⟩
    have a := (recovered i h.1).mp (by simp [e])
    exact ⟨h,.inl ⟨a,.inr rfl⟩⟩

def sample (k : Key) (s : Option Support) (m : String) : Input :=
  ⟨k,s,1,1,[1,2],[1,3],[[[(m,"attribute"),("udaka","water")]]],true⟩

def sugar := sample .sugar (some ⟨6,[(1,2)]⟩) "guḍamiśra"
def sesame := sample .sesame (some ⟨8,[(2,1)]⟩) "tilamiśra"
def cool := sample .cold none "śīta"
def warm := sample .hot none "uṣṇa"

theorem contrast :
    derive.outputs sugar = [("guḍodaka",highO),("guḍodaka",fallingO)] ∧
    derive.outputs sesame = [("tilodaka",highO),("tilodaka",fallingO)] ∧
    derive.outputs cool = [("śītodaka",finalA)] ∧
    derive.outputs warm = [("uṣṇodaka",finalA)] := by decide

theorem controls :
    ("guḍodaka",finalA) ∉ derive.outputs sugar ∧
    ("śītodaka",fallingO) ∉ derive.outputs cool ∧
    derive.outputs {sugar with inner := some ⟨3,[(1,2)]⟩} = [] ∧
    derive.outputs {sugar with inner := some ⟨6,[]⟩} = [] ∧
    derive.outputs {sugar with inner := none} = [] ∧
    derive.outputs {cool with head := 2} = [] ∧
    derive.outputs {cool with qualifiers := [1]} = [] ∧
    derive.outputs {cool with citations := []} = [] ∧
    derive.outputs {warm with connected := false} = [] := by decide

end Panini.Whole.WaterTone
