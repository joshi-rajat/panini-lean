import Panini.Whole.Pass
import Panini.Certified.Lineage
import Panini.Certified.FeminineDerivations
import Panini.Certified.PitchConditions
import Panini.Certified.RootFormation
import Panini.Certified.EndingChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi
import Panini.Certified.ItMarkers
import Panini.Certified.RemainingVoices

/-!
# Aunts and siblings from interpretation to accented stem

The input cites one of the four whole kin lexemes in IAST, a source
occurrence and the intended reading of the derivative. On the ordinary
branch the caller has chosen derivation and supplied the analysis of
the genitive construction. The enemy reading of bhrātṛ carries no such
requirement. The same frame can therefore test the two readings.

Follow the Kāśikā on 4.1.132–134 and 143–145, including the implied
ḍhak, both operations carried by ca, the -srīya spelling and the
independent enemy interpretation. The alternative analysis of 145
requiring a hostile descendant is outside this reading.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.133.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.144.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.145.htm

The accent tier follows the affix reading of tit in 6.1.185 and the
initial accent of n-it in 6.1.197, final udātta of k-it taddhita
in 6.1.165 and ordinary affix-initial udātta
elsewhere. The output is SLP1 at the stem stage. This omits optional
-strīya, inflection, dependent svarita and sentence effects. No other
family grants in 4.1.121–149, homonyms, additional compound members or
independent lexical overrides are claimed.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
-/

namespace Panini.Whole.KinName
open Certified Batch
open FamilyNames (Frame Descent)
open Lineage (Form Reading Site)

structure Request where
  frame : Frame
  reading : Reading := .descendant

def Kin (k : String) : Prop :=
  k = "pitṛṣvasṛ" ∨ k = "mātṛṣvasṛ" ∨ k = "svasṛ" ∨ k = "bhrātṛ"

def DomainOf (q : Request) : Prop :=
  (q.reading = .descendant ∧ Descent q.frame ∧ Kin q.frame.stem) ∨
  (q.reading = .enemy ∧ q.frame.stem = "bhrātṛ")

/-- The pair records the actual left side after any simultaneous loss
and the full marked suffix. In particular, the bare sister receives
neither of the aunt operations. -/
def Relative (k : String) (m : Form) : Prop :=
  (k = "pitṛṣvasṛ" ∧ (m = ("pitṛṣvasṛ","chaṇ") ∨ m = ("pitṛṣvas","ḍhak"))) ∨
  (k = "mātṛṣvasṛ" ∧ (m = ("mātṛṣvasṛ","chaṇ") ∨ m = ("mātṛṣvas","ḍhak"))) ∨
  (k = "svasṛ" ∧ m = ("svasṛ","cha")) ∨
  (k = "bhrātṛ" ∧ (m = ("bhrātṛ","vyat") ∨ m = ("bhrātṛ","cha")))

def Award (q : Request) (i : Nat) (m : Form) : Prop :=
  i = q.frame.source ∧
  ((q.reading = .descendant ∧ Descent q.frame ∧ Relative q.frame.stem m) ∨
   (q.reading = .enemy ∧ q.frame.stem = "bhrātṛ" ∧ m = ("bhrātṛ","vyan")))

def relatives (s : Site) :=
  let give := fun p => Lineage.generate (Lineage.attach p) s
  give (Lineage.fromKeys ["pitṛṣvasṛ"] ["chaṇ"]) ++
    Lineage.generate (Lineage.aunt "pitṛṣvasṛ") s ++
    Lineage.generate Lineage.maternal s ++
    give (Lineage.fromKeys ["svasṛ"] ["cha"]) ++
    give (Lineage.fromKeys ["bhrātṛ"] ["vyat","cha"])

private theorem plan (s : Site) (i : Nat) (m : Form) (p : Lineage.Plan) :
    (i,m) ∈ Lineage.generate p s ↔ Lineage.run p ⟨s,i,m⟩ = true := by
  simp [Lineage.run]

private theorem offer (s : Site) (i : Nat) (m : Form) (p : Lineage.Choices) :
    (i,m) ∈ Lineage.generate (Lineage.attach p) s ↔
      Lineage.offer p ⟨s,i,m⟩ = true := plan s i m _

theorem relatives_iff (s : Site) (i : Nat) (m : Form) :
    (i,m) ∈ relatives s ↔
      i = s.frame.source ∧ Descent s.frame ∧ Relative s.frame.stem m := by
  rcases m with ⟨b,a⟩
  simp only [relatives, List.mem_append, offer]
  simp only [plan, Lineage.exactPaternal.iff_spec, Lineage.exactAuntLoss.iff_spec,
    Lineage.exactMaternal.iff_spec, Lineage.exactSister.iff_spec, Lineage.exactBrother.iff_spec,
    Lineage.Grant, Lineage.Permits, Relative, Prod.mk.injEq]
  by_cases p : s.frame.stem = "pitṛṣvasṛ"
  · simp [p, and_or_left, or_and_right]
    simp [and_assoc, and_left_comm, and_comm]
  by_cases t : s.frame.stem = "mātṛṣvasṛ"
  · simp [t, or_comm, and_assoc, and_left_comm, and_comm]
  by_cases u : s.frame.stem = "svasṛ"
  · simp [u, and_assoc, and_left_comm, and_comm]
  by_cases v : s.frame.stem = "bhrātṛ"
  · simp [v, or_comm, and_or_left, or_and_right]
    simp [and_assoc, and_left_comm, and_comm]
  simp [p,t,u,v]

def grants (q : Request) : List (Nat × Form) :=
  let f := q.frame
  let m := (f.stem,"vyan")
  if Lineage.enemy ⟨f.stem,q.reading,m⟩ then [(f.source,m)]
  else if q.reading == .descendant &&
      FamilyNames.interpret ⟨f,.authorize f.source f.stem⟩
    then relatives {frame := f}
    else []

theorem grants_iff (q : Request) (i : Nat) (m : Form) :
    (i,m) ∈ grants q ↔ Award q i m := by
  cases r : q.reading with
  | descendant =>
    by_cases d : Descent q.frame <;>
      simp [grants,Lineage.exactEnemy.iff_spec,r,FamilyNames.exactDescent.iff_spec,
        FamilyNames.meaning,d,Award,relatives_iff]
  | enemy =>
    by_cases k : q.frame.stem = "bhrātṛ" <;>
      simp [grants,Lineage.exactEnemy.iff_spec,r,k,Award]
  | className | other => simp [grants,Lineage.exactEnemy.iff_spec,r,Award]

theorem progress (q : Request) : DomainOf q ↔ ∃ i m, Award q i m := by
  constructor
  · rintro (⟨h,d,a|a|a|a⟩|⟨h,a⟩)
    · exact ⟨_,_,rfl,.inl ⟨h,d,.inl ⟨a,.inl rfl⟩⟩⟩
    · exact ⟨_,_,rfl,.inl ⟨h,d,.inr (.inl ⟨a,.inl rfl⟩)⟩⟩
    · exact ⟨_,_,rfl,.inl ⟨h,d,.inr (.inr (.inl ⟨a,rfl⟩))⟩⟩
    · exact ⟨_,_,rfl,.inl ⟨h,d,.inr (.inr (.inr ⟨a,.inl rfl⟩))⟩⟩
    · exact ⟨_,_,rfl,.inr ⟨h,a,rfl⟩⟩
  · rintro ⟨i,m,_,(⟨h,d,a⟩|⟨h,a,_⟩)⟩
    · refine .inl ⟨h,d,?_⟩
      rcases a with a|a|a|a
      · exact .inl a.1
      · exact .inr (.inl a.1)
      · exact .inr (.inr (.inl a.1))
      · exact .inr (.inr (.inr a.1))
    · exact .inr ⟨h,a⟩

def choose : Pass Request Nat Form :=
  ⟨DomainOf,Award,grants,grants_iff,progress⟩

/-! ## Displacement at the same occurrence

Project the two related roles of 4.1.92 to the construction of 4.1.83.
The comparison is against these six rules only. No default derivative
is output for stems outside our domain. -/

def construction (f : Frame) : FeminineDerivations.Domain.Construction :=
  ⟨41092,⟨f.source,f.stem,.stem,f.head⟩,[⟨f.head,"apatya",.stem,f.head⟩]⟩

def ordinary (f : Frame) (xs : List (Nat × Form)) :=
  FeminineDerivations.Domain.basic ⟨construction f, xs.map (fun x => (x.1,x.2.2)),f.source,f.stem,"aṇ"⟩

theorem ordinary_iff (f : Frame) (d : Descent f) (xs : List (Nat × Form)) :
    ordinary f xs = true ↔ ∀ m, (f.source,m) ∉ xs := by
  have h : FeminineDerivations.Domain.Related (construction f) := by
    refine ⟨.inl rfl,by simp [construction],?_⟩
    simp [construction,Ne.symm d.2.1]
  rw [ordinary,FeminineDerivations.Domain.exactDefault.iff_spec,FeminineDerivations.Domain.basicSpec]
  simp only [h, true_and]
  simp [construction]
  exact ⟨fun k a b => k b a, fun k a b => k b a⟩

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.Lineage | displaced | Resolve ordinary aṇ on the actual genitive occurrence using all and only the kin grants generated for it.
theorem displaced (f : Frame) (d : Descent f) :
    ordinary f [] = true ∧ (ordinary f (grants {frame := f}) = true ↔ ¬ Kin f.stem) := by
  rw [ordinary_iff f d, ordinary_iff f d]
  refine ⟨by simp,?_⟩
  constructor
  · intro no k
    obtain ⟨i,m,h⟩ := (progress {frame := f}).mp (.inl ⟨rfl,d,k⟩)
    have a : i = f.source := h.1
    subst i
    exact no m ((grants_iff _ _ _).mpr h)
  · intro no m hm
    have u := (progress {frame := f}).mpr ⟨_,_,(grants_iff _ _ _).mp hm⟩
    exact no (u.resolve_right (by simp)).2.2

/-! ## Releasing the marked affix

Only the phonemes of these eight licensed pairs are needed. An input
stem ending in s on the ḍhak route already reflects ṛ-loss. We apply
the grade before editing the right edge, and expand the initial
aspirate on the affix side before testing vowel contact.
-/

def slp : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: xs => 'E' :: slp xs
  | 'b' :: 'h' :: xs => 'B' :: slp xs
  | 'c' :: 'h' :: xs => 'C' :: slp xs
  | 'ḍ' :: 'h' :: xs => 'Q' :: slp xs
  | 'ā' :: xs => 'A' :: slp xs
  | 'ī' :: xs => 'I' :: slp xs
  | 'ṛ' :: xs => 'f' :: slp xs
  | 'ṣ' :: xs => 'z' :: slp xs
  | 'ṇ' :: xs => 'R' :: slp xs
  | c :: xs => c :: slp xs

def encode (s : String) := String.mk (slp s.toList)

def release (cs : List Char) : List Char × List Char :=
  if cs.getLast?.any B132.isVowel then (cs,[])
  else (cs.dropLast,cs.getLast?.toList)

def expand : List Char → List Char
  | [] => []
  | c :: cs => (EndingChanges.targets.lookup c).getD [c] ++ cs

def strengthen : List Char → List Char
  | [] => []
  | c :: cs =>
    if B132.isVowel c then VerbAlternation.vrddhi c ++ cs
    else c :: strengthen cs

def grade (base marks : List Char) :=
  if marks.contains 'k' || marks.contains 'R' then strengthen base else base

def join (base ending : List Char) :=
  if base.getLast? == some 'f' && ending.head?.any B132.isVowel then base.dropLast ++ ['r']
  else base

structure Segments where
  base : String
  ending : String
  marks : List Char
  deriving DecidableEq

def sound (m : Form) : Segments :=
  let (body,marks) := release (slp m.2.toList)
  let ending := expand body
  let base := grade (slp m.1.toList) marks
  ⟨String.mk (join base ending),String.mk ending,marks⟩

/-- An independent IAST analysis. B070 edits the boundary *before*
raising the first vowel and computes the suffix by affix identity.
This also fixes the retained marker information independently of
terminal-consonant detection. Only the five reachable keys matter. -/
def identityOf : String → B070.Affix × List Char
  | "chaṇ" => (.chan,['R'])
  | "ḍhak" => (.dhak,['k'])
  | "vyat" => (.vyat,['t'])
  | "vyan" => (.vyan,['n'])
  | _ => (.cha,[])

def reference (m : Form) : Segments :=
  let (a,marks) := identityOf m.2
  let b := B070.boundary m.1 a
  let stem := if a.raises then String.mk (B070.raiseFirst b.toList) else b
  ⟨encode stem,encode a.sound,marks⟩

def Reachable (m : Form) : Prop :=
  m = ("pitṛṣvasṛ","chaṇ") ∨ m = ("pitṛṣvas","ḍhak") ∨
  m = ("mātṛṣvasṛ","chaṇ") ∨ m = ("mātṛṣvas","ḍhak") ∨
  m = ("svasṛ","cha") ∨ m = ("bhrātṛ","vyat") ∨
  m = ("bhrātṛ","cha") ∨ m = ("bhrātṛ","vyan")

theorem reaches {q i m} (h : Award q i m) : Reachable m := by
  rcases h.2 with ⟨_,_,⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩ | ⟨_,_,rfl⟩ <;>
    simp [Reachable]

theorem agrees {m : Form} (h : Reachable m) : sound m = reference m := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

/-- The same run records a source, an intervening marked form and the
actual split of the stem that supplies the accent tier. -/
def segment : Pass Request (Nat × Form) Segments where
  accepts := DomainOf
  allows q t s := Award q t.1 t.2 ∧ s = reference t.2
  run q := (choose.run q).map (fun t => (t,sound t.2))
  checked := by
    rintro q ⟨i,m⟩ s
    rw [List.mem_map]
    constructor
    · rintro ⟨t,h,w⟩
      have a := (Prod.mk.inj w).1
      subst t
      have b := (grants_iff q i m).mp h
      exact ⟨b,(Prod.mk.inj w).2.symm.trans (agrees (reaches b))⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(i,m),(grants_iff q i m).mpr h,Prod.ext rfl (agrees (reaches h))⟩
  progress := by
    intro q
    rw [progress]
    exact ⟨fun ⟨i,m,h⟩ => ⟨(i,m),_,h,rfl⟩,fun ⟨t,_,h,_⟩ => ⟨t.1,t.2,h⟩⟩

/-! ## Accent competition

There are five marked suffixes and four distinct grounds for placement.
All predicates concern the *same* surviving text and retained it log.
The default applies to cha and chaṇ. Retroflex ṇ is not dental n.
-/
open AccentBases (Ask word seats readTone)
open B132 (Pattern nuclei)

def tier (s : Segments) : AccentBases.Form :=
  {base := s.base, ending := s.ending, markers := s.marks, taddhita := true}

inductive Ground where
  | affix | tit | nit | kit
  deriving DecidableEq

def Ready (s : Segments) : Prop :=
  0 < nuclei s.ending ∧ s.marks ∈ [[],['R'],['t'],['n'],['k']]

def ready (s : Segments) :=
  decide (0 < nuclei s.ending) && [[],['R'],['t'],['n'],['k']].contains s.marks

theorem ready_iff (s : Segments) : ready s = true ↔ Ready s := by
  simp [ready,Ready]

def Accent (s : Segments) (g : Ground) (p : Pattern) : Prop :=
  let a : Ask := ⟨tier s,p⟩
  match g with
  | .affix => (s.marks = [] ∨ s.marks = ['R']) ∧ AccentBases.Peak a (nuclei s.base)
  | .tit => PitchConditions.Falling a
  | .nit => AccentBases.Nasal a
  | .kit => AccentBases.KitSecondary a

def checks (s : Segments) (g : Ground) (p : Pattern) :=
  let a : Ask := ⟨tier s,p⟩
  match g with
  | .affix => (s.marks.isEmpty || s.marks == ['R']) &&
      AccentBases.put a (nuclei s.base)
  | .tit => PitchConditions.falling a
  | .nit => AccentBases.nasal a
  | .kit => AccentBases.markedSecondary a 'k'

theorem checks_iff (s : Segments) (g : Ground) (p : Pattern) :
    checks s g p = true ↔ Accent s g p := by
  cases g
  · simp [checks,Accent,AccentBases.put_iff]
  · exact PitchConditions.exactFalling.iff_spec _
  · exact AccentBases.exactNasals.iff_spec _
  · exact AccentBases.exactKitSecondary.iff_spec _

def winner (s : Segments) :=
  if s.marks.contains 't' then Ground.tit
  else if s.marks.contains 'n' then .nit
  else if s.marks.contains 'k' then .kit
  else .affix

def contour (s : Segments) (g : Ground) : Pattern :=
  let xs := word (tier s)
  let i := (seats s.base).length
  let act := match g with
    | .affix => B130.place .acute i xs
    | .tit => B130.place .falling i xs
    | .nit => B130.place .acute 0 xs
    | .kit => B130.place .acute (xs.length-1) xs
  act.map readTone

/-- Positivity of the realized ending puts the default and every
exception in bounds. The winner is unique even for arbitrary strings
with one of the five possible logs and a vocalic ending. -/
theorem placement (s : Segments) (h : Ready s) (g : Ground) (p : Pattern) :
    Accent s g p ↔ g = winner s ∧ p = contour s g := by
  have b : nuclei s.base < (word (tier s)).length := by
    rw [AccentBases.size_iff,AccentBases.size]
    exact Nat.lt_add_of_pos_right h.1
  have n : 0 < (word (tier s)).length := Nat.lt_of_le_of_lt (Nat.zero_le _) b
  have k : (word (tier s)).length - 1 < (word (tier s)).length := by omega
  rw [← checks_iff]
  simp only [Ready,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h.2 with e|e|e|e|e <;> cases g <;>
    simp [checks,winner,contour,PitchConditions.falling,AccentBases.nasal,
      AccentBases.markedSecondary,AccentBases.initial,AccentBases.ult,AccentBases.choose,
      AccentBases.put,show (tier s).elided = false from rfl,
      show (tier s).taddhita = true from rfl,show (tier s).markers = s.marks from rfl,
      show (tier s).base = s.base from rfl,e,AccentBases.lengthSeats,b,n,k]

abbrev Stem := String × Pattern

def Recorded (s : Segments) (g : Ground) (o : Stem) : Prop :=
  Ready s ∧ o.1 = s.base ++ s.ending ∧ Accent s g o.2

def utter (s : Segments) : List (Ground × Stem) :=
  if ready s then
    let g := winner s
    [(g,s.base ++ s.ending,contour s g)]
  else []

theorem utter_iff (s : Segments) (g : Ground) (o : Stem) :
    (g,o) ∈ utter s ↔ Recorded s g o := by
  rcases o with ⟨k,p⟩
  by_cases h : Ready s
  · simp only [utter,ready_iff,h,if_true,List.mem_singleton,Prod.mk.injEq,
      Recorded,placement s h,true_and]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl,rfl,rfl⟩
  · simp [utter,ready_iff,h,Recorded]

def voice : Pass Segments Ground Stem where
  accepts := Ready
  allows := Recorded
  run := utter
  checked := utter_iff
  progress := by
    intro s
    constructor
    · intro h
      exact ⟨winner s,(_,contour s (winner s)),h,rfl,(placement s h _ _).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem audible : segment.Feeds voice := by
  intro q t s h
  have e : s = reference t.2 := h.2
  rw [e]
  change Ready _
  rw [← ready_iff]
  generalize hm : t.2 = m
  have a := reaches h.1
  rw [hm] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

abbrev Path := (Nat × Form) × Segments × Ground
def grammar : Pass Request Path Stem := segment.chain voice audible

def Derives (q : Request) (t : Path) (o : Stem) : Prop :=
  Award q t.1.1 t.1.2 ∧ t.2.1 = reference t.1.2 ∧
  o.1 = t.2.1.base ++ t.2.1.ending ∧ Accent t.2.1 t.2.2 o.2

-- connects: Panini.Certified.Lineage | Panini.Certified.PitchConditions | exact | Match source occurrence and reading to a marked form, the independently rendered stem and its licensed accent, including the two homographic vya branches.
theorem exact (q : Request) (t : Path) (o : Stem) :
    (t,o) ∈ grammar.run q ↔ Derives q t o := by
  rw [grammar.checked]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h =>
    ⟨⟨h.1,h.2.1⟩,audible q t.1 t.2.1 ⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem outputs (q : Request) (o : Stem) :
    o ∈ grammar.outputs q ↔ ∃ t, Derives q t o := by
  rw [grammar.realizes]
  simp only [← exact,grammar.checked]

theorem productive (q : Request) : grammar.run q ≠ [] ↔ DomainOf q :=
  (grammar.productive q).symm

/-! ## Check the sound changes against the individual sound rules

The renderer above agrees with the IAST derivation. For each actual
path we can also reconstruct the operation sites in the distinct
alphabets used by the local rules. Only the five suffix citations
occur here. In particular the reserved ch and ḍh of 1.3.7 survive
to undergo 7.1.2.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

def alphabet : Char → Panini.Sound
  | 'C' => .ch | 'Q' => .«ḍh» | 'R' => .«ṇ»
  | 'k' => .k | 'v' => .v | 'y' => .y
  | 't' => .t | 'n' => .n | _ => .a

def phone : Char → B008.Phone
  | 'C' => .c (.stop .palatal .voicelessAsp)
  | 'Q' => .c (.stop .retroflex .voicedAsp)
  | 'R' => .c (.stop .retroflex .nasal)
  | 'k' => .c (.stop .velar .voiceless)
  | 'v' => .c .v | 'y' => .c .y
  | 't' => .c (.stop .dental .voiceless)
  | 'n' => .c (.stop .dental .nasal)
  | _ => B008.oral .a

def Marking (cs body marks : List Char) : Prop :=
  let first : RemainingVoices.MarkQuery :=
    ⟨.affix .other,true,cs.map alphabet,0,alphabet (cs.headD 'a')⟩
  let last : ItMarkers.Site :=
    {domain := .affix true false, text := cs.map phone, pos := cs.length - 1,
      span := (cs.getLast?.toList).map phone}
  ¬ RemainingVoices.markSpec first ∧ cs = body ++ marks ∧
  if marks = [] then ¬ ItMarkers.finalSpec last
  else ItMarkers.finalSpec last ∧ ItMarkers.deletionSpec
    ⟨(body.map fun c => .sound (phone c)) ++ (marks.map fun c => .it (phone c) []),
      body.map phone⟩

def Expansion (body ending : List Char) : Prop :=
  if body.head? = some 'v' then ending = body
  else EndingChanges.InitialChange ⟨.otherAffix,body,[],ending⟩

def Grading (original raised : List Char) (s : Segments) : Prop :=
  let onset := original.takeWhile (fun c => !B132.isVowel c)
  let vowelsOn := original.drop onset.length
  let marks := s.marks.filterMap fun c =>
    if c == 'R' then some VerbAlternation.Mark.nn
    else if c == 'k' then some .k else none
  let affix : VerbAlternation.Suffix := {cls := .taddhita,text := s.ending.toList,marks}
  let q : VerbAlternation.Site :=
    {left := onset,trial := vowelsOn.headD ' ',right := vowelsOn.tail,a := affix,out := raised}
  if 'R' ∈ s.marks then VerbAlternation.Initial q
  else if 'k' ∈ s.marks then VerbAlternation.Kit q
  else raised = original

def Contact (raised : List Char) (s : Segments) : Prop :=
  if raised.getLast? = some 'f' ∧ s.ending.toList.head? = some 'I' then
    s.base.toList = raised.dropLast ++ ['r'] ∧
      Sandhi.BeforeVowel Sandhi.yanRows
        ⟨Sandhi.basic .«ṛ»,Sandhi.ii,true,[Sandhi.basic .r,Sandhi.ii]⟩
  else s.base.toList = raised

def Operations (m : Form) (s : Segments) : Prop :=
  ∃ body raised,
    Marking (slp m.2.toList) body s.marks ∧ Expansion body s.ending.toList ∧
    Grading (slp m.1.toList) raised s ∧ Contact raised s

theorem replay {m : Form} (h : Reachable m) : Operations m (reference m) := by
  refine ⟨(release (slp m.2.toList)).1, grade (slp m.1.toList) (reference m).marks,?_⟩
  simp only [Marking, Expansion, Grading, Contact, ← RemainingVoices.exactCutu.iff_spec,
    ← ItMarkers.exactFinal.iff_spec, ← ItMarkers.exactDeletion.iff_spec,
    ← EndingChanges.exactInitial.iff_spec, ← VerbAlternation.exactInitial.iff_spec,
    ← VerbAlternation.exactKit.iff_spec, ← Sandhi.exactGlide.iff_spec]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

-- connects: Panini.Certified.EndingChanges | Panini.Certified.VerbAlternation | sound_path | Replay the same marked ending, deletion, expansion, first-vowel grade and contact underlying the actual accent sites, in both directions.
theorem sound_path (q : Request) (t : Path) (o : Stem) :
    (t,o) ∈ grammar.run q ↔ Derives q t o ∧ Operations t.1.2 t.2.1 := by
  rw [exact]
  exact ⟨fun h => ⟨h,by rw [h.2.1]; exact replay (reaches h.1)⟩,And.left⟩

/-! ## When the earlier affix accent survives

Check 3.1.3 on the surviving suffix, encoding consonants as gaps
in the vowel tier. The comparison uses the actual number of nuclei
on the left after yaṇ. A low here is the absence of an independent
accent at this stage.
-/

def suffixInput (s : Segments) : RootFormation.Accent :=
  ⟨s.ending.toList.map (fun c =>
    if B132.isVowel c then B032.Sound.vowel c else .consonant c), false,false⟩

def readMark : B032.Marked → Option B132.Tone
  | (.consonant _,_) => none
  | (.vowel _,some .udatta) => some .udatta
  | (.vowel _,_) => some .low

def Unchanged (s : Segments) (p : Pattern) : Prop :=
  ∃ ys, RootFormation.acuteReading ⟨suffixInput s,ys⟩ ∧
    p = B132.lows (nuclei s.base) ++ ys.filterMap readMark

private theorem unchanged_iff (s : Segments) (p : Pattern) :
    Unchanged s p ↔ p = B132.lows (nuclei s.base) ++
      (B032.markFirst .udatta (suffixInput s).sounds).filterMap readMark := by
  simp [Unchanged,← RootFormation.exactAcute.iff_spec,RootFormation.run_iff,RootFormation.marked]

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | retained | Characterize exactly which kin suffixes retain the ordinary initial affix accent on their realized vowel tier.
theorem retained {q : Request} {t : Path} {o : Stem} (h : (t,o) ∈ grammar.run q) :
    Unchanged t.2.1 o.2 ↔ t.1.2.2 = "cha" ∨ t.1.2.2 = "chaṇ" := by
  obtain ⟨⟨i,m⟩,s,g⟩ := t
  obtain ⟨a,e,_,p⟩ := (exact _ _ _).mp h
  change s = reference m at e
  subst s
  have w : Ready (reference m) := audible q (i,m) _ ⟨a,rfl⟩
  obtain ⟨u,v⟩ := (placement _ w g _).mp p
  change Unchanged (reference m) o.2 ↔ m.2 = "cha" ∨ m.2 = "chaṇ"
  rw [v,u,unchanged_iff]
  have b : Reachable m := reaches a
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-! ## Reading an accented stem back

The enemy expression has an initial independent udātta. Every
descendant in this fragment has at least one low base nucleus before
the affix. The decoder tests this distinction and verifies the
*entire* spelling and tier on just the predicted branch.
-/

def pronounced (m : Form) : Stem :=
  let s := reference m
  (s.base ++ s.ending,contour s (winner s))

theorem realized (q : Request) (o : Stem) :
    o ∈ grammar.outputs q ↔
      ∃ m, Award q q.frame.source m ∧ o = pronounced m := by
  rw [outputs]
  constructor
  · rintro ⟨⟨⟨i,m⟩,s,g⟩,a,e,k,p⟩
    change s = reference m at e
    subst s
    have b : i = q.frame.source := a.1
    subst i
    have h : Ready (reference m) := audible q (q.frame.source,m) _ ⟨a,rfl⟩
    obtain ⟨u,v⟩ := (placement _ h g _).mp p
    exact ⟨m,a,Prod.ext k (by rw [v,u]; rfl)⟩
  · rintro ⟨m,a,rfl⟩
    have h : Ready (reference m) := audible q (q.frame.source,m) _ ⟨a,rfl⟩
    exact ⟨((q.frame.source,m),reference m,winner (reference m)),a,rfl,rfl,
      (placement _ h _ _).mpr ⟨rfl,rfl⟩⟩

def predict (p : Pattern) :=
  if p.head? == some .udatta then Reading.enemy else .descendant

theorem recover {q : Request} {o : Stem} (h : o ∈ grammar.outputs q) :
    predict o.2 = q.reading := by
  obtain ⟨m,a,rfl⟩ := (realized q o).mp h
  rcases a.2 with ⟨e,_,⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩ | ⟨e,_,rfl⟩ <;>
    rw [e] <;> rfl

def read (f : Frame) (o : Stem) : Option Reading :=
  let r := predict o.2
  if (grammar.outputs ⟨f,r⟩).contains o then some r else none

-- connects: Panini.Certified.AccentBases | Panini.Certified.Lineage | read_iff | Recover the reading from the initial accent and validate the complete stem against exactly that branch of the same input frame.
theorem read_iff (f : Frame) (o : Stem) (r : Reading) :
    read f o = some r ↔ o ∈ grammar.outputs ⟨f,r⟩ := by
  unfold read
  simp only [List.contains_iff_mem]
  split
  · rename_i h
    exact ⟨fun e => (Option.some.inj e) ▸ h,fun u => congrArg some (recover u)⟩
  · rename_i h
    refine ⟨by simp,fun u => ?_⟩
    have k : predict o.2 = r := recover u
    rw [k] at h
    exact False.elim (h u)

/-- Exact ambiguity after forgetting accent. The reading can change
with the base and even the case analysis held fixed. -/
theorem overlap (f : Frame) (w : String) :
    ((∃ p, (w,p) ∈ grammar.outputs ⟨f,.descendant⟩) ∧
     (∃ p, (w,p) ∈ grammar.outputs ⟨f,.enemy⟩)) ↔
    Descent f ∧ f.stem = "bhrātṛ" ∧ w = "BrAtfvya" := by
  constructor
  · rintro ⟨⟨p,h⟩,⟨u,k⟩⟩
    obtain ⟨_,⟨_,d | e⟩,_⟩ := (realized _ _).mp h
    · obtain ⟨_,⟨_,a | ⟨_,b,rfl⟩⟩,g⟩ := (realized _ _).mp k
      · cases a.1
      · exact ⟨d.2.1,b,congrArg Prod.fst g⟩
    · cases e.1
  · rintro ⟨d,b,rfl⟩
    exact ⟨⟨[.low,.low,.svarita],(realized _ _).mpr
      ⟨("bhrātṛ","vyat"),⟨rfl,.inl ⟨rfl,d,.inr (.inr (.inr ⟨b,.inl rfl⟩))⟩⟩,rfl⟩⟩,
      ⟨[.udatta,.low,.low],(realized _ _).mpr
        ⟨("bhrātṛ","vyan"),⟨rfl,.inr ⟨rfl,b,rfl⟩⟩,rfl⟩⟩⟩

/-! ## Termination and branch bound

The search makes five finite list queries or one independent query.
The encoding and grade scans recurse on proper tails. Both passes
use terminating list operations, with no open-ended rule iteration.
-/

private theorem relatives_bound (s : Site) : (relatives s).length ≤ 2 := by
  cases h : FamilyNames.related s.frame with
  | false => simp [relatives,Lineage.generate,h]
  | true =>
    by_cases a : s.frame.stem = "pitṛṣvasṛ"
    · simp [relatives,Lineage.generate,h,Lineage.attach,Lineage.fromKeys,Lineage.whenTrue,
        Lineage.aunt,Lineage.maternal,Lineage.update,a]
    by_cases b : s.frame.stem = "mātṛṣvasṛ"
    · simp [relatives,Lineage.generate,h,Lineage.attach,Lineage.fromKeys,Lineage.whenTrue,
        Lineage.aunt,Lineage.maternal,Lineage.update,b]
    by_cases c : s.frame.stem = "svasṛ"
    · simp [relatives,Lineage.generate,h,Lineage.attach,Lineage.fromKeys,Lineage.whenTrue,
        Lineage.aunt,Lineage.maternal,Lineage.update,c]
    by_cases d : s.frame.stem = "bhrātṛ" <;>
      simp [relatives,Lineage.generate,h,Lineage.attach,Lineage.fromKeys,Lineage.whenTrue,
        Lineage.aunt,Lineage.maternal,Lineage.update,a,b,c,d]

private theorem pass_bound (xs : List Segments) :
    (xs.flatMap voice.outputs).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a : (voice.outputs x).length ≤ 1 := by
      cases h : ready x <;> simp [Pass.outputs,voice,utter,h]
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem bounded (q : Request) : (grammar.run q).length ≤ 2 := by
  have h : (grants q).length ≤ 2 := by
    simp only [grants]
    split
    · simp
    · split
      · exact relatives_bound _
      · decide
  have a : (grammar.outputs q).length ≤ 2 := by
    rw [grammar,Pass.outputs_chain]
    exact Nat.le_trans (pass_bound _) (by simpa [segment,Pass.outputs,choose] using h)
  simpa [Pass.outputs] using a

/-! ## Witnesses and counterexamples -/

private def brother : Frame := {stem := "bhrātṛ"}

theorem two_readings :
    grammar.outputs ⟨brother,.descendant⟩ =
      [("BrAtfvya",[.low,.low,.svarita]),("BrAtrIya",[.low,.udatta,.low])] ∧
    grammar.outputs ⟨brother,.enemy⟩ =
      [("BrAtfvya",[.udatta,.low,.low])] := by decide

theorem sister_and_aunts :
    grammar.outputs {frame := {stem := "svasṛ"}} =
      [("svasrIya",[.low,.udatta,.low])] ∧
    grammar.outputs {frame := {stem := "pitṛṣvasṛ"}} =
      [("pEtfzvasrIya",[.low,.low,.low,.udatta,.low]),
       ("pEtfzvaseya",[.low,.low,.low,.low,.udatta])] ∧
    grammar.outputs {frame := {stem := "mātṛṣvasṛ"}} =
      [("mAtfzvasrIya",[.low,.low,.low,.udatta,.low]),
       ("mAtfzvaseya",[.low,.low,.low,.low,.udatta])] := by decide

/-- Reject a broken dependency for descent only. Reject initial
accent on the wrong realization, default pitch on vya, an unremoved
vocalic ṛ before eya, and a mere ending match in the wrong lexeme. -/
theorem controls :
    grammar.outputs ⟨{brother with governor := 9},.descendant⟩ = [] ∧
    grammar.outputs ⟨{brother with governor := 9},.enemy⟩ =
      [("BrAtfvya",[.udatta,.low,.low])] ∧
    read brother ("BrAtrIya",[.udatta,.low,.low]) = none ∧
    read brother ("BrAtfvya",[.low,.low,.udatta]) = none ∧
    read {stem := "pitṛṣvasṛ"} ("pEtfzvasfeya",[.low,.low,.low,.low,.low,.udatta]) = none ∧
    grammar.outputs ⟨{stem := "svasṛ"},.enemy⟩ = [] ∧
    grammar.outputs {frame := {stem := "mātṛ"}} = [] := by decide

end Panini.Whole.KinName
