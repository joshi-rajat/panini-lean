import Panini.Whole.Pass
import Panini.Certified.CaseCompounds
import Panini.Certified.Coordination
import Panini.Certified.AccentRemainders
import Panini.Certified.FirstAccent
import Panini.Certified.FinalAccent
import Panini.Derivation.RecitedAccent

/-!
# Cloth in a simile, praise, and the pejorative particle

The joined branch of two positive nominatives, or a pair before suP.
The lexical slice is the first members in the examples below and the
two disyllables cela and cīra. Semantic units, transferred reference,
distinct grounds, the subject and qualities of a comparison, explicit
quality words, praise and censure of a particular ground are supplied.
For early ku the occurrence IDs are 0,1. Only its indeclinable use
before cela is in scope, with a dependency in either direction and no
finite member. Neither gati nor prādi is at issue. The other readings
are nominal. Parama is restricted to praise here. In the nominal input
the compared term or laudatory modifier is submitted on the left.

* Kāśikā on 2.1.56 (an open vyāghrādi list, subject first, unexpressed
  quality) and 61 (praise, parama first).
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* 6.2.126 explicitly invokes 2.1.56. Nyāsa on 127 extends that analysis
  to vastra-cīra. Use the accented Puṣpā readings for kambala and the
  two literal parama contrasts.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.127.htm
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* Early compulsory ku under 2.2.18 and retained lexical high under 6.2.2.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.2.htm
* Kāśikā and Nyāsa under 6.2.130 explicitly entertain both accents on
  ku-cela and award the first by pūrvavipratiṣedha. The strict local
  126 certificate requires a comparison. We do not turn the particle
  into a compared noun. The additional contender reported at 130 can
  be included or removed without changing any licensed output.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.130.htm
* General compound-final udātta, the remaining alternative.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm

Assume ordinary inner ending loss, unchanged stems and no competing
accent outside these readings. No genitive (including 6.2.135), free
phrase, other comparison types, outer inflection or sentence accents.
The stem and primary tier precede dependent tones. Additional combinations
of the lexical inputs are conditional predictions on the supplied senses.
Only the examples marked as cited below are attributed to the commentary.
-/

namespace Panini.Whole.ClothTone

open Batch Certified Derivation
open B132 (acute nuclei Pattern)
open B163 (Stem)
open Grammar.Phonemes (slp)
open Integration.Nasal (spell)

inductive First where
  | vastra | pata | kambala | putra | bharya | parama | ku
  deriving DecidableEq

inductive Cloth where
  | cira | cela
  deriving DecidableEq

def First.body : First → Stem
  | .vastra => [.listed .v,.listed .a,.listed .s,.listed .t,.listed .r,.listed .a]
  | .pata => [.listed .p,.listed .a,.listed .«ṭ»,.listed .a]
  | .kambala => [.listed .k,.listed .a,.listed .m,.listed .b,.listed .a,.listed .l,.listed .a]
  | .putra => [.listed .p,.listed .u,.listed .t,.listed .r,.listed .a]
  | .bharya => [.listed .bh,.aa,.listed .r,.listed .y,.aa]
  | .parama => [.listed .p,.listed .a,.listed .r,.listed .a,.listed .m,.listed .a]
  | .ku => [.listed .k,.listed .u]

def Cloth.body : Cloth → Stem
  | .cira => [.listed .c,.ii,.listed .r,.listed .a]
  | .cela => [.listed .c,.listed .e,.listed .l,.listed .a]

structure Fact where
  unitId : Nat
  referent : Nat
  ground : Nat

structure Input where
  x : First
  y : Cloth
  a : Fact
  b : Fact
  compared : Bool := false
  standards : List Nat := []
  expressed : List Nat := []
  laud : List Nat := []
  blame : List Nat := []
  edges : List (Nat × Nat) := []
  indeclinable : List Nat := []
  finite : List Nat := []

/-- The lexical references identify the two commentarial extensions
of the open list independently of the presence of comparison. -/
def sourceRef : Cloth → Nat
  | .cela => 126
  | .cira => 127

def nominals (i : Input) : CaseCompounds.Query :=
  {left := {key := spell i.x.body, unitId := i.a.unitId, vibhakti := .nom,
            object := i.a.referent, ground := i.a.ground,
            senses := (if i.compared then [.compared] else []) ++
              i.laud.map CaseCompounds.Sense.praise},
   right := {key := spell i.y.body, unitId := i.b.unitId, vibhakti := .nom,
             object := i.b.referent, ground := i.b.ground, gender := .neuter,
             senses := i.standards.map CaseCompounds.Sense.standard,
             vyaghradiRefs := [sourceRef i.y]},
   context := {expressedTraits := i.expressed},
   result := .tatpurusa .left .right}

def early (i : Input) : Coordination.Query Coordination.Particle :=
  ⟨⟨⟨⟨⟨0,spell i.x.body,none⟩,⟨1,spell i.y.body,none⟩,i.edges⟩,i.finite⟩,
     i.indeclinable,[],[],[]⟩,.join .tatpurusa [0,1]⟩

inductive Link where
  | simile | praise | particle
  deriving DecidableEq

def similar (i : Input) :=
  i.x != .ku && i.x != .parama &&
    CaseCompounds.run .shared CaseCompounds.silent (nominals i)

def commends (i : Input) :=
  CaseCompounds.run .shared CaseCompounds.praiseFirst (nominals i)

def modifies (i : Input) := i.y == .cela && Coordination.particleRun (early i)

def Shared (i : Input) :=
  i.a.unitId = i.b.unitId ∧ i.a.referent = i.b.referent ∧ i.a.ground ≠ i.b.ground

def Simile (i : Input) :=
  i.x ≠ .ku ∧ i.x ≠ .parama ∧ Shared i ∧ i.compared = true ∧
    (∃ q, q ∈ i.standards) ∧ i.expressed = []

def Praise (i : Input) :=
  i.x = .parama ∧ Shared i ∧ i.b.ground ∈ i.laud

def Ku (i : Input) :=
  i.x = .ku ∧ i.y = .cela ∧ 0 ∈ i.indeclinable ∧
    ((0,1) ∈ i.edges ∨ (1,0) ∈ i.edges) ∧ 0 ∉ i.finite ∧ 1 ∉ i.finite

def Joins (i : Input) : Link → Prop
  | .simile => Simile i
  | .praise => Praise i
  | .particle => Ku i

def Domain (i : Input) := Simile i ∨ Praise i ∨ Ku i

private theorem fixed (p : CaseCompounds.Condition) (i : Input) :
    CaseCompounds.Licenses .shared p (nominals i) ↔
      Shared i ∧ p (nominals i).context (nominals i).left (nominals i).right := by
  constructor
  · rintro ⟨u,v,_,eq,⟨w,h,k,d⟩,hp,e | ⟨e,_⟩⟩
    · change CaseCompounds.Result.tatpurusa .left .right = .tatpurusa u v at e
      cases e
      exact ⟨⟨eq,h.trans k.symm,d⟩,hp⟩
    · cases e
  · rintro ⟨⟨eq,h,d⟩,hp⟩
    exact ⟨.left,.right,by decide,eq,⟨_,h,rfl,d⟩,hp,.inl rfl⟩

theorem similar_iff (i : Input) : similar i = true ↔ Simile i := by
  have silent : (∀ n, n ∉ i.expressed) ↔ i.expressed = [] := by
    cases i.expressed with
    | nil => simp
    | cons n _ =>
      exact ⟨fun h => False.elim (h n List.mem_cons_self),fun h => by cases h⟩
  have subject : CaseCompounds.Sense.compared ∈ (nominals i).left.senses ↔
      i.compared = true := by
    cases h : i.compared <;> simp [nominals,h]
  simp only [similar,Bool.and_eq_true,bne_iff_ne,CaseCompounds.exactSilent.iff_spec,
    fixed,CaseCompounds.Silent,subject]
  simp [nominals,silent,Simile,and_left_comm,and_assoc,and_comm]

theorem commends_iff (i : Input) : commends i = true ↔ Praise i := by
  have entry : (CaseCompounds.Named (nominals i).left "sat" ∨
      CaseCompounds.Named (nominals i).left "mahat" ∨
      CaseCompounds.Named (nominals i).left "parama" ∨
      CaseCompounds.Named (nominals i).left "uttama" ∨
      CaseCompounds.Named (nominals i).left "utkṛṣṭa") ↔ i.x = .parama := by
    simp only [CaseCompounds.Named,nominals,and_true]
    cases i.x <;> decide
  rw [commends,CaseCompounds.exactPraiseFirst.iff_spec,fixed]
  simp only [CaseCompounds.PraiseFirst,entry]
  cases h : i.compared <;>
    simp [CaseCompounds.Praises,CaseCompounds.NonClass,nominals,h,Praise,and_left_comm,
      and_assoc,and_comm]

theorem modifies_iff (i : Input) : modifies i = true ↔ Ku i := by
  have ku : spell i.x.body = "ku" ↔ i.x = .ku := by cases i.x <;> decide
  simp [modifies,Coordination.exactParticles.iff_spec,Coordination.particleSpec,
    Coordination.Compatible,Coordination.Pair.ids,early,ku,Ku,and_assoc,and_comm,and_left_comm]

def form (i : Input) : Option Link :=
  if similar i then some .simile
  else if commends i then some .praise
  else if modifies i then some .particle
  else none

theorem exclusive {i : Input} {k l : Link} (a : Joins i k) (b : Joins i l) : k = l := by
  cases k <;> cases l <;> try rfl
  · exact (a.2.1 b.1).elim
  · exact (a.1 b.1).elim
  · exact (b.2.1 a.1).elim
  · have e := a.1.symm.trans b.1
    cases e
  · exact (b.1 a.1).elim
  · have e := a.1.symm.trans b.1
    cases e

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.Coordination | form_iff | One pair yields exactly the admissible nominal comparison, commendation or independently licensed ku construction.
theorem form_iff (i : Input) (l : Link) : form i = some l ↔ Joins i l := by
  unfold form
  split
  · next h =>
    have a : Joins i .simile := (similar_iff i).mp h
    exact ⟨fun e => Option.some.inj e ▸ a,fun b => congrArg some (exclusive a b)⟩
  · next h =>
    split
    · next k =>
      have a : Joins i .praise := (commends_iff i).mp k
      exact ⟨fun e => Option.some.inj e ▸ a,fun b => congrArg some (exclusive a b)⟩
    · next k =>
      split
      · next v =>
        have a : Joins i .particle := (modifies_iff i).mp v
        exact ⟨fun e => Option.some.inj e ▸ a,fun b => congrArg some (exclusive a b)⟩
      · next v =>
        have a := mt (similar_iff i).mpr h
        have b := mt (commends_iff i).mpr k
        have c := mt (modifies_iff i).mpr v
        cases l <;> simp [Joins,a,b,c]

def width (i : Input) := WordAccent.width i.x.body
def whole (i : Input) := i.x.body ++ i.y.body
def text (i : Input) := slp (whole i)

theorem width_pos (i : Input) : 0 < width i := by
  unfold width
  cases i.x <;> decide

theorem total (i : Input) : nuclei (text i) = width i + 2 := by
  rw [text,WordAccent.nuclei_count,whole,WordAccent.width_append]
  have h : WordAccent.width i.y.body = 2 := by cases i.y <;> rfl
  rw [h]
  rfl

def ordinary (i : Input) (l : Link) : AccentRemainders.Samasa :=
  ⟨⟨{base := text i},acute (width i + 1) 0⟩,
   if l == .particle then .nityaHeading else .elsewhere,slp i.y.body,[]⟩

theorem ordinary_ok (i : Input) (l : Link) :
    AccentRemainders.compound (ordinary i l) = true := by
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨?_,?_,?_,?_⟩
  · cases l <;> simp [ordinary]
  · change nuclei (text i) ≠ 0
    rw [total]
    omega
  · change nuclei (text i) - 1 < nuclei (text i) + 0
    rw [total]
    omega
  · change acute (width i + 1) 0 =
      acute (nuclei (text i) - 1) (nuclei (text i) + 0 - (nuclei (text i) - 1) - 1)
    rw [total]
    congr 1 <;> omega

/-- Absolute accent assignments consult member widths, lexical identity,
comparison direction and the ground faulted. Unread lexical slots are low. -/
def frame (i : Input) (l : Link) : FinalAccent.Frame :=
  {left := ⟨spell i.x.body,⟨.low,.low⟩,List.replicate (width i - 1) ⟨.low,.low⟩⟩,
   right := ⟨spell i.y.body,⟨.low,.low⟩,[⟨.low,.low⟩]⟩,
   kind := .tatpurusa, karmadharaya := l != .particle,
   comparison := if l == .simile then .secondStandard else .none,
   censure := i.blame.contains i.a.ground}

def convert : B132.Tone → FinalAccent.Pitch
  | .udatta => .high | .low => .low | .svarita => .svarita

def joint (i : Input) (l : Link) : FinalAccent.Query :=
  ⟨frame i l,(acute (width i) 1).map convert⟩

def strict (i : Input) (l : Link) :=
  FinalAccent.run .rightFirst FinalAccent.disparage (joint i l) ||
    FinalAccent.run .rightFirst FinalAccent.cloth (joint i l)

def Marked (i : Input) := i.y = .cira ∨ i.a.ground ∈ i.blame

theorem strict_iff (i : Input) (l : Link) :
    strict i l = true ↔ l = .simile ∧ Marked i := by
  have shape : FinalAccent.Pattern .rightFirst (frame i l) (joint i l).tones := by
    rw [FinalAccent.pattern_iff]
    simp only [joint,FinalAccent.score,FinalAccent.mute,FinalAccent.Member.all,
      frame,width]
    cases i.x <;> rfl
  have site : (joint i l).b = frame i l := rfl
  simp only [strict,Bool.or_eq_true,FinalAccent.exactDisparage.iff_spec,
    FinalAccent.exactCloth.iff_spec,FinalAccent.Assign,site,shape,and_true]
  have tag : (frame i l).comparison = .secondStandard ↔ l = .simile := by
    cases l <;> simp [frame]
  have key : (frame i l).right.key = match i.y with
      | .cira => "cīra" | .cela => "cela" := by
    simp only [frame]
    cases i.y <;> rfl
  simp only [tag,key]
  cases h : i.y <;> simp [h,Marked,frame,and_comm]

def preserved (i : Input) (l : Link) :=
  l == .particle && FirstAccent.run FirstAccent.firstClasses .retain
    ⟨{first := spell i.x.body,second := spell i.y.body},
      [FirstAccent.high],2,[FirstAccent.high,none,none]⟩

theorem preserved_iff (i : Input) (l : Link) (h : Joins i l) :
    preserved i l = true ↔ l = .particle := by
  cases l with
  | simile | praise => simp [preserved]
  | particle =>
    have x : i.x = .ku := h.1
    have y : i.y = .cela := h.2.1
    rw [preserved,Bool.and_eq_true,FirstAccent.exactFirstClasses.iff_spec,x,y]
    exact iff_of_true ⟨rfl,.inl rfl,.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      ⟨.udatta,List.mem_cons_self⟩,⟨[none,none],(FirstAccent.low_iff ..).mpr rfl,rfl⟩⟩ rfl

/-- The vṛtti's additional ku-cela contender has the same right initial
target as 126. Keep it separate from the comparison-based proposal. -/
def contender (i : Input) (l : Link) (includeKu : Bool) :=
  strict i l || (includeKu && l == .particle && i.x == .ku && i.y == .cela)

def winner (i : Input) (l : Link) (includeKu : Bool) :=
  if preserved i l then acute 0 2
  else if contender i l includeKu then acute (width i) 1
  else acute (width i + 1) 0

def Pitched (i : Input) (l : Link) (t : Pattern) :=
  (l = .particle ∧ t = acute 0 2) ∨
  (l = .simile ∧ Marked i ∧ t = acute (width i) 1) ∨
  ((l = .praise ∨ l = .simile ∧ ¬ Marked i) ∧ t = acute (width i + 1) 0)

-- connects: Panini.Certified.FirstAccent | Panini.Certified.FinalAccent | winner_iff | The ku retention defeats a competing head peak. Only a qualifying nominal simile can displace the ordinary final peak to the first vowel of the cloth word.
theorem winner_iff (i : Input) (l : Link) (b : Bool) (t : Pattern) (h : Joins i l) :
    t = winner i l b ↔ Pitched i l t := by
  simp only [winner,preserved_iff i l h,contender,Bool.or_eq_true,Bool.and_eq_true,
    strict_iff,beq_iff_eq]
  cases l <;> by_cases m : Marked i <;> simp [m,Pitched,strict_iff]

theorem ku_priority (i : Input) (h : Ku i) :
    strict i .particle = false ∧ contender i .particle true = true ∧
    winner i .particle true = acute 0 2 ∧ winner i .particle false = acute 0 2 ∧
    winner i .particle true ≠ acute (width i) 1 := by
  have a := (preserved_iff i .particle h).mpr rfl
  have n : strict i .particle = false := by simp [← Bool.not_eq_true,strict_iff]
  simp only [n,contender,h.1,h.2.1,winner,a,if_true]
  exact ⟨trivial,rfl,trivial,trivial,B132.different_sites (Nat.ne_of_lt (width_pos i))⟩

structure Output where
  stem : String
  tier : Pattern
  deriving DecidableEq

def run (i : Input) : List (Link × Output) :=
  (form i).toList.filterMap fun l =>
    if AccentRemainders.compound (ordinary i l) then
      some (l,⟨text i,winner i l true⟩)
    else none

def Path (i : Input) (l : Link) (o : Output) :=
  Joins i l ∧ o.stem = text i ∧ Pitched i l o.tier

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.AccentRemainders | run_iff | Carry the actual comparison or praise analysis to the accented spelling, displacing the compound-final candidate only on the supported special branches.
theorem run_iff (i : Input) (l : Link) (o : Output) :
    (l,o) ∈ run i ↔ Path i l o := by
  rcases o with ⟨s,t⟩
  simp only [run,List.mem_filterMap,Option.mem_toList,Option.mem_def,form_iff,ordinary_ok,if_true,
    Option.some.injEq,Prod.mk.injEq,Output.mk.injEq,Path]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨h,rfl,(winner_iff i _ true _ h).mp rfl⟩
  · rintro ⟨h,rfl,k⟩
    exact ⟨l,h,rfl,rfl,((winner_iff i l true _ h).mpr k).symm⟩

theorem continues {i : Input} {l : Link} (h : Joins i l) :
    (l,⟨text i,winner i l true⟩) ∈ run i :=
  (run_iff ..).mpr ⟨h,rfl,(winner_iff i l true _ h).mp rfl⟩

def grammar : Pass Input Link Output where
  accepts := Domain
  allows := Path
  run := run
  checked := run_iff
  progress i := by
    constructor
    · intro h
      have j : ∃ l, Joins i l := by
        rcases h with a | a | a
        · exact ⟨.simile,a⟩
        · exact ⟨.praise,a⟩
        · exact ⟨.particle,a⟩
      obtain ⟨l,p⟩ := j
      exact ⟨l,_,(run_iff ..).mp (continues p)⟩
    · rintro ⟨l,_,j,_⟩
      cases l
      · exact .inl j
      · exact .inr (.inl j)
      · exact .inr (.inr j)

def Derives (i : Input) (o : Output) :=
  o.stem = text i ∧
  ((Ku i ∧ o.tier = acute 0 2) ∨
   (Simile i ∧ Marked i ∧ o.tier = acute (width i) 1) ∨
   ((Praise i ∨ Simile i ∧ ¬ Marked i) ∧ o.tier = acute (width i + 1) 0))

-- connects: Panini.Certified.Coordination | Panini.Certified.FinalAccent | complete | Remove the internal trace and characterize the three effective pitches directly by dependency, comparison and praise evidence.
theorem complete (i : Input) (o : Output) :
    o ∈ grammar.outputs i ↔ Derives i o := by
  rw [Pass.realizes]
  change (∃ l, Path i l o) ↔ _
  constructor
  · rintro ⟨l,j,e,p⟩
    refine ⟨e,?_⟩
    rcases p with ⟨rfl,t⟩ | ⟨rfl,m,t⟩ | ⟨rfl | ⟨rfl,m⟩,t⟩
    · exact .inl ⟨j,t⟩
    · exact .inr (.inl ⟨j,m,t⟩)
    · exact .inr (.inr ⟨.inl j,t⟩)
    · exact .inr (.inr ⟨.inr ⟨j,m⟩,t⟩)
  · rintro ⟨e,⟨j,t⟩ | ⟨j,m,t⟩ | ⟨j | ⟨j,m⟩,t⟩⟩
    · exact ⟨.particle,j,e,.inl ⟨rfl,t⟩⟩
    · exact ⟨.simile,j,e,.inr (.inl ⟨rfl,m,t⟩)⟩
    · exact ⟨.praise,j,e,.inr (.inr ⟨.inl rfl,t⟩)⟩
    · exact ⟨.simile,j,e,.inr (.inr ⟨.inr ⟨rfl,m⟩,t⟩)⟩

theorem progress (i : Input) : grammar.outputs i ≠ [] ↔ Domain i := by
  simpa only [Pass.outputs,ne_eq,List.map_eq_nil_iff] using (grammar.productive i).symm

/-- No search beyond a single successful link. Lexicon, edges, senses,
phones and vowel contours are finite, structurally traversed lists. -/
theorem bound (i : Input) : (grammar.outputs i).length ≤ 1 := by
  rw [Pass.outputs,List.length_map]
  change (run i).length ≤ 1
  unfold run
  apply Nat.le_trans (List.length_filterMap_le ..)
  cases form i <;> simp

theorem aligned {i : Input} {o : Output} (h : o ∈ grammar.outputs i) :
    o.tier.length = nuclei o.stem ∧ o.tier.count .udatta = 1 := by
  obtain ⟨s,p⟩ := (complete i o).mp h
  rw [s,total]
  rcases p with ⟨k,e⟩ | ⟨_,_,e⟩ | ⟨_,e⟩
  · have w : width i = 1 := by rw [width,k.1]; rfl
    rw [e,w]
    exact ⟨rfl,rfl⟩
  · rw [e]
    exact ⟨(B132.one_peak ..).1,(B132.one_peak ..).2.2⟩
  · rw [e]
    exact ⟨(B132.one_peak ..).1,(B132.one_peak ..).2.2⟩

/-! A final check against actual vowels. The connected tone input is
obtained from the generated SLP1 spelling and primary tier. We use the
distinct scan of RecitedAccent in a single isolated window.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.40.htm
-/

def recite (s : B200.School) (i : Input) :=
  (grammar.outputs i).filterMap fun o =>
    (RecitedAccent.parse .other o.stem o.tier).map (RecitedAccent.spoken s)

-- connects: Panini.Derivation.WordAccent | Panini.Derivation.RecitedAccent | pronounceable | Each generated tier attaches to exactly the vowels of the surviving stem and supplies an actual connected accent window.
theorem pronounceable {i : Input} {o : Output} (h : o ∈ grammar.outputs i) :
    ∃ xs, RecitedAccent.parse .other o.stem o.tier = some xs := by
  obtain ⟨len,ct⟩ := aligned h
  have e := ((complete ..).mp h).1
  apply (RecitedAccent.parse_domain ..).mpr
  refine ⟨?_,whole i,?_,?_⟩
  · intro a
    simp [a] at ct
  · rw [e,text,Grammar.Phonemes.slp_roundtrip]
  · rw [len,e,text,WordAccent.nuclei_count]

theorem spoken_iff (s : B200.School) (i : Input) (z : RecitedAccent.Line) :
    z ∈ recite s i ↔ ∃ o xs, Derives i o ∧
      RecitedAccent.parse .other o.stem o.tier = some xs ∧
      z = RecitedAccent.spoken s xs := by
  simp only [recite,List.mem_filterMap,complete,Option.map_eq_some']
  constructor
  · rintro ⟨o,g,xs,p,rfl⟩
    exact ⟨o,xs,g,p,rfl⟩
  · rintro ⟨o,xs,g,p,rfl⟩
    exact ⟨o,g,xs,p,rfl⟩

theorem spoken_progress (s : B200.School) (i : Input) : recite s i ≠ [] ↔ Domain i := by
  constructor
  · intro v
    obtain ⟨z,w⟩ := List.exists_mem_of_ne_nil _ v
    obtain ⟨o,_,h,_⟩ := (spoken_iff ..).mp w
    exact (progress i).mp (List.ne_nil_of_mem ((complete i o).mpr h))
  · intro h
    obtain ⟨o,g⟩ := List.exists_mem_of_ne_nil _ ((progress i).mpr h)
    obtain ⟨xs,p⟩ := pronounceable g
    exact List.ne_nil_of_mem ((spoken_iff s i (RecitedAccent.spoken s xs)).mpr
      ⟨o,xs,(complete ..).mp g,p,rfl⟩)

def mask (p : Pattern) := p.map (· == .udatta)

private theorem extracted (w : WordAccent.Reading) :
    RecitedAccent.peaks (RecitedAccent.extract .other w) = mask (WordAccent.contour w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨x,_ | t⟩
    · exact ih
    · change RecitedAccent.high (RecitedAccent.accent (RecitedAccent.tone t)) ::
        RecitedAccent.peaks (RecitedAccent.extract .other w) =
        (t == .udatta) :: mask (WordAccent.contour w)
      rw [ih]
      cases t <;> rfl

private theorem parsed (o : Output) (xs : RecitedAccent.Input)
    (p : RecitedAccent.parse .other o.stem o.tier = some xs) :
    RecitedAccent.peaks xs = mask o.tier := by
  cases r : Grammar.Phonemes.readSLP? o.stem with
  | none => simp [RecitedAccent.parse,r] at p
  | some w =>
    cases a : WordAccent.attach w o.tier with
    | none => simp [RecitedAccent.parse,r,a] at p
    | some v =>
      cases e : o.tier.isEmpty <;> simp [RecitedAccent.parse,r,a,e] at p
      rw [← p,extracted,((WordAccent.attach_iff ..).mp a).2.1]

private theorem index (a b : Nat) : (mask (acute a b)).idxOf true = a := by
  simp [mask,acute,B132.lows,List.idxOf_append,List.mem_replicate]

/-- The observed high at the junction recovers a particular formation
and its extra semantic condition, even after dependent svarita. -/
-- connects: Panini.Certified.FinalAccent | Panini.Derivation.RecitedAccent | heard_iff | In any of the four recitation schools the measured peak at the initial vowel of the cloth word diagnoses the licensed and appropriately qualified simile.
theorem heard_iff (s : B200.School) (i : Input) :
    (∃ z ∈ recite s i, ∃ ps, RecitedAccent.readPeaks z = some ps ∧
      ps.idxOf true = width i) ↔ Simile i ∧ Marked i := by
  constructor
  · rintro ⟨z,h,ps,e,j⟩
    obtain ⟨o,xs,⟨_,d⟩,p,rfl⟩ := (spoken_iff ..).mp h
    rw [RecitedAccent.peaks_recovered,parsed o xs p] at e
    rw [← Option.some.inj e] at j
    rcases d with ⟨_,t⟩ | ⟨a,m,_⟩ | ⟨_,t⟩
    · rw [t,index] at j
      exact (Nat.ne_of_lt (width_pos i) j).elim
    · exact ⟨a,m⟩
    · rw [t,index] at j
      omega
  · rintro ⟨a,m⟩
    let o : Output := ⟨text i,acute (width i) 1⟩
    have d : Derives i o := ⟨rfl,.inr (.inl ⟨a,m,rfl⟩)⟩
    obtain ⟨xs,p⟩ := pronounceable ((complete i o).mpr d)
    refine ⟨RecitedAccent.spoken s xs,(spoken_iff ..).mpr ⟨o,xs,d,p,rfl⟩,
      mask o.tier,?_,index _ _⟩
    rw [RecitedAccent.peaks_recovered,parsed o xs p]

private def sim : Input :=
  {x := .vastra,y := .cira,a := ⟨3,6,10⟩,b := ⟨3,6,20⟩,
   compared := true,standards := [27]}

private def fault : Input := {sim with x := .putra,y := .cela,blame := [10]}

private def best : Input :=
  {sim with x := .parama,compared := false,standards := [],laud := [20]}

private def bad : Input :=
  {fault with
    x := .ku,compared := false,standards := [],edges := [(1,0)],indeclinable := [0]}

/-- Cited in the Puṣpā Kāśikā, 126–127 and the remark at 130,
projected to uninflected stems. -/
theorem cited :
    grammar.outputs sim = [⟨"vastracIra",[.low,.low,.udatta,.low]⟩] ∧
    grammar.outputs {sim with x := .kambala} =
      [⟨"kambalacIra",[.low,.low,.low,.udatta,.low]⟩] ∧
    grammar.outputs fault = [⟨"putracela",[.low,.low,.udatta,.low]⟩] ∧
    grammar.outputs best = [⟨"paramacIra",[.low,.low,.low,.low,.udatta]⟩] ∧
    grammar.outputs {best with y := .cela} =
      [⟨"paramacela",[.low,.low,.low,.low,.udatta]⟩] ∧
    grammar.outputs bad = [⟨"kucela",[.udatta,.low,.low]⟩] := by decide +kernel

/-- Censure of a different ground is a counterfactual control. Its
compound remains licensed but the special cela accent is lost. -/
theorem controls :
    grammar.outputs {fault with blame := [20]} =
      [⟨"putracela",[.low,.low,.low,.udatta]⟩] ∧
    grammar.outputs {sim with expressed := [27]} = [] ∧
    grammar.outputs {sim with standards := []} = [] ∧
    grammar.outputs {sim with b := ⟨3,7,20⟩} = [] ∧
    grammar.outputs {best with laud := [10]} = [] ∧
    grammar.outputs {bad with indeclinable := [1]} = [] ∧
    grammar.outputs {bad with edges := [(2,0),(1,2)]} = [] := by decide +kernel

theorem audible :
    recite .common sim = [.distinct [.keep .anudatta,.sannatara,
      .keep .udatta,.keep .svarita]] ∧
    recite .common best = [.distinct [.keep .anudatta,.keep .anudatta,
      .keep .anudatta,.sannatara,.keep .udatta]] ∧
    recite .common bad = [.distinct [.keep .udatta,.keep .svarita,.level]] := by
  decide +kernel

end Panini.Whole.ClothTone
