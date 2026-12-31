import Panini.Whole.Pass
import Panini.Whole.NityaScale
import Panini.Certified.StemEndings

/-!
# Exceptional vowel-initial comparisons through the bha operations

Scope is the additional ajādi path at 5.3.59–65, disjoint from the gha
path in AdhyaStem. A strict comparison, its semantic frame and the
analysed source are supplied, never a rule number or an affix decision.
Results are SLP1 pairs before vowel junctions, accent and inflection.
Supplying a segmented source presupposes genuine affix provenance,
the appropriate prepared bha material and any independent grading.
The tṛ input is the prepared part before tṛ. The vin/mat input is
the pre-alternation basis, with ordinary residual ṭi treatment only
(no independently exceptional lexical operations on this residue).
An absent possessive tag and agent .other catch mere homophony.
Paṭu stands outside this exceptional lexicon. There is no negative
claim about the ordinary comparison of any of these words.

Sources are the Kāśikā and Nyāsa on the following rules.
* [5.3.59](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.59.htm)
  and [6.4.154](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.154.htm)
  supply the two Vedic tṛ routes and ordinary lopa of both sounds.
* [5.3.60](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.60.htm)
  licenses ajādi by the force of the replacement itself. The two
  alternatives of [5.3.62](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.62.htm)
  compete. The varṣa label is realized directly from vṛddha by 6.4.157.
  Only jya before īyas takes [6.4.160](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.160.htm).
* [5.3.63](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.63.htm)
  pairs the replacements with the lexemes. Under
  [5.3.64](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.64.htm)
  retention of yuvan feeds 6.4.156, whereas retention of alpa feeds 6.4.155.
* [5.3.65](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.65.htm)
  and [6.4.163](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.163.htm)
  distinguish luk of the whole inner suffix from ṭi loss on the residue.
  Compare sraj and vasu, with the latter still eligible for ṭi loss.

This does not treat praise or approximation (5.3.66–68).
-/

namespace Panini.Whole.BetterBase

open Batch Certified
open B112 (Lexeme Tape Possessive)
open B111 (Register)
open Comparisons (gate)
open StemEndings (Agent ac w)

inductive Grade where
  | highest | comparative
  deriving DecidableEq

def grade : Comparisons.Frame → Grade
  | .unmarked => .highest
  | _ => .comparative

def outer : Grade → B112.Degree
  | .highest => .isthan
  | .comparative => .iyasun

def next : Grade → StemEndings.DegreeSuffix
  | .highest => .istha
  | .comparative => .iyas

def text (g : Grade) := (outer g).material.toList

def form (g : Grade) (x y : Tape) : StemEndings.Form :=
  {stem := x, suffix := next g, out := y}

theorem inScope (g : Grade) (x y : Tape) : StemEndings.Degree (form g x y) := by
  cases g <;> simp [StemEndings.Degree,form,next]

theorem ajadi (g : Grade) : Comparisons.vowelDegree (some (outer g)) := by
  cases g <;> simp [Comparisons.vowelDegree,outer]

/-! The residue is inspected *after* marker deletion. The last vowel
and everything following it is a relational witness to ṭi. -/
def Syllabic (x : Tape) := ∃ c ∈ x, c ∈ StemEndings.vowels
def Mono (x : Tape) := ∃ c, x.filter ac = [c]

def hasVowel (x : Tape) := x.any ac

theorem vowel_iff (x : Tape) : hasVowel x = true ↔ Syllabic x := by
  simp [Syllabic,hasVowel,ac]

def Residue (x y : Tape) :=
  (Mono x ∧ y = x) ∨ (¬ Mono x ∧ StemEndings.RemovedTi x y)

theorem last_vowel {x : Tape} (h : Syllabic x) :
    ∃ y, StemEndings.RemovedTi x y := by
  induction x with
  | nil => simp [Syllabic] at h
  | cons a xs ih =>
    by_cases s : Syllabic xs
    · obtain ⟨y,c,t,e,hc,k⟩ := ih s
      exact ⟨a :: y,c,t,by simp [e],hc,k⟩
    · obtain ⟨b,hb,kv⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨[],b,xs,rfl,kv,fun c hc hv => s ⟨c,hc,hv⟩⟩
      · exact (s ⟨b,hb,kv⟩).elim

theorem cut_eq {x y : Tape} (h : StemEndings.RemovedTi x y) :
    B158.cut ac x = y := by
  obtain ⟨c,t,rfl,hc,k⟩ := h
  exact B158.rightmost_cut ac y c t (by simp [ac,hc])
    (fun d hd => by simp [ac,k d hd])

def regular (g : Grade) (x : Tape) :=
  if StemEndings.protect (form g x x) then [x]
  else
    let y := B158.cut ac x
    gate (StemEndings.ordinary (form g x y)) [y]

theorem protect_iff (g : Grade) (x : Tape) :
    StemEndings.protect (form g x x) = true ↔ Mono x := by
  rw [StemEndings.exactOneVowel.iff_spec]
  rw [and_iff_right (inScope g x x)]
  exact and_iff_left rfl

theorem cut_iff (g : Grade) (x y : Tape) :
    StemEndings.ordinary (form g x y) = true ↔ StemEndings.RemovedTi x y := by
  rw [StemEndings.exactDegree.iff_spec]
  exact and_iff_right (inScope g x y)

theorem regular_iff (g : Grade) (x y : Tape) :
    y ∈ regular g x ↔ Residue x y := by
  unfold regular Residue
  split
  · next h => simp [(protect_iff g x).mp h]
  · next h =>
    have n := mt (protect_iff g x).mpr h
    simp only [Comparisons.mem_gate,cut_iff,List.mem_singleton,n,false_and,
      not_false_eq_true,true_and,false_or]
    exact ⟨fun ⟨a,b⟩ => b.symm ▸ a,fun a => ⟨(cut_eq a).symm ▸ a,(cut_eq a).symm⟩⟩

theorem residue_exists (x : Tape) : (∃ y, Residue x y) ↔ Syllabic x := by
  constructor
  · rintro ⟨y,⟨⟨c,e⟩,_⟩ | ⟨_,c,t,e,hc,_⟩⟩
    · obtain ⟨u,v⟩ := List.mem_filter.mp (show c ∈ x.filter ac by simp [e])
      exact ⟨c,u,by simpa [ac] using v⟩
    · exact ⟨c,by simp [e],hc⟩
  · intro h
    by_cases m : Mono x
    · exact ⟨x,.inl ⟨m,rfl⟩⟩
    · obtain ⟨y,k⟩ := last_vowel h
      exact ⟨y,.inr ⟨m,k⟩⟩

theorem regular_bound (g : Grade) (x : Tape) : (regular g x).length ≤ 1 := by
  unfold regular
  split
  · simp
  · simp only [gate]
    split <;> simp

/-! The first pass issues a concrete replacement, an exposed basis, or
the still-segmented tṛ occurrence. The second pass gets the very grade
selected on the first pass. -/

inductive Source where
  | word (l : Lexeme)
  | owner (basis : Tape) (suffix : Option Possessive)
  | agent (basis : Tape) (inner : Agent)

structure Request where
  scale : Nitya.Scale
  register : Register
  source : Source

inductive Seed where
  | named (s : String)
  | exposed (x : Tape)
  | doer (x : Tape) (a : Agent) (r : Register)
  deriving DecidableEq

abbrev Site := Grade × Seed

def replacements (g : Grade) (l : Lexeme) :=
  let env : Comparisons.Environment := (some l, some (outer g))
  let first := Comparisons.stems .shra env
  let extra := (Comparisons.stems .both env).filter (fun s => !first.contains s)
  first ++ extra ++ Comparisons.stems .old env ++ Comparisons.stems .near env ++
    Comparisons.stems .young env

def Lexical (l : Lexeme) (s : String) : Prop :=
  match l with
  | .prashasya => s = "Sra" ∨ s = "jya"
  | .vrddha => s = "jya" ∨ s = "varza"
  | .antika => s = "neda"
  | .badha => s = "sADa"
  | .yuvan => s = "kan" ∨ s = "yuvan"
  | .alpa => s = "kan" ∨ s = "alpa"
  | .patu => False

theorem lexical_iff (g : Grade) (l : Lexeme) (s : String) :
    s ∈ replacements g l ↔ Lexical l s := by
  let env : Comparisons.Environment := (some l, some (outer g))
  have a := Comparisons.exactShra.iff_spec ⟨env,s⟩
  have b := Comparisons.exactSecondBase.iff_spec ⟨env,s⟩
  have c := Comparisons.exactVrddha.iff_spec ⟨env,s⟩
  have d := Comparisons.exactNedaSadha.iff_spec ⟨env,s⟩
  have e := Comparisons.exactKan.iff_spec ⟨env,s⟩
  simp only [Comparisons.test_iff,env,ajadi,true_and] at a b c d e
  simp only [replacements,List.mem_append,List.mem_filter,Bool.not_eq_true,
    Bool.eq_false_iff,List.contains_iff_mem,a,b,c,d,e]
  cases l <;> simp [Comparisons.changes,Lexical]
  by_cases h : s = "Sra" <;> simp [h]
  exact fun _ hmem => h (a.mp hmem).2

def agentWord : Agent → Comparisons.Word
  | .trn => .trn
  | .trc => .trc
  | .other => .otherNominal

def veda (s : Nitya.Scale) (r : Register) (a : Agent) :=
  Comparisons.test Comparisons.agentDegree
    ⟨⟨agentWord a,s.rank,s.standard,s.frame,r⟩,outer (grade s.frame)⟩

theorem veda_iff (s : Nitya.Scale) (r : Register) (a : Agent) :
    veda s r a = true ↔ r = .vedic ∧ a ≠ .other ∧ s.standard < s.rank := by
  rw [veda, Comparisons.exactVedicAgent.iff_spec]
  cases s with
  | mk n m f =>
    cases f <;> cases a <;> simp [Comparisons.agentReading,agentWord,Comparisons.higher,
      Comparisons.narrower,outer,grade]

def expose (g : Grade) (x : Tape) (p : Option Possessive) :=
  Comparisons.dropPossessive ⟨x,p,some (outer g)⟩

theorem expose_iff (g : Grade) (x : Tape) (p : Option Possessive) (y : Tape) :
    y ∈ expose g x p ↔ p ≠ none ∧ y = x := by
  have h := Comparisons.exactPossessiveLuk.iff_spec ⟨⟨x,p,some (outer g)⟩,y⟩
  simp only [Comparisons.test_iff,Comparisons.possessionReading,ajadi,true_and] at h
  rw [expose,h]
  cases p with
  | none => simp
  | some p => cases p <;> simp

def proposals (q : Request) : List Seed :=
  let g := grade q.scale.frame
  gate (decide (q.scale.standard < q.scale.rank)) (match q.source with
    | .word l => (replacements g l).map Seed.named
    | .owner x p => gate (hasVowel x) ((expose g x p).map Seed.exposed)
    | .agent x a => gate (hasVowel x && veda q.scale q.register a)
        [.doer x a q.register])

def Choice (q : Request) (s : Seed) :=
  q.scale.standard < q.scale.rank ∧
    match q.source with
    | .word l => ∃ t, Lexical l t ∧ s = .named t
    | .owner x p => Syllabic x ∧ p ≠ none ∧ s = .exposed x
    | .agent x a => Syllabic x ∧ q.register = .vedic ∧ a ≠ .other ∧ s = .doer x a q.register

def Domain (q : Request) :=
  q.scale.standard < q.scale.rank ∧
    match q.source with
    | .word l => l ≠ .patu
    | .owner x p => Syllabic x ∧ p ≠ none
    | .agent x a => Syllabic x ∧ q.register = .vedic ∧ a ≠ .other

theorem proposals_iff (q : Request) (s : Seed) : s ∈ proposals q ↔ Choice q s := by
  rcases q with ⟨k,r,l⟩
  cases l with
  | word l => simp [proposals,Choice,lexical_iff,eq_comm]
  | owner x p =>
    simp [proposals,Choice,vowel_iff,expose_iff,← and_assoc]
    constructor
    · rintro ⟨h,a,⟨n,rfl⟩,rfl⟩
      exact ⟨⟨h,n⟩,rfl⟩
    · rintro ⟨⟨h,n⟩,rfl⟩
      exact ⟨h,x,⟨n,rfl⟩,rfl⟩
  | agent x a =>
    simp [proposals,Choice,vowel_iff,veda_iff,and_assoc]
    exact fun h _ _ _ _ => h

theorem lexical_exists (l : Lexeme) : (∃ t, Lexical l t) ↔ l ≠ .patu := by
  cases l <;> simp [Lexical]

theorem choices (q : Request) : (∃ s, Choice q s) ↔ Domain q := by
  rcases q with ⟨k,r,l⟩
  cases l <;> simp [Choice,Domain,← and_assoc,exists_and_left,lexical_exists]
  intro _
  constructor
  · rintro ⟨s,t,u,_⟩
    exact (lexical_exists _).mp ⟨t,u⟩
  · intro b
    obtain ⟨t,u⟩ := (lexical_exists _).mpr b
    exact ⟨_,t,u,rfl⟩

def issue : Pass Request Unit Site where
  accepts := Domain
  allows q _ m := m.1 = grade q.scale.frame ∧ Choice q m.2
  run q := (proposals q).map fun s => ((),(grade q.scale.frame,s))
  checked := by
    rintro q ⟨⟩ ⟨g,s⟩
    simp [proposals_iff]
    exact ⟨fun ⟨h,e⟩ => ⟨e.symm,h⟩,fun ⟨e,h⟩ => ⟨h,e.symm⟩⟩
  progress := by
    intro q
    rw [← choices]
    exact ⟨fun ⟨s,h⟩ => ⟨(),(_,s),rfl,h⟩, fun ⟨_,m,_,h⟩ => ⟨m.2,h⟩⟩

theorem gate_bound {α : Type} (b : Bool) (xs : List α) :
    (gate b xs).length ≤ xs.length := by cases b <;> simp [gate]

theorem proposals_bound (q : Request) : (proposals q).length ≤ 2 := by
  rcases q with ⟨k,r,l⟩
  cases l with
  | word l =>
    apply Nat.le_trans (gate_bound _ _)
    simp only [List.length_map]
    cases grade k.frame <;> cases l <;> decide
  | agent x a =>
    simp [proposals]
    exact Nat.le_trans (gate_bound _ _) (Nat.le_trans (gate_bound _ _) (by simp))
  | owner x p =>
    simp [proposals]
    apply Nat.le_trans (gate_bound _ _)
    apply Nat.le_trans (gate_bound _ _)
    rw [List.length_map]
    cases p with
    | none => simp [expose,Comparisons.dropPossessive]
    | some p =>
      simp only [expose,Comparisons.dropPossessive]
      exact Nat.le_trans (gate_bound _ _) (by simp)

/-! Effective pairs. The varṣa branch recovers the underlying vṛddha
entry. In particular it must not simply pass the display label through.
The two jya sources converge, and only the comparative changes the
initial of the suffix. -/

abbrev Pieces := Tape × Tape

def oldBase := (B158.replacements.lookup (w "vfdDa")).getD []
def youngBase := B158.glideEdit (w "yuvan")
def changed := 'A' :: (text .comparative).tail

theorem old_ok (g : Grade) :
    StemEndings.listed (form g (w "vfdDa") oldBase) = true := by
  rw [StemEndings.exactTen.iff_spec]
  refine ⟨inScope ..,?_⟩
  change (w "vfdDa",oldBase) ∈ StemEndings.originals.zip StemEndings.substitutes
  decide

theorem young_ok (g : Grade) :
    StemEndings.onGroup B158.glideBases B158.glideEdit
      (form g (w "yuvan") youngBase) = true := by
  rw [StemEndings.exactGlides.iff_spec]
  refine ⟨inScope ..,?_⟩
  change (w "yuvan",youngBase) ∈ StemEndings.glideResults
  decide

def alter (x : Tape) : StemEndings.Pair :=
  {stem := x, suffix := next .comparative, left := x, right := changed}

theorem changed_iff (x : Tape) :
    StemEndings.growA (alter x) = true ↔ x = w "jya" := by
  rw [StemEndings.exactJya.iff_spec]
  simp [alter,next,show changed = w "Ayas" by rfl]

def normalPairs (g : Grade) (x : Tape) : List Pieces :=
  (regular g x).map (fun y => (y,text g))

def namedPairs (g : Grade) (s : String) : List Pieces :=
  if s = "varza" then
    gate (StemEndings.listed (form g (w "vfdDa") oldBase)) [(oldBase,text g)]
  else if s = "yuvan" then
    gate (StemEndings.onGroup B158.glideBases B158.glideEdit
      (form g (w s) youngBase)) [(youngBase,text g)]
  else if g = .comparative ∧ s = "jya" then
    ((regular g (w s)).filter (fun y => StemEndings.growA (alter y))).map
      (fun y => (y,changed))
  else normalPairs g (w s)

def agentForm (g : Grade) (x : Tape) (a : Agent) (r : Register) : StemEndings.AgentQuery :=
  ⟨{stem := x ++ ['t','f'], suffix := next g, vedic := r == .vedic, out := x},
   a,.ordinaryLopa⟩

def realize : Site → List Pieces
  | (g,.named s) => namedPairs g s
  | (g,.exposed x) => normalPairs g x
  | (g,.doer x a r) =>
    gate (StemEndings.agentCut (agentForm g x a r)) [(x,text g)]

def Normal (g : Grade) (x : Tape) (z : Pieces) :=
  Residue x z.1 ∧ z.2 = text g

def Named (g : Grade) (s : String) (z : Pieces) : Prop :=
  if s = "varza" then z = (w "varz",text g)
  else if s = "yuvan" then z = (w "yo",text g)
  else if g = .comparative ∧ s = "jya" then z = (w "jya",w "Ayas")
  else Normal g (w s) z

def Effect (m : Site) (z : Pieces) : Prop :=
  match m with
  | (g,.named s) => Named g s z
  | (g,.exposed x) => Normal g x z
  | (g,.doer x a r) => r = .vedic ∧ a ≠ .other ∧ z = (x,text g)

theorem normal_iff (g : Grade) (x : Tape) (z : Pieces) :
    z ∈ normalPairs g x ↔ Normal g x z := by
  rcases z with ⟨y,z⟩
  simp [normalPairs,regular_iff,Normal,eq_comm]
  exact ⟨fun ⟨_,h,e,k⟩ => ⟨e.symm ▸ h,k⟩, fun ⟨h,k⟩ => ⟨y,h,rfl,k⟩⟩

theorem named_iff (g : Grade) (s : String) (z : Pieces) :
    z ∈ namedPairs g s ↔ Named g s z := by
  unfold namedPairs Named
  split
  · rw [Comparisons.mem_gate,old_ok]
    simp [show oldBase = w "varz" by rfl]
  · split
    · next h =>
      subst s
      rw [Comparisons.mem_gate,young_ok]
      simp [show youngBase = w "yo" by rfl]
    · split
      · next h =>
        obtain ⟨rfl,rfl⟩ := h
        have k : regular .comparative (w "jya") = [w "jya"] := by
          have u : Mono (w "jya") := ⟨'a',rfl⟩
          simp [regular,(protect_iff .comparative _).mpr u]
        simp [k,(changed_iff _).mpr rfl,show changed = w "Ayas" by rfl]
      · exact normal_iff ..

theorem agent_iff (g : Grade) (x : Tape) (a : Agent) (r : Register) :
    StemEndings.agentCut (agentForm g x a r) = true ↔ r = .vedic ∧ a ≠ .other := by
  rw [StemEndings.exactAgent.iff_spec]
  cases g <;> cases a <;> simp [agentForm,next]

theorem realize_iff (m : Site) (z : Pieces) : z ∈ realize m ↔ Effect m z := by
  rcases m with ⟨g,s⟩
  cases s <;> simp [realize,Effect,named_iff,normal_iff,agent_iff,and_assoc]

def Usable (m : Site) : Prop :=
  match m.2 with
  | .named s => Syllabic (w s)
  | .exposed x => Syllabic x
  | .doer _ a r => r = .vedic ∧ a ≠ .other

theorem normal_progress (g : Grade) (x : Tape) :
    (∃ z, Normal g x z) ↔ Syllabic x := by
  rw [← residue_exists]
  exact ⟨fun ⟨z,h,_⟩ => ⟨z.1,h⟩, fun ⟨y,h⟩ => ⟨(y,text g),h,rfl⟩⟩

theorem effect_progress (m : Site) : (∃ z, Effect m z) ↔ Usable m := by
  rcases m with ⟨g,s⟩
  cases s with
  | named s =>
    simp only [Effect,Usable,Named]
    by_cases a : s = "varza"
    · subst s
      simp [show Syllabic (w "varza") by rw [← vowel_iff]; rfl]
    simp only [if_neg a]
    by_cases b : s = "yuvan"
    · subst s
      simp [show Syllabic (w "yuvan") by rw [← vowel_iff]; rfl]
    simp only [if_neg b]
    by_cases c : g = .comparative ∧ s = "jya"
    · simp [c,c.2,show Syllabic (w "jya") by rw [← vowel_iff]; rfl]
    · simp only [if_neg c,normal_progress]
  | exposed x => exact normal_progress g x
  | doer x a r => simp [Usable,Effect]

theorem realize_bound (m : Site) : (realize m).length ≤ 1 := by
  have n (g : Grade) (x : Tape) : (normalPairs g x).length ≤ 1 := by
    rw [normalPairs,List.length_map]
    exact regular_bound g x
  rcases m with ⟨g,s⟩
  cases s with
  | exposed x => exact n g x
  | doer x a r => exact Nat.le_trans (gate_bound _ _) (by simp)
  | named s =>
    rw [realize,namedPairs]
    split
    · exact Nat.le_trans (gate_bound _ _) (by simp)
    split
    · exact Nat.le_trans (gate_bound _ _) (by simp)
    split
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (regular_bound g _)
    · exact n g _

def finish : Pass Site Unit Pieces where
  accepts := Usable
  allows m _ z := Effect m z
  run m := (realize m).map (fun z => ((),z))
  checked := by
    rintro m ⟨⟩ z
    simp [realize_iff]
  progress := by
    intro m
    rw [← effect_progress]
    exact ⟨fun ⟨z,h⟩ => ⟨(),z,h⟩,fun ⟨_,z,h⟩ => ⟨z,h⟩⟩

theorem lexical_syllabic {l : Lexeme} {s : String} (h : Lexical l s) :
    Syllabic (w s) := by
  rw [← vowel_iff]
  cases l <;> simp only [Lexical] at h
  all_goals first | contradiction | subst s; rfl | rcases h with rfl | rfl <;> rfl

theorem feeds : issue.Feeds finish := by
  rintro ⟨k,r,l⟩ _ ⟨g,s⟩ ⟨_,_,h⟩
  change Usable (g,s)
  cases l with
  | word l =>
    obtain ⟨t,e,rfl⟩ := h
    exact lexical_syllabic e
  | owner x p =>
    obtain ⟨u,_,rfl⟩ := h
    exact u
  | agent x a =>
    obtain ⟨_,v,k,rfl⟩ := h
    exact ⟨v,k⟩

def pipeline := issue.chain finish feeds
def forms (q : Request) := pipeline.outputs q

def Framed (f : Comparisons.Frame) (g : Grade) :=
  (f = .unmarked ∧ g = .highest) ∨
  ((f = .pair ∨ f = .separated) ∧ g = .comparative)

def Derivation (q : Request) (z : Pieces) :=
  ∃ g s, Framed q.scale.frame g ∧ Choice q s ∧ Effect (g,s) z

theorem frame_iff (f : Comparisons.Frame) (g : Grade) :
    g = grade f ↔ Framed f g := by
  cases f <;> simp [grade,Framed]

-- connects: Panini.Certified.Comparisons | Panini.Certified.StemEndings | forms_iff | The selected vowel degree and each alternative replacement, possessive residue or Vedic tṛ site feed their own bha operations, through the special ī to ā change.
theorem forms_iff (q : Request) (z : Pieces) : z ∈ forms q ↔ Derivation q z := by
  rw [forms,Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨g,s⟩,_⟩,⟨h,a⟩,b⟩
    exact ⟨g,s,(frame_iff _ _).mp h,a,b⟩
  · rintro ⟨g,s,h,a,b⟩
    exact ⟨((),(g,s),()),⟨(frame_iff _ _).mpr h,a⟩,b⟩

theorem progress (q : Request) : forms q ≠ [] ↔ Domain q := by
  change pipeline.outputs q ≠ [] ↔ pipeline.accepts q
  rw [Pass.productive]
  simp [Pass.outputs]

theorem every_branch (q : Request) (s : Seed) (hs : Choice q s) :
    ∃ z, (((),(grade q.scale.frame,s),()),z) ∈ pipeline.run q := by
  have h := (issue.checked q () (grade q.scale.frame,s)).mpr ⟨rfl,hs⟩
  obtain ⟨⟨⟩,z,k⟩ := issue.continues finish feeds h
  exact ⟨z,k⟩

/-- Only finite lists and structural scans over the input tapes occur.
There are at most two first-pass alternatives and each continues once. -/
theorem bound (q : Request) : (forms q).length ≤ 2 := by
  have small (xs : List Site) : (xs.flatMap finish.outputs).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons m ms ih =>
      have h : (finish.outputs m).length ≤ 1 := by
        simp only [Pass.outputs,finish,List.length_map]
        exact realize_bound m
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  rw [forms,pipeline,Pass.outputs_chain]
  apply Nat.le_trans (small _)
  simp only [Pass.outputs,issue,List.length_map]
  exact proposals_bound q

/-- Eliminate the internal handoff for a possessive. Any output left
of the degree suffix is either protected or exactly the remaining
prefix of the basis before the last vowel. -/
theorem owner_iff (k : Nitya.Scale) (r : Register) (x : Tape)
    (p : Option Possessive) (z : Pieces) :
    z ∈ forms ⟨k,r,.owner x p⟩ ↔
      k.standard < k.rank ∧ p ≠ none ∧ Residue x z.1 ∧ z.2 = text (grade k.frame) := by
  rw [forms_iff]
  constructor
  · rintro ⟨g,s,h,⟨rank,_,m,rfl⟩,e⟩
    obtain rfl := (frame_iff k.frame g).mpr h
    exact ⟨rank,m,e⟩
  · rintro ⟨rank,m,y,t⟩
    have syll := (residue_exists x).mp ⟨_,y⟩
    exact ⟨_,.exposed x,(frame_iff _ _).mp rfl,⟨rank,syll,m,rfl⟩,y,t⟩

-- connects: Panini.Certified.Comparisons | Panini.Certified.StemEndings | owner_intact | After vin or mat disappears, the entire preceding basis survives before the selected degree exactly in the one-vowel case.
theorem owner_intact (k : Nitya.Scale) (r : Register) (x : Tape)
    (p : Option Possessive) :
    (x,text (grade k.frame)) ∈ forms ⟨k,r,.owner x p⟩ ↔
      k.standard < k.rank ∧ p ≠ none ∧ Mono x := by
  have shorter : ¬StemEndings.RemovedTi x x := by
    rintro ⟨c,t,e,_⟩
    have h := congrArg List.length e
    simp at h
  simp [owner_iff,Residue,shorter]

/-! Positive and rejecting computations use the same public runner. -/
private def pair (s : Source) : Request := ⟨⟨3,2,.pair⟩,.ordinary,s⟩
private def highest (s : Source) : Request := ⟨⟨3,2,.unmarked⟩,.ordinary,s⟩

example : forms (pair (.word .prashasya)) =
    [(w "Sra",w "Iyas"),(w "jya",w "Ayas")] := by decide
example : forms (pair (.word .vrddha)) =
    [(w "jya",w "Ayas"),(w "varz",w "Iyas")] := by decide
example : (w "jya",w "Iyas") ∉ forms (pair (.word .vrddha)) := by decide
example : forms (highest (.word .vrddha)) =
    [(w "jya",w "izWa"),(w "varz",w "izWa")] := by decide
example : forms (highest (.word .yuvan)) =
    [(w "kan",w "izWa"),(w "yo",w "izWa")] := by decide
example : forms (highest (.word .alpa)) =
    [(w "kan",w "izWa"),(w "alp",w "izWa")] := by decide
example : forms (pair (.word .antika)) = [(w "ned",w "Iyas")] := by decide
example : forms (pair (.word .badha)) = [(w "sAD",w "Iyas")] := by decide
example : forms (highest (.owner (w "sraj") (some .vini))) = [(w "sraj",w "izWa")] := by decide
example : forms (highest (.owner (w "vasu") (some .matup))) = [(w "vas",w "izWa")] := by decide
example : (w "vasu",w "izWa") ∉ forms (highest (.owner (w "vasu") (some .matup))) := by decide
example : forms (highest (.owner (w "sraj") none)) = [] := by decide
example : forms ⟨⟨3,2,.unmarked⟩,.vedic,.agent (w "kar") .trn⟩ =
    [(w "kar",w "izWa")] := by decide
example : forms (highest (.agent (w "kar") .trn)) = [] := by decide
example : forms ⟨⟨3,2,.separated⟩,.vedic,.agent (w "kar") .other⟩ = [] := by decide
example : forms ⟨⟨3,3,.pair⟩,.ordinary,.word .vrddha⟩ = [] := by decide

end Panini.Whole.BetterBase
