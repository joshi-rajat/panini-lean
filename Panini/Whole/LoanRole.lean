import Panini.Whole.LostCause
import Panini.Whole.DeicticStem
import Panini.Whole.Nominal
import Panini.Whole.Alternating

/-!
# From an observed kṣi participle to its separately inflected actor

LostCause starts with an observed actor case and generates the head stem.
Here only the uninflected **head** is observed. Recover the possible rows
of the actor, then generate its words at pause. Thus a plain short stem
with an open actor slot can give devadattena, but not devadattasya. A
long stem allows the genitive and excludes that instrumental. Marked
discourse can neutralize the distinction. This is an inverse constraint
on analyses, with no claim that a late nasal instructs earlier syntax.

The masculine actor is an ordinary short-a noun or a simplex principal
pronoun in the two oblique rows and two numbers covered by DeicticStem.
Only one of those two rows survives the head test, even in the dual.
Pronoun nominatives, instrumentals and plurals are outside the interface.
We assume the actor's lexical analysis, reference and ordinary cardinal
reading. Number belongs to that actor, independently of the locus.
As in LostCause, take past intransitive kṣi 'decay', direct kta without
iṭ, no preverb, other case grounds or compound. Keep its convention for
prior expression. Return one row per successful case, collapsing multiple
semantic paths within the same row. No head inflection or external sandhi.

Kāśikā and Nyāsa on the long and short stems and the actor of the
locus reading. The example with Devadatta has pra, here excluded from
the local stem. The substitutions of actors below are constructed tests.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.61.htm
Nyāsa distinguishes the genitive of the actual locus reading from
the action instrumental and a kta already expressing its agent.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
For the proximal dual and the contrasting loss before a consonant
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.112.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Whole.LoanRole
open Batch Certified Integration
open B063 (Case Count)

inductive Actor where
  | noun (stem : String)
  | pronoun (base : DeicticStem.Base) (use : PronounChanges.Use)

structure Input where
  time : Tense.Calendar
  root : StemChanges.ShortRoot := .ksiDecay
  style : StemChanges.Expression := .plain
  event : Nat := 0
  actor : Nat := 1
  prior : List CaseAssignment.Expression := []
  heard : String
  dependent : Actor
  count : Nat := 1

def trial (i : Input) (c : Case) (n : Count) : LostCause.Input :=
  {time := i.time, root := i.root, style := i.style, observed := c, number := n,
   event := i.event, actor := i.actor, prior := i.prior}

def argument (i : Input) : CaseAssignment.Argument :=
  ⟨⟨i.event,i.actor,.agent⟩,i.prior⟩

def Free (i : Input) := CaseAssignment.Unexpressed (argument i)
def Heading (i : Input) := i.root = .ksiDecay ∧ Tense.Past i.time

/-- The personal and locus readings share this range of spellings. -/
def Personal (i : Input) :=
  i.heard = "kṣīṇa" ∨ (i.heard = "kṣita" ∧ (i.style = .akrosa ∨ i.style = .dainya))

def Row (i : Input) (c : Case) :=
  Heading i ∧
    ((c = .nom ∧ (Personal i ∨ (¬ Free i ∧ i.heard = "kṣita"))) ∨
     (c = .instr ∧ Free i ∧ i.heard = "kṣita") ∨
     (c = .gen ∧ Free i ∧ Personal i))

def fits (i : Input) (n : Count) (c : Case) :=
  (LostCause.grammar.outputs (trial i c n)).contains i.heard

theorem fits_iff (i : Input) (n : Count) (c : Case) :
    fits i n c = true ↔ Row i c := by
  have f : LostCause.Pending (trial i c n) ↔ Free i := Iff.rfl
  rw [fits,List.contains_iff_mem,LostCause.surface_iff]
  simp only [LostCause.Heard,LostCause.Action,LostCause.Personal,LostCause.Place,
    LostCause.Special,LostCause.Heading,f,Row,Heading,Personal]
  cases c <;> by_cases p : Free i <;>
    simp [trial,p,or_comm] <;>
    by_cases sh : i.heard = "kṣita" <;> simp [sh]

/-- An already expressed actor needs just the nominative probe. -/
def probes (i : Input) : List Case :=
  if CaseAssignment.pending (argument i) then [.nom,.instr,.gen] else [.nom]

def rows (i : Input) (n : Count) := (probes i).filter (fits i n)

-- connects: Panini.Certified.CaseAssignment | Panini.Whole.LostCause | rows_iff | Prune already expressed actor slots before inverting the head stem, without dropping any viable case.
theorem rows_iff (i : Input) (n : Count) (c : Case) :
    c ∈ rows i n ↔ Row i c := by
  rw [rows,List.mem_filter,fits_iff,and_iff_right_iff_imp]
  have p : CaseAssignment.pending (argument i) = true ↔ Free i :=
    CaseAssignment.exactScope.iff_spec _
  rintro ⟨_,⟨rfl,_⟩ | ⟨rfl,a,_⟩ | ⟨rfl,a,_⟩⟩
  · unfold probes
    split <;> simp
  · simp [probes,p,a]
  · simp [probes,p,a]

/-- A locus **head** never places this actor in the locative, even
when the pronoun's dual genitive and locative sound alike. -/
theorem no_locative (i : Input) (n : Count) :
    i.heard ∉ LostCause.grammar.outputs (trial i .loc n) := by
  rw [← List.contains_iff_mem,← fits,fits_iff]
  simp [Row]

def oblique : Case → Option DeicticStem.Row
  | .gen => some .gen
  | .loc => some .loc
  | _ => none

def forms (i : Input) (c : Case) : List String :=
  match i.dependent with
  | .noun s => (Nominal.grammar false).outputs ⟨s,.masc,c,i.count⟩
  | .pronoun b u => (oblique c).toList.flatMap fun r =>
      DeicticStem.grammar.outputs ⟨b,u,r,i.count⟩

/-- Independent check on a proposed actor word, using the full inverse
paradigm for nouns and lexical body and tail for pronouns. -/
def Word (i : Input) (c : Case) (n : Count) (w : String) : Prop :=
  match i.dependent with
  | .noun s => (c,n) ∈ Grammar.Paradigm.analyze s .masc w
  | .pronoun b u => c = .gen ∧ u = .principal ∧
      ∃ k, n = DeicticStem.col k ∧ w = DeicticStem.word b .gen k

theorem same_number (i : Input) (n : Count) (k : DeicticStem.Column)
    (hn : Nominal.Numbered i.count n) :
    DeicticStem.Numbered i.count k ↔ n = DeicticStem.col k := by
  cases k <;> cases n <;>
    simp [DeicticStem.Numbered,DeicticStem.col,Nominal.Numbered] at hn ⊢ <;> omega

theorem pronoun_iff (i : Input) (b : DeicticStem.Base) (u : PronounChanges.Use)
    (e : i.dependent = .pronoun b u) (c : Case) (h : Row i c) (w : String) :
    w ∈ forms i c ↔ c = .gen ∧ u = .principal ∧
      ∃ k, DeicticStem.Numbered i.count k ∧ w = DeicticStem.word b .gen k := by
  rcases h.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    simp [forms,e,oblique,DeicticStem.words]

theorem forms_iff (i : Input) (c : Case) (n : Count) (w : String)
    (hc : Row i c) (hn : Nominal.Numbered i.count n) :
    w ∈ forms i c ↔ Word i c n w := by
  cases e : i.dependent with
  | noun s =>
    simp only [forms,Word,e,Nominal.words,Nominal.inverse]
    exact ⟨fun ⟨_,m,h⟩ => Construction.number_unique hn m ▸ h,fun h => ⟨n,hn,h⟩⟩
  | pronoun b u =>
    rw [pronoun_iff i b u e c hc w]
    simp only [Word,e,same_number i n _ hn]

abbrev Cell := Case × Count

def branch (i : Input) (n : Count) (c : Case) :=
  (forms i c).map fun w => ((c,n),w)

def run (i : Input) : List (Cell × String) :=
  (NumberCase.number? i.count).toList.flatMap fun n =>
    (rows i n).flatMap (branch i n)

def Licenses (i : Input) (z : Cell) (w : String) :=
  Nominal.Numbered i.count z.2 ∧ Row i z.1 ∧ Word i z.1 z.2 w

-- connects: Panini.Whole.LostCause | Panini.Whole.DeicticStem | sound_complete | The same kta stem observation and actor history that admit the locus reading determine the surviving pronoun row, even across dual syncretism.
-- connects: Panini.Whole.LostCause | Panini.Whole.Nominal | sound_complete | Invert the short or long participle and recover exactly the independent masculine actor words at the inferred cases.
theorem sound_complete (i : Input) (c : Case) (n : Count) (w : String) :
    ((c,n),w) ∈ run i ↔ Licenses i (c,n) w := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,Nominal.column,
    rows_iff,branch,List.mem_map,Prod.mk.injEq,Licenses]
  constructor
  · rintro ⟨_,k,_,h,_,f,⟨rfl,rfl⟩,rfl⟩
    exact ⟨k,h,(forms_iff _ _ _ _ h k).mp f⟩
  · rintro ⟨k,h,f⟩
    exact ⟨n,k,c,h,w,(forms_iff _ _ _ _ h k).mpr f,⟨rfl,rfl⟩,rfl⟩

/-- A support condition on the actor, with no hypothesis of a word. -/
def Supports (i : Input) (c : Case) : Prop :=
  match i.dependent with
  | .noun s => ∃ b, Nominal.BaseOf s b
  | .pronoun _ u => c = .gen ∧ u = .principal ∧ (i.count = 1 ∨ i.count = 2)

theorem available (i : Input) (c : Case) (n : Count)
    (hc : Row i c) (hn : Nominal.Numbered i.count n) :
    (∃ w, ((c,n),w) ∈ run i) ↔ Supports i c := by
  have pos := (Alternating.has_number i.count).mpr ⟨n,hn⟩
  simp only [sound_complete,Licenses,hn,hc,true_and,← forms_iff i c n _ hc hn]
  cases e : i.dependent with
  | noun s =>
    simp only [Supports,forms,e,Pass.outputs,List.mem_map]
    constructor
    · rintro ⟨_,_,m,_⟩
      exact ((Nominal.total_iff false _).mp (List.ne_nil_of_mem m)).1
    · intro h
      have ne := (Nominal.total_iff false ⟨s,.masc,c,i.count⟩).mpr ⟨h,pos⟩
      obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨_,a,m,rfl⟩
  | pronoun b u =>
    simp only [pronoun_iff i b u e c hc,Supports,e]
    constructor
    · rintro ⟨_,a,p,k,r,_⟩
      exact ⟨a,p,by cases k <;> simp_all [DeicticStem.Numbered]⟩
    · rintro ⟨a,p,d|d⟩
      · exact ⟨_,a,p,.one,d,rfl⟩
      · exact ⟨_,a,p,.two,d,rfl⟩

def Domain (i : Input) :=
  Heading i ∧ 0 < i.count ∧
  match i.dependent with
  | .noun s => (∃ b, Nominal.BaseOf s b) ∧ (i.heard = "kṣita" ∨ i.heard = "kṣīṇa")
  | .pronoun _ u =>
      u = .principal ∧ (i.count = 1 ∨ i.count = 2) ∧ Free i ∧ Personal i

theorem some_row (i : Input) :
    Domain i ↔ 0 < i.count ∧ ∃ c, Row i c ∧ Supports i c := by
  cases e : i.dependent with
  | noun s =>
    simp only [Domain,Supports,e]
    constructor
    · rintro ⟨h,k,b,sh|lg⟩
      · by_cases p : Free i
        · exact ⟨k,.instr,⟨h,.inr (.inl ⟨rfl,p,sh⟩)⟩,b⟩
        · exact ⟨k,.nom,⟨h,.inl ⟨rfl,.inr ⟨p,sh⟩⟩⟩,b⟩
      · exact ⟨k,.nom,⟨h,.inl ⟨rfl,.inl (.inl lg)⟩⟩,b⟩
    · rintro ⟨k,_,⟨h,r⟩,b⟩
      refine ⟨h,k,b,?_⟩
      by_cases sh : i.heard = "kṣita"
      · exact .inl sh
      · right
        simp [Personal,sh] at r
        rcases r with ⟨_,m⟩ | ⟨_,_,m⟩ <;> exact m
  | pronoun b u =>
    simp only [Domain,Supports,e]
    constructor
    · rintro ⟨h,k,p,d,f,a⟩
      exact ⟨k,.gen,⟨h,.inr (.inr ⟨rfl,f,a⟩)⟩,rfl,p,d⟩
    · rintro ⟨k,_,⟨h,r⟩,rfl,p,d⟩
      simp only [reduceCtorEq,false_and,false_or,true_and] at r
      exact ⟨h,k,p,d,r⟩

theorem continues (i : Input) (c : Case) (n : Count) :
    (∃ w, ((c,n),w) ∈ run i) ↔
      Nominal.Numbered i.count n ∧ Row i c ∧ Supports i c := by
  constructor
  · rintro ⟨w,m⟩
    obtain ⟨k,h,_⟩ := (sound_complete i c n w).mp m
    exact ⟨k,h,(available i c n h k).mp ⟨w,m⟩⟩
  · rintro ⟨k,h,b⟩
    exact (available i c n h k).mpr b

theorem progress (i : Input) : Domain i ↔ ∃ z w, (z,w) ∈ run i := by
  rw [some_row,Alternating.has_number]
  constructor
  · rintro ⟨⟨n,k⟩,c,r,s⟩
    exact ⟨(c,n),(continues i c n).mpr ⟨k,r,s⟩⟩
  · rintro ⟨⟨c,n⟩,w,h⟩
    obtain ⟨k,r,s⟩ := (continues i c n).mp ⟨w,h⟩
    exact ⟨⟨n,k⟩,c,r,s⟩

def grammar : Pass Input Cell String where
  accepts := Domain
  allows := Licenses
  run := run
  checked i z w := sound_complete i z.1 z.2 w
  progress i := by simpa only [Prod.exists,sound_complete] using progress i

/-- The genitive and instrumental can both be recovered from one
observation exactly at an expressive short stem with an open actor. -/
theorem both_iff (i : Input) (s : String) (e : i.dependent = .noun s) (n : Count) :
    ((∃ w, ((.instr,n),w) ∈ run i) ∧ (∃ w, ((.gen,n),w) ∈ run i)) ↔
      Nominal.Numbered i.count n ∧ (∃ b, Nominal.BaseOf s b) ∧ Heading i ∧ Free i ∧
      i.heard = "kṣita" ∧ (i.style = .akrosa ∨ i.style = .dainya) := by
  simp only [continues,Row,Supports,e,Personal,reduceCtorEq,false_and,false_or,
    or_false,true_and]
  by_cases sh : i.heard = "kṣita" <;> simp [sh]
  constructor
  · rintro ⟨_,k,⟨h,f,a⟩,b⟩
    exact ⟨k,b,h,f,a⟩
  · rintro ⟨k,b,h,f,a⟩
    exact ⟨⟨k,⟨h,f⟩,b⟩,k,⟨h,f,a⟩,b⟩

theorem shared_dual (i : Input) (b : DeicticStem.Base)
    (e : i.dependent = .pronoun b .principal) (d : i.count = 2)
    (h : Heading i) (p : Free i) (a : Personal i) :
    ∃ t u w, (t,w) ∈ DeicticStem.run ⟨b,.principal,.gen,2⟩ ∧
      (u,w) ∈ DeicticStem.run ⟨b,.principal,.loc,2⟩ ∧ t.index ≠ u.index ∧
      ((.gen,.du),w) ∈ run i ∧ ((.loc,.du),w) ∉ run i := by
  obtain ⟨t,u,w,g,l,diff⟩ :=
    (DeicticStem.common b .principal 2).mpr ⟨rfl,rfl⟩
  refine ⟨t,u,w,g,l,diff,?_,?_⟩
  · obtain ⟨k,kc,_,_,eq⟩ := (DeicticStem.complete _ _ _).mp g
    apply (sound_complete i .gen .du w).mpr
    refine ⟨d,⟨h,.inr (.inr ⟨rfl,p,a⟩)⟩,?_⟩
    rw [Word,e]
    exact ⟨rfl,rfl,k,(same_number i .du k d).mp (d.symm ▸ kc),eq⟩
  · simp [sound_complete,Licenses,Row]

/-! Termination uses a single cardinal lookup, at most three bounded
LostCause searches and one terminating inflection per surviving row.
Neither downstream grammar can branch on any reachable row. -/
theorem one (i : Input) (n : Count) (c : Case) (a : Row i c)
    (k : Nominal.Numbered i.count n) : (branch i n c).length ≤ 1 := by
  rw [branch,List.length_map]
  cases e : i.dependent with
  | noun s =>
    simp only [forms,e,Pass.outputs,List.length_map]
    by_cases ok : ∃ b, Nominal.BaseOf s b
    · obtain ⟨b,h⟩ := ok
      have na : c ≠ .abl := by
        rcases a.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      rw [Nominal.multiplicity false _ b n h k]
      simp [na]
    · have empty : (Nominal.grammar false).run ⟨s,.masc,c,i.count⟩ = [] := by
        apply Classical.byContradiction
        intro ne
        exact ok ((Nominal.total_iff false _).mp ne).1
      simp [empty]
  | pronoun b u =>
    simp only [forms,e]
    cases oblique c with
    | none => simp
    | some r =>
      simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        Pass.outputs,List.length_map]
      exact DeicticStem.bound _

theorem bound (i : Input) : (run i).length ≤ 3 := by
  unfold run
  cases hn : NumberCase.number? i.count with
  | none => simp
  | some n =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    have aux (cs : List Case) (h : ∀ c ∈ cs, Row i c) :
        (cs.flatMap (branch i n)).length ≤ cs.length := by
      induction cs with
      | nil => simp
      | cons c cs ih =>
        have a := one i n c (h _ (by simp)) ((Nominal.column _ _).mp hn)
        have b := ih (fun x m => h x (List.mem_cons_of_mem _ m))
        rw [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    refine Nat.le_trans (aux _ (fun c m => (rows_iff i n c).mp m)) ?_
    apply Nat.le_trans (List.length_filter_le _ _)
    unfold probes
    split <;> decide

def sample : Input :=
  {time := LostCause.sample.time, heard := "kṣita", dependent := .noun "devadatta"}

def near : Input :=
  {sample with heard := "kṣīṇa", dependent := .pronoun .idam .principal}

theorem contrasts :
    grammar.outputs sample = ["devadattena"] ∧
    grammar.outputs {sample with heard := "kṣīṇa"} = ["devadattaḥ","devadattasya"] ∧
    grammar.outputs {sample with style := .dainya} =
      ["devadattaḥ","devadattena","devadattasya"] ∧
    grammar.outputs near = ["asya"] ∧
    grammar.outputs {near with count := 2} = ["anayoḥ"] ∧
    grammar.outputs {near with heard := "kṣita", style := .akrosa} = ["asya"] := by
  decide +kernel

theorem controls :
    grammar.outputs {near with heard := "kṣita"} = [] ∧
    grammar.outputs {near with heard := "kṣīna"} = [] ∧
    grammar.outputs {near with dependent := .pronoun .idam .name} = [] ∧
    grammar.outputs {near with count := 3} = [] ∧
    grammar.outputs {near with prior := [⟨⟨0,1,.agent⟩,some .ting⟩]} = [] ∧
    grammar.outputs {near with prior := [⟨⟨2,1,.agent⟩,some .ting⟩]} = ["asya"] ∧
    grammar.outputs {sample with count := 0} = [] ∧
    grammar.outputs {sample with root := .ksisHarm} = [] := by
  decide +kernel

end Panini.Whole.LoanRole
