import Panini.Whole.FinalKap
import Panini.Whole.AbstractName
import Panini.Whole.Belonging
import Panini.Whole.Nominal
import Panini.Certified.WordJoins
import Panini.Certified.InitialGrade
import Panini.Certified.VerbAlternation
import Panini.Certified.StemEndings

/-!
# When the last member of suhṛdaya still has a choice

Read śobhanaṃ hṛdayam asya as in Nyāsa on 6.3.51. The ordered
nominatives in this paraphrase have the normalized member keys su and
hṛdaya. This correspondence is supplied. We check coreference, a separate
possessor and competing analyses. We require the joined, kap-free
suhṛdaya branch. The lexical friend reading would already replace
hṛdaya under 5.4.150. It cannot supply the untouched member here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.150.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.51.htm

Only the special abstract suffix in the bhāva reading and the ordinary
residual relation in the idam reading are requested. The open brāhmaṇādi
classification of this compound is explicit in Kāśikā 6.3.51. On the same
base Nyāsa 7.3.19 identifies both affixes and distinguishes the two
sources of hṛd. Neither the separate hṛd lexeme nor WorthyUse's yat
reading enters this search. No action reading, tva, tal, optional free
phrase, derivation from a kap base, or claim of exhaustive usage.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.19.htm

The Puṣpā Kāśikā at 6.3.51 gives sauhārdyam and sauhṛdayyam. We follow
its double y and the final-a deletion analysis of Bālamanoramā there.
The Sanskrit Documents transcription of Kāśikā there prints a single y.
Kāśikā at 7.3.19 gives sauhārdam for the relational reading.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm

Marker analyses and exponents are supplied from the two technical
suffixes. Grade placement uses the current member. Trimming the final a
does not change either first vowel. We apply the ordinary short-a
neuter nominative singular paradigm to the new derivative. No accent or
external sandhi. Internal sound strings use SLP1, public outputs IAST.
-/

namespace Panini.Whole.HeartWord

open Certified
open Batch.B101 (Case)

inductive Reading where
  | state | related | sequence
  deriving DecidableEq

structure Input where
  qualified : Nat
  heart : Nat
  owner : Nat
  possessions : List (Nat × Nat)
  prior : Coordination.Record := []
  friend : Bool := false
  role : Case := .gen
  reading : Reading := .state
  intended : Nat := 1
  expressed : List Nat := [1]
  index : List RegionalDerivation.Entry := []

/-- The local occurrences 1, 2 are independent of the referent indices.
The genitive of the possessive paraphrase differs from the later genitive
of the compound in the taddhita paraphrase. -/
def compound (x : Input) : FinalKap.Input :=
  {left := (⟨1,"su",some .nom⟩,x.qualified),
   right := (⟨2,"hfdaya",some .nom⟩,x.heart),
   target := x.owner, prior := x.prior,
   links := x.possessions.map fun p => (p.1,p.2,.gen),
   a := {relation := if x.friend then .friend else .other}}

def bare (x : Input) :=
  let i := compound x
  (FinalKap.enumerate i).contains (.suffix .residual,CompoundTails.retain (FinalKap.frame i))

def Source (x : Input) :=
  x.qualified = x.heart ∧ x.heart ≠ x.owner ∧
  (x.heart,x.owner) ∈ x.possessions ∧ Coordination.Residual x.prior [1,2] ∧
  x.friend = false

private theorem owners (x : Input) (n : Nat) :
    CompoundLimits.OtherCase (FinalKap.group (compound x)) n ↔
      (n,x.owner) ∈ x.possessions := by
  simp [CompoundLimits.OtherCase,FinalKap.group,compound,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨_,⟨_,_,h,rfl,rfl,rfl⟩,_⟩
    exact h
  · intro h
    exact ⟨.gen,⟨n,x.owner,h,rfl,rfl,rfl⟩,by decide⟩

theorem bare_iff (x : Input) : bare x = true ↔ Source x := by
  let i := compound x
  have survives : FinalKap.Explains i (.suffix .residual)
      (CompoundTails.retain (FinalKap.frame i)) ↔ x.friend = false := by
    rw [← FinalKap.paths_iff]
    let fixed (b : Bool) := compound
      {qualified := 1,heart := 1,owner := 2,possessions := [(1,2)],friend := b}
    change (.suffix .residual,CompoundTails.retain (FinalKap.frame (fixed x.friend))) ∈
      FinalKap.paths (fixed x.friend) ↔ x.friend = false
    cases x.friend <;> decide +kernel
  rw [bare,List.contains_iff_mem,FinalKap.complete,FinalKap.Derives,survives,
    FinalKap.Valid,CompoundLimits.Internal]
  simp only [owners]
  simp [Source,FinalKap.group,compound,CompoundLimits.Group.ids,and_assoc]
  constructor
  · rintro ⟨⟨n,h,g,d,p⟩,q,f⟩
    rw [← d] at h g p
    exact ⟨g,h,p,q,f⟩
  · rintro ⟨g,h,p,q,f⟩
    exact ⟨⟨x.heart,h,g,rfl,p⟩,q,f⟩

/-! ## The affix depends on the construction -/

inductive Affix where
  | syan | an
  deriving DecidableEq

def quality (x : Input) : ComparisonSense.Abstract :=
  {word := "suhṛdaya",role := x.role,formation := .bahuvrihi false,
   reading := if x.reading = .state then .ground else .other,
   ending := some "hṛdaya",lists := [.brahmanadi],
   soundsRev := ["a","y","a","d","ṛ","h","u","s"],
   syllablesRev := [.light,.light,.light,.light]}

def special (x : Input) := (AbstractName.ranked (quality x)).contains .syan

theorem special_iff (x : Input) :
    special x = true ↔ x.role = .gen ∧ x.reading = .state := by
  rw [special,List.contains_iff_mem,AbstractName.ranked_iff]
  cases h : x.reading <;>
    simp [AbstractName.Strong,AbstractName.Wins,AbstractName.Shape,
      ComparisonSense.officeSpec,ComparisonSense.colorSpec,ComparisonSense.ikLightSpec,
      ComparisonSense.traitSpec,ComparisonSense.Both,ComparisonSense.Allowed,quality,h]

def translate : Case → Materials.Case
  | .nom => .nom | .acc => .acc | .instr => .ins | .dat => .dat
  | .abl => .abl | .gen => .gen | .loc => .loc

def survey (x : Input) : Belonging.Input :=
  {f := {stem := "suhṛdaya",role := translate x.role,
         sense := match x.reading with
           | .related => .belonging
           | .sequence => .sequence
           | .state => .other},
   origin := .noun (some (.other,"hṛdaya")) .other,
   intended := x.intended, expressed := x.expressed, index := x.index}

def ordinary (x : Input) :=
  (Belonging.grammar.outputs (survey x)).contains (.perform 1 (.add "suhṛdaya" .an))

def Association (x : Input) :=
  x.reading = .related ∧ x.intended ∈ x.expressed ∧
    RegionalDerivation.Fresh x.intended x.index

theorem ordinary_iff (x : Input) :
    ordinary x = true ↔ x.role = .gen ∧ Association x := by
  have common : Belonging.Wins (survey x) .common := by
    apply (Belonging.winner ⟨survey x,Belonging.preliminary (survey x)⟩
      ((Belonging.preliminary_iff ..).mp rfl) .common).mp
    unfold survey
    cases x.role <;> cases x.reading <;> rfl
  have opens : ordinary x = true ↔ Belonging.Scope (survey x) := by
    rw [ordinary,List.contains_iff_mem,Belonging.complete]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨.common,h,common,.an,rfl,rfl⟩⟩
  have gen : translate x.role = .gen ↔ x.role = .gen := by cases x.role <;> decide
  rw [opens]
  cases h : x.reading <;>
    simp [Belonging.Scope,Belonging.Anchored,Belonging.CorporateLine,
      Belonging.Input.group,Belonging.Change,Belonging.Input.single,
      Belonging.Association,Materials.Related,Materials.Support,Association,
      survey,h,gen,and_assoc]

def select (x : Input) : List (Unit × Affix) :=
  if bare x then
    if special x then [((),.syan)] else if ordinary x then [((),.an)] else []
  else []

def Justified (x : Input) : Affix → Prop
  | .syan => x.reading = .state
  | .an => Association x

def Offered (x : Input) (a : Affix) := Source x ∧ x.role = .gen ∧ Justified x a
def Domain (x : Input) := Source x ∧ x.role = .gen ∧ (x.reading = .state ∨ Association x)

-- connects: Panini.Whole.FinalKap | Panini.Whole.AbstractName | select_iff | The retained non-friend compound can now supply the brāhmaṇādi special on a state reading.
-- connects: Panini.Whole.FinalKap | Panini.Whole.Belonging | select_iff | The other reading requires a fresh expressed relation and the retained member on that same compound.
theorem select_iff (x : Input) (a : Affix) : ((),a) ∈ select x ↔ Offered x a := by
  cases h : x.reading <;> cases a <;>
    simp [select,bare_iff,special_iff,ordinary_iff,Offered,Justified,Association,h,
      List.mem_ite_nil_right,and_assoc]

def choose : Pass Input Unit Affix where
  accepts := Domain
  allows x _ a := Offered x a
  run := select
  checked x _ a := select_iff x a
  progress := by
    intro x
    constructor
    · rintro ⟨s,g,h|h⟩
      · exact ⟨(),.syan,s,g,h⟩
      · exact ⟨(),.an,s,g,h⟩
    · rintro ⟨_,a,s,g,h⟩
      refine ⟨s,g,?_⟩
      cases a
      · exact .inl h
      · exact .inr h

/-! ## The lexical choice and the two competing grade placements -/

inductive Edge where
  | short | full
  deriving DecidableEq

def first : VrddhiBases.Member := ⟨['s'],.u,[]⟩

def last (e : Edge) : VrddhiBases.Member :=
  ⟨['h'],.r,if e = .short then ['d'] else ['d','a','y','a']⟩

/-- Only the additional letters in this phoneme inventory. -/
def iast (cs : List Char) : String := String.mk (cs.flatMap fun
  | 'f' => ['ṛ']
  | 'O' => ['a','u']
  | 'A' => ['ā']
  | c => [c])

def key : Affix → String
  | .an => "aṇ"
  | .syan => "ṣyañ"

def trial (a : Affix) (e : Edge) : WordJoins.Query :=
  ⟨{left := iast (VrddhiBases.Word (last .full)),site := .affix (key a)},
    iast (VrddhiBases.Word (last e))⟩

def admitEdge (a : Affix) (e : Edge) :=
  WordJoins.form "hṛdaya" WordJoins.heart "hṛd" false (trial a e) ||
  WordJoins.form "hṛdaya" WordJoins.heartOption "hṛd" true (trial a e)

theorem edge_iff (a : Affix) (e : Edge) :
    admitEdge a e = true ↔ e = .short ∨ a = .syan := by
  rw [admitEdge,Bool.or_eq_true,WordJoins.exactHeart.iff_spec,
    WordJoins.exactHeartOption.iff_spec]
  cases a <;> cases e <;>
    simp [WordJoins.Heart,WordJoins.HeartOption,WordJoins.Allows,
      WordJoins.Takes,WordJoins.Inside,trial,key,
      show iast (VrddhiBases.Word (last .full)) = "hṛdaya" from rfl,
      show iast (VrddhiBases.Word (last .short)) = "hṛd" from rfl]

def suffix : Affix → VrddhiBases.Affix
  | .an => ⟨.taddhita,['R'],"aR"⟩
  | .syan => ⟨.taddhita,['z','Y'],"zyaY"⟩

def visible : Affix → VerbAlternation.Suffix
  | .an => {cls := .taddhita,text := ['a'],marks := [.nn]}
  | .syan => {cls := .taddhita,text := ['y','a'],marks := [.ny]}

def doubled (a : Affix) (e : Edge) : InitialGrade.HeartSite :=
  ⟨⟨first,last e,suffix a,[],
    ⟨true,true,VrddhiBases.render true first,VrddhiBases.render true (last e)⟩⟩,
   false,false⟩

def simple (a : Affix) (e : Edge) : VerbAlternation.Site :=
  {left := first.onset,trial := VrddhiBases.sound first.vowel,
   right := VrddhiBases.Word (last e),a := visible a,
   out := VrddhiBases.render true first ++ VrddhiBases.Word (last e)}

theorem both_iff (a : Affix) (e : Edge) :
    InitialGrade.heart (doubled a e) = true ↔ e = .short := by
  rw [InitialGrade.exactHeart.iff_spec,InitialGrade.Heart,
    ← VrddhiBases.marked_iff,← InitialGrade.mantra_iff,
    ← VrddhiBases.form_iff,← VrddhiBases.form_iff]
  cases a <;> cases e <;> decide

theorem first_available (a : Affix) (e : Edge) :
    VerbAlternation.initialRun (simple a e) = true := by
  rw [VerbAlternation.exactInitial.iff_spec,VerbAlternation.Initial,
    ← VerbAlternation.marked_iff,VerbAlternation.First,← VerbAlternation.raiseSite_iff]
  refine ⟨?_,?_,?_,?_⟩
  · cases a <;> rfl
  · cases a <;> rfl
  · change ∀ c ∈ ['s'], c ∉ Batch.B175.vowels
    decide
  · cases a <;> cases e <;> rfl

/-- An available ordinary first grade is superseded when the changed
member licenses the specific two-target proposal. -/
def graded (a : Affix) (e : Edge) :=
  let d := doubled a e
  let s := simple a e
  if InitialGrade.heart d then d.site.proposed.left ++ d.site.proposed.right
  else if VerbAlternation.initialRun s then s.out else []

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.InitialGrade | graded_eq | The general first-vowel proposal succeeds even with hṛd but only the two-target proposal survives there.
theorem graded_eq (a : Affix) (e : Edge) :
    graded a e = (if e = .short then "sOhArd".toList else "sOhfdaya".toList) := by
  unfold graded
  dsimp only
  simp only [both_iff,first_available,if_true]
  cases e <;> rfl

/-! ## The surviving stem reaches the ordinary neuter paradigm -/

def position (a : Affix) (e : Edge) : Bases.Edge :=
  let after : Bases.Suffix := match a with
    | .an => {family := .afterSupThroughKap (key a),onset := .a,markers := [.«ṇ»]}
    | .syan => {family := .afterSupThroughKap (key a),onset := .y,markers := [.«ṣ»,.«ñ»]}
  ⟨[.s,.u,.h,.«ṛ»,.d] ++ (if e = .short then [] else [.a,.y,.a]),some after,.bha⟩

theorem bha (a : Affix) (e : Edge) :
    Bases.classify Bases.bha (position a e) = true := by
  rw [Bases.exactBha.iff_spec]
  cases a <;>
    refine ⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,by decide,?_,rfl⟩
  · exact .inl rfl
  · exact .inr (by decide)

def junction (a : Affix) (e : Edge) (cs : List Char) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (position a e),cs.dropLast,(cs.getLast?).getD '?',
    {exposed := (visible a).text},cs.dropLast⟩

theorem loss_iff (a : Affix) (e : Edge) :
    StemEndings.elideAI (junction a e (graded a e)) = true ↔ e = .full := by
  rw [StemEndings.exactAI.iff_spec,graded_eq]
  unfold junction
  rw [bha]
  cases e <;> cases a <;> decide

def stem (a : Affix) (e : Edge) :=
  let cs := graded a e
  let q := junction a e cs
  iast ((if StemEndings.elideAI q then q.out else cs) ++ (visible a).text)

def trunk : Edge → String
  | .short => "sauhārd"
  | .full => "sauhṛday"

def exponent : Affix → String
  | .syan => "ya"
  | .an => "a"

-- connects: Panini.Certified.InitialGrade | Panini.Certified.StemEndings | stem_eq | Loss applies on the singly graded branch, preserving the y before the incoming ya.
theorem stem_eq (a : Affix) (e : Edge) : stem a e = trunk e ++ exponent a := by
  unfold stem
  dsimp only
  simp only [loss_iff]
  rw [graded_eq]
  cases a <;> cases e <;> rfl

def decline (a : Affix) (e : Edge) :=
  (Nominal.grammar false).outputs ⟨stem a e,.neuter,.nom,1⟩

def citation (a : Affix) (e : Edge) := trunk e ++ exponent a ++ "m"

theorem inflection (a : Affix) (e : Edge) : decline a e = [citation a e] := by
  rw [decline,stem_eq,Nominal.agreement]
  cases a <;> cases e <;> rfl

def finish (a : Affix) : List (Edge × String) :=
  ([Edge.short,.full].filter (admitEdge a)).flatMap fun e =>
    (decline a e).map (e,·)

def ReadingOf (a : Affix) (e : Edge) (w : String) :=
  (e = .short ∨ a = .syan) ∧ w = citation a e

-- connects: Panini.Certified.WordJoins | Panini.Certified.InitialGrade | finish_iff | Only genuine hṛd outcomes acquire the second grade. The direct aṇ and ṣyañ offer different sets of members.
theorem finish_iff (a : Affix) (e : Edge) (w : String) :
    (e,w) ∈ finish a ↔ ReadingOf a e w := by
  have all (z : Edge) : z ∈ [Edge.short,.full] := by cases z <;> simp
  simp only [finish,List.mem_flatMap,List.mem_filter,all,true_and,edge_iff,
    inflection,List.map_cons,List.map_nil,List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨e,h,rfl,rfl⟩

def spelling : Pass Affix Edge String where
  accepts _ := True
  allows := ReadingOf
  run := finish
  checked := finish_iff
  progress a := ⟨fun _ => ⟨.short,citation a .short,.inl rfl,rfl⟩,fun _ => trivial⟩

def grammar := choose.chain spelling (fun _ _ _ _ => trivial)

theorem history_iff (x : Input) (a : Affix) (e : Edge) (w : String) :
    (((),a,e),w) ∈ grammar.run x ↔ Offered x a ∧ ReadingOf a e w :=
  grammar.checked x ((),a,e) w

/-- A criterion directly on the incoming analysis and the observed
nominative. It mentions no technical suffix, intermediate or algorithm. -/
def Evidence (x : Input) (w : String) :=
  Source x ∧ x.role = .gen ∧
    ((x.reading = .state ∧ (w = "sauhārdyam" ∨ w = "sauhṛdayyam")) ∨
     (Association x ∧ w = "sauhārdam"))

-- connects: Panini.Certified.WordJoins | Panini.Whole.Nominal | complete | The two suffix environments produce exactly the three cited neuter nominatives, with their semantic conditions recovered.
theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Evidence x w := by
  rw [grammar.realizes]
  change (∃ p : Unit × Affix × Edge, Offered x p.2.1 ∧ ReadingOf p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨_,a,e⟩,⟨s,g,r⟩,h,rfl⟩
    refine ⟨s,g,?_⟩
    cases a with
    | syan =>
      left
      refine ⟨r,?_⟩
      cases e
      · exact .inl rfl
      · exact .inr rfl
    | an =>
      rcases h with rfl | h
      · exact .inr ⟨r,rfl⟩
      · contradiction
  · rintro ⟨s,g,⟨r,rfl|rfl⟩|⟨r,rfl⟩⟩
    · exact ⟨((),.syan,.short),⟨s,g,r⟩,.inl rfl,rfl⟩
    · exact ⟨((),.syan,.full),⟨s,g,r⟩,.inr rfl,rfl⟩
    · exact ⟨((),.an,.short),⟨s,g,r⟩,.inl rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

/-- All input lists are scanned structurally. There is one retained
compound under test, at most one affix, and two edges with singleton
inflections. No later operation reopens an earlier competition. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  have few (a : Affix) : (spelling.outputs a).length ≤ 2 := by
    change ((finish a).map Prod.snd).length ≤ 2
    rw [List.length_map]
    unfold finish
    cases a <;> simp [List.filter_cons,edge_iff,inflection]
  rw [grammar,Pass.outputs_chain]
  change ((select x).map Prod.snd |>.flatMap spelling.outputs).length ≤ 2
  unfold select
  split
  · split
    · simpa using few .syan
    · split
      · simpa using few .an
      · simp
  · simp

def kindhearted : Input :=
  {qualified := 7,heart := 7,owner := 8,possessions := [(7,8)]}

def related : Input := {kindhearted with reading := .related}

theorem contrast :
    grammar.outputs kindhearted = ["sauhārdyam","sauhṛdayyam"] ∧
    grammar.outputs related = ["sauhārdam"] := by decide +kernel

theorem controls :
    grammar.outputs {kindhearted with friend := true} = [] ∧
    grammar.outputs {kindhearted with qualified := 6} = [] ∧
    grammar.outputs {kindhearted with possessions := [(8,7)]} = [] ∧
    grammar.outputs {kindhearted with role := .acc} = [] ∧
    grammar.outputs {related with reading := .sequence} = [] ∧
    grammar.outputs {related with expressed := [3]} = [] ∧
    grammar.outputs {related with index := [(1,⟨1,92⟩)]} = [] ∧
    "sauhṛdayam" ∉ grammar.outputs kindhearted ∧
    "sauhṛdyam" ∉ grammar.outputs kindhearted ∧
    "sauhārdayyam" ∉ grammar.outputs kindhearted ∧
    "sauhṛdayam" ∉ grammar.outputs related := by decide +kernel

end Panini.Whole.HeartWord
