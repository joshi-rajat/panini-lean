import Panini.Whole.GenitiveJoin
import Panini.Whole.KeeperTone
import Panini.Whole.GodsTone
import Panini.Certified.CaseOptions
import Panini.Grammar.Phonemes

/-!
# Whose village? From the dependent's sense to the written udātta

Kāśikā and Nyāsa on 6.2.84 explicitly distinguish the genitive of the
owner in devagrāma from that of the inhabitants in dākṣigrāma and
māhakigrāma. The latter settlements are referred to as theirs. This is
a connection expressed by the dependent, even when one can infer a
residing event. A demand to express a direct role is a different input.
On 85 Kāśikā records two views. Follow the one dropping anivasantaḥ,
also used in FurtherPitch. Thus dākṣighoṣa can name a habitation of
the Dākṣis and still receive initial high. Nyāsa identifies the genitive
compounds and the displacement of the ordinary compound accent.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.85.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm

Scope is the joined branch of an ordinary two-member genitive tatpuruṣa,
with a nominative singular settlement as the head in the expansion.
Take lexical identity, referents, number of the dependent, semantic
alternatives and remaining word-level demands as input. Use the normal
dependent-first order and simple concatenation after internal suP loss.
Each analysis of an edge supplies a single reading. No lexical accent
is needed for either competing assignment. Exclude group-denoting
grāma, other ghoṣādi, regional derivatives, other accent exceptions,
external inflection and dependent svarita. Output is IAST with a combining
acute at the high vowel. Uncited combinations are conditional predictions.

CityTone assumes a compound in -pura. EndTone treats the adjacent school
rule. TownForms uses a dākṣigrāma base for derivation. Here the same
directed evidence must survive case assignment and genitive compounding
before its meaning can distinguish the vowels of the settlement name.
-/

namespace Panini.Whole.HamletTone

open Batch Certified
open CaseOptions (Dependency Content Relational)
open CompoundPitch (Beat Boundary score)
open Integration.Nasal (spell)
open Grammar.Phonemes (slp)

inductive People where
  | deva | daksi | mahaki
  deriving DecidableEq

inductive Settlement where
  | grama | ghosa
  deriving DecidableEq

inductive Reading where
  | ownership | residence
  deriving DecidableEq

def People.stem : People → B163.Stem
  | .deva => [.listed .d,.listed .e,.listed .v,.listed .a]
  | .daksi => [.listed .d,.aa,.listed .k,.listed .«ṣ»,.listed .i]
  | .mahaki => [.listed .m,.aa,.listed .h,.listed .a,.listed .k,.listed .i]

def Settlement.stem : Settlement → B163.Stem
  | .grama => [.listed .g,.listed .r,.aa,.listed .m,.listed .a]
  | .ghosa => [.listed .gh,.listed .o,.listed .«ṣ»,.listed .a]

structure Name where
  people : People
  place : Settlement

def Name.word (n : Name) := spell n.people.stem ++ spell n.place.stem
def Name.base (n : Name) := slp (n.people.stem ++ n.place.stem)
def Name.width (n : Name) := (B133.nuclei n.word.data).length

abbrev Edge := Dependency Nat × Nat

/-- The first index of the graph is the meaning to be conveyed.
Within each graph an edge has a head and a directed dependent. -/
structure Input where
  name : Name
  left : Nat
  right : Nat
  leftRef : Nat
  rightRef : Nat
  links : Reading → List Edge
  number : B063.Count := .pl
  headContent : List Content := [.stem,.number]

def Linked (i : Input) (r : Reading) : Prop :=
  ∃ d, (d,i.left) ∈ i.links r ∧ d.head = i.right ∧ Relational d

def Plain (i : Input) : Prop :=
  ∀ x ∈ i.headContent, x = .stem ∨ x = .gender ∨ x = .measure ∨ x = .number

def Eligible (i : Input) (r : Reading) : Prop :=
  Linked i r ∧ Plain i ∧ i.left ≠ i.right ∧ i.rightRef ≠ i.leftRef

def graph (i : Input) (r : Reading) : CaseAssignment.Graph (Dependency Nat) :=
  ⟨i.left,(i.links r).filter fun edge => edge.1.head == i.right⟩

def dependent (i : Input) (r : Reading) :=
  CaseOptions.residue ⟨graph i r,i.number,.gen,B063.sup .gen i.number⟩

def head (i : Input) :=
  CaseOptions.plain ⟨i.headContent,.sg,.nom,B063.sup .nom .sg⟩

theorem dependent_iff (i : Input) (r : Reading) :
    dependent i r = true ↔ Linked i r := by
  rw [dependent,CaseOptions.exactResidue.iff_spec]
  simp [CaseOptions.residueSpec,CaseAssignment.Related,CaseAssignment.Reads,
    B063.readSupIff,graph,Linked,and_assoc]

theorem head_iff (i : Input) : head i = true ↔ Plain i := by
  rw [head,CaseOptions.exactPlain.iff_spec]
  simp [CaseOptions.plainSpec,CaseAssignment.Reads,B063.readSupIff,Plain]

/-- A failed case test cannot furnish a subanta to the joined branch.
Project the original edges to undirected support only at this point. -/
def request (i : Input) (r : Reading) : CompoundLimits.Gen :=
  {pair := ⟨⟨i.left,spell i.name.people.stem,if dependent i r then some .gen else none⟩,
            ⟨i.right,spell i.name.place.stem,if head i then some .nom else none⟩,
            (i.links r).map fun edge => (edge.2,edge.1.head)⟩
   dependentRef := i.leftRef
   headRef := i.rightRef}

theorem source_iff (i : Input) (r : Reading) :
    CompoundLimits.Source (request i r) ↔ Linked i r ∧ Plain i ∧ i.left ≠ i.right := by
  by_cases d : Linked i r
  · have edge : ((request i r).pair.x.id,(request i r).pair.y.id) ∈
        (request i r).pair.dependencies := by
      obtain ⟨x,h,k,_⟩ := d
      exact List.mem_map.mpr ⟨(x,i.left),h,Prod.ext rfl k⟩
    simp only [CompoundLimits.Source,Coordination.Supported,edge,true_or,and_true]
    by_cases h : Plain i <;>
      simp [request,dependent_iff,head_iff,d,h]
  · simp [CompoundLimits.Source,request,dependent_iff,d]

def forms (i : Input) (r : Reading) :=
  (GenitiveJoin.plans (request i r)).contains (GenitiveJoin.joined (request i r))

-- connects: Panini.Certified.CaseOptions | Panini.Whole.GenitiveJoin | forms_iff | The same directed dependency must express a residual connection and survive the genitive exclusions, including coreference.
theorem forms_iff (i : Input) (r : Reading) : forms i r = true ↔ Eligible i r := by
  rw [forms,List.contains_iff_mem,GenitiveJoin.join_iff,source_iff]
  simp [GenitiveJoin.Barred,GenitiveJoin.Withheld,GenitiveJoin.Present,GenitiveJoin.Place,
    CompoundLimits.Restricted,request,Eligible,and_assoc]

/-! ## The competing contours on the joined stem -/

private def flat : Beat := ⟨.low,.low⟩

def site (n : Name) (r : Reading) : Boundary :=
  {x := ⟨spell n.people.stem,flat,
          List.replicate (B132.nuclei (slp n.people.stem) - 1) flat⟩
   y := ⟨spell n.place.stem,flat,[⟨.low,.high⟩]⟩
   form := .genitive
   named := true
   link := if r = .residence then .residence else .other}

def patternAt (n : Name) (r : Reading) (a : CompoundPitch.Accent) :=
  (score (site n r) a).map GodsTone.lower

def baseline (n : Name) (r : Reading) : AccentRemainders.Samasa :=
  ⟨⟨{base := n.base},patternAt n r .earlier⟩,.elsewhere,slp n.place.stem,[]⟩

theorem widths (n : Name) : B132.nuclei n.base = n.width ∧ 2 ≤ n.width := by
  obtain ⟨x,y⟩ := n
  cases x <;> cases y <;> exact ⟨rfl,by decide⟩

theorem contours (n : Name) (r : Reading) :
    patternAt n r .earlier = B132.acute (n.width - 1) 0 ∧
    patternAt n r .initial = B132.acute 0 (n.width - 1) := by
  obtain ⟨x,y⟩ := n
  cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem background (n : Name) (r : Reading) :
    AccentRemainders.compound (baseline n r) = true := by
  have h := (widths n).2
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_⟩
  · change B132.nuclei n.base ≠ 0
    rw [(widths n).1]
    omega
  · have z : B132.nuclei "" = 0 := rfl
    simp only [AccentBases.Peak,AccentBases.size,baseline,(widths n).1,z,Nat.add_zero,
      (contours n r).1,show n.width - (n.width - 1) - 1 = 0 by omega,and_true]
    omega

def village (n : Name) (r : Reading) :=
  CompoundPitch.applyPitch .initial false CompoundPitch.village
    ⟨site n r,score (site n r) .initial⟩

def hamlet (n : Name) (r : Reading) :=
  FurtherPitch.propose FurtherPitch.hamlet .initial
    ⟨{b := site n r,tatpurusa := true},score (site n r) .initial⟩

theorem village_iff (n : Name) (r : Reading) :
    village n r = true ↔ n.place = .grama ∧ r = .ownership := by
  rw [village,CompoundPitch.exactGrama.iff_spec]
  simp only [CompoundPitch.Assign,CompoundPitch.realizes_iff,and_true,site]
  cases n.place <;> cases r <;> decide

theorem hamlet_iff (n : Name) (r : Reading) :
    hamlet n r = true ↔ n.place = .ghosa := by
  rw [hamlet,FurtherPitch.exactHamlet.iff_spec]
  simp only [FurtherPitch.Hamlet,FurtherPitch.Effect,CompoundPitch.realizes_iff,and_true,site]
  cases n.place <;> decide

def RetainsFinal (n : Name) (r : Reading) := n.place = .grama ∧ r = .residence

def resolve (n : Name) (r : Reading) :=
  if village n r || hamlet n r then patternAt n r .initial else patternAt n r .earlier

-- connects: Panini.Certified.CompoundPitch | Panini.Certified.FurtherPitch | priority | Residences block initial high before grāma alone. The ghoṣa grant does not inherit that restriction.
theorem priority (n : Name) (r : Reading) :
    resolve n r = if n.place = .grama ∧ r = .residence then
      B132.acute (n.width - 1) 0 else B132.acute 0 (n.width - 1) := by
  simp only [resolve,Bool.or_eq_true,village_iff,hamlet_iff,(contours n r).1,
    (contours n r).2]
  cases h : n.place <;> cases r <;> simp

theorem peak (n : Name) (r : Reading) :
    (resolve n r).length = n.width ∧ (resolve n r).count .udatta = 1 ∧
    (resolve n r).idxOf .udatta < n.width := by
  have h := (widths n).2
  rw [priority]
  split
  · obtain ⟨a,b,c⟩ := B132.one_peak (n.width - 1) 0
    rw [a,b,c]
    exact ⟨by omega,rfl,by omega⟩
  · obtain ⟨a,b,c⟩ := B132.one_peak 0 (n.width - 1)
    rw [a,b,c]
    exact ⟨by omega,rfl,by omega⟩

/-! ## A written result and an independent relation on the split word -/

def write (n : Name) (k : Nat) := String.mk (KeeperTone.writeAt n.word.data k)

theorem written (n : Name) (k : Nat) (h : k < n.width) (w : String) :
    w = write n k ↔ KeeperTone.Printed n.word k w := by
  constructor
  · rintro rfl
    obtain ⟨l,v,t,e,a,b⟩ := KeeperTone.seat n.word.data k h
    refine ⟨l,v,t,e,a,b,?_⟩
    change KeeperTone.writeAt n.word.data k = _
    rw [← b,e,KeeperTone.write_split l t v a]
  · rintro ⟨l,v,t,e,a,b,z⟩
    apply String.ext
    change w.data = KeeperTone.writeAt n.word.data k
    rw [← b,e,z,KeeperTone.write_split l t v a]

def Surface (n : Name) (r : Reading) (w : String) : Prop :=
  (RetainsFinal n r ∧ KeeperTone.Printed n.word (n.width - 1) w) ∨
  ((r = .ownership ∨ n.place = .ghosa) ∧ KeeperTone.Printed n.word 0 w)

def output (n : Name) (r : Reading) := write n ((resolve n r).idxOf .udatta)

theorem surface_iff (n : Name) (r : Reading) (w : String) :
    w = output n r ↔ Surface n r w := by
  rw [output,written n _ (peak n r).2.2,priority]
  cases p : n.place <;> cases r <;>
    simp [Surface,RetainsFinal,p,(B132.one_peak _ _).2.1]

def histories (i : Input) :=
  [Reading.ownership,.residence].filter fun r =>
    forms i r && AccentRemainders.compound (baseline i.name r)

def run (i : Input) : List (Reading × String) :=
  (histories i).map fun r => (r,output i.name r)

def Derives (i : Input) (r : Reading) (w : String) :=
  Eligible i r ∧ Surface i.name r w

def Domain (i : Input) := ∃ r, Eligible i r

theorem histories_iff (i : Input) (r : Reading) : r ∈ histories i ↔ Eligible i r := by
  have all : r ∈ [Reading.ownership,.residence] := by cases r <;> decide
  rw [histories,List.mem_filter,Bool.and_eq_true,forms_iff,background]
  simp only [all,true_and,and_true]

-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.AccentRemainders | run_iff | The surviving genitive readings alone enter the regular final accent assignment on the corresponding name.
-- connects: Panini.Certified.FurtherPitch | Panini.Whole.KeeperTone | run_iff | Effective priority selects the actual IAST vowel in each compound, with the surrounding letters preserved.
theorem run_iff (i : Input) (r : Reading) (w : String) :
    (r,w) ∈ run i ↔ Derives i r w := by
  rw [run,List.mem_map,Derives,← surface_iff]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(histories_iff ..).mp h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨r,(histories_iff ..).mpr h,rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ r w, Derives i r w := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,output i.name r,h,(surface_iff ..).mp rfl⟩
  · rintro ⟨r,_,h,_⟩
    exact ⟨r,h⟩

def grammar : Pass Input Reading String where
  accepts := Domain
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

theorem exact_outputs (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ ∃ r, Eligible i r ∧ Surface i.name r w :=
  grammar.realizes i w

theorem productive (i : Input) : run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

/-- Two sense trials regardless of the number of graph edges. Each
trial traverses finite lists, followed by two accent tests on a fixed
finite stem and structural recursion on its characters. -/
theorem bounded (i : Input) : (run i).length ≤ 2 := by
  rw [run,List.length_map,histories]
  exact List.length_filter_le _ _

theorem different (n : Name) : write n 0 ≠ write n (n.width - 1) := by
  obtain ⟨x,y⟩ := n
  cases x <;> cases y <;> decide

/-- After discarding the reading tag, final high still determines both
the head and the availability of a resident analysis on that edge. -/
theorem final_iff (i : Input) :
    write i.name (i.name.width - 1) ∈ grammar.outputs i ↔
      i.name.place = .grama ∧ Eligible i .residence := by
  rw [exact_outputs]
  have h := (widths i.name).2
  have dis := Ne.symm (different i.name)
  simp only [Surface,← written i.name 0 (by omega),
    ← written i.name (i.name.width - 1) (by omega),dis,and_false,or_false,and_true,
    RetainsFinal]
  constructor
  · rintro ⟨r,e,g,rfl⟩
    exact ⟨g,e⟩
  · rintro ⟨g,e⟩
    exact ⟨_,e,g,rfl⟩

private def test (p : People) (s : Settlement) (r : Reading) : Input :=
  {name := ⟨p,s⟩,left := 11,right := 22,leftRef := 8,rightRef := 4
   links := fun a => if a = r then [(⟨22,[.connection]⟩,11)] else []}

/-- The four commentary stems, omitting the external nominative ending. -/
theorem attested :
    run (test .deva .grama .ownership) = [(.ownership,"dévagrāma")] ∧
    run (test .daksi .grama .residence) = [(.residence,"dākṣigrāmá")] ∧
    run (test .mahaki .grama .residence) = [(.residence,"māhakigrāmá")] ∧
    run (test .daksi .ghosa .residence) = [(.residence,"dā́kṣighoṣa")] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Prediction for competing interpretations of the same two words.
An unrelated ownership edge cannot move the accent of a residence. -/
theorem contrast :
    let i := test .daksi .grama .residence
    run {i with links := fun _ => [(⟨22,[.connection]⟩,11)]} =
      [(.ownership,"dā́kṣigrāma"),(.residence,"dākṣigrāmá")] ∧
    run {i with links := fun r =>
        if r = .ownership then [(⟨25,[.connection]⟩,11)] else i.links r} =
      [(.residence,"dākṣigrāmá")] := by
  exact ⟨rfl,rfl⟩

theorem controls :
    let i := test .daksi .grama .residence
    run {i with links := fun _ => [(⟨11,[.connection]⟩,22)]} = [] ∧
    run {i with links := fun _ => [(⟨22,[.connection,.direct .agent]⟩,11)]} = [] ∧
    run {i with rightRef := i.leftRef} = [] ∧
    run {i with headContent := [.address]} = [] ∧
    run {i with links := fun _ => []} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.HamletTone
