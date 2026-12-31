import Panini.Whole.FeminineGrade
import Panini.Whole.MakerBase
import Panini.Whole.BoundRole
import Panini.Certified.StemElisions

/-!
# When can one recover mental disaffection from the vowel of duṣ?

One unprefixed divādi duṣ 'undergo alteration', a single causal ṇic,
ordinary active third singular laṭ, no competing voice grounds. A
singular neuter citta or sādhana is the original independent participant.
We check its proposed case even though the nominative and accusative
would sound alike. The finite verb expresses only the causer. We join
the adjacent object and verb without a written space.

Kāśikā 6.4.90 cites dūṣayati. Bālamanoramā explains the graded citation
doṣ and the exception to light-penultimate guṇa. The graded form here
is a *proposal*, not a claim about unrestricted serial order. At 6.4.91
Kāśikā gives cittaṃ dūṣayati and cittaṃ doṣayati. Nyāsa contrasts damage
to a sādhana. We follow the disaffection reading and model one positive
subcase from Bālamanoramā, becoming averse to one's usual duties. The
input is a complete analysis in this restricted contrast. Reports of
aversion to activities are keyed by event and bearer. Absence of a
matching report means ordinary impairment in this model. The dental n
variants under optional word-final correspondence are predictions.
No claim for prajñā, other mental predicates, a bare noun doṣa, nested
causatives, other tenses, doubling, accent or free sentence order.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.CauseLoss

open Batch Certified Derivation
open RootFormation (Step)
open B063 (Case)

inductive Target where
  | mind | means
  deriving DecidableEq

def Target.stem : Target → String
  | .mind => "citta"
  | .means => "sādhana"

structure Input where
  unit : RootFormation.UnitKind := .root
  token : Nat
  prior : B015.Scene
  causer : Nat
  bearer : Nat
  name : Target
  prompts : List (Nat × Nat)
  duties : List Nat
  averse : List (Nat × Nat × Nat)
  observed : Case := .acc

def Disaffected (x : Input) :=
  x.name = .mind ∧ ∃ d ∈ x.duties, (x.token,x.bearer,d) ∈ x.averse

def mental (x : Input) :=
  x.name == .mind && x.duties.any fun d => x.averse.contains (x.token,x.bearer,d)

theorem mental_iff (x : Input) : mental x = true ↔ Disaffected x := by
  simp [mental,Disaffected,List.any_eq_true]

/-- The same bearer is the sole candidate for the inner actor and the
new object's case. The control graph lists controller before dependent. -/
def question (x : Input) : RootFormation.Causing :=
  ⟨"duṣ",x.unit,[x.bearer],x.prior.controls.map Prod.swap,x.prompts,some x.causer⟩

def shift (x : Input) (s : Step) : Causee.InputData :=
  {token := x.token, prior := x.prior, person := x.bearer,
   themes := x.prior.objects.map (fun _ => .other),
   addition := if s = .add "duṣ" .nic then .causative else .other}

def argument (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.token,x.bearer,.object⟩,[⟨⟨x.token,x.causer,.agent⟩,some .ting⟩]⟩

def checkRole (x : Input) (s : Step) :=
  x.causer != x.bearer && Causee.choose (shift x s) .object &&
    Arguments.ordinary (Cases.canonical (argument x) .sg x.observed)

def Frame (x : Input) :=
  x.causer ≠ x.bearer ∧ Relations.Principal x.prior x.bearer ∧
    x.prior.objects = [] ∧ x.observed = .acc

def Domain (x : Input) :=
  Frame x ∧ x.unit = .root ∧ (x.causer,x.bearer) ∈ x.prompts

def nic : Step := .add "duṣ" .nic

-- connects: Panini.Whole.Causee | Panini.Whole.Arguments | role_iff | The earlier independent participant must transfer to object before its still pending relation can license the proposed accusative.
theorem role_iff (x : Input) : checkRole x nic = true ↔ Frame x := by
  have fresh : CaseAssignment.Unexpressed (argument x) := by
    simp [CaseAssignment.Unexpressed,argument]
  have legal : Arguments.ordinary (Cases.canonical (argument x) .sg x.observed) = true ↔
      x.observed = .acc := by
    rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
    change (CaseAssignment.Unexpressed (argument x) ∧ x.observed = .acc ∨
      ¬ CaseAssignment.Unexpressed (argument x) ∧ x.observed = .nom) ↔ _
    simp [fresh]
  simp [checkRole,Causee.choice,Causee.Offered,Causee.special,Causee.ordinary,
    Causee.applies,shift,nic,legal,Frame,and_assoc]

def grants (x : Input) := (RootFormation.cause (question x)).filter (checkRole x)

-- connects: Panini.Certified.RootFormation | Panini.Whole.Causee | grants_iff | Restrict the actor witness of the root grant to the very intransitive bearer whose role changes under the new suffix.
theorem grants_iff (x : Input) (s : Step) :
    s ∈ grants x ↔ Domain x ∧ s = nic := by
  have g := RootFormation.exactCause.iff_spec ⟨question x,s⟩
  rw [RootFormation.run_iff] at g
  rw [grants,List.mem_filter,g]
  simp only [RootFormation.causeSpec,question,Option.some.injEq,List.mem_singleton]
  constructor
  · rintro ⟨⟨u,⟨h,a,p,hc,ab,_⟩,rfl⟩,r⟩
    subst h a
    exact ⟨⟨(role_iff x).mp r,u,p⟩,rfl⟩
  · rintro ⟨⟨f,u,p⟩,rfl⟩
    refine ⟨⟨u,⟨x.causer,x.bearer,p,rfl,rfl,?_⟩,rfl⟩,(role_iff x).mpr f⟩
    intro y e
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact f.2.1.2 a m

theorem grant_shape (x : Input) : grants x = [nic] ∨ grants x = [] := by
  unfold grants RootFormation.cause RootFormation.whenTrue
  split
  · change [nic].filter (checkRole x) = [nic] ∨ [nic].filter (checkRole x) = []
    cases h : checkRole x nic <;> simp [h]
  · exact .inr rfl

/-! The ordinary guṇa of the surviving host supplies the actual
penultimate to the special rule. Even in a mental context the ordinary
proposal can survive only if the narrower permission applies. -/

abbrev Text := List Char

def encode (w : String) := w.toList.map fun c => if c = 'ṣ' then 'z' else c

def site (x : Input) (w z : Text) : StemElisions.Penult :=
  {verb := .dus, left := w.take 1, middle := w[1]?.getD ' ', last := w[2]?.getD ' ',
   following := {tag := .ni, sounds := MakerBase.ni.text, marks := ['R','c']},
   disaffection := mental x, out := z}

def edits (x : Input) : Step → List Text
  | .add host .nic =>
    let w := FeminineGrade.grade (encode host)
    let z := B155.editPenult w (some 'U')
    if StemElisions.spoil (site x w z) then
      z :: (if StemElisions.aversion (site x w w) then [w] else [])
    else []
  | _ => []

-- connects: Panini.Whole.FeminineGrade | Panini.Certified.StemElisions | priority | Only the computed doṣ proposal feeds ū substitution and the semantic permission to retain o.
theorem priority (x : Input) :
    edits x nic = ['d','U','z'] ::
      (if mental x then [['d','o','z']] else []) := by
  have g : FeminineGrade.grade (encode "duṣ") = ['d','o','z'] :=
    (FeminineGrade.grade_at ['d'] 'z' (by decide)).2.2
  have a : StemElisions.spoil (site x ['d','o','z'] ['d','U','z']) = true :=
    (StemElisions.exactSpoil.iff_spec _).mpr ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  have b : StemElisions.aversion (site x ['d','o','z'] ['d','o','z']) = true ↔
      mental x = true := by
    rw [StemElisions.exactAversion.iff_spec]
    exact ⟨fun h => h.1,fun h => ⟨h,⟨rfl,rfl,rfl,rfl⟩,.inr rfl⟩⟩
  have e : B155.editPenult ['d','o','z'] (some 'U') = ['d','U','z'] :=
    B155.editPenult_at ['d'] 'o' 'z' (some 'U')
  simp only [nic,edits,g,e,a,b,if_true]

inductive Vowel where
  | long | retained
  deriving DecidableEq

def stem : Vowel → Text
  | .long => ['d','U','z','i']
  | .retained => ['d','o','z','i']

def Allowed (x : Input) (v : Vowel) := v = .long ∨ Disaffected x

abbrev Base := Target × Case × Text

def frame (x : Input) (v : Vowel) : Base := (x.name,.acc,stem v)

def prepare (x : Input) : List (Step × Base) :=
  (grants x).flatMap fun s =>
    (edits x s).map fun w => (s,x.name,x.observed,w ++ MakerBase.ni.text)

def Admitted (x : Input) (s : Step) (b : Base) :=
  Domain x ∧ s = nic ∧ ∃ v, Allowed x v ∧ b = frame x v

-- connects: Panini.Whole.MakerBase | Panini.Certified.StemElisions | prepared | The audible part of the actual ṇic is appended to each surviving edited host, never to ungraded duṣ.
theorem prepared (x : Input) (s : Step) (b : Base) :
    (s,b) ∈ prepare x ↔ Admitted x s b := by
  simp only [prepare,List.mem_flatMap,grants_iff,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨d,rfl⟩,w,h,hs,e⟩
    rw [priority,List.mem_cons,List.mem_ite_nil_right,mental_iff,List.mem_singleton] at h
    subst s
    rw [d.1.2.2.2,MakerBase.marker.1] at e
    refine ⟨d,rfl,?_⟩
    rcases h with rfl | ⟨m,rfl⟩
    · exact ⟨.long,.inl rfl,e.symm⟩
    · exact ⟨.retained,.inr m,e.symm⟩
  · rintro ⟨d,rfl,v,k,rfl⟩
    refine ⟨nic,⟨d,rfl⟩,?_⟩
    rw [priority,d.1.2.2.2,MakerBase.marker.1]
    cases v
    · exact ⟨_,.head _,rfl,rfl⟩
    · have m := (mental_iff x).mpr (k.resolve_left (by decide))
      rw [if_pos m]
      exact ⟨_,.tail _ (.head _),rfl,rfl⟩

def start : Pass Input Step Base where
  accepts := Domain
  allows := Admitted
  run := prepare
  checked := prepared
  progress x :=
    ⟨fun d => ⟨nic,frame x .long,d,rfl,.long,.inl rfl,rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

/-! Compute both words, then inspect the two sounds actually touching.
The short-a nominal and the new secondary root each have a singleton
realization here. The junction is independently optional on each path. -/

abbrev Pair := String × String

def touch (u w : String) :=
  if u.toList.getLast? == some 'm' && w.toList.head? == some 'd' then
    (BoundRole.surface ⟨u.toList.dropLast,.m,.d⟩ (String.mk w.toList.tail)).map Prod.snd
  else []

def conclude (b : Base) : List (Pair × String) :=
  ((Nominal.grammar false).outputs ⟨b.1.stem,.neuter,b.2.1,1⟩).flatMap fun u =>
    (SecondaryRoots.lat b.2.2 .parasmai).flatMap fun w =>
      (touch u w).map fun z => ((u,w),z)

def verb : Vowel → String
  | .long => "dūṣayati"
  | .retained => "doṣayati"

def pair (x : Input) (v : Vowel) : Pair := (x.name.stem ++ "m",verb v)

def sound (x : Input) (v : Vowel) (n : String) :=
  x.name.stem ++ n ++ verb v

def Spoken (x : Input) (v : Vowel) (z : String) :=
  z = sound x v "ṃ" ∨ z = sound x v "n"

theorem finite (v : Vowel) : SecondaryRoots.lat (stem v) .parasmai = [verb v] := by
  cases v
  · exact FearBase.final_contact ['d','U','z'] .parasmai rfl
  · exact FearBase.final_contact ['d','o','z'] .parasmai rfl

theorem contact (x : Input) (v : Vowel) :
    touch (x.name.stem ++ "m") (verb v) = [sound x v "ṃ",sound x v "n"] := by
  let tail := String.mk (verb v).toList.tail
  have h : touch (x.name.stem ++ "m") (verb v) =
      (BoundRole.surface ⟨x.name.stem.toList,.m,.d⟩ tail).map Prod.snd := by
    cases x.name <;> cases v <;> rfl
  rw [h,BoundRole.labial]
  cases v <;> rfl

-- connects: Panini.Whole.FearBase | Panini.Whole.BoundRole | concludes | The surviving final i reaches śap on either base. Its actual finite word supplies d to the final-m operation on the inflected object.
-- connects: Panini.Whole.Nominal | Panini.Whole.BoundRole | concludes | The realized singular accusative supplies m before d and licenses exactly two joined nasal outcomes.
theorem concludes (x : Input) (v : Vowel) :
    conclude (frame x v) =
      [(pair x v,sound x v "ṃ"),(pair x v,sound x v "n")] := by
  have n : (Nominal.grammar false).outputs ⟨x.name.stem,.neuter,.acc,1⟩ =
      [x.name.stem ++ "m"] := by
    rw [Nominal.agreement]
    cases x.name <;> rfl
  simp only [conclude,frame,n,finite,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    contact,List.map_cons,List.map_nil,pair]

abbrev History := Step × Base × Pair

def run (x : Input) : List (History × String) :=
  (start.run x).flatMap fun (s,b) =>
    (conclude b).map fun (p,z) => ((s,b,p),z)

def history (x : Input) (v : Vowel) : History := (nic,frame x v,pair x v)

def Derives (x : Input) (t : History) (z : String) :=
  Domain x ∧ ∃ v, Allowed x v ∧ t = history x v ∧ Spoken x v z

theorem link (x : Input) (s : Step) (b : Base) (p : Pair) (z : String) :
    ((s,b,p),z) ∈ run x ↔ Admitted x s b ∧ (p,z) ∈ conclude b := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,c⟩,h,m⟩
    obtain ⟨⟨r,w⟩,k,e⟩ := List.mem_map.mp m
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := e
    exact ⟨(prepared ..).mp h,k⟩
  · rintro ⟨h,m⟩
    exact ⟨(s,b),(prepared ..).mpr h,List.mem_map.mpr ⟨(p,z),m,rfl⟩⟩

-- connects: Panini.Certified.StemElisions | Panini.Whole.FearBase | sound_complete | Every licensed retention or substitution reaches the changed finite word, and inverting the joint spelling recovers the licensed intermediate.
theorem sound_complete (x : Input) (t : History) (z : String) :
    (t,z) ∈ run x ↔ Derives x t z := by
  obtain ⟨s,b,p⟩ := t
  rw [link]
  constructor
  · rintro ⟨⟨d,rfl,v,a,rfl⟩,m⟩
    rw [concludes] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact ⟨d,v,a,rfl,.inl e⟩
    · exact ⟨d,v,a,rfl,.inr e⟩
  · rintro ⟨d,v,a,h,k⟩
    simp only [history,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    refine ⟨⟨d,rfl,v,a,rfl⟩,?_⟩
    rw [concludes]
    rcases k with rfl | rfl <;> simp

def grammar : Pass Input History String where
  accepts := Domain
  allows := Derives
  run := run
  checked := sound_complete
  progress _ :=
    ⟨fun d => ⟨_,_,d,.long,.inl rfl,rfl,.inl rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

theorem continues {x : Input} {s : Step} {b : Base} (h : (s,b) ∈ prepare x) :
    ∃ p z, ((s,b,p),z) ∈ run x := by
  have a := (prepared ..).mp h
  obtain ⟨v,_,rfl⟩ := a.2.2
  exact ⟨pair x v,sound x v "ṃ",(link ..).mpr ⟨a,by rw [concludes]; exact .head _⟩⟩

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := grammar.productive x

theorem surface_iff (x : Input) (z : String) :
    z ∈ grammar.outputs x ↔ Domain x ∧
      (Spoken x .long z ∨ (Disaffected x ∧ Spoken x .retained z)) := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨_,d,v,a,_,m⟩
    cases v
    · exact ⟨d,.inl m⟩
    · exact ⟨d,.inr ⟨a.resolve_left (by decide),m⟩⟩
  · rintro ⟨d,m | ⟨e,m⟩⟩
    · exact ⟨_,d,.long,.inl rfl,rfl,m⟩
    · exact ⟨_,d,.retained,.inr e,rfl,m⟩

/-- An o after d diagnoses the mental reading in either nasal spelling.
The corresponding ū forms alone cannot make that diagnosis. -/
theorem recover (x : Input) (n : String) (h : n = "ṃ" ∨ n = "n") :
    (sound x .retained n ∈ grammar.outputs x ↔ Domain x ∧ Disaffected x) ∧
    (sound x .long n ∈ grammar.outputs x ↔ Domain x) := by
  rcases h with rfl | rfl <;> cases e : x.name <;>
    simp +decide [surface_iff,Spoken,sound,e,Target.stem,verb]

/-- All scans are structural on the finite input lists. There is at most
one grant, two possible stems per grant, and two contacts per stem. -/
theorem bounded (x : Input) : (run x).length ≤ 4 := by
  have k : (prepare x).length ≤ 2 := by
    rcases grant_shape x with h | h
    · simp only [prepare,h,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_map,priority]
      split <;> decide
    · simp [prepare,h]
  have size (l : List (Step × Base)) (ok : ∀ a ∈ l, Admitted x a.1 a.2) :
      (l.flatMap fun (s,b) => (conclude b).map fun (p,z) => ((s,b,p),z)).length =
        2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨s,b⟩ := a
      have m : Admitted x s b := ok _ (.head _)
      obtain ⟨v,_,rfl⟩ := m.2.2
      have recBound := ih (fun a h => ok a (.tail _ h))
      rw [List.flatMap_cons,List.length_append,recBound,List.length_map,concludes]
      simp only [List.length_cons,List.length_nil]
      omega
  change ((prepare x).flatMap _).length ≤ 4
  rw [size (prepare x) (by rintro ⟨s,b⟩ h; exact (prepared ..).mp h)]
  omega

def sample : Input :=
  {token := 17, prior := {participants := [4],controls := []}, causer := 8, bearer := 4,
   name := .mind, prompts := [(8,4)], duties := [1,2], averse := [(17,4,2)]}

theorem contrast :
    grammar.outputs sample =
      ["cittaṃdūṣayati","cittandūṣayati","cittaṃdoṣayati","cittandoṣayati"] ∧
    grammar.outputs {sample with name := .means, averse := []} =
      ["sādhanaṃdūṣayati","sādhanandūṣayati"] ∧
    grammar.outputs {sample with averse := [(18,4,2),(17,7,2),(17,4,3)]} =
      ["cittaṃdūṣayati","cittandūṣayati"] := by
  decide +kernel

theorem controls :
    grammar.outputs {sample with prompts := [(8,3)]} = [] ∧
    grammar.outputs {sample with prior.controls := [(9,4)]} = [] ∧
    grammar.outputs {sample with prior.objects := [10]} = [] ∧
    grammar.outputs {sample with unit := .subanta} = [] ∧
    grammar.outputs {sample with observed := .nom} = [] ∧
    "cittamdūṣayati" ∉ grammar.outputs sample ∧
    "cittaṃduṣayati" ∉ grammar.outputs sample := by
  decide +kernel

end Panini.Whole.CauseLoss
