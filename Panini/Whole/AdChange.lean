import Panini.Whole.Lyap
import Panini.Whole.PrefixStack
import Panini.Certified.Coordination
import Panini.Certified.StemOptions
import Panini.Certified.Sandhi

/-!
# Why vi keeps i in vijagdhya

Kāśikā on 2.4.36 cites vijagdhya. Nyāsa there gives the chain
3.4.21, 2.2.18, 7.1.37 for the parallel pra example and explains
why lyap must be mentioned even though the displaced ktvā was kit.
The i of jagdhi is articulatory. Use the intended class of the
original formation (Kāśikā on 2.4.35) and the *current* suffix for
36. This is a dependency order, without a claim about global priority.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm

StemReplacements.lyap assumes an already licensed prior-action compound.
Its B161.First inventory lacks vi. Here vi and the verbal base have local
occurrence IDs 1 and 2. Recover the prefix relation and compound from
the links, reference and finite occurrences. Reuse Lyap's marker analysis
only, since its three roots exclude ad. A single ordinary, nonrepeated
qualifying action with no upapadas, adjacent vi and no karmapravacanīya
reading. The root key is lexical, ad in eating or a residual control.
Output only the isolated, unaccented lyap word in the ad branch.
Assume transparent dh + ya as in the cited form. No unprefixed ktvā,
Vedic options, or reconstruction of the main verb. The stale-root glide
below is a counterfactual prediction at one seam, not a cited form.
-/

namespace Panini.Whole.AdChange
open Certified

structure Input where
  root : String := "ad"
  agent : Nat
  mainAgent : Nat
  finish : Nat
  mainStart : Nat
  links : List Nat
  finite : List Nat := []
  reference : Particles.Reference := .nonSubstantial

def Earlier (x : Input) := x.agent = x.mainAgent ∧ x.finish < x.mainStart

def Linked (x : Input) :=
  x.reference = .nonSubstantial ∧ 2 ∈ x.links ∧ 1 ∉ x.finite ∧ 2 ∉ x.finite

def proposal (x : Input) : Nonfinite.Sequence :=
  let i : Nonfinite.Input :=
    {pre := ["vi"], root := .other (if x.root = "ad" then 1011 else 0), out := .defer}
  {i := {i with out := .build (Nonfinite.attach i .ktva)},
   agent := x.agent, mainAgent := x.mainAgent, time := x.finish, mainTime := x.mainStart}

def suffix (x : Input) :=
  if Nonfinite.earlier (proposal x) then
    match (proposal x).i.out with
    | .build [.pre "vi",.base _,.affix .ktva] => Lyap.label .ktva
    | _ => ""
  else ""

theorem suffix_iff (x : Input) : suffix x = "ktvā" ↔ Earlier x := by
  have h : Nonfinite.earlier (proposal x) = true ↔ Earlier x := by
    rw [Nonfinite.exactEarlier.iff_spec]
    simp [Nonfinite.EarlierSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,
      proposal,Nonfinite.attach,Earlier,List.append_assoc]
  unfold suffix
  split
  · rename_i e
    exact iff_of_true rfl (h.mp e)
  · rename_i e
    exact iff_of_false (by decide) (mt h.mpr e)

def attached (x : Input) :=
  Stack.marked ⟨2,.other x.root,false⟩
    {word := "vi", reference := x.reference, related := x.links}

def pair (x : Input) : Coordination.Particle :=
  {context := ⟨⟨⟨1,"vi",none⟩,⟨2,x.root,none⟩,x.links.map (1,·)⟩,x.finite⟩
   gati := if attached x then [1] else []
   indeclinables := [], pradi := [], karmapravacaniya := []}

/-- Only the gati route is needed. The same link supplies compatibility.
The resulting compound ends in the member at occurrence 2. -/
def compound (x : Input) :=
  Coordination.particleRun ⟨pair x,.join .tatpurusa [1,2]⟩

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Coordination | compound_iff | Require vi to qualify as a verbal gati and exclude a finite occurrence in either position.
theorem compound_iff (x : Input) : compound x = true ↔ Linked x := by
  have a : attached x = true ↔ x.reference = .nonSubstantial ∧ 2 ∈ x.links := by
    rw [attached,Stack.marked_iff]
    simp [Stack.Member,show "vi" ∈ Batch.B015.pradi by decide]
  rw [compound,Coordination.exactParticles.iff_spec]
  simp [Coordination.particleSpec,Coordination.Compatible,Coordination.Pair.ids,
    pair,List.mem_ite_nil_right,a,Linked,and_assoc,and_left_comm,and_comm]

def lyap (x : Input) :=
  CompoundGender.check NasalPositions.absolutive
    ⟨⟨.indeclinable "vi",compound x,suffix x⟩,(Lyap.label .lyap,[.listed .y,.listed .a])⟩

-- connects: Panini.Certified.Nonfinite | Panini.Certified.NasalPositions | lyap_iff | Only the earlier agent's granted ktvā is available for replacement at the licensed compound end.
theorem lyap_iff (x : Input) : lyap x = true ↔ Earlier x ∧ Linked x := by
  rw [lyap,NasalPositions.exactLyap.iff_spec]
  simp [NasalPositions.Lyap,compound_iff,suffix_iff,show Lyap.label .lyap = "lyap" from rfl]

def governed (d : Absolutives.Designation) :=
  CompoundGender.check CompoundGender.downstream
    ⟨if Absolutives.assigns d .ardhadhatuka then .ardha else .none,36⟩

-- connects: Panini.Certified.Absolutives | Panini.Certified.CompoundGender | governed_iff | The intended dhātoḥ affix must pass the residual class test for the heading to reach 36.
theorem governed_iff (d : Absolutives.Designation) :
    governed d = true ↔ Absolutives.RemainderSpec d := by
  rw [governed,CompoundGender.exactField.iff_spec,← Absolutives.exactRemainder.iff_spec]
  simp [CompoundGender.governed]

def request (x : Input) (d : Absolutives.Designation) (r : String) : StemOptions.Verb :=
  {root := x.root, preverbs := ["vi"],
   following := if lyap x then Lyap.label .lyap else "",
   division := if governed d then .ardha else .other,
   phones := [.con .y,.vow .a], markers := (Lyap.tags .lyap).map String.singleton,
   result := (.replace r,["vi",r,Lyap.label .lyap])}

def Accepts (x : Input) := x.root = "ad" ∧ Earlier x ∧ Linked x

/-- The l and p leave ya. Thus the live proposal has neither initial t
nor marker k, and must obtain its licence by the explicit lyap limb. -/
-- connects: Panini.Certified.CompoundGender | Panini.Certified.StemOptions | change_iff | Propagate the heading to the root site while allowing only the effective lyap, with the whole preverb and suffix context retained.
theorem change_iff (x : Input) (d : Absolutives.Designation) (r : String) :
    StemOptions.jagdhRun (request x d r) = true ↔
      Accepts x ∧ Absolutives.RemainderSpec d ∧ r = "jagdh" := by
  rw [StemOptions.exactJagdh.iff_spec]
  by_cases h : lyap x = true <;>
    simp [StemOptions.Jagdh,StemOptions.Changed,request,Accepts,← lyap_iff,h,
      governed_iff,show Lyap.label .lyap = "lyap" from rfl,and_assoc]

def intended := Lyap.classOf .ktva

def edit (x : Input) := request x intended "jagdh"

-- connects: Panini.Whole.Lyap | Panini.Certified.StemOptions | selected | The parsed intention licenses the change even though the replacement suffix has only l and p as markers.
theorem selected (x : Input) : StemOptions.jagdhRun (edit x) = true ↔ Accepts x := by
  have h : Absolutives.RemainderSpec intended := (Lyap.markers .ktva).2.2.1
  simp only [edit,change_iff,h,and_true]

/-- Read the second constituent of the checked replacement. Only the
two possible onsets of ad and jagdh are transcribed for this contrast. -/
def current (x : Input) := (edit x).result.2[1]?.getD ""

def window (r : String) : Sandhi.Window :=
  let onset := match r.toList.head? with
    | some 'a' => Sandhi.basic .a
    | some 'j' => Sandhi.basic .j
    | _ => Sandhi.Letter.accessory
  ⟨Sandhi.basic .i,onset,true,[Sandhi.basic .y,onset]⟩

def glide (r : String) := Sandhi.beforeVowel Sandhi.yan (window r)

-- connects: Panini.Certified.StemOptions | Panini.Certified.Sandhi | contrast | Only a counterfactual use of lexical ad would let vi receive the yaṇ substitute.
theorem contrast (x : Input) (h : StemOptions.jagdhRun (edit x) = true) :
    Sandhi.BeforeVowel Sandhi.yanRows (window x.root) ∧
    ¬ Sandhi.BeforeVowel Sandhi.yanRows (window (current x)) := by
  rw [(selected x).mp h |>.1,← Sandhi.exactGlide.iff_spec,← Sandhi.exactGlide.iff_spec]
  exact ⟨rfl,by change ¬ glide "jagdh" = true; decide⟩

def spell (r : String) :=
  (if glide r then "vy" else "vi") ++ r ++ Lyap.spoken .lyap

def run (x : Input) : List ((String × String) × String) :=
  if StemOptions.jagdhRun (edit x) then [((x.root,current x),spell (current x))] else []

def Reading (x : Input) (history : String × String) (word : String) :=
  Accepts x ∧ history = ("ad","jagdh") ∧ word = "vi" ++ history.2 ++ "ya"

theorem sound_complete (x : Input) (history : String × String) (word : String) :
    (history,word) ∈ run x ↔ Reading x history word := by
  unfold run
  split
  · rename_i h
    have ok := (selected x).mp h
    have no : ¬ glide (current x) = true :=
      fun e => (contrast x h).2 ((Sandhi.exactGlide.iff_spec _).mp e)
    have ya : Lyap.spoken .lyap = "ya" :=
      congrArg (fun p : String × List Char × String => p.2.2) (Lyap.markers .lyap).2.2.2
    rw [spell,if_neg no,ya]
    simp [Reading,ok,ok.1,show current x = "jagdh" from rfl]
    rintro rfl
    rfl
  · rename_i h
    simp [Reading,mt (selected x).mpr h]

def grammar : Pass Input (String × String) String where
  accepts := Accepts
  allows := Reading
  run := run
  checked := sound_complete
  progress _ := ⟨fun h => ⟨("ad","jagdh"),_,h,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

/-- Fixed stages and finite scans of the occurrence lists. Each successful
proposal reaches exactly one output, with no further search. -/
theorem progress (x : Input) : Accepts x ↔ (run x).length = 1 := by
  rw [← selected,run]
  cases StemOptions.jagdhRun (edit x) <;> simp

theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

def sample : Input :=
  {agent := 7, mainAgent := 7, finish := 3, mainStart := 4, links := [2]}

theorem witness : grammar.outputs sample = ["vijagdhya"] := rfl

theorem controls :
    run {sample with agent := 8} = [] ∧ run {sample with finish := 4} = [] ∧
    run {sample with links := [3]} = [] ∧ run {sample with finite := [2]} = [] ∧
    run {sample with root := "pac"} = [] ∧
    StemOptions.jagdhRun (request sample {intended with markers := ['ś']} "jagdh") = false ∧
    glide sample.root = true ∧ glide (current sample) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.AdChange
