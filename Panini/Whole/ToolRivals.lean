import Panini.Whole.ToolNames
import Panini.Whole.RelationSuffix
import Panini.Whole.Unknown

/-!
# Masculine instrument and locus names on a shared lexical analysis

The preceding member, root, role, gender and naming decision are those
of a single InstrumentNames.Frame. Keep the citation evidence and nasal
indices of ToolNames. The extra net reading concerns the referent of an
instrument name. It cannot introduce a missing ā, a different root or a
new role. Compare the Kāśikā and Padamañjarī at 3.3.124 as read in
Certified.ActionRelations.

The inventory is the nine gha exceptions and the ram contrast of
QuestionName, the attested ākara, six names, ud-añc and ā-khan of
ToolNames, and the net name of RelationSuffix. This gives a finite
fragment of 3.3.118–125 excluding 120. We retain all their alternatives
and identify equal IAST stems before inflection. This is restricted to
the readings implemented in those modules, including their assumptions
about lexical senses and ordinary masculine inflection. In particular
the general consonant rule contributes only through their derivations.
We do not extend the usage reading to arbitrary citations or claim
that a missing stem has no derivation elsewhere.

* [Kāśikā and Nyāsa at 3.3.119](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.119.htm)
* [Laghu at 3.3.121](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.121.htm)
* [Kāśikā at 3.3.124](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.124.htm)
-/

namespace Panini.Whole.ToolRivals

open Batch Certified InstrumentNames

structure Input where
  tool : ToolNames.Input
  net : Bool := false

def question (f : Frame) :=
  (QuestionName.choose f).toList.map (QuestionName.realize f)

/-- The exception must supply its own stem. The regular ram analysis
has a lengthened vowel in the final result. -/
def Name (f : Frame) (s : String) :=
  Pasture ⟨f,.gha,s⟩ ∨
    (IL f ∧ f.naming = true ∧ f.site = QuestionName.joy ∧ s = "rāma")

theorem question_iff (f : Frame) (s : String) : s ∈ question f ↔ Name f s := by
  simp only [question,List.mem_map,Option.mem_toList,Option.mem_def,QuestionName.choose_iff]
  constructor
  · rintro ⟨⟨a,t⟩,h,rfl⟩
    have g := (QuestionName.grade_iff h _).mp rfl
    rcases h with ⟨⟨hi,hn,_⟩,hg | ⟨hj,he⟩⟩
    · have ha : a = .gha := hg.2.2.1
      subst a
      have e : QuestionName.realize f (.gha,t) = t := by
        simpa [QuestionName.Realized] using g
      rw [e]
      exact .inl hg
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact .inr ⟨hi,hn,hj,by rw [QuestionName.realize,hj]; rfl⟩
  · rintro (hg | ⟨hi,hn,hj,rfl⟩)
    · have hw : QuestionName.Wins f (.gha,s) :=
        ⟨(QuestionName.competes_iff f).mp (QuestionName.overlap hg).1,.inl hg⟩
      exact ⟨_,hw,(QuestionName.grade_iff hw _).mpr (.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨(.ghan,f.site.root ++ "a"),
        ⟨QuestionName.eligible hi hn (List.mem_cons.mpr (.inl hj)),.inr ⟨hj,rfl⟩⟩,
        by rw [QuestionName.realize,hj]; rfl⟩

def context (x : Input) : ActionRelations.Input :=
  {ToolNames.matter x.tool .aa with facts := if x.net then [.net] else []}

def fishing (x : Input) :=
  if x.tool.f.site.left == "ā" then RelationSuffix.netStems (context x) else []

def Net (x : Input) (s : String) :=
  x.tool.f.site.left = "ā" ∧ x.tool.f.site.root = "nī" ∧
  x.tool.f.gender = .masculine ∧ x.tool.f.site.role = .instrument ∧
  x.tool.f.naming = true ∧ x.net = true ∧ s = "ānāya"

theorem fishing_iff (x : Input) (s : String) : s ∈ fishing x ↔ Net x s := by
  have g : (context x).gender = .masc ↔ x.tool.f.gender = .masculine := by
    cases e : x.tool.f.gender <;> simp [context,ToolNames.matter,e]
  have r : (context x).sense = .means ↔ x.tool.f.site.role = .instrument := by
    cases e : x.tool.f.site.role <;> simp [context,ToolNames.matter,e]
  have fact : ActionRelations.Fact.net ∈ (context x).facts ↔ x.net = true := by
    cases e : x.net <;> simp [context,e]
  rw [fishing,List.mem_ite_nil_right,beq_iff_eq,RelationSuffix.net_name]
  simp only [ActionRelations.NetReading,RelationSuffix.gives_iff,g,r,fact]
  change (_ ∧ x.tool.f.site.root = "nī" ∧
      (∃ p, x.tool.f.site.root = "nī" ∧ [ActionRelations.Left.aa] = [.aa] ∧
        _ ∧ _ ∧ x.tool.f.naming = true ∧ _ ∧ p = _) ∧ _) ↔ _
  simp [Net,and_assoc]

def stems (x : Input) : List String :=
  Unknown.unique (question x.tool.f ++ (ToolNames.stems x.tool).map Prod.snd ++ fishing x)

def Licensed (x : Input) (s : String) : Prop :=
  Name x.tool.f s ∨ (∃ src, ToolNames.Stated x.tool s src) ∨ Net x s

-- connects: Panini.Certified.InstrumentNames | Panini.Certified.ActionRelations | stems_iff | Preserve the actual prefix and role when testing the ordinary names and the net on the same analysis.
-- connects: Panini.Certified.NominalUsage | Panini.Certified.ActionNames | stems_iff | Include the evidence based locus and the six stipulated names in the same set before inflection.
theorem stems_iff (x : Input) (s : String) : s ∈ stems x ↔ Licensed x s := by
  simp [stems,Licensed,question_iff,fishing_iff,List.mem_map,Prod.exists,
    ToolNames.stems_iff,or_assoc]

theorem distinct (x : Input) : (stems x).Nodup := Unknown.nodup _

/-- Input separation is stronger than rejecting a particular output.
Test the left member and the spelling independently on every lexical case. -/
private def Safe (left s : String) :=
  left ≠ "ava" ∧ s ≠ "avatāra" ∧ (Integration.Retroflex.base? s).isSome = true

private theorem safe {x : Input} {s : String} (h : Licensed x s) :
    Safe x.tool.f.site.left s := by
  rcases h with (hg | ⟨_,_,hj,rfl⟩) | ⟨src,h⟩ | ⟨hl,_,_,_,_,_,rfl⟩
  · obtain ⟨_,_,_,it,hm,hk,hs⟩ := (QuestionName.listed _ _).mp hg
    change s = it.stem at hs
    rw [hk,hs]
    have table : ∀ i ∈ pasture, Safe i.key.left i.stem := by
      unfold Safe
      decide
    exact table it hm
  · rw [hj]
    unfold Safe
    decide
  · cases src with
    | evidence =>
      rw [h.1.1,h.2]
      unfold Safe
      decide
    | list =>
      have row := (prescribed_iff ActionNames.chapters .ghan ⟨x.tool.f,.ghan,s⟩).mp
        ((ActionNames.exactSix.iff_spec _).mpr h)
      obtain ⟨it,hm,hk,hs⟩ := row.2.2.2
      change s = it.stem at hs
      change x.tool.f.site = it.key at hk
      rw [hk,hs]
      have table : ∀ i ∈ ActionNames.chapters, Safe i.key.left i.stem := by
        unfold Safe
        decide
      exact table it hm
    | lift =>
      rw [h.1.2.2.1,h.2.2]
      unfold Safe
      decide
    | fallback =>
      rw [h.1.2.2.1,h.2.2.2]
      unfold Safe
      decide
    | digging e =>
      rw [h.1.2.2.1,h.2]
      unfold Safe
      cases e <;> decide
  · rw [hl]
    unfold Safe
    decide

theorem valid {x : Input} {s : String} (h : Licensed x s) :
    (∃ b, Nominal.BaseOf s b) ∧ s ≠ "avatāra" := by
  obtain ⟨_,ne,ok⟩ := safe h
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨⟨b,(Nominal.parse_iff s b).mp hb⟩,ne⟩

theorem ava_empty {x : Input} (h : x.tool.f.site.left = "ava") : stems x = [] := by
  cases e : stems x with
  | nil => rfl
  | cons s rest =>
    have hs : s ∈ stems x := by rw [e]; simp
    exact ((safe ((stems_iff x s).mp hs)).1 h).elim

private def sample (pre root : String) (role : B054.Role) : Input :=
  ⟨{f := exampleFrame pre root role},true⟩

example :
    stems (sample "ā" "nī" .instrument) = ["ānāya"] ∧
    stems (sample "" "nī" .instrument) = [] ∧
    stems (sample "ā" "nī" .locus) = [] ∧
    stems {sample "ā" "nī" .instrument with net := false} = [] ∧
    stems {sample "ā" "nī" .instrument with tool.f.naming := false} = [] ∧
    stems {sample "ā" "nī" .instrument with tool.f.gender := .neuter} = [] := by decide

example :
    stems (sample "go" "car" .locus) = ["gocara"] ∧
    stems (sample "go" "car" .instrument) = [] ∧
    stems (sample "" "ram" .locus) = ["rāma"] ∧
    stems (sample "ni" "iṇ" .instrument) = ["nyāya"] ∧
    stems (sample "ava" "tṝ" .locus) = [] := by decide

example :
    stems ⟨ToolNames.resource,false⟩ = ["ākara"] ∧
    stems ⟨{ToolNames.resource with evidence.readings := []},false⟩ = [] ∧
    stems ⟨ToolNames.oil,false⟩ = ["udaṅka"] ∧
    stems ⟨ToolNames.water,false⟩ = ["udañcana"] ∧
    stems ⟨{ToolNames.water with nasal := []},false⟩ = [] ∧
    stems ⟨ToolNames.pit,false⟩ =
      ["ākhana","ākhāna","ākha","ākhara","ākhanika","ākhanikavaka"] := by decide

end Panini.Whole.ToolRivals
