import Panini.Whole.FordScene

/-!
# The exact image of the instrument and locus inventory

Quantify over all analyses of FordScene, including their evidence.
One genuine naming analysis of ava + tṝ suffices independently of the
extra river reading. At a fixed pool this need not hold. Compare
FordScene.missing. For ā-kṛ we use the aligned probe of ToolNames.resource
as witness. This is an existence result in the model. It does not claim
attestation in a particular corpus.

An origin keeps the source of the derivative and its full lexical site
(preceding member, root and denoted role). We distinguish the six khan
suffixes and the two ud-añc routes. We also separate the additional
non-name reading from conventional ghañ. We ignore variations in
evidence, unrelated topic fields and other input data which leave the
route and site unchanged. We count collisions both with and without
the instrument versus locus distinction.

The scope and readings are those of ToolRivals, ToolNames, QuestionName,
RelationSuffix and FordWord. See in particular the Kāśikā on
[3.3.120](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.120.htm)
and the Nyāsa supplements on
[3.3.125](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm).
-/

namespace Panini.Whole.FordCatalog

open Batch Certified InstrumentNames
open ToolRivals (Input)
open B054 (Site)

inductive Route where
  | pasture | ram | tool (src : ToolNames.Source) | net | conventional | river
  deriving DecidableEq

abbrev Origin := Route × Site
abbrev Entry := String × Origin

def Grant (b : Bool) (x : Input) (s : String) : Route → Prop
  | .pasture => Pasture ⟨x.tool.f,.gha,s⟩
  | .ram => IL x.tool.f ∧ x.tool.f.naming = true ∧ x.tool.f.site = QuestionName.joy ∧ s = "rāma"
  | .tool src => ToolNames.Stated x.tool s src
  | .net => ToolRivals.Net x s
  | .conventional => FordWord.Allowed b x.tool.f ∧ x.tool.f.naming = true ∧
      s = FordWord.base x.tool.f ++ "a"
  | .river => FordWord.Allowed b x.tool.f ∧ x.tool.f.naming = false ∧
      s = FordWord.base x.tool.f ++ "a"

theorem licenses_iff (b : Bool) (x : Input) (s : String) :
    FordScene.Licenses b x s ↔ ∃ r, Grant b x s r := by
  constructor
  · rintro (((h|h)|⟨src,h⟩|h)|⟨h,k⟩)
    · exact ⟨.pasture,h⟩
    · exact ⟨.ram,h⟩
    · exact ⟨.tool src,h⟩
    · exact ⟨.net,h⟩
    · cases e : x.tool.f.naming
      · exact ⟨.river,h,e,k⟩
      · exact ⟨.conventional,h,e,k⟩
  · rintro ⟨r,h⟩
    cases r with
    | pasture => exact .inl (.inl (.inl h))
    | ram => exact .inl (.inl (.inr h))
    | tool src => exact .inl (.inr (.inl ⟨src,h⟩))
    | net => exact .inl (.inr (.inr h))
    | conventional | river => exact .inr ⟨h.1,h.2.2⟩

def tests (b : Bool) (x : Input) (s : String) : Route → Bool
  | .pasture => (ToolRivals.question x.tool.f).contains s && x.tool.f.site != QuestionName.joy
  | .ram => (ToolRivals.question x.tool.f).contains s && x.tool.f.site == QuestionName.joy
  | .tool src => (ToolNames.stems x.tool).contains (src,s)
  | .net => (ToolRivals.fishing x).contains s
  | .conventional => (FordWord.stems b x.tool.f true).contains s && x.tool.f.naming
  | .river => (FordWord.stems b x.tool.f true).contains s && !x.tool.f.naming

theorem tests_iff (b : Bool) (x : Input) (s : String) (r : Route) :
    tests b x s r = true ↔ Grant b x s r := by
  have disjoint : Pasture ⟨x.tool.f,.gha,s⟩ → x.tool.f.site ≠ QuestionName.joy :=
    fun h => (QuestionName.overlap h).2
  cases r <;> simp only [tests,Grant,List.contains_iff_mem,Bool.and_eq_true,
    Bool.not_eq_true',ToolRivals.question_iff,ToolRivals.Name,beq_iff_eq,bne_iff_ne,
    ToolNames.stems_iff,ToolRivals.fishing_iff,FordWord.stems_iff]
  · exact ⟨fun ⟨h,e⟩ => h.resolve_right fun k => e k.2.2.1,fun h => ⟨.inl h,disjoint h⟩⟩
  · exact ⟨fun ⟨h,e⟩ => h.resolve_left fun k => disjoint k e,fun h => ⟨.inr h,h.2.2.1⟩⟩
  all_goals simp [and_assoc,and_comm,and_left_comm]

def pair (s : String) (r : Route) (left root : String) : List Entry :=
  [(s,r,⟨left,root,.instrument⟩),(s,r,⟨left,root,.locus⟩)]

def fixed : List Entry :=
  pasture.map (fun i => (i.stem,.pasture,i.key)) ++
  [("rāma",.ram,QuestionName.joy),("ākara",.tool .evidence,⟨"ā","kṛ",.locus⟩)] ++
  ActionNames.chapters.map (fun i => (i.stem,.tool .list,i.key)) ++
  pair "udaṅka" (.tool .lift) "ud" "añc" ++
  pair "udañcana" (.tool .fallback) "ud" "añc" ++
  [("ānāya",.net,⟨"ā","nī",.instrument⟩)] ++
  ToolNames.endings.flatMap (fun e => pair (ToolNames.drawn e) (.tool (.digging e)) "ā" "khan") ++
  pair "avatāra" .conventional "ava" "tṝ" ++
  pair "avastāra" .conventional "ava" "stṝ"

def crossing : Entry := ("avatāra",.river,⟨"ava","tṝ",.locus⟩)

def rows (b : Bool) := (if b then [crossing] else []) ++ fixed

def witness (o : Origin) : Input :=
  let f := exampleFrame o.2.left o.2.root o.2.role
  match o.1 with
  | .tool .evidence => ⟨ToolNames.resource,false⟩
  | .tool .fallback => {tool.f := {f with topic := .water}}
  | .river => FordScene.river
  | r => {tool.f := f,net := r == .net}

def verified (b : Bool) (e : Entry) :=
  let x := witness e.2
  x.tool.f.site == e.2.2 && tests b x e.1 e.2.1

theorem checked (b : Bool) : (rows b).all (verified b) = true := by
  cases b <;> decide

private theorem site {f : Site} {l r : String} (hl : f.left = l) (hr : f.root = r) :
    f = ⟨l,r,f.role⟩ := by rw [← hl,← hr]

private theorem tool_complete (x : Input) (s : String) (src : ToolNames.Source)
    (h : ToolNames.Stated x.tool s src) :
    (s,Route.tool src,x.tool.f.site) ∈ fixed := by
  cases src with
  | evidence => rw [h.1.1,h.2]; decide
  | list =>
    have row := (prescribed_iff ActionNames.chapters .ghan ⟨x.tool.f,.ghan,s⟩).mp
      ((ActionNames.exactSix.iff_spec _).mpr h)
    obtain ⟨i,hm,hk,hs⟩ := row.2.2.2
    change s = i.stem at hs
    change x.tool.f.site = i.key at hk
    rw [hk,hs]
    exact (by decide : ∀ i ∈ ActionNames.chapters, (i.stem,Route.tool .list,i.key) ∈ fixed) i hm
  | lift =>
    rw [h.2.2,site h.1.2.2.1 h.1.2.2.2]
    rcases h.1.1.2 with e|e <;> rw [e] <;> decide
  | fallback =>
    rw [h.2.2.2,site h.1.2.2.1 h.1.2.2.2]
    rcases h.1.1.2 with e|e <;> rw [e] <;> decide
  | digging a =>
    rw [h.2,site h.1.2.2.1 h.1.2.2.2]
    rcases h.1.1.2 with e|e <;> rw [e] <;> cases a <;> decide

theorem complete {b : Bool} {x : Input} {s : String} {r : Route} (h : Grant b x s r) :
    (s,r,x.tool.f.site) ∈ rows b := by
  rw [rows,List.mem_append,or_comm,List.mem_ite_nil_right,List.mem_singleton]
  cases r with
  | pasture =>
    left
    obtain ⟨_,_,_,i,hm,hk,hs⟩ := (QuestionName.listed _ _).mp h
    change s = i.stem at hs
    rw [hs,hk]
    exact (by decide : ∀ i ∈ pasture, (i.stem,Route.pasture,i.key) ∈ fixed) i hm
  | ram => left; rw [h.2.2.1,h.2.2.2]; decide
  | tool src => exact .inl (tool_complete x s src h)
  | net =>
    left
    obtain ⟨l,r,_,a,_,_,rfl⟩ := h
    rw [site l r,a]
    decide
  | conventional =>
    left
    obtain ⟨hl,hr⟩ := FordWord.roots h.1
    have role := h.1
    rcases role with ⟨i,_⟩|⟨_,e⟩
    · rw [h.2.2,FordWord.base]
      rcases hr with root|root <;> rw [site hl root] <;>
        rcases i.2 with a|a <;> rw [a] <;> decide
    · exact Bool.noConfusion (h.2.1.symm.trans e.2.2.2.2.1)
  | river =>
    right
    obtain ⟨a,n,rfl⟩ := h
    rcases a with ⟨_,_,_,e⟩|⟨b,l,r,t,_⟩
    · exact Bool.noConfusion (n.symm.trans e)
    · exact ⟨b,by rw [FordWord.base,site l r,t]; rfl⟩

def OriginOf (b : Bool) (s : String) (o : Origin) :=
  ∃ x : Input, x.tool.f.site = o.2 ∧ Grant b x s o.1

theorem rows_iff (b : Bool) (s : String) (o : Origin) :
    (s,o) ∈ rows b ↔ OriginOf b s o := by
  constructor
  · intro h
    have ok := List.all_eq_true.mp (checked b) _ h
    simp only [verified,Bool.and_eq_true,beq_iff_eq,tests_iff] at ok
    exact ⟨_,ok⟩
  · rintro ⟨x,k,g⟩
    have m := complete g
    rw [k] at m
    exact m

def catalog : List String := Unknown.unique (fixed.map Prod.fst)

theorem inventory :
    catalog = ["gocara","saṃcara","vaha","vraja","vyaja","āpaṇa","nigama","kaṣa","nikaṣa",
      "rāma","ākara","adhyāya","nyāya","udyāva","saṃhāra","ādhāra","āvāya","udaṅka",
      "udañcana","ānāya","ākhana","ākhāna","ākha","ākhara","ākhanika","ākhanikavaka",
      "avatāra","avastāra"] ∧ catalog.length = 28 ∧ catalog.Nodup := by decide

private theorem spellings (b : Bool) :
    Unknown.unique ((rows b).map Prod.fst) = catalog := by
  cases b <;> decide


-- connects: Panini.Whole.ToolRivals | Panini.Whole.FordWord | image_iff | The shared spelling catalog is exhaustive and has a checked witness for each entry at either reading.
theorem image_iff (b : Bool) (s : String) :
    s ∈ catalog ↔ ∃ x, FordScene.Licenses b x s := by
  rw [← spellings b,Unknown.mem_unique,List.mem_map]
  constructor
  · rintro ⟨⟨t,o⟩,hm,e⟩
    change t = s at e
    subst t
    obtain ⟨x,_,g⟩ := (rows_iff ..).mp hm
    exact ⟨x,(licenses_iff ..).mpr ⟨_,g⟩⟩
  · rintro ⟨x,h⟩
    obtain ⟨r,g⟩ := (licenses_iff ..).mp h
    exact ⟨_,complete g,rfl⟩

theorem invariant (s : String) :
    (∃ x, FordScene.Licenses true x s) ↔ ∃ x, FordScene.Licenses false x s := by
  rw [← image_iff,← image_iff]

/-! ## Collisions with and without role -/

def origins (b : Bool) (s : String) :=
  ((rows b).filter fun e => e.1 == s).map Prod.snd

theorem origins_iff (b : Bool) (s : String) (o : Origin) :
    o ∈ origins b s ↔ OriginOf b s o := by
  simp [origins,List.mem_map,Prod.exists,rows_iff]

variable {α : Type}

def Ambiguous (key : Origin → α) (b : Bool) (s : String) :=
  ∃ u v, OriginOf b s u ∧ OriginOf b s v ∧ key u ≠ key v

def Unique (key : Origin → α) (b : Bool) (s : String) :=
  ∃ u, OriginOf b s u ∧ ∀ v, OriginOf b s v → key v = key u

def collisions [DecidableEq α] (key : Origin → α) (b : Bool) :=
  catalog.filter fun s =>
    let os := origins b s
    os.any fun u => os.any fun v => key u != key v

theorem collisions_iff [DecidableEq α] (key : Origin → α) (b : Bool) (s : String) :
    s ∈ collisions key b ↔ Ambiguous key b s := by
  simp only [collisions,List.mem_filter,List.any_eq_true,origins_iff,bne_iff_ne]
  constructor
  · rintro ⟨_,u,hu,v,hv,ne⟩
    exact ⟨u,v,hu,hv,ne⟩
  · rintro ⟨u,v,hu,hv,ne⟩
    refine ⟨(image_iff b s).mpr ?_,u,hu,v,hv,ne⟩
    obtain ⟨x,_,g⟩ := hu
    exact ⟨x,(licenses_iff ..).mpr ⟨_,g⟩⟩

theorem unique_iff [DecidableEq α] (key : Origin → α) (b : Bool) (s : String) :
    Unique key b s ↔ s ∈ catalog ∧ s ∉ collisions key b := by
  rw [image_iff b,collisions_iff]
  constructor
  · rintro ⟨u,⟨x,_,g⟩,only⟩
    refine ⟨⟨x,(licenses_iff ..).mpr ⟨_,g⟩⟩,?_⟩
    rintro ⟨v,w,hv,hw,ne⟩
    exact ne ((only v hv).trans (only w hw).symm)
  · rintro ⟨⟨x,h⟩,n⟩
    obtain ⟨r,g⟩ := (licenses_iff ..).mp h
    have u : OriginOf b s (r,x.tool.f.site) := ⟨x,rfl,g⟩
    refine ⟨_,u,fun v hv => ?_⟩
    exact Classical.byContradiction fun ne => n ⟨_,_,hv,u,ne⟩

def formation (o : Origin) := (o.1,o.2.left,o.2.root)

theorem formation_collisions (b : Bool) :
    collisions formation b = if b then ["avatāra"] else [] := by
  cases b <;> decide

theorem site_collisions (b : Bool) :
    collisions id b = ["udaṅka","udañcana","ākhana","ākhāna","ākha","ākhara",
      "ākhanika","ākhanikavaka","avatāra","avastāra"] := by
  cases b <;> decide

theorem counts (b : Bool) :
    (rows b).Nodup ∧ (rows b).length = (if b then 39 else 38) ∧
      origins b "avatāra" = (if b then [(Route.river,⟨"ava","tṝ",.locus⟩)] else []) ++
        [(.conventional,⟨"ava","tṝ",.instrument⟩),(.conventional,⟨"ava","tṝ",.locus⟩)] := by
  cases b <;> decide

end Panini.Whole.FordCatalog
