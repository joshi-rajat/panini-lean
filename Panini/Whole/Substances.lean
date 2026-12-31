import Panini.Certified.Materials
import Panini.Certified.OriginUsage
import Panini.Certified.WordIdentity
import Panini.Whole.Pass

/-!
# Food derivatives of plants, from the genitive to the controller

This is the elected derivation branch of 4.1.82. The input is an analysed
ordinary food paraphrase. In this slice 4.3.143–144 do not introduce mayaṭ.
The closed lexicon below avoids other suffix classes, offerings, the
bahulam supplements for flowers and roots and the special bailvāni example.
We follow the Puṣpā Kāśikā on 4.3.134–137,139–140,143 and 163–167.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
Compare Bālamanoramā on tarku and Nyāsa on the accent of nakharajanī.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.137.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.167.htm
For agreement use the earlier teachers' analysis of 1.2.51–52 including
the limited transfer for harītakyādi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.52.htm

The supplied pitch, category, lexical senses, event causes and two
referents' features are analyses. Their real-world truth is not inferred.
The fragment declines overlapping botanical and special fruit classes.
It does not decide 4.3.120–133, other materials, Vedic usage, conventional
names overriding transfer, or 4.3.168. The result is a marked operation
and agreement before independent feminine stem edits, grading or inflection.
-/

namespace Panini.Whole.Substances

open Panini.Certified
open Panini.Certified.Materials
open Panini.Certified.OriginUsage (Event namedPlants)

structure Input where
  frame : Frame
  pitch : Pitch
  plant : Agreement
  food : Agreement
  use : Use := .food
  causes : List (Event × Event) := []

def figsList := ["plakṣa","nyagrodha","aśvattha","iṅgudī","śigru","karkandhu","bṛhatī"]

def plants := figsList ++ ["vrīhi","mudga","gavedhukā","ikṣu","veṇu","karkandhū",
  "tarku","kapittha","badara","kuvala","jambū","drākṣā","nakharajanī"]

def Ripening (x : Input) :=
  x.frame.stem ∈ namedPlants ∨ (Event.fruitRipens,Event.plantDries) ∈ x.causes

def Fig (x : Input) := x.frame.stem ∈ figsList
def Berry (x : Input) := x.frame.stem = "jambū"

def Scope (x : Input) :=
  Material x.frame ∧ x.frame.stem ∈ plants ∧
  (x.frame.kind = .herb ∨ x.frame.kind = .tree) ∧
  x.frame.register = .ordinary ∧ x.use = .food ∧ x.frame.named = false ∧
  (x.frame.target = .fruit ∨ x.frame.target = .other) ∧
  ¬ (Ripening x ∧ (Fig x ∨ Berry x))

/-- A changed state uses 134. The extra possibility in 135 is confined
to components. Residual association and unsupported orderings fail. -/
def context (x : Input) :=
  let f := x.frame
  let ripens := namedPlants.contains f.stem || x.causes.contains (.fruitRipens,.plantDries)
  (product f || (material f && f.sense == .component)) &&
    plants.contains f.stem && (f.kind == .herb || f.kind == .tree) &&
    f.register == .ordinary && x.use == .food && !f.named &&
    (f.target == .fruit || f.target == .other) &&
    !(ripens && (figsList.contains f.stem || f.stem == "jambū"))

theorem context_exact (x : Input) : context x = true ↔ Scope x := by
  have partition : (Product x.frame ∨ Material x.frame ∧ x.frame.sense = .component)
      ↔ Material x.frame := by
    unfold Product Material
    constructor
    · rintro (⟨h,g⟩ | ⟨h,_⟩)
      · exact ⟨h,Or.inl g⟩
      · exact h
    · rintro ⟨h,g | ⟨g,k⟩⟩
      · exact Or.inl ⟨h,g⟩
      · exact Or.inr ⟨⟨h,Or.inr ⟨g,k⟩⟩,g⟩
  simp only [context, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, exactProduct.iff_spec,
    exactMaterial.iff_spec, partition, List.contains_iff_mem, Scope, Ripening, Fig, Berry,
    Bool.not_eq_true', Bool.not_eq_false, and_assoc]
  simp [← Bool.not_eq_true]

/-- Only the final character and its immediate predecessor are queried.
All keys here end in a single vowel. The coarse projection preserves k
and the two u vowels, independent of the length of the preceding stem. -/
def edges (x : Input) : List Phone := x.frame.stem.toList.map fun c =>
  if c = 'k' then .k else if c = 'u' then .shortU else if c = 'ū' then .longU
  else if c ∈ ['a','ā','i','ī','e','o','ṛ'] then .otherVowel else .otherConsonant

def key (x : Input) (m : Mark) : Spoken := ⟨request x.frame m, edges x, x.pitch⟩

def Over (x : Input) := Bilva x.frame.stem ∨ KBeforeLast (edges x)
def Sound (x : Input) := EndsU (edges x) ∨ x.pitch = .low

/-- The default is aṇ. Bilvādi and k-penultimate aṇ defeat both
grounds for añ. These are background proposals before fruit exceptions. -/
def Prior (x : Input) (m : Mark) :=
  (m = .anj ∧ Sound x ∧ ¬ Over x) ∨ (m = .an ∧ (Over x ∨ ¬ Sound x))

def affix (x : Input) : Mark :=
  if lex bilva .an (request x.frame .an) || byK (key x .an) then .an
  else if byU (key x .anj) || byPitch (key x .anj) then .anj
  else .an

theorem prior_exact (x : Input) (h : Material x.frame) (m : Mark) :
    m = affix x ↔ Prior x m := by
  have a : (lex bilva .an (request x.frame .an) || byK (key x .an)) = true ↔ Over x := by
    simp [Bool.or_eq_true,exactBilva.iff_spec,exactK.iff_spec,bilvaReading,kReading,
      key,request,h,Single,Takes,Does,Over]
  have b : (byU (key x .anj) || byPitch (key x .anj)) = true ↔ Sound x := by
    simp [Bool.or_eq_true,exactU.iff_spec,exactLow.iff_spec,uReading,lowReading,
      key,request,h,Single,Takes,Does,Sound]
  simp only [affix, Prior, ← a, ← b]
  cases lex bilva .an (request x.frame .an) || byK (key x .an) <;>
    cases byU (key x .anj) || byPitch (key x .anj) <;> simp

theorem berry_affix (x : Input) (h : Material x.frame) (b : Berry x) :
    affix x = .anj := by
  symm
  apply (prior_exact x h _).mpr
  refine Or.inl ⟨rfl,Or.inl ?_,?_⟩
  · rw [← final_iff]
    unfold edges
    rw [show x.frame.stem = "jambū" from b]
    rfl
  · unfold Over edges
    rw [← k_iff,show x.frame.stem = "jambū" from b]
    simp [Bilva]
    decide

structure Seed where
  x : Input
  mark : Mark

def grant : Pass Input Mark Seed where
  accepts := Scope
  allows x m s := Scope x ∧ Prior x m ∧ s = ⟨x,m⟩
  run x := if context x then [(affix x,⟨x,affix x⟩)] else []
  checked := by
    intro x m s
    by_cases h : Scope x
    · simp [context_exact,h, ← prior_exact x h.1]
      exact fun e => by rw [e]
    · simp [context_exact,h]
  progress := by
    intro x
    exact ⟨fun h => ⟨affix x,⟨x,affix x⟩,h,(prior_exact x h.1 _).mp rfl,rfl⟩,
      fun ⟨_,_,h,_,_⟩ => h⟩

/-! The slot passes an actual marked candidate to loss. A surviving
special aṇ replaces the candidate even when the background was añ. -/

inductive Mode where
  | keep | erase | protect | copy | mix
  deriving DecidableEq

def issue (s : Seed) (e : Effect) : Ask :=
  ⟨s.x.frame,.perform s.x.frame.source e⟩

def dropped (s : Seed) := lose ⟨issue s (.luk s.x.frame.stem s.mark),s.mark⟩
def protectedFig (s : Seed) := figs (request s.x.frame .an)

def berries (s : Seed) :=
  berry false (request s.x.frame .an) &&
  berry false (issue s (.luk s.x.frame.stem s.mark)) &&
  berry true (issue s (.lup s.x.frame.stem))

def harvestCase (s : Seed) : OriginUsage.Harvest :=
  ⟨⟨issue s (.lup s.x.frame.stem),s.mark⟩,s.x.causes,s.x.plant,s.x.food,
    (s.x.plant.1,s.x.food.2)⟩

theorem drops (s : Seed) : dropped s = true ↔ Fruit s.x.frame := by
  simp [dropped,exactLoss.iff_spec,lossReading,issue,Does,Fruit]

theorem figs_exact (s : Seed) :
    protectedFig s = true ↔ Fruit s.x.frame ∧ Fig s.x := by
  simp [protectedFig,exactFigs.iff_spec,figReading,Fig,figsList,request,Single,Takes,Does]

theorem berries_exact (s : Seed) :
    berries s = true ↔ Fruit s.x.frame ∧ Berry s.x ∧ s.mark = .anj := by
  by_cases b : s.x.frame.stem = "jambū" <;>
    simp [berries,exactBerry.iff_spec,exactExtraLoss.iff_spec,extendedBerry,berryReading,
      Jambu,Berry,b,issue,Single,Keep,Takes,Does,request,and_assoc]
  exact fun h _ => h

theorem harvest_exact (s : Seed) :
    OriginUsage.harvest (harvestCase s) = true ↔ Fruit s.x.frame ∧ Ripening s.x := by
  simp [OriginUsage.exactHarvest.iff_spec,OriginUsage.FruitReading,harvestCase,
    issue,Does,Fruit,Ripening,and_assoc]

/-- A finite cascade. Luk uses the incoming mark. It is pre-empted by
harvest lup and protected fig aṇ, but survives in the jambū menu. -/
def menu (s : Seed) : List Mode :=
  if !dropped s then [.keep]
  else if OriginUsage.harvest (harvestCase s) then [.mix]
  else if berries s then [.protect,.erase,.copy]
  else if protectedFig s then [.protect]
  else [.erase]

def Eligible (x : Input) : Mode → Prop
  | .keep => x.frame.target ≠ .fruit
  | .erase => x.frame.target = .fruit ∧ ¬ Fig x ∧ ¬ Ripening x
  | .protect => x.frame.target = .fruit ∧ (Fig x ∨ Berry x)
  | .copy => x.frame.target = .fruit ∧ Berry x
  | .mix => x.frame.target = .fruit ∧ Ripening x

theorem menu_exact (s : Seed) (h : Scope s.x) (p : Prior s.x s.mark) (t : Mode) :
    t ∈ menu s ↔ Eligible s.x t := by
  have b : berries s = true ↔ Fruit s.x.frame ∧ Berry s.x := by
    rw [berries_exact]
    exact ⟨fun ⟨f,j,_⟩ => ⟨f,j⟩,
      fun ⟨f,j⟩ => ⟨f,j,((prior_exact _ h.1 _).mpr p).trans (berry_affix _ h.1 j)⟩⟩
  have sep : ¬ (Ripening s.x ∧ (Fig s.x ∨ Berry s.x)) := h.2.2.2.2.2.2.2
  have fg : Berry s.x → ¬ Fig s.x := by
    intro j
    simp [Fig,figsList, show s.x.frame.stem = "jambū" from j]
  simp only [menu, Bool.not_eq_true', ← Bool.not_eq_true,drops,harvest_exact,
    b,figs_exact,Fruit,h.1,true_and]
  by_cases f : s.x.frame.target = .fruit
  · by_cases r : Ripening s.x
    · have n := fun z => sep ⟨r,z⟩
      have nf : ¬ Fig s.x := fun z => n (Or.inl z)
      have nb : ¬ Berry s.x := fun z => n (Or.inr z)
      cases t <;> simp [Eligible,f,r,nf,nb,harvest_exact,Fruit,h.1]
    · by_cases j : Berry s.x
      · cases t <;> simp [Eligible,f,r,j,fg j,harvest_exact,b,Fruit,h.1]
      · by_cases g : Fig s.x <;> cases t <;> simp [Eligible,f,r,j,g,harvest_exact,b,figs_exact,Fruit,h.1]
  · cases t <;> simp [Eligible,f]

theorem menu_bound (s : Seed) : 1 ≤ (menu s).length ∧ (menu s).length ≤ 3 := by
  unfold menu
  split <;> first | decide | skip
  split <;> first | decide | skip
  split <;> first | decide | skip
  split <;> decide


/-! Agreement is read off the selected history. The user does not
supply an elision tag or an agreement class. -/

def features (a : Agreement) : WordIdentity.Features :=
  ⟨match a.1 with
    | .feminine => .fem | .masculine => .masc | .neuter => .neuter,
   match a.2 with
    | .singular => .sg | .dual => .du | .plural => .pl⟩

def controller (x : Input) (t : Mode) : WordIdentity.Lup :=
  { treatment := match t with
      | .copy | .mix => .lup
      | .erase => .luk
      | _ => .overt
    basis := features x.plant
    denoted := features x.food
    group := if t = .mix then .haritakyadi else .other
    human := false }

def reading (x : Input) (t : Mode) :=
  (WordIdentity.inheritPair (controller x t)).getD (features x.food)

def Agrees (x : Input) (t : Mode) (v : WordIdentity.Features) :=
  match t with
  | .copy => v.gender = (features x.plant).gender ∧ v.number = (features x.plant).number
  | .mix => v.gender = (features x.plant).gender ∧ v.number = (features x.food).number
  | _ => v = features x.food

theorem copied (x : Input) (t : Mode) (v : WordIdentity.Features) :
    WordIdentity.Transfer (controller x t) v ↔
      (t = .copy ∨ t = .mix) ∧ Agrees x t v := by
  cases t <;> simp [controller,WordIdentity.Transfer,Agrees]

theorem agreement_exact (x : Input) (t : Mode) (v : WordIdentity.Features) :
    reading x t = v ↔ Agrees x t v := by
  by_cases h : t = .copy ∨ t = .mix
  · have ok := WordIdentity.exactTransfer.iff_spec (controller x t,v)
    have seen : WordIdentity.inheritPair (controller x t) = some (reading x t) := by
      rcases h with rfl | rfl <;> rfl
    simpa only [WordIdentity.transferHead,beq_iff_eq,seen,Option.some.injEq,copied,h,true_and]
      using ok
  · cases t <;> first | exact eq_comm | simp at h

def effect (s : Seed) : Mode → Effect
  | .keep => .add s.x.frame.stem s.mark
  | .erase => .luk s.x.frame.stem s.mark
  | .protect => .add s.x.frame.stem .an
  | .copy | .mix => .lup s.x.frame.stem

abbrev Result := Action × WordIdentity.Features

def result (s : Seed) (t : Mode) : Result :=
  (.perform s.x.frame.source (effect s t),reading s.x t)

def Realized (x : Input) (m : Mark) (t : Mode) (r : Result) :=
  (match t with
    | .keep => r.1 = .perform x.frame.source (.add x.frame.stem m)
    | .erase => r.1 = .perform x.frame.source (.luk x.frame.stem m)
    | .protect => r.1 = .perform x.frame.source (.add x.frame.stem .an)
    | .copy | .mix => r.1 = .perform x.frame.source (.lup x.frame.stem)) ∧
  Agrees x t r.2

theorem result_exact (s : Seed) (t : Mode) (r : Result) :
    result s t = r ↔ Realized s.x s.mark t r := by
  cases t <;> simp only [result,Prod.ext_iff,agreement_exact,Realized,effect] <;>
    exact and_congr eq_comm Iff.rfl

def Ready (s : Seed) := Scope s.x ∧ Prior s.x s.mark

def valid (s : Seed) := context s.x && s.mark == affix s.x

theorem valid_exact (s : Seed) : valid s = true ↔ Ready s := by
  simp only [valid,Bool.and_eq_true,context_exact,beq_iff_eq,Ready]
  exact and_congr_right fun h => prior_exact s.x h.1 s.mark

def finish : Pass Seed Mode Result where
  accepts := Ready
  allows s t r := Ready s ∧ Eligible s.x t ∧ Realized s.x s.mark t r
  run s := if valid s then (menu s).map fun t => (t,result s t) else []
  checked := by
    intro s t r
    by_cases h : Ready s
    · simp [valid_exact,h,menu_exact s h.1 h.2,result_exact]
      exact ⟨fun ⟨_,e,rfl,a⟩ => ⟨e,a⟩, fun ⟨e,a⟩ => ⟨t,e,rfl,a⟩⟩
    · simp [valid_exact,h]
  progress := by
    intro s
    constructor
    · intro h
      have ne : menu s ≠ [] := by
        intro e
        have count := (menu_bound s).1
        simp [e] at count
      obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ ne
      exact ⟨t,result s t,h,(menu_exact s h.1 h.2 t).mp ht,(result_exact ..).mp rfl⟩
    · exact fun ⟨_,_,h,_⟩ => h

theorem feeds : grant.Feeds finish := by
  rintro x m s ⟨h,p,e⟩
  subst s
  exact ⟨h,p⟩

def derive := grant.chain finish feeds

def Evidence (x : Input) (m : Mark) (t : Mode) (r : Result) :=
  Scope x ∧ Prior x m ∧ Eligible x t ∧ Realized x m t r

/-- Replay includes the entire intermediate state. Mismatched stems,
unsupported incoming suffixes and stale occurrence identifiers fail. -/
theorem replay (x : Input) (m : Mark) (s : Seed) (t : Mode) (r : Result) :
    ((m,s,t),r) ∈ derive.run x ↔ s = ⟨x,m⟩ ∧ Evidence x m t r := by
  rw [derive.checked]
  change (Scope x ∧ Prior x m ∧ s = ⟨x,m⟩) ∧
    (Ready s ∧ Eligible s.x t ∧ Realized s.x s.mark t r) ↔ _
  constructor
  · rintro ⟨⟨h,p,rfl⟩,_,e,a⟩
    exact ⟨rfl,h,p,e,a⟩
  · rintro ⟨rfl,h,p,e,a⟩
    exact ⟨⟨h,p,rfl⟩,⟨h,p⟩,e,a⟩

-- connects: Panini.Certified.Materials | Panini.Certified.OriginUsage | complete | A material suffix computed from the analysed stem is retained, protected, lost by luk or removed by lup with agreement at the same occurrence.
theorem complete (x : Input) (r : Result) :
    r ∈ derive.outputs x ↔ ∃ m t, Evidence x m t r := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,replay]
  constructor
  · rintro ⟨m,s,t,a,v,⟨_,h⟩,e⟩
    exact ⟨m,t,e ▸ h⟩
  · rintro ⟨m,t,h⟩
    exact ⟨m,⟨x,m⟩,t,r.1,r.2,⟨rfl,h⟩,rfl⟩

theorem progress (x : Input) : Scope x ↔ derive.run x ≠ [] :=
  derive.productive x

/-- Two acyclic passes. Only finite list and string scans take place
inside their tests. At most three full paths survive, independent of
the lengths of the input support and causal histories. -/
theorem bounded (x : Input) : (derive.run x).length ≤ 3 := by
  change ((grant.run x).flatMap fun (m,s) =>
    (finish.run s).map fun (t,r) => ((m,s,t),r)).length ≤ 3
  have localBound (s : Seed) : (finish.run s).length ≤ 3 := by
    simp only [finish]
    split
    · simpa using (menu_bound s).2
    · decide
  have formula : grant.run x = if context x then [(affix x,⟨x,affix x⟩)] else [] := rfl
  rw [formula]
  split
  · simpa using localBound ⟨x,affix x⟩
  · simp


/-! A query at a dependent word. This asks specifically for transfer
licensed by lup. A negative answer leaves independent agreement rules
untouched. A class noun anywhere on the path blocks this transfer. -/

def qualify (x : Input) (path : List WordIdentity.Link) (v : WordIdentity.Features) :=
  (derive.run x).any fun row =>
    WordIdentity.transferAttribute ⟨controller x row.1.2.2,path,v⟩

def Spread (x : Input) (path : List WordIdentity.Link) (v : WordIdentity.Features) :=
  Scope x ∧ x.frame.target = .fruit ∧ path ≠ [] ∧ (∀ z ∈ path, z = .quality) ∧
  ((Berry x ∧ v.gender = (features x.plant).gender ∧ v.number = (features x.plant).number) ∨
   (Ripening x ∧ v.gender = (features x.plant).gender ∧ v.number = (features x.food).number))

theorem carries (x : Input) (t : Mode) (path : List WordIdentity.Link)
    (v : WordIdentity.Features) :
    WordIdentity.transferAttribute ⟨controller x t,path,v⟩ = true ↔
    path ≠ [] ∧ ((t = .copy ∨ t = .mix) ∧ Agrees x t v) ∧ (∀ z ∈ path, z = .quality) := by
  rw [WordIdentity.exactAttribute.iff_spec]
  simp only [WordIdentity.attributeSpec,copied,show (controller x t).human = false from rfl,
    true_and]

-- connects: Panini.Certified.OriginUsage | Panini.Certified.WordIdentity | adjective | A quality path receives plant number on jambū lup but fruit number on harvest lup. Non-fruit and intervening class expressions are rejected.
theorem adjective (x : Input) (path : List WordIdentity.Link) (v : WordIdentity.Features) :
    qualify x path v = true ↔ Spread x path v := by
  rw [qualify,List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨m,s,t⟩,r⟩,seen,a⟩
    obtain ⟨_,h,_,e,_⟩ := (replay x m s t r).mp seen
    obtain ⟨ne,⟨tags,hv⟩,ok⟩ := (carries x t path v).mp a
    rcases tags with rfl | rfl
    · exact ⟨h,e.1,ne,ok,Or.inl ⟨e.2,hv⟩⟩
    · exact ⟨h,e.1,ne,ok,Or.inr ⟨e.2,hv⟩⟩
  · rintro ⟨h,f,ne,ok,k⟩
    let s : Seed := ⟨x,affix x⟩
    have go (t : Mode) (e : Eligible x t) :
        ((affix x,s,t),result s t) ∈ derive.run x :=
      (replay ..).mpr ⟨rfl,h,(prior_exact _ h.1 _).mp rfl,e,(result_exact ..).mp rfl⟩
    rcases k with ⟨b,hv⟩ | ⟨r,hv⟩
    · exact ⟨_,go .copy ⟨f,b⟩,(carries x .copy path v).mpr ⟨ne,⟨Or.inl rfl,hv⟩,ok⟩⟩
    · exact ⟨_,go .mix ⟨f,r⟩,(carries x .mix path v).mpr ⟨ne,⟨Or.inr rfl,hv⟩,ok⟩⟩

/-! Worked contrasts. The same plant can supply either a changed
food or its fruit. The fruit's prior mark is computed in both cases. -/

private def tree (s : String) (p : Pitch) : Input :=
  { frame := {stem := s,kind := .tree,sense := .component,target := .fruit}
    pitch := p, plant := (.feminine,.singular), food := (.neuter,.plural) }

private def berryTree := tree "jambū" .high

theorem three_berries (n m : Number) :
    let x := {berryTree with plant := (.feminine,n),food := (.neuter,m)}
    derive.outputs x =
      [(.perform 1 (.add "jambū" .an),features x.food),
       (.perform 1 (.luk "jambū" .anj),features x.food),
       (.perform 1 (.lup "jambū"),features x.plant)] := by
  rfl

example : derive.outputs {berryTree with
    frame := {berryTree.frame with sense := .changed,target := .other}} =
    [(.perform 1 (.add "jambū" .anj),⟨.neuter,.pl⟩)] := by rfl

example : (.perform 1 (.luk "jambū" .an),features berryTree.food) ∉
    derive.outputs berryTree := by decide

example : derive.outputs (tree "śigru" .high) =
    [(.perform 1 (.add "śigru" .an),⟨.neuter,.pl⟩)] := by rfl

example : affix (tree "tarku" .high) = .an ∧
    affix (tree "karkandhū" .high) = .an ∧ affix (tree "karkandhu" .high) = .anj :=
  ⟨rfl,rfl,rfl⟩

private def herb (e : Event) : Input :=
  { frame := {stem := "mudga",kind := .herb,target := .fruit}
    pitch := .low, plant := (.masculine,.singular), food := (.neuter,.plural)
    causes := [(e,.plantDries)] }

example : derive.outputs (herb .fruitRipens) =
    [(.perform 1 (.lup "mudga"),⟨.masc,.pl⟩)] := by rfl

example : derive.outputs (herb .drought) =
    [(.perform 1 (.luk "mudga" .an),⟨.neuter,.pl⟩)] := by rfl

example : derive.outputs (tree "nakharajanī" .low) =
    [(.perform 1 (.lup "nakharajanī"),⟨.fem,.pl⟩)] := by rfl

example : qualify berryTree [.quality,.quality] ⟨.fem,.sg⟩ = true ∧
    qualify berryTree [.quality] ⟨.fem,.pl⟩ = false ∧
    qualify berryTree [.classNoun,.quality] ⟨.fem,.sg⟩ = false :=
  ⟨rfl,rfl,rfl⟩

example : qualify (herb .fruitRipens) [.quality] ⟨.masc,.pl⟩ = true ∧
    qualify (herb .fruitRipens) [.quality] ⟨.masc,.sg⟩ = false ∧
    qualify (herb .drought) [.quality] ⟨.masc,.pl⟩ = false :=
  ⟨rfl,rfl,rfl⟩

example : derive.outputs {berryTree with frame := {berryTree.frame with links := []}} = [] ∧
    derive.outputs {berryTree with frame := {berryTree.frame with sense := .belonging}} = [] ∧
    derive.outputs {berryTree with frame := {berryTree.frame with role := .ins}} = [] ∧
    derive.outputs {berryTree with causes := [(.fruitRipens,.plantDries)]} = [] ∧
    derive.outputs {berryTree with use := .clothing} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Substances
