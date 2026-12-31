import Panini.Whole.GatherKrt
import Panini.Whole.MakeKrt
import Panini.Whole.ActionName
import Panini.Whole.Attachment
import Panini.Certified.VowelStrength
import Panini.Derivation.Khas

/-!
# Which carrier is meant by the instrumental?

Kāśikā, 3.2.25 in the Puṣpā text, puts the paśu condition on the
agent. Its four citations are dṛtihariḥ, nāthahariḥ and, after *paśāv
iti kim*, dṛtihāraḥ, nāthahāraḥ. The instrumental singulars below are
predictions. Khas.carrier supplies the stems given an animal flag.
Here we compute that decision separately for each possible principal
of the act. The animate status of the object, a bystander, or another
principal cannot change that reading. Even when two such readings
survive, their inflections must still be kept apart.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
  (25, and 9–11 on the scope of ac)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm

One unprefixed hṛ in the lifting sense, with no age indication,
one prepared first member after ordinary inner suP loss and a
masculine agent noun. The request is for an externally assigned
instrumental of one carrier. Assume the two lexical senses of the
passage and the standard overt in vs aṇ competition. No other object
grounds, usage tests, accent, other case forms or external contacts.
The supplied scene has one target ID shared with its noun occurrence.
The actor links identify possible referents of the derivative in this
event. Each such reading has its own ranking of goals. The independent
semantic classification is partial. Unknown agents do not default to
people. Multiple principals denote alternative readings of the same
target, never a jointly inflected group.

Kāśikā on residual ghi and ṭā, Laghu under 7.3.120 (119 in the
unsplit numbering) on hariṇā, and Kāśikā on the intervening vowels.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.FruitKrt
open Batch Certified Derivation

inductive Kind where
  | beast | person
  deriving DecidableEq

structure Input where
  scene : B015.Scene
  thing : Nat
  verb : Nat
  rank : Nat → Relations.Scale
  kind : Nat → Option Kind
  links : List (Nat × Nat)
  noun : GatherKrt.Noun
  finite : List Nat := []
  preverbs : List String := []
  count : Nat := 1

/-- The event and upapada part of GatherKrt is independent of
preverbs. No effects by analogy are supplied for this construction. -/
def view (x : Input) (i : Nat) : GatherKrt.Reading :=
  {scene := x.scene, actor := i, thing := x.thing, verb := x.verb,
   rank := x.rank, links := x.links, finite := x.finite, noun := x.noun,
   habitual := false}

def Object (x : Input) (i : Nat) :=
  x.thing ∈ x.scene.participants ∧ Relations.Principal x.scene i ∧
  0 < x.rank i x.thing ∧
  ∀ y ∈ x.scene.participants, x.rank i y ≤ x.rank i x.thing

theorem object_iff (x : Input) (i : Nat) :
    GatherKrt.Object (view x i) ↔ Object x i := by
  simp [GatherKrt.Object,view,ObjectsFromEvents.Mimics,Object]

def frame (x : Input) (i : Nat) : AgentNouns.Frame :=
  {base := .root "hṛ", last := "ṛ", prep := x.preverbs, word := x.noun.lemma,
   link := if ClassMarkers.designate (GatherKrt.mention (view x i))
      then .object else .absent,
   traits := if x.kind i == some .beast then [.lift,.animal] else [.lift]}

def ordinary (x : Input) (i : Nat) :=
  KrtQualifications.objectAn (AgentNouns.attach (frame x i) "aṇ")

def special (x : Input) (i : Nat) :=
  AgentNouns.animal (AgentNouns.attach (frame x i) "in")

/-- Transfer only the general object test. Its preverb freedom lets us
reuse the nonfinite ordering proof without importing ā into the noun. -/
-- connects: Panini.Whole.GatherKrt | Panini.Certified.KrtQualifications | same_object | The general aṇ grant depends on the same designated goal even when the preverb and the animal trait change.
theorem same_object (x : Input) (i : Nat) :
    ordinary x i = GatherKrt.ordinary (view x i) := by
  rw [Bool.eq_iff_iff]
  simp only [ordinary,GatherKrt.ordinary,KrtQualifications.exactObjectAn.iff_spec,
    KrtQualifications.ObjectAn,MakeKrt.takes,and_true]
  rfl

def governor (x : Input) (i : Nat) : Coordination.Governor :=
  ⟨⟨⟨⟨x.thing,x.noun.lemma,none⟩,⟨x.verb,"hṛ",none⟩,x.links⟩,x.finite⟩,
    if ordinary x i then [(x.thing,x.verb)] else []⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.thing,x.verb]

def Ordered (x : Input) (i : Nat) :=
  (Object x i ∧ (x.thing,x.verb) ∈ x.links) ∧
  x.thing ≠ x.verb ∧ x.thing ∉ x.finite ∧ x.verb ∉ x.finite

theorem order_iff (x : Input) (i : Nat) (p : Coordination.Plan) :
    Coordination.regular ⟨governor x i,p⟩ = true ↔ Ordered x i ∧ p = plan x := by
  rw [governor,same_object]
  change Coordination.regular ⟨GatherKrt.governor (view x i),p⟩ = true ↔ _
  rw [GatherKrt.formation]
  simp only [GatherKrt.Domain,GatherKrt.Eligible,object_iff]
  simp [view,GatherKrt.plan,Ordered,plan]

def Listed (u : String) := u = "dṛti" ∨ u = "nātha"

def Core (x : Input) (i : Nat) :=
  Ordered x i ∧ Listed x.noun.lemma ∧ x.preverbs = [] ∧ i ≠ x.thing ∧
  (i,x.verb) ∈ x.links ∧ x.count = 1

def Reading (x : Input) (i : Nat) (k : Kind) := Core x i ∧ x.kind i = some k

def accepts (x : Input) (i : Nat) :=
  Coordination.regular ⟨governor x i,plan x⟩ &&
  ["dṛti","nātha"].contains x.noun.lemma && x.preverbs.isEmpty &&
  i != x.thing && x.links.contains (i,x.verb) &&
  Nominal.acceptsNumber .instr x.count .sg && (x.kind i).isSome

theorem accepts_iff (x : Input) (i : Nat) :
    accepts x i = true ↔ ∃ k, Reading x i k := by
  simp [accepts,order_iff,Listed,Nominal.number_iff,Nominal.Numbered,
    Option.isSome_iff_exists,Reading,Core,and_assoc]

-- connects: Panini.Whole.GatherKrt | Panini.Certified.AgentNouns | priority | The intended object licenses aṇ for both kinds, but only its own beast agent activates the competing in.
theorem priority (x : Input) (i : Nat) (k : Kind) (h : Reading x i k) :
    ordinary x i = true ∧ (special x i = true ↔ k = .beast) := by
  obtain ⟨⟨⟨⟨obj,link⟩,_⟩,listed,bare,_⟩,tag⟩ := h
  have d := (GatherKrt.directed (view x i)).mpr ⟨(object_iff x i).mpr obj,link⟩
  simp only [ordinary,special,KrtQualifications.exactObjectAn.iff_spec,
    KrtQualifications.ObjectAn,AgentNouns.exactAnimal.iff_spec,
    AgentNouns.AnimalSpec,MakeKrt.takes,and_true]
  unfold Listed at listed
  cases k <;> simp [AgentNouns.Object,AgentNouns.Plain,AgentNouns.attach,
    frame,d,listed,bare,tag]

def affix : Kind → B040.Affix
  | .beast => .inAff
  | .person => .an

def stem (u : String) (k : Kind) :=
  u ++ match k with | .beast => "hari" | .person => "hāra"

def issue (x : Input) (i : Nat) :=
  if accepts x i then
    Khas.derive (Khas.obj x.noun.lemma .hr) {animal := special x i}
  else []

-- connects: Panini.Certified.AgentNouns | Panini.Derivation.Khas | issued | Supply the animal condition of the earlier stem derivation from the winning grant on the linked object.
theorem issued (x : Input) (i : Nat) (k : Kind) (h : Reading x i k) :
    issue x i = [(affix k,stem x.noun.lemma k)] := by
  have mem : x.noun.lemma ∈ ["dṛti","nātha"] := by
    simpa [Listed] using h.1.2.1
  rw [issue,if_pos ((accepts_iff x i).mpr ⟨k,h⟩),Khas.carrier _ mem]
  simp only [(priority x i k h).2]
  cases k <;> rfl

theorem issue_iff (x : Input) (i : Nat) (a : B040.Affix) (s : String) :
    (a,s) ∈ issue x i ↔
      ∃ k, Reading x i k ∧ a = affix k ∧ s = stem x.noun.lemma k := by
  constructor
  · intro m
    have ok : accepts x i = true := by
      cases no : accepts x i with
      | true => rfl
      | false => simp [issue,no] at m
    obtain ⟨k,h⟩ := (accepts_iff x i).mp ok
    rw [issued x i k h,List.mem_singleton,Prod.mk.injEq] at m
    exact ⟨k,h,m⟩
  · rintro ⟨k,h,rfl,rfl⟩
    rw [issued x i k h]
    exact List.mem_cons_self

/-! Instrumental realization reads only the actual compound stem.
The erased n of in is absent here. The n we will change comes from
one of two different replacements of the new case suffix. -/

def ghi (s : String) :=
  Bases.submit Bases.residue [.grantGhi]
    {key := s, next := .sup (Nominal.cellIndex .instr .sg), propose := .grantGhi}

theorem ghi_iff (u : String) (k : Kind) : ghi (stem u k) = true ↔ k = .beast := by
  rw [ghi,Bases.exactResidue.iff_spec]
  have ne : stem u k ≠ "sakhi" := by
    intro eq
    have v := congrArg (fun s : String => s.data.dropLast.getLast?) eq
    cases k <;> simp [stem] at v
  simp [Bases.ghiSpec,Bases.residual,ne,← (Bases.endings _).2]
  cases k <;> simp [stem,Bases.lastIU,B013.iuFinal,String.toList]

def longNa (s : String) :=
  VowelStrength.instrumental
    {last := if s.data.getLast? == some 'i' then .i else .a,
     ending := .sg .ta, right := [.a], proposed := VowelStrength.replace .naLong,
     classOfStem := if ghi s then .ghi else .neither}

-- connects: Panini.Certified.Bases | Panini.Certified.VowelStrength | longNa_iff | The i left by in yields residual ghi on this compound and thereby nā at the instrumental singular.
theorem longNa_iff (u : String) (k : Kind) :
    longNa (stem u k) = true ↔ k = .beast := by
  rw [longNa,VowelStrength.exactInstrumental.iff_spec]
  simp only [VowelStrength.instrumentalSpec,VowelStrength.Ghi,ghi_iff]
  cases k <;> simp [VowelStrength.ShortIU,VowelStrength.Optionally,
    VowelStrength.replace,stem]

inductive Change where
  | naLong | ina
  deriving DecidableEq

def replacement : Kind → Change
  | .beast => .naLong
  | .person => .ina

def ins (s : String) :=
  Feminines.inflect ⟨.stem,s,.instr,.sg,s,
    Nominal.notationOf (Nominal.recorded .instr .sg)⟩

def dental (s : String) : Option (Change × List Char) :=
  if ins s then
    if longNa s then some (.naLong,s.data ++ ['n','ā'])
    else (ActionName.dental s.data).map (.ina,·)
  else none

def before (u : String) (k : Kind) :=
  u.data ++ match k with
  | .beast => ['h','a','r','i','n','ā']
  | .person => ['h','ā','r','e','n','a']

-- connects: Panini.Whole.ActionName | Panini.Certified.VowelStrength | dental_eq | Only the hāra result takes ina with a plus i giving e. The hari result keeps i before nā.
theorem dental_eq (u : String) (k : Kind) :
    dental (stem u k) = some (replacement k,before u k) := by
  have ok (s : String) : ins s = true := by
    rw [ins,Feminines.exactSup.iff_spec]
    exact ⟨.inl rfl,congrArg (Prod.mk s) (Nominal.recitations .instr .sg).2.1⟩
  rw [dental,if_pos (ok _)]
  simp only [longNa_iff]
  cases k with
  | beast => simp [stem,before,replacement]
  | person =>
    have edit : ActionName.dental (stem u .person).data = some (before u .person) :=
      (ActionName.dental_iff _ _).mpr
        ⟨u.data ++ ['h','ā','r'],by simp [stem],by simp [before]⟩
    simp [edit,replacement]

open ClusterChanges (lit)

/-- Inspect the last four phones, so a more distant ṛ in dṛti cannot
stand in for the r of the actual graded root. -/
def window (c : Char) : ClusterChanges.Local :=
  let gap := if c = 'i' then lit .i else ActionName.letter c
  ⟨ClusterChanges.propose (lit .r) [gap],0,0⟩

def turn (w : List Char) : Option String :=
  match w.reverse with
  | v :: 'n' :: c :: 'r' :: rest =>
      if ClusterChanges.separated (window c) then
        some (String.mk (rest.reverse ++ ['r',c,'ṇ',v]))
      else none
  | _ => none

def word (u : String) (k : Kind) :=
  u ++ match k with | .beast => "hariṇā" | .person => "hāreṇa"

theorem turn_eq (u : String) (k : Kind) : turn (before u k) = some (word u k) := by
  have passes (c : Char) (h : c = 'i' ∨ c = 'e') :
      ClusterChanges.separated (window c) = true := by
    rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
      ← ClusterChanges.sound_iff]
    rcases h with rfl|rfl <;> exact ⟨rfl,rfl,by intro e; contradiction,rfl⟩
  have i := passes 'i' (.inl rfl)
  have e := passes 'e' (.inr rfl)
  cases k <;> simp [turn,before,i,e,word,String.ext_iff]

def finish (s : String) : Option (Change × String) := do
  let (c,w) ← dental s
  let z ← turn w
  return (c,z)

-- connects: Panini.Whole.ActionName | Panini.Certified.ClusterChanges | finish_eq | The actual i or contracted e is the intervening vowel in the ṇatva test on the new case suffix.
theorem finish_eq (u : String) (k : Kind) :
    finish (stem u k) = some (replacement k,word u k) := by
  simp [finish,dental_eq,turn_eq]

structure Trace where
  actor : Nat
  krt : B040.Affix
  nominal : String
  change : Change

def emit (x : Input) (i : Nat) :=
  (issue x i).filterMap fun (a,s) =>
    (finish s).map fun (c,w) => (Trace.mk i a s c,w)

def run (x : Input) := x.scene.participants.flatMap (emit x)

def Path (x : Input) (t : Trace) (w : String) :=
  ∃ k, Reading x t.actor k ∧ t.krt = affix k ∧
    t.nominal = stem x.noun.lemma k ∧ t.change = replacement k ∧
    w = word x.noun.lemma k

theorem participant {x : Input} {i : Nat} {k : Kind} (h : Reading x i k) :
    i ∈ x.scene.participants := h.1.1.1.1.2.1.1

theorem emits (x : Input) (i : Nat) (k : Kind) (h : Reading x i k) :
    emit x i = [(⟨i,affix k,stem x.noun.lemma k,replacement k⟩,word x.noun.lemma k)] := by
  simp [emit,issued x i k h,finish_eq]

theorem continues (x : Input) (i : Nat) (a : B040.Affix) (s : String)
    (h : (a,s) ∈ issue x i) :
    ∃ c w, (⟨i,a,s,c⟩,w) ∈ run x := by
  obtain ⟨k,r,rfl,rfl⟩ := (issue_iff ..).mp h
  refine ⟨replacement k,word x.noun.lemma k,List.mem_flatMap.mpr ⟨i,participant r,?_⟩⟩
  rw [emits x i k r]
  exact List.mem_cons_self

theorem run_iff (x : Input) (t : Trace) (w : String) : (t,w) ∈ run x ↔ Path x t w := by
  constructor
  · intro m
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
    have ok : accepts x i = true := by
      cases no : accepts x i with
      | true => rfl
      | false => simp [emit,issue,no] at h
    obtain ⟨k,r⟩ := (accepts_iff x i).mp ok
    rw [emits x i k r,List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨k,r,rfl,rfl,rfl,rfl⟩
  · obtain ⟨i,a,s,c⟩ := t
    change (∃ k, Reading x i k ∧ a = affix k ∧ s = stem x.noun.lemma k ∧
      c = replacement k ∧ w = word x.noun.lemma k) → _
    rintro ⟨k,h,rfl,rfl,rfl,rfl⟩
    refine List.mem_flatMap.mpr ⟨i,participant h,?_⟩
    rw [emits x i k h]
    exact List.mem_cons_self

def Domain (x : Input) := ∃ i k, Reading x i k

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Path
  run := run
  checked := run_iff
  progress := by
    intro x
    constructor
    · rintro ⟨i,k,h⟩
      exact ⟨⟨i,affix k,stem x.noun.lemma k,replacement k⟩,_,k,h,rfl,rfl,rfl,rfl⟩
    · rintro ⟨t,_,k,h,_⟩
      exact ⟨t.actor,k,h⟩

-- connects: Panini.Certified.AgentNouns | Panini.Certified.ClusterChanges | sound_complete | The same ranked actor who activates or excludes in determines which vowel survives between the new r and the retroflex nasal.
-- connects: Panini.Derivation.Khas | Panini.Certified.VowelStrength | sound_complete | The hṛ stems from the object competition distinguish nā from the ina replacement before the final segmental change.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔
      ∃ i k, Reading x i k ∧ w = word x.noun.lemma k := by
  rw [Pass.realizes]
  change (∃ t, Path x t w) ↔ _
  constructor
  · rintro ⟨t,k,h,_,_,_,e⟩
    exact ⟨t.actor,k,h,e⟩
  · rintro ⟨i,k,h,e⟩
    exact ⟨⟨i,affix k,stem x.noun.lemma k,replacement k⟩,k,h,rfl,rfl,rfl,e⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · rintro ⟨i,k,h⟩
    exact ⟨_,(sound_complete ..).mpr ⟨i,k,h,rfl⟩⟩
  · rintro ⟨w,m⟩
    obtain ⟨i,k,h,_⟩ := (sound_complete ..).mp m
    exact ⟨i,k,h⟩

/-- The last vowel alone distinguishes the two histories. Two actors
of one kind can still give the same spelling. -/
theorem recover (x : Input) (k : Kind) :
    word x.noun.lemma k ∈ grammar.outputs x ↔ ∃ i, Reading x i k := by
  rw [sound_complete]
  constructor
  · rintro ⟨i,l,h,e⟩
    have eq : k = l := by
      have z := congrArg (fun s : String => s.data.getLast?) e
      cases k <;> cases l <;> first | rfl | simp [word] at z
    exact ⟨i,eq.symm ▸ h⟩
  · rintro ⟨i,h⟩
    exact ⟨i,k,h,rfl⟩

/-- One finite scan over prospective agents, with no iteration between
the stem and case operations. Each occurrence supplies at most one
trace, even with duplicated links and ties among the goals. -/
theorem bound (x : Input) : (grammar.run x).length ≤ x.scene.participants.length := by
  have per (i : Nat) : (emit x i).length ≤ 1 := by
    by_cases ok : accepts x i = true
    · obtain ⟨k,h⟩ := (accepts_iff x i).mp ok
      rw [emits x i k h]
      exact Nat.le_refl _
    · simp [emit,issue,ok]
  have all (xs : List Nat) : (xs.flatMap (emit x)).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have h := per a
      omega
  exact all _

def skin : Input :=
  {scene := ⟨[1,2,3],[(1,2),(3,2)],[],[]⟩, thing := 2, verb := 9,
   rank := fun _ j => if j = 2 then 2 else 1,
   kind := fun i => if i = 1 then some .beast else some .person,
   links := [(1,9),(2,9),(3,9)], noun := ⟨"dṛt",.i⟩}

def other : Input := {skin with noun := ⟨"nāth",.a⟩}

theorem predictions :
    grammar.outputs skin = ["dṛtihariṇā","dṛtihāreṇa"] ∧
    grammar.outputs other = ["nāthahariṇā","nāthahāreṇa"] ∧
    grammar.outputs {skin with links := [(1,9),(2,9)]} = ["dṛtihariṇā"] ∧
    grammar.outputs {skin with links := [(3,9),(2,9)]} = ["dṛtihāreṇa"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem contrast :
    grammar.outputs {other with
      rank := fun i j => if i = 1 then (if j = 3 then 3 else 1) else skin.rank i j}
      = ["nāthahāreṇa"] ∧
    grammar.outputs {skin with
      kind := fun i => if i = 2 then some .beast else some .person,
      links := [(1,9),(2,9)]} = ["dṛtihāreṇa"] ∧
    grammar.outputs {skin with kind := fun _ => some .beast} = ["dṛtihariṇā","dṛtihariṇā"] :=
  ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {skin with links := [(1,9),(9,2)]} = [] ∧
    grammar.outputs {skin with finite := [9]} = [] ∧
    grammar.outputs {skin with kind := fun _ => none} = [] ∧
    grammar.outputs {skin with preverbs := ["ā"]} = [] ∧
    grammar.outputs {skin with count := 2} = [] ∧
    grammar.outputs {skin with noun := ⟨"bhār",.a⟩} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FruitKrt
