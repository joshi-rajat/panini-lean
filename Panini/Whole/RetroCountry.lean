import Panini.Whole.YucName
import Panini.Whole.GovernedJoin
import Panini.Whole.FinalKap
import Panini.Whole.Retention
import Panini.Certified.ClusterChanges

/-!
# Milk as the drink of a people or as the object of drinking

Kāśikā 8.4.9 explains kṣīrapāṇā uśīnarāḥ by kṣīraṃ pānaṃ yeṣām.
The thing drunk is the object of pā expressed by exceptional lyuṭ
(3.3.113). The external people convey a region. Contrast 8.4.10,
kṣīrapāṇaṃ vartate and kṣīrapānam. Nyāsa cites action lyuṭ (3.3.115)
and Bālamanoramā explicitly gives kṣīrasya pānam.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.10.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/

The two-role qualification matters to the second analysis. Kāśikā
2.2.14 has payasaḥ pānaṃ devadattena. Our control substitutes kṣīra
and predicts failure of the joined branch. See also 2.2.8,11,24 and
2.3.65–66,69. Treat short u on the effective exponent as in CaseOptions.
The comparison with unexpanded yu is a deliberately premature audit.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

Fixed lexemes kṣīra and transitive pā 'drink', lyuṭ only. The input
describes a proposed relation between these two occurrences. Supplied
referents, prior analyses, role inventory, previous expressions, nasal
positions and normalized nominal evidence have their usual meanings.
The other slots concern the action reading. A possessive needs a
genitive link to its external referent. peoples lists the groups whose
mention conveys a region here. The nonregional common possessive is
a prediction within these two rules. No proper names, other sources
of ṇ, instrumental pāna, direct place names, independent phrase,
competing suffixes, kap, accent or external sandhi. Outputs are at
pause, masculine nominative plural of the possessors and neuter
nominative singular of the action. The terminal nominal calculation
only supplies a tail. Neither tail here contains another n.

The target is inside -ana. HabitWitness concerns stem-final n in pāyin.
ForestTone uses vana and NamedRetro a locative plural s. The passes
below run once each, with structural searches on the supplied finite
lists, one suffix junction, two candidate nasals and one cell per nasal.
-/

namespace Panini.Whole.RetroCountry

open Certified
open CaseAssignment (Slot Expression Unexpressed)

structure Input where
  milk : Nat
  head : Nat
  target : Nat := 0
  links : List (Nat × Nat × Batch.B023.Vibhakti) := []
  prior : Coordination.Record := []
  peoples : List Nat := []
  citations : List NominalUsage.Citation := []
  others : List Slot := []
  marks : List Expression := []
  nasalAt : List Nat := [0]

inductive Reading where
  | possessive | action
  deriving DecidableEq

def analysis (s : ActionRelations.Sense) : ActionRelations.Input :=
  {key := "pā",sounds := "pā",gender := .neut,sense := s,transitive := true}

def ordinary : ActionRelations.Query :=
  let i := analysis .action
  ⟨i,i.left,i.sounds,ActionRelations.add .lyut⟩

def evidence (x : Input) : NominalUsage.Evidence :=
  ⟨"pīyate","pā",x.citations⟩

def additional (x : Input) : NominalUsage.Interpretation :=
  let i := analysis .object
  ⟨i,.lyut,[],evidence x,⟨i.left,i.sounds,.lyut,.object⟩⟩

def Beverage (x : Input) := NominalUsage.Cited (evidence x) (analysis .object) "ana"

def grant (x : Input) (r : Reading) :=
  ActionRelations.applyOne ActionRelations.neuterLyutTest .lyut .ordinary ordinary &&
    (r == .action || NominalUsage.exceptional (additional x))

-- connects: Panini.Certified.ActionRelations | Panini.Certified.NominalUsage | grant_iff | The neuter action licence makes the same suffix available for the usage test on the object.
theorem grant_iff (x : Input) (r : Reading) :
    grant x r = true ↔ r = .action ∨ Beverage x := by
  have a : ActionRelations.NeuterLyutReading ordinary := ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
  rw [grant,Bool.and_eq_true,ActionRelations.exactNeuterLyut.iff_spec,and_iff_right a,
    Bool.or_eq_true,beq_iff_eq,NominalUsage.exactNewRole.iff_spec]
  simp [NominalUsage.NewReading,additional,NominalUsage.OrdinarySense,analysis,
    NominalUsage.Prior.exponent,NominalUsage.Prior.affix,Beverage]

def glide (x : Input) : EndingChanges.Glide :=
  ⟨.afterRoot,YuVuStem.residue .lyut,x.nasalAt,YuVuStem.replacement .lyut⟩

def exponent (x : Input) :=
  if EndingChanges.glideRun (glide x) then (glide x).output else (glide x).sounds

def right (b : List Char) := YucName.render (YucName.join ['p','A'] b)

theorem expanded (x : Input) :
    exponent x = if 0 ∈ x.nasalAt then ['a','n','a'] else ['y','u'] := by
  have h : EndingChanges.glideRun (glide x) = true ↔ 0 ∈ x.nasalAt := by
    rw [EndingChanges.exactYuVu.iff_spec]
    exact ⟨fun t => t.2.1, fun t =>
      ⟨.inl rfl,t,.inl ⟨(YuVuStem.citations .lyut).2.2.1,rfl⟩⟩⟩
  simp only [exponent,h]
  rfl

-- connects: Panini.Certified.EndingChanges | Panini.Whole.YucName | member | Carry the actual replacement through ā plus a and retain its n inside the second member.
theorem member (x : Input) (h : 0 ∈ x.nasalAt) : right (exponent x) = "pāna" := by
  rw [expanded,if_pos h]
  have j : YucName.Joined ['p','A'] ['a','n','a'] ['p','A','n','a'] :=
    .inl ⟨⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩,rfl⟩
  rw [right,← (YucName.join_iff ..).mp j]
  rfl

/-! The same replacement supplies the effective kṛt for the case audit. -/

def patient (x : Input) : Slot := ⟨x.head,x.milk,.object⟩

def facts (x : Input) (b : List Char) : Dependent.Facts :=
  {g := ⟨{affix := .other,reversed := b.reverse,root := "pā"},
         ⟨patient x,x.marks⟩,x.others⟩}

def Live (x : Input) := Unexpressed ⟨patient x,x.marks⟩

def Rival (x : Input) :=
  ∃ s ∈ x.others, s.predicate = x.head ∧ Unexpressed ⟨s,x.marks⟩ ∧ s.role = .agent

theorem eligible (x : Input) (b : List Char) :
    Dependent.Genitive (facts x b) ↔ Live x ∧ ¬∃ t, b.reverse = 'u' :: t := by
  have e : Dependent.Eligible (facts x b) ↔ Live x := and_iff_left (.inr rfl)
  have p : Dependent.Priority (facts x b) := fun _ => rfl
  simp only [Dependent.Genitive,e,Dependent.Survives,p]
  simp [Dependent.Restored,
    Dependent.coarse,Dependent.Blocked,Dependent.Special,CaseOptions.Prohibited,
    CaseOptions.Varies,facts]

-- connects: Panini.Whole.Dependent | Panini.Whole.YuVuStem | premature | An audit on marker-free yu would suppress the genitive which survives on expanded ana.
theorem premature (x : Input) (h : 0 ∈ x.nasalAt) (l : Live x) :
    Dependent.gen (facts x (YuVuStem.residue .lyut)) .sg = false ∧
    Dependent.gen (facts x (exponent x)) .sg = true := by
  rw [← Bool.not_eq_true,Dependent.gen_iff,Dependent.gen_iff,eligible,eligible,
    (YuVuStem.citations .lyut).2.2.1,expanded,if_pos h]
  simp [l]

def relation (x : Input) (b : List Char) : CompoundLimits.Gen :=
  GovernedJoin.query (facts x b)
    {predicate := x.head,head := right b,referent := x.head,occurrence := 1} 0 "kṣīra"

def joined (x : Input) (b : List Char) :=
  let g := relation x b
  Dependent.gen (facts x b) .sg && (GenitiveJoin.plans g).contains (GenitiveJoin.joined g)

theorem bar_iff (x : Input) (b : List Char) :
    GenitiveJoin.Barred (relation x b) ↔ x.head = x.milk ∨ Rival x := by
  have opp : CaseOptions.Opposed (facts x b).g ↔ Rival x := by
    simp [CaseOptions.Opposed,facts,patient,Rival]
  have role : (relation x b).relation =
      if CaseOptions.opposed (facts x b).g then .objectWithBothRoles else .object := by
    simp [relation,GovernedJoin.query,GovernedJoin.role,GovernedJoin.restored,facts,patient]
  have shape : (relation x b).formation = .other := rfl
  have core : CompoundLimits.Restricted (relation x b) ↔ x.head = x.milk := by
    simp [CompoundLimits.Restricted,relation,GovernedJoin.query,GovernedJoin.form,facts,patient]
  by_cases h : Rival x <;>
    simp [GenitiveJoin.Barred,GenitiveJoin.Present,GenitiveJoin.Place,core,shape,role,
      GovernedJoin.opposed_iff,opp,h]

-- connects: Panini.Whole.GovernedJoin | Panini.Whole.GenitiveJoin | joined_iff | Case competition survives in the relation of the dependent to this head and blocks the general compound grant.
theorem joined_iff (x : Input) (h : 0 ∈ x.nasalAt) :
    joined x (exponent x) = true ↔ Live x ∧ x.head ≠ x.milk ∧ ¬Rival x := by
  have src : CompoundLimits.Source (relation x (exponent x)) :=
    (GovernedJoin.source ..).mpr Nat.zero_ne_one
  have free : ¬GenitiveJoin.Withheld (relation x (exponent x)) :=
    fun t => by cases t.1 <;> contradiction
  have gen : Dependent.gen (facts x (exponent x)) .sg = true ↔ Live x := by
    rw [Dependent.gen_iff,eligible,expanded,if_pos h]
    simp
  simp only [joined,Bool.and_eq_true,gen,List.contains_iff_mem,GenitiveJoin.join_iff,
    src,true_and,free,not_false_eq_true,or_true,and_true,bar_iff,not_or]

/-! The external relation uses two nominatives and must be residual.
The two occurrence IDs are fixed at 0 and 1 in both constructions. -/

def external (x : Input) (s : String) : FinalKap.Input :=
  {left := (⟨0,"kṣīra",some .nom⟩,x.milk),right := (⟨1,s,some .nom⟩,x.head),
   target := x.target,links := x.links,prior := x.prior}

def owners (x : Input) (s : String) :=
  FinalKap.valid (external x s) && x.links.contains (x.milk,x.target,.gen)

def Possession (x : Input) :=
  x.head = x.milk ∧ x.milk ≠ x.target ∧ (x.milk,x.target,.gen) ∈ x.links ∧
    Coordination.Residual x.prior [0,1]

theorem owners_iff (x : Input) (s : String) :
    owners x s = true ↔ Possession x := by
  rw [owners,Bool.and_eq_true,FinalKap.valid_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨_,a,ne,all,_⟩,_,prior⟩,link⟩
    have m : x.milk = a := (all (external x s).left (by simp [FinalKap.group])).2
    have t : x.head = a := (all (external x s).right (by simp [FinalKap.group])).2
    exact ⟨t.trans m.symm,m ▸ ne,link,prior⟩
  · rintro ⟨same,dist,link,prior⟩
    refine ⟨⟨⟨Nat.le_refl 2, x.milk,dist,?_,.intro .gen ⟨link,by decide⟩⟩,
      ?_,prior⟩,link⟩
    · simp [FinalKap.group,external,same]
    · change [0,1].Nodup
      decide

def clearNominative :=
  RootChanges.internalLuk ⟨.sup .first .sg,.pratipadika,.luk⟩

def clearGenitive (s : String) :=
  (Retention.choices ⟨"kṣīra",s,.sg,.other,.other,false⟩).contains none

theorem bare (s : String) : clearNominative = true ∧ clearGenitive s = true := by
  refine ⟨(RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩,?_⟩
  rw [clearGenitive,Retention.only_luk _ rfl (by
    intro t
    exact (by simp [WordJoins.Relation] : ¬ WordJoins.Relation .other) t.2.1)]
  rfl

def formation (x : Input) (r : Reading) :=
  let b := exponent x
  grant x r && (b == ['a','n','a']) && clearNominative &&
    match r with
    | .possessive => owners x (right b)
    | .action => joined x b && clearGenitive (right b)

def Source (x : Input) : Reading → Prop
  | .possessive => 0 ∈ x.nasalAt ∧ Beverage x ∧ Possession x
  | .action => 0 ∈ x.nasalAt ∧ Live x ∧ x.head ≠ x.milk ∧ ¬Rival x

-- connects: Panini.Whole.FinalKap | Panini.Certified.NominalUsage | formation_iff | A cited object can identify the same milk in both nominatives but needs a separate, residual external possessive relation.
-- connects: Panini.Whole.Retention | Panini.Whole.GovernedJoin | formation_iff | Only a surviving object genitive in a joined compound loses its own ending here.
theorem formation_iff (x : Input) (r : Reading) :
    formation x r = true ↔ Source x r := by
  have body : exponent x = ['a','n','a'] ↔ 0 ∈ x.nasalAt := by
    rw [expanded]
    split <;> simp_all
  by_cases h : 0 ∈ x.nasalAt
  · cases r <;>
      simp [formation,grant_iff,owners_iff,joined_iff x h,(bare "").1,(bare _).2,
        Source,body,h]
  · cases r <;> simp [formation,body,h,Source]

/-- Build the sound frame from the compound history. -/
structure Frame where
  reading : Reading
  regional : Bool
  second : String
  deriving DecidableEq

def build (x : Input) (r : Reading) : Frame :=
  ⟨r,x.peoples.contains x.target,right (exponent x)⟩

def segment (b : Bool) : Sound := if b then .«ṇ» else .n

open ClusterChanges (propose lit)

def span (b : Bool) :=
  propose (lit .r) [lit .a,lit .p,.plain .aa] (segment b)

def probe (f : Frame) (b : Bool) : ClusterChanges.Compound :=
  {w := span b,first := "kṣīra",second := f.second,
   place := if f.regional then .peopleOfCountry else .other,
   pana := if f.reading == .action then .drinking else .beverage}

def offered (f : Frame) (b : Bool) :=
  ClusterChanges.country (probe f b) || ClusterChanges.action (probe f b)

theorem offered_iff (r : Reading) (p b : Bool) :
    offered ⟨r,p,"pāna"⟩ b = true ↔ r = .action ∨ (p = true ∧ b = true) := by
  have path : ClusterChanges.Path (span b) :=
    (ClusterChanges.sound_iff _).mp (by cases b <;> decide)
  have change : ClusterChanges.Changes (span b) ↔ b = true := by
    cases b <;> simp [ClusterChanges.Changes,span,propose,segment,
      ClusterChanges.Unit.spell,lit]
  have either : ClusterChanges.EitherForm (span b) := by
    cases b
    · exact .inl rfl
    · exact .inr rfl
  rw [offered,Bool.or_eq_true,ClusterChanges.exactCountry.iff_spec,
    ClusterChanges.exactAction.iff_spec]
  cases r <;> cases p <;>
    simp [ClusterChanges.CountrySpec,ClusterChanges.ActionSpec,ClusterChanges.Members,
      probe,path,change,either]

/-- No grant on an ordinary, nonregional object preserves n by default.
A successful grant suppresses that fallback, even if it only licenses ṇ. -/
def nasals (f : Frame) :=
  let found := [false,true].filter (offered f)
  if found.isEmpty then [false] else found

theorem nasals_eq (r : Reading) (p : Bool) :
    nasals ⟨r,p,"pāna"⟩ =
      match r with
      | .action => [false,true]
      | .possessive => [p] := by
  cases r <;> cases p <;>
    simp [nasals,List.filter_cons,offered_iff]

def request (f : Frame) (b : Bool) : Nominal.Request :=
  let stem := "kṣīra" ++ (if b then f.second.dropRight 2 ++ "ṇa" else f.second)
  match f.reading with
  | .possessive => ⟨stem,.masc,.nom,3⟩
  | .action => ⟨stem,.neuter,.nom,1⟩

def render (f : Frame) :=
  (nasals f).flatMap fun b => (Nominal.grammar false).outputs (request f b)

def series : Reading → Bool → List String
  | .possessive, true => ["kṣīrapāṇāḥ"]
  | .possessive, false => ["kṣīrapānāḥ"]
  | .action, _ => ["kṣīrapānam","kṣīrapāṇam"]

-- connects: Panini.Certified.ClusterChanges | Panini.Whole.Nominal | rendered | The country exception and action option change the internal n of the compound carried into each nominative.
theorem rendered (r : Reading) (p : Bool) :
    render ⟨r,p,"pāna"⟩ = series r p := by
  rw [render,nasals_eq]
  cases r <;> cases p <;>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Nominal.agreement] <;> rfl

def classify (x : Input) :=
  if x.head == x.milk then Reading.possessive else .action

theorem classified {x : Input} {r : Reading} (h : Source x r) : classify x = r := by
  cases r with
  | possessive => simp [classify,h.2.2.1]
  | action => simp [classify,h.2.2.1]

def run (x : Input) : List (Reading × String) :=
  let r := classify x
  if formation x r then (render (build x r)).map (fun w => (r,w)) else []

def Ends (x : Input) : Reading → String → Prop
  | .possessive,w => (x.target ∈ x.peoples ∧ w = "kṣīrapāṇāḥ") ∨
                     (x.target ∉ x.peoples ∧ w = "kṣīrapānāḥ")
  | .action,w => w = "kṣīrapānam" ∨ w = "kṣīrapāṇam"

def Permits (x : Input) (r : Reading) (w : String) := Source x r ∧ Ends x r w

def Domain (x : Input) := Source x .possessive ∨ Source x .action

theorem transfer (x : Input) (r : Reading) (h : Source x r) :
    render (build x r) = series r (x.peoples.contains x.target) := by
  have n : 0 ∈ x.nasalAt := by cases r <;> exact h.1
  rw [build,member x n,rendered]

theorem realization (x : Input) (r : Reading) (w : String) :
    w ∈ series r (x.peoples.contains x.target) ↔ Ends x r w := by
  have places : x.peoples.contains x.target = true ↔ x.target ∈ x.peoples :=
    List.contains_iff_mem
  by_cases h : x.target ∈ x.peoples
  · rw [places.mpr h]
    cases r <;> simp [series,Ends,h]
  · rw [Bool.eq_false_iff.mpr (mt places.mp h)]
    cases r <;> simp [series,Ends,h]

-- connects: Panini.Whole.GovernedJoin | Panini.Certified.ClusterChanges | sound_complete | Only an unblocked object relation can introduce the optional pronunciation of the drinking event.
-- connects: Panini.Certified.NominalUsage | Panini.Certified.ClusterChanges | sound_complete | Identify the beverage by a separate usage witness before the external region forces retroflexion.
theorem sound_complete (x : Input) (r : Reading) (w : String) :
    (r,w) ∈ run x ↔ Permits x r w := by
  constructor
  · simp only [run]
    split
    · next a =>
      have h := (formation_iff _ _).mp a
      rw [transfer x _ h]
      intro t
      obtain ⟨v,k,e⟩ := List.mem_map.mp t
      cases e
      exact ⟨h,(realization ..).mp k⟩
    · simp
  · rintro ⟨s,e⟩
    simp only [run,classified s,if_pos ((formation_iff ..).mpr s),transfer x r s]
    exact List.mem_map.mpr ⟨w,(realization ..).mpr e,rfl⟩

theorem continues (x : Input) (r : Reading) (h : Source x r) : ∃ w, (r,w) ∈ run x := by
  have k : ∃ w, w ∈ series r (x.peoples.contains x.target) := by
    cases r <;> cases x.peoples.contains x.target <;> exact ⟨_,List.mem_cons_self⟩
  obtain ⟨w,m⟩ := k
  exact ⟨w,(sound_complete ..).mpr ⟨h,(realization ..).mp m⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ r w, Permits x r w := by
  constructor
  · rintro (h|h)
    · obtain ⟨w,m⟩ := continues x _ h
      exact ⟨_,w,(sound_complete ..).mp m⟩
    · obtain ⟨w,m⟩ := continues x _ h
      exact ⟨_,w,(sound_complete ..).mp m⟩
  · rintro ⟨r,_,h,_⟩
    cases r
    · exact .inl h
    · exact .inr h

def grammar : Pass Input Reading String := ⟨Domain,Permits,run,sound_complete,progress⟩

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ r, Source x r ∧ Ends x r w := grammar.realizes x w

theorem bound (x : Input) : (run x).length ≤ 2 := by
  simp only [run]
  split
  · next a =>
    rw [List.length_map,transfer x _ ((formation_iff ..).mp a)]
    cases classify x <;> cases x.peoples.contains x.target <;> decide
  · decide

theorem priority (x : Input) (h : Rival x) (w : String) : (.action,w) ∉ run x := by
  rw [sound_complete]
  exact fun p => p.1.2.2.2 h

def testimony : NominalUsage.Citation :=
  {key := ⟨"pā",[],{},.neut,true,false,false,"pīyate"⟩,word := "pāana",
   head := 1,links := [(.object,1),(.agent,2)]}

def usinara : Input :=
  {milk := 1,head := 1,target := 2,links := [(1,2,.gen)],
   peoples := [2],citations := [testimony]}

def drinking : Input := {milk := 1,head := 5}

/-- The first two pāṇa words are restored to pause from continuous citation. -/
theorem cited :
    grammar.outputs usinara = ["kṣīrapāṇāḥ"] ∧
    grammar.outputs drinking = ["kṣīrapānam","kṣīrapāṇam"] := by decide

theorem controls :
    grammar.outputs {usinara with peoples := [7]} = ["kṣīrapānāḥ"] ∧
    grammar.outputs {usinara with citations := [{testimony with head := 2}]} = [] ∧
    grammar.outputs {usinara with prior := [(.tatpurusa,[0,1])]} = [] ∧
    grammar.outputs {drinking with others := [⟨5,3,.agent⟩]} = [] ∧
    grammar.outputs {drinking with others := [⟨6,3,.agent⟩]} =
      ["kṣīrapānam","kṣīrapāṇam"] ∧
    grammar.outputs {drinking with nasalAt := []} = [] := by decide

end Panini.Whole.RetroCountry
