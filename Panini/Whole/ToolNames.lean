import Panini.Certified.NominalUsage
import Panini.Certified.ActionNames
import Panini.Whole.QuestionName
import Panini.Whole.YuVuStem

/-!
# When a general suffix is blocked, does its rival survive?

Compare the usage-supported ā-kṛ locus, the six names of 3.3.122,
ud-añc and ā-khan. Their masculine short-a stems feed the same paradigm.
For ud-añc we test both bans. Restoring gha in place of the vetoed
ghañ would give the same spelling, also ruled out in the water context.
The ordinary lyuṭ route must therefore be tested on the instrument or
locus itself. The examples in 123 have a further specifying member
(water or oil). We return just the right member. With khan, by contrast,
the audible a after deleting markers can represent two different lengths
of the preceding stem vowel. Four supplementary suffixes remain.

Use the six lexical identifications in ActionNames, and the Nyāsa
supplements adopted in InstrumentNames. Compare the examples under
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.118.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.122.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.123.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.125.htm

Assume the supplied lexical identities, transitive readings for ā-kṛ
and ud-añc, no Vedic use and ordinary masculine inflection. The 118
route requests evidence for the specific locus ākara and does not
generalize the distribution from one citation. The two surface contacts
for ud-añc and the supplementary stem spellings are supplied. No outer
compound formation, pitch, additional lexical prescriptions or external
sandhi. A failed test excludes only these readings.
-/

namespace Panini.Whole.ToolNames
open Batch Certified InstrumentNames
open CompoundGender (check check_iff)

structure Input where
  f : Frame
  evidence : NominalUsage.Evidence := ⟨"place of origin","ākar",[]⟩
  nasal : List Nat := [0]

def matter (x : Input) (pre : ActionRelations.Left) : ActionRelations.Input :=
  { key := x.f.site.root, sounds := x.f.site.root, left.chain := [pre],
    gender := match x.f.gender with
      | .masculine => .masc | .feminine => .fem | .neuter => .neut
    name := x.f.naming, transitive := true
    sense := match x.f.site.role with
      | .instrument => .means | .locus => .locus | _ => .other }

def ask (x : Input) (p : ActionRelations.Left) (s : ActionRelations.Suffix) :
    ActionRelations.Query :=
  let m := matter x p
  ⟨m,m.left,m.sounds,ActionRelations.add s⟩

def mine (x : Input) :=
  x.f.site == ⟨"ā","kṛ",.locus⟩ && x.evidence.radical == "ākar" &&
  NominalUsage.issue NominalUsage.masculine .gha ⟨ask x .aa .gha,x.evidence⟩

def Mine (x : Input) :=
  x.f.site = ⟨"ā","kṛ",.locus⟩ ∧ x.evidence.radical = "ākar" ∧
  x.f.gender = .masculine ∧ x.f.naming = true ∧ NominalUsage.Cited x.evidence (matter x .aa) "a"

theorem mine_iff (x : Input) : mine x = true ↔ Mine x := by
  simp only [mine,Bool.and_eq_true,beq_iff_eq,NominalUsage.exactMasculine.iff_spec,
    NominalUsage.MasculineReading,ask,ActionRelations.Gives,ActionRelations.Result,
    ActionRelations.add, Mine,and_assoc]
  by_cases h : x.f.site = ⟨"ā","kṛ",.locus⟩
  · cases g : x.f.gender <;> simp [matter,h,g]
  · simp [h]

def lift (x : Input) : Prop :=
  IL x.f ∧ x.f.naming = true ∧ x.f.site.left = "ud" ∧ x.f.site.root = "añc"

def ordinary (x : Input) := check consonant ⟨x.f,.ghan⟩

theorem ordinary_lift {x : Input} (h : lift x) : ordinary x = true := by
  rw [ordinary,exactConsonant.iff_spec]
  exact ⟨h.1,h.2.1,(hal_correct _).mp (by simp only [B054.Site.hal,h.2.2.2]; decide),rfl⟩

def veto (x : Input) (a : B054.Affix) := check liftLiquid ⟨x.f,.preclude a⟩

def dry (x : Input) :=
  ordinary x && check liftLiquid ⟨x.f,.stipulate "udaṅka" .ghan⟩

theorem dry_iff (x : Input) : dry x = true ↔ lift x ∧ x.f.topic ≠ .water := by
  simp only [dry,Bool.and_eq_true,exactWater.iff_spec,WaterExclusion]
  simp only [reduceCtorEq,or_self,and_false,false_or,and_true]
  exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.2.2.2⟩,
    fun ⟨l,k⟩ => ⟨ordinary_lift l,l.1,l.2.1,l.2.2.1,l.2.2.2,k⟩⟩

def yu (x : Input) : EndingChanges.Glide :=
  ⟨.afterRoot,YuVuStem.residue .lyut,x.nasal,['a','n','a']⟩

def wet (x : Input) :=
  ordinary x && veto x .ghan && veto x .gha &&
  ActionRelations.applyOne ActionRelations.instrumentOrLocusTest .lyut .ordinary
    (ask x .ud .lyut) && EndingChanges.glideRun (yu x)

theorem both (x : Input) :
    (veto x .ghan = true ∧ veto x .gha = true) ↔ lift x ∧ x.f.topic = .water := by
  simp [veto,exactWater.iff_spec,WaterExclusion,lift,and_assoc]

theorem wet_iff (x : Input) :
    wet x = true ↔ lift x ∧ x.f.topic = .water ∧ 0 ∈ x.nasal := by
  have h : EndingChanges.YuVu (yu x) ↔ 0 ∈ x.nasal := by
    simp [EndingChanges.YuVu,yu,(YuVuStem.citations _).2.2.1]
  simp only [wet,Bool.and_eq_true,ActionRelations.exactInstrumentOrLocus.iff_spec,
    EndingChanges.exactYuVu.iff_spec,h]
  constructor
  · rintro ⟨⟨⟨⟨_,p⟩,q⟩,_⟩,k⟩
    obtain ⟨a,b⟩ := (both x).mp ⟨p,q⟩
    exact ⟨a,b,k⟩
  · rintro ⟨a,b,k⟩
    obtain ⟨p,q⟩ := (both x).mpr ⟨a,b⟩
    refine ⟨⟨⟨⟨ordinary_lift a,p⟩,q⟩,?_,rfl,rfl,rfl⟩,k⟩
    rcases a.1.2 with r|r <;> simp [ask,matter,r]


inductive Ending where
  | gha | ghan | da | dara | ika | ikavaka
  deriving DecidableEq

def label : Ending → String
  | .gha => "gha" | .ghan => "ghañ" | .da => "ḍa"
  | .dara => "ḍara" | .ika => "ika" | .ikavaka => "ikavaka"

def dug (x : Input) (e : Ending) :=
  x.f.site.left == "ā" && check dig ⟨x.f,label e⟩

def excavation (x : Input) :=
  IL x.f ∧ x.f.naming = true ∧ x.f.site.left = "ā" ∧ x.f.site.root = "khan"

theorem dug_iff (x : Input) (e : Ending) : dug x e = true ↔ excavation x := by
  have all : label e = "gha" ∨ label e = "ghañ" ∨ label e = "ḍa" ∨
      label e = "ḍara" ∨ label e = "ika" ∨ label e = "ikavaka" := by cases e <;> decide
  simp only [dug,Bool.and_eq_true,beq_iff_eq,exactDig.iff_spec,Dig,all,and_true,excavation]
  exact ⟨fun ⟨p,i,n,r⟩ => ⟨i,n,p,r⟩,fun ⟨i,n,p,r⟩ => ⟨p,i,n,r⟩⟩

def digGrade (x : Input) (a : B054.Affix) :=
  let stem := if VerbAlternation.penultRun (QuestionName.trial x.f.site a)
    then "khān" else x.f.site.root
  x.f.site.left ++ stem ++ QuestionName.heard a

theorem grade {x : Input} (h : excavation x) (a : B054.Affix)
    (k : a = .gha ∨ a = .ghan) :
    digGrade x a = if a = .ghan then "ākhāna" else "ākhana" := by
  have yes : VerbAlternation.penultRun (QuestionName.trial x.f.site a) = true ↔
      a = .ghan := by
    have v : (QuestionName.phones x.f.site).dropLast.getLast?.getD '?' = 'a' := by
      rw [QuestionName.phones,h.2.2.2]
      rfl
    rw [VerbAlternation.exactPenult.iff_spec]
    simp [VerbAlternation.Penult,QuestionName.trial,v,(QuestionName.markers a k).2.2]
  simp only [digGrade,yes,h.2.2.1,h.2.2.2,(QuestionName.markers a k).2.1]
  split <;> rfl

def spelling (x : Input) : Ending → String
  | .gha => digGrade x .gha | .ghan => digGrade x .ghan
  | .da => "ākha" | .dara => "ākhara" | .ika => "ākhanika" | .ikavaka => "ākhanikavaka"

def drawn : Ending → String
  | .gha => "ākhana" | .ghan => "ākhāna"
  | .da => "ākha" | .dara => "ākhara" | .ika => "ākhanika" | .ikavaka => "ākhanikavaka"

theorem realization {x : Input} (h : excavation x) (e : Ending) :
    spelling x e = drawn e := by
  cases e
  · exact grade h .gha (.inl rfl)
  · exact grade h .ghan (.inr rfl)
  all_goals rfl

def endings : List Ending := [.gha,.ghan,.da,.dara,.ika,.ikavaka]

def digs (x : Input) :=
  (endings.filter (dug x)).map (fun e => (e,spelling x e))

theorem six (x : Input) :
    digs x = if x.f.site.left == "ā" && il x.f && x.f.naming && x.f.site.root == "khan"
      then endings.map (fun e => (e,drawn e)) else [] := by
  by_cases a : excavation x
  · have g (e : Ending) : dug x e = true := (dug_iff ..).mpr a
    simp [digs,endings,g,realization a,a.2.2.1,a.2.2.2,a.2.1,(il_iff _).mpr a.1]
  · have g (e : Ending) : dug x e = false := Bool.eq_false_iff.mpr (mt (dug_iff ..).mp a)
    have no : (x.f.site.left == "ā" && il x.f && x.f.naming && x.f.site.root == "khan") = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [Bool.and_eq_true,beq_iff_eq,il_iff] at h
      exact a ⟨h.1.1.2,h.1.2,h.1.1.1,h.2⟩
    rw [no]
    simp [digs,endings,g]


inductive Source where
  | evidence | list | lift | fallback | digging (e : Ending)
  deriving DecidableEq

def stems (x : Input) : List (Source × String) :=
  (if mine x then [(.evidence,x.evidence.radical ++ QuestionName.heard .gha)] else []) ++
  ((prescribed ActionNames.chapters .ghan x.f).map (fun p => (.list,p.2))) ++
  (if dry x then [(.lift,"udaṅka")] else []) ++
  (if wet x then [(.fallback,"udañc" ++ String.mk (YuVuStem.replacement .lyut))] else []) ++
  (digs x).map (fun e => (.digging e.1,e.2))

def Stated (x : Input) (s : String) : Source → Prop
  | .evidence => Mine x ∧ s = "ākara"
  | .list => ActionNames.Six ⟨x.f,.ghan,s⟩
  | .lift => lift x ∧ x.f.topic ≠ .water ∧ s = "udaṅka"
  | .fallback => lift x ∧ x.f.topic = .water ∧ 0 ∈ x.nasal ∧ s = "udañcana"
  | .digging e => excavation x ∧ s = drawn e

theorem chapter_iff (x : Input) (s : String) :
    (∃ a, (a,s) ∈ prescribed ActionNames.chapters .ghan x.f) ↔
      ActionNames.Six ⟨x.f,.ghan,s⟩ := by
  rw [← ActionNames.exactSix.iff_spec,check_iff]
  constructor
  · rintro ⟨a,h⟩
    have ha : a = .ghan := ((prescribed_iff ActionNames.chapters .ghan ⟨x.f,a,s⟩).mp
      ((check_iff ..).mpr h)).2.2.1
    exact ha ▸ h
  · exact fun h => ⟨_,h⟩

theorem digs_iff (x : Input) (e : Ending) (s : String) :
    (e,s) ∈ digs x ↔ excavation x ∧ s = drawn e := by
  simp only [digs,List.mem_map,List.mem_filter,Prod.mk.injEq,dug_iff]
  constructor
  · rintro ⟨e,⟨_,h⟩,rfl,rfl⟩
    exact ⟨h,realization h _⟩
  · rintro ⟨h,rfl⟩
    exact ⟨e,⟨by cases e <;> decide,h⟩,rfl,realization h _⟩

theorem evidence_iff (x : Input) (s : String) :
    (Mine x ∧ s = x.evidence.radical ++ QuestionName.heard .gha) ↔
    (Mine x ∧ s = "ākara") := by
  by_cases h : Mine x
  · rw [h.2.1]
    rfl
  · simp [h]

-- connects: Panini.Certified.NominalUsage | Panini.Certified.InstrumentNames | stems_iff | Compare usage, lexical exceptions, the two water bans and the surviving excavation affixes before declension.
theorem stems_iff (x : Input) (r : Source) (s : String) :
    (r,s) ∈ stems x ↔ Stated x s r := by
  have rep : "udañc" ++ String.mk (YuVuStem.replacement .lyut) = "udañcana" := rfl
  cases r <;>
    simp [stems,List.mem_ite_nil_right,List.mem_map,Prod.exists,Stated,rep,
      mine_iff,chapter_iff,dry_iff,wet_iff,digs_iff,and_assoc,evidence_iff]
  exact fun _ => eq_comm

def request (s : String) (c : B063.Case) (k : Nat) : Nominal.Request := ⟨s,.masc,c,k⟩

def words (x : Input) (c : B063.Case) (k : Nat) :=
  (stems x).flatMap fun p =>
    ((Nominal.grammar false).outputs (request p.2 c k)).map fun w => (p.1,w)

-- connects: Panini.Certified.ActionNames | Panini.Whole.Nominal | sound_complete | The same proposed source survives precisely with a matching case and number in its own stem's inverse paradigm.
theorem sound_complete (x : Input) (c : B063.Case) (k : Nat) (r : Source) (w : String) :
    (r,w) ∈ words x c k ↔ ∃ s, Stated x s r ∧ ∃ n, Nominal.Numbered k n ∧
      (c,n) ∈ Grammar.Paradigm.analyze s .masc w := by
  simp only [words,List.mem_flatMap,Prod.exists,List.mem_map,Prod.mk.injEq,
    stems_iff,(fun (q : Nominal.Request) (v : String) => (Nominal.words false q v).trans (Nominal.inverse q v)),request]
  constructor
  · rintro ⟨_,s,a,_,h,rfl,rfl⟩
    exact ⟨s,a,h⟩
  · rintro ⟨s,a,h⟩
    exact ⟨_,s,a,w,h,rfl,rfl⟩


theorem available {x : Input} {s : String} {r : Source} (h : Stated x s r) :
    ∃ b, Nominal.BaseOf s b := by
  suffices q : (Integration.Retroflex.base? s).isSome = true by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp q
    exact ⟨_,(Nominal.parse_iff _ _).mp hb⟩
  cases r with
  | evidence => rw [h.2]; decide
  | lift => rw [h.2.2]; decide
  | fallback => rw [h.2.2.2]; decide
  | digging e => rw [h.2]; cases e <;> decide
  | list =>
    have a := (prescribed_iff ActionNames.chapters .ghan ⟨x.f,.ghan,s⟩).mp
      ((ActionNames.exactSix.iff_spec _).mpr h)
    obtain ⟨i,hi,_,he⟩ := a.2.2.2
    change s = i.stem at he
    rw [he]
    have ok : ∀ k ∈ ActionNames.chapters,
        (Integration.Retroflex.base? k.stem).isSome = true := by
      simp [ActionNames.chapters]
      decide
    exact ok i hi

theorem progress (x : Input) (c : B063.Case) (k : Nat) (r : Source) :
    (∃ w, (r,w) ∈ words x c k) ↔ (∃ s, Stated x s r) ∧ 0 < k := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨s,a,n,t,_⟩ := (sound_complete ..).mp h
    exact ⟨⟨s,a⟩,by cases n <;> simp [Nominal.Numbered] at t <;> omega⟩
  · rintro ⟨⟨s,a⟩,k'⟩
    let y := request s c k
    have d : Nominal.Domain y := ⟨available a,k'⟩
    obtain ⟨h,w,q⟩ := ((Nominal.grammar false).progress y).mp d
    exact ⟨w,(sound_complete ..).mpr ⟨s,a,(Nominal.inverse y w).mp ⟨h,q⟩⟩⟩

theorem vessel {x : Input} (h : lift x) (c : B063.Case) {k : Nat} (pos : 0 < k) :
    ((∃ w, (Source.lift,w) ∈ words x c k) ↔ x.f.topic ≠ .water) ∧
    ((∃ w, (Source.fallback,w) ∈ words x c k) ↔ x.f.topic = .water ∧ 0 ∈ x.nasal) := by
  simp [progress,Stated,h,pos]

def oil : Input := {f := exampleFrame "ud" "añc" .instrument .oil}
def water : Input := {f := exampleFrame "ud" "añc" .instrument .water}
def pit : Input := {f := exampleFrame "ā" "khan" .locus}

def resource : Input :=
  let x : Input := {f := exampleFrame "ā" "kṛ" .locus}
  let c : NominalUsage.Citation :=
    {key := NominalUsage.keyFor (matter x .aa) x.evidence,
     word := "ākara",head := 3,links := [(.locus,3)]}
  {x with evidence.readings := [c]}

theorem examples :
    words resource .nom 1 = [(.evidence,"ākaraḥ")] ∧
    words {resource with evidence.readings := []} .nom 1 = [] ∧
    words {f := exampleFrame "ni" "iṇ" .instrument} .nom 1 = [(.list,"nyāyaḥ")] ∧
    words {f := exampleFrame "ni" "iṇ" .locus} .nom 1 = [] ∧
    words oil .nom 1 = [(.lift,"udaṅkaḥ")] ∧
    words water .nom 1 = [(.fallback,"udañcanaḥ")] ∧
    words {water with nasal := [1]} .nom 1 = [] := by decide +kernel

theorem contrasts :
    (words pit .nom 1).map Prod.snd =
      ["ākhanaḥ","ākhānaḥ","ākhaḥ","ākharaḥ","ākhanikaḥ","ākhanikavakaḥ"] ∧
    (words pit .abl 1).length = 12 ∧ words {pit with f.naming := false} .nom 1 = [] := by
  decide +kernel

end Panini.Whole.ToolNames
