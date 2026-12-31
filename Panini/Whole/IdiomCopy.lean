import Panini.Whole.EchoPair
import Panini.Whole.Nominal
import Panini.Certified.WordIdentity
import Panini.Certified.RootChanges
import Panini.Certified.Consonants
import Panini.Certified.Sibilants
import Panini.Batch.B182

/-!
# A fixed repetition with an external, independently tracked case ending

Kāśikā and Nyāsa on 8.1.11, 14, 15, and Bālamanoramā on 14–15.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.14.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.15.htm

Take the unsplit rule 15. The input identifies the lexical entry, meaning
and occasion, including the distinction between a spoken and inferred
limit. Supply a pitch track on two raw vowel positions (yathā or dvi + au
before contact). No lexical accent inference. The transfer from 11 includes
puṃvadbhāva, vacuous for these non-feminine inputs, and final high pitch,
which overrides the provisional lowering at 3. There is no internal sup on
bare yathā. Its doubled stem receives neuter shortening at its right edge.
For dvi both internal au's disappear before substitution and reinflection.
Choose the homorganic spelling in m + d, the citation convention of
Certified.Repetition. See 8.3.23 and 8.4.58–59 at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm

The outer request is morphological. We study the two direct singular
cells with the fixed citation shape, without deciding which syntax assigns
the case. The count is grammatical, independent of how many entities
participate. Other uses, obliques, split-rule extensions, the compound
name, external sandhi and alternative nasal orthography are outside scope.
-/

namespace Panini.Whole.IdiomCopy

open Batch Certified
open B183 (Contour)
open Repetition (Form Work Own PairSense Occasion Gender)

inductive Reading where
  | own (useAs : Own)
  | two (meaning : PairSense) (occasion : Occasion)
  deriving DecidableEq

structure Request where
  word : String
  sense : Reading
  tones : Contour
  gender : Gender
  cas : B063.Case
  count : Nat

def Denotes (w : String) : Reading → Prop
  | .own u => w = "yathā" ∧ (u = .nature ∨ u = .belonging)
  | .two m o => w = "dvi" ∧ (m = .secret ∨ (m = .pairing ∧
      (o = .statedLimit ∨ o = .division ∨ o = .sacrificialVessels ∨ o = .knownByAssociation)))

def Eligible (x : Request) :=
  Denotes x.word x.sense ∧ x.tones.length = 2 ∧ x.gender = .neuter ∧
    (x.cas = .nom ∨ x.cas = .acc) ∧ x.count = 1

def selects (w : String) : Reading → Bool
  | .own u => w == "yathā" && u != .other
  | .two m o => w == "dvi" && (m == .secret || (m == .pairing &&
      [Occasion.statedLimit,.division,.sacrificialVessels,.knownByAssociation].contains o))

def admits (x : Request) :=
  selects x.word x.sense && x.tones.length == 2 && x.gender == .neuter &&
    [B063.Case.nom,.acc].contains x.cas && x.count == 1

theorem selected (w : String) (r : Reading) : selects w r = true ↔ Denotes w r := by
  cases r with
  | own u => cases u <;> simp [selects,Denotes]
  | two m o => simp [selects,Denotes]

theorem admitted (x : Request) : admits x = true ↔ Eligible x := by
  simp [admits,Eligible,selected,and_assoc]

def source (x : Request) : Echo.Source :=
  match x.sense with
  | .own _ => ⟨14,{key := x.word,tones := x.tones},[]⟩
  | .two _ _ => ⟨15,{key := x.word,ending := [B063.sup .nom .du],tones := x.tones},[]⟩

theorem copies (x : Request) (p : Echo.Pair) :
    Echo.Copies (source x) (source x).first p ↔ p = Echo.pair (source x).first := by
  rw [Echo.presentation]
  cases e : x.sense <;> simp [source,e,Echo.scope]

theorem generated (x : Request) : Echo.generate (source x) =
    [((source x).first,Echo.pair (source x).first)] := by
  have h := (Echo.accepted ..).mpr ((copies x _).mpr rfl)
  have v : (source x).variants = [] := by cases e : x.sense <;> simp [source,e]
  unfold Echo.generate
  simp [v,h]

/-- The fixed slot is the final ā of yathā-yathā. The history before
this vowel includes the unshortened ā of the first member. -/
def beforeLast : List WordIdentity.Segment :=
  [⟨.y,1⟩,⟨.a,2⟩,⟨.th,1⟩,⟨.a,4⟩,⟨.y,1⟩,⟨.a,2⟩,⟨.th,1⟩]

def shortening : WordIdentity.EditQuery :=
  ⟨{stage := .stem,gender := .neuter,front := beforeLast,last := ⟨.a,4⟩},
    .short (beforeLast ++ [⟨.a,2⟩])⟩

def shortenOK := WordIdentity.shortenWhen (·.gender == .neuter) shortening

theorem short_ok : shortenOK = true := by
  apply (WordIdentity.exactNeuter.iff_spec shortening).mpr
  exact ⟨rfl,rfl,.a,.inl ⟨List.mem_cons_self,rfl⟩,rfl⟩

/-- Internal au is a whole affix. If it is not removed, it remains
present in the material entering substitution. -/
def strip (f : Form) (tasks : List Work) :=
  if tasks.contains .firstSupLoss && f.ending == [B063.sup .nom .du] &&
      RootChanges.internalLuk ⟨.sup .first .du,.pratipadika,.luk⟩
  then f.key else f.key ++ String.join f.ending

def dentalOK :=
  Sibilants.finalM (Sibilants.propose (Sibilants.lit .m) (Sibilants.lit .d) .anusvara) &&
    Consonants.nasalRun ⟨.anusvara,.d,true,true,.bare .n⟩

theorem dental_ok : dentalOK = true := by
  rw [dentalOK,Bool.and_eq_true,Sibilants.exactFinalM.iff_spec,Consonants.exactAnusvara.iff_spec]
  constructor
  · refine ⟨rfl,rfl,rfl,?_,rfl⟩
    exact ⟨.d,rfl,by decide⟩
  · refine ⟨rfl,rfl,.bare .n,?_,.inl rfl⟩
    exact .inr (.inr (.inr (.inl ⟨by decide,rfl⟩)))

def join (a b : String) :=
  if a.toList.getLast? == some 'm' && b.toList.head? == some 'd' && dentalOK then
    a.dropRight 1 ++ "n" ++ b
  else a ++ b

structure Trace where
  pair : Echo.Pair
  tasks : List Work
  left : String
  right : String
  deriving DecidableEq

def adjust (r : Reading) (p : Echo.Pair) (tasks : List Work) (a b : Form) : Trace :=
  let u := strip a tasks
  let v := strip b tasks
  match r with
  | .own _ => ⟨p,tasks,u,if shortenOK then v.dropRight 1 ++ "a" else v⟩
  | .two _ _ => ⟨p,tasks,u.dropRight 1 ++ "am",v.dropRight 1 ++ "a"⟩

/-- Feed the two actual marked occurrences into 8.1.11. The case
and count requested on the whole enter Nominal only after adjustment. -/
def next (x : Request) (p : Echo.Pair) : List (Trace × Nominal.Request) :=
  match p.occurrences with
  | [a,b] =>
    let tasks := Repetition.asKarmadharaya
    if Repetition.later ⟨⟨8,1,(source x).number⟩,.whole,a.expression,b.expression,tasks⟩ then
      let t := adjust x.sense p tasks a.expression b.expression
      [(t,⟨join t.left t.right,.neuter,x.cas,x.count⟩)]
    else []
  | _ => []

def prepare (x : Request) :=
  if admits x then (Echo.generate (source x)).flatMap (fun z => next x z.2)
  else []

/-! ## Independent intermediate evidence -/

def limbs : Reading → String × String
  | .own _ => ("yathā","yatha")
  | .two _ _ => ("dvam","dva")

def base : Reading → String
  | .own _ => "yathāyatha"
  | .two _ _ => "dvandva"

def AtStem (x : Request) (t : Trace) (n : Nominal.Request) :=
  Eligible x ∧ Echo.Copies (source x) (source x).first t.pair ∧
    t.tasks = [.firstSupLoss,.karmadharayaMasculine,.finalHigh] ∧
    (t.left,t.right) = limbs x.sense ∧ n = ⟨base x.sense,.neuter,x.cas,1⟩

def expected (x : Request) : Trace :=
  ⟨Echo.pair (source x).first,Repetition.asKarmadharaya,(limbs x.sense).1,(limbs x.sense).2⟩

def outer (x : Request) : Nominal.Request := ⟨base x.sense,.neuter,x.cas,1⟩

theorem canonical (x : Request) (t : Trace) (n : Nominal.Request) :
    AtStem x t n ↔ Eligible x ∧ t = expected x ∧ n = outer x := by
  cases t
  simp [AtStem,copies,expected,outer,Repetition.asKarmadharaya,Prod.ext_iff,and_assoc]

theorem transferred (x : Request) :
    Repetition.later ⟨⟨8,1,(source x).number⟩,.whole,(source x).first,(source x).first,
      Repetition.asKarmadharaya⟩ = true := by
  rw [Repetition.exactLater.iff_spec]
  refine ⟨⟨rfl,_,rfl,rfl⟩,rfl,rfl,?_,rfl⟩
  cases e : x.sense <;> simp [source,e]

theorem adjusted (x : Request) (p : Echo.Pair) (h : Denotes x.word x.sense) :
    adjust x.sense p Repetition.asKarmadharaya (source x).first (source x).first =
      ⟨p,Repetition.asKarmadharaya,(limbs x.sense).1,(limbs x.sense).2⟩ := by
  rcases x with ⟨w,r,ts,g,c,k⟩
  cases r <;> obtain rfl := h.1 <;> simp only [adjust,source,limbs,short_ok,if_true]
  all_goals rfl

theorem contact (r : Reading) : join (limbs r).1 (limbs r).2 = base r := by
  cases r <;> simp only [limbs,base,join,dental_ok] <;> decide +kernel

theorem prepare_ok (x : Request) (h : Eligible x) :
    prepare x = [(expected x,outer x)] := by
  rw [prepare,if_pos ((admitted x).mpr h),generated]
  simp only [List.flatMap_singleton,next,Echo.pair,transferred,if_true,adjusted x _ h.1,
    contact,h.2.2.2.2,outer,expected]

theorem prepare_iff (x : Request) (t : Trace) (n : Nominal.Request) :
    (t,n) ∈ prepare x ↔ AtStem x t n := by
  rw [canonical]
  by_cases h : Eligible x
  · simp [prepare_ok x h,h]
  · simp [prepare,admitted,h]

def repetition : Pass Request Trace Nominal.Request where
  accepts := Eligible
  allows := AtStem
  run := prepare
  checked := prepare_iff
  progress _ :=
    ⟨fun h => ⟨_,_,(canonical ..).mpr ⟨h,rfl,rfl⟩⟩,
     fun ⟨_,_,h⟩ => h.1⟩

theorem feeds (s : Bool) : repetition.Feeds (Nominal.grammar s) := by
  intro x t n h
  change AtStem x t n at h
  rw [h.2.2.2.2]
  change Nominal.Domain _
  refine ⟨?_,Nat.zero_lt_one⟩
  cases x.sense with
  | own _ => exact ⟨"yathāyath",(Nominal.parse_iff "yathāyatha" "yathāyath").mp (by decide +kernel)⟩
  | two _ _ => exact ⟨"dvandv",(Nominal.parse_iff "dvandva" "dvandv").mp (by decide +kernel)⟩

def combined (s : Bool) := repetition.chain (Nominal.grammar s) (feeds s)

abbrev Path := Trace × Nominal.Request × Nominal.History

/-- Count vowel slots in the actual spelling after attachment. In the
two direct singular cells the final stem vowel and am share one slot. -/
def accent (w : String) : Contour :=
  match B182.slots w.toList with
  | 0 => []
  | n+1 => List.replicate n .anudatta ++ [.udatta]

abbrev Spoken := String × Contour

def say (w : String) : Spoken := (w,accent w)

def run (s : Bool) (x : Request) :=
  ((combined s).run x).map fun z => (z.1,say z.2)

def Licenses (x : Request) (h : Path) (y : Spoken) :=
  AtStem x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 y.1 ∧ y.2 = accent y.1

theorem sound_complete (s : Bool) (x : Request) (h : Path) (y : Spoken) :
    (h,y) ∈ run s x ↔ Licenses x h y := by
  rcases y with ⟨w,ts⟩
  have eq (p : Path) (v : String) :
      (p,v) ∈ (combined s).run x ↔ AtStem x p.1 p.2.1 ∧ Nominal.Licenses p.2.1 p.2.2 v :=
    (combined s).checked x p v
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨p,v⟩,m,e⟩
    change (p,v,accent v) = (h,w,ts) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨((eq ..).mp m).1,((eq ..).mp m).2,rfl⟩
  · rintro ⟨t,m,a⟩
    change ts = accent w at a
    exact ⟨(h,w),(eq ..).mpr ⟨t,m⟩,by rw [a]; rfl⟩

/-! ## Observations independent of internal histories

Spelling and contour are specified directly. In particular, no fixed
citation from the repetition certificates was used to compute a word.
-/

def citation : Reading → Spoken
  | .own _ => ("yathāyatham",[.anudatta,.anudatta,.anudatta,.udatta])
  | .two _ _ => ("dvandvam",[.anudatta,.udatta])

theorem direct (s : Bool) (r : Reading) (c : B063.Case) (a : c = .nom ∨ c = .acc) :
    ((Nominal.grammar s).outputs ⟨base r,.neuter,c,1⟩).map say = [citation r] := by
  rw [Nominal.agreement]
  rcases a with rfl | rfl <;> cases r <;> simp only [base,citation] <;> decide +kernel

theorem outputs (s : Bool) (x : Request) :
    (run s x).map Prod.snd = if admits x then [citation x.sense] else [] := by
  change (List.map Prod.snd (List.map _ ((combined s).run x))) = _
  rw [List.map_map]
  have e : (Prod.snd ∘ (fun z : Path × String => (z.1,say z.2))) =
      say ∘ Prod.snd := rfl
  rw [e,← List.map_map]
  change ((combined s).outputs x).map say = _
  rw [combined,Pass.outputs_chain]
  change ((List.map Prod.snd (prepare x)).flatMap _).map say = _
  split
  · rename_i h
    have k := (admitted _).mp h
    rw [prepare_ok x k]
    simpa only [List.map_cons,List.map_nil,List.flatMap_singleton,outer] using
      direct s x.sense x.cas k.2.2.2.1
  · rename_i h
    simp [prepare,h]

theorem language (s : Bool) (x : Request) (y : Spoken) :
    (∃ h, (h,y) ∈ run s x) ↔ Eligible x ∧ y = citation x.sense := by
  have p : (∃ h, (h,y) ∈ run s x) ↔ y ∈ (run s x).map Prod.snd := by
    constructor
    · exact fun ⟨h,m⟩ => List.mem_map.mpr ⟨(h,y),m,rfl⟩
    · intro m
      obtain ⟨⟨h,v⟩,a,e⟩ := List.mem_map.mp m
      change v = y at e
      exact ⟨h,e ▸ a⟩
  rw [p,outputs,← admitted]
  split <;> simp_all

/-- Two copied occurrences, one outer inflection, at most one history.
Every function is total. All traversals are finite list maps, filters,
flatMaps or structural scans of the input strings and tracks. -/
theorem bound (s : Bool) (x : Request) :
    (run s x).length = if admits x then 1 else 0 := by
  rw [← List.length_map (f := Prod.snd),outputs]
  split <;> rfl

def idioms : Pass Request Path Spoken := by
  exact {
    accepts := Eligible
    allows := Licenses
    run := run false
    checked := sound_complete false
    progress := fun x => by
      constructor
      · intro h
        obtain ⟨p,m⟩ := (language false x _).mpr ⟨h,rfl⟩
        exact ⟨p,_,(sound_complete ..).mp m⟩
      · rintro ⟨p,y,h⟩
        exact h.1.1
  }

/-- The cell is recoverable from the history even though both cells
spell -am. The numerical positions are zero based. -/
theorem ending {s x h y} (m : (h,y) ∈ run s x) :
    let n := h.2.2
    n.2.1.num = .sg ∧ n.2.1.gender = .neuter ∧ n.2.1.cas = x.cas ∧
      ((x.cas = .nom ∧ n.1.val = 0 ∧ n.2.1.suffix = "su") ∨
       (x.cas = .acc ∧ n.1.val = 3 ∧ n.2.1.suffix = "am")) := by
  obtain ⟨t,b,_⟩ := (sound_complete ..).mp m
  obtain ⟨u,k,_,num,i,a⟩ := b.1
  rw [t.2.2.2.2] at num i a
  have sg : k = .sg := by
    cases k <;> simp [Nominal.Numbered] at num ⊢
  subst k
  dsimp only
  rw [a,i]
  refine ⟨rfl,rfl,rfl,?_⟩
  rcases t.1.2.2.2.1 with e|e
  · rw [e]
    exact .inl ⟨rfl,rfl,rfl⟩
  · rw [e]
    exact .inr ⟨rfl,rfl,rfl⟩

def agrees (x : Request) (h : Path) (y : Spoken) :=
  match x.sense with
  | .own u => Repetition.respective ⟨x.word,u,y.1,x.gender,h.1.tasks⟩
  | .two m o =>
    let n := match h.2.2.2.1.num with
      | .sg => SentenceAccent.Number.singular
      | .du => .dual
      | .pl => .plural
    Repetition.idiom ⟨x.word,m,o,⟨h.1.left,h.1.right,y.1,x.gender,n,h.1.tasks⟩⟩

/-- Check the local fixed-form prescriptions *after* independent generation
through Echo, the internal edits and the complete nominal history. -/
theorem certified {s x h y} (m : (h,y) ∈ run s x) : agrees x h y = true := by
  have a := (sound_complete ..).mp m
  have n := (ending m).1
  have w := ((language ..).mp ⟨h,m⟩).2
  have t := ((canonical ..).mp a.1).2.1
  have g := a.1.1.2.2.1
  have d := a.1.1.1
  unfold agrees
  rw [w,t,g]
  cases e : x.sense with
  | own u =>
    rw [e] at d
    apply (Repetition.exactRespective.iff_spec _).mpr
    exact ⟨d.1,d.2,rfl,rfl,rfl⟩
  | two p o =>
    rw [e] at d
    simp only [expected,e,n]
    apply (Repetition.exactIdiom.iff_spec _).mpr
    exact ⟨d.1,d.2,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def ownExample : Request :=
  ⟨"yathā",.own .nature,[.anudatta,.udatta],.neuter,.acc,1⟩

private def twoExample : Request :=
  ⟨"dvi",.two .pairing .statedLimit,[.udatta,.anudatta],.neuter,.nom,1⟩

theorem examples :
    (run false ownExample).map Prod.snd =
      [("yathāyatham",[.anudatta,.anudatta,.anudatta,.udatta])] ∧
    (run true twoExample).map Prod.snd = [("dvandvam",[.anudatta,.udatta])] ∧
    (run false {twoExample with sense := .two .secret .other,cas := .acc}).map Prod.snd =
      [("dvandvam",[.anudatta,.udatta])] := by
  simp only [outputs]
  decide +kernel

theorem rejected :
    run false {twoExample with sense := .two .pairing .impliedLimit} = [] ∧
    run true {twoExample with count := 2} = [] ∧
    run true {twoExample with word := "yathā"} = [] ∧
    run false {ownExample with gender := .masculine} = [] ∧
    run true {ownExample with cas := .gen} = [] ∧
    run false {ownExample with tones := [.udatta]} = [] := by
  simp only [← List.length_eq_zero_iff,bound]
  decide +kernel

theorem wrong_surfaces (s : Bool) :
    (¬ ∃ h, (h,("yathāyathām",[.anudatta,.anudatta,.anudatta,.udatta])) ∈ run s ownExample) ∧
    (¬ ∃ h, (h,("dvandvam",[.anudatta,.anudatta])) ∈ run s twoExample) := by
  simp only [language]
  exact ⟨fun h => (by decide : ("yathāyathām" : String) ≠ "yathāyatham") (congrArg Prod.fst h.2),
    fun h => (by decide : ([.anudatta,.anudatta] : Contour) ≠ [.anudatta,.udatta])
      (congrArg Prod.snd h.2)⟩

end Panini.Whole.IdiomCopy
