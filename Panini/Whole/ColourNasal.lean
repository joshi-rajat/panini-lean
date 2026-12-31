import Panini.Whole.Hire
import Panini.Whole.Promotion
import Panini.Whole.QuestionName
import Panini.Whole.NasalPlace
import Panini.Grammar.Phonemes
import Panini.Certified.ActionNouns
import Panini.Certified.StemChanges
import Panini.Certified.RootGrades

/-!
# Unprefixed rañj. Which masculine names can retain the nasal?

Kāśikā on 6.4.27 gives rāgaḥ for the action and for the means and
raṅgaḥ for the locus. Nyāsa explicitly uses 3.3.121 in BOTH participant
examples. The difference cannot be attributed to gha versus ghañ.
The act has ghañ under 3.3.18. The Kāśikā there includes rāgaḥ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.27.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.121.htm

No participant role is supplied. For an entity, take the positive maximum
in the speaker's efficacy ordering, or a registered support via the agent
or object. Require one such construal and conventional naming. Neither
an unresolved overlap of the two analyses nor a non-name is decided here.
The scene, naming use and choice of event versus entity are analysed data.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.45.htm

Nyāsa on 7.2.116 cites the very loss of 6.4.27 in rāgaḥ. It exposes
penultimate a to ñ. In both analyses gh licenses j → g. Keep underlying
dental n in the SLP1 input ranj until internal anusvāra and assimilation
to this new g. Settle the internal contact in the isolated stem spelling
passed to Nominal. This is a spelling interface, not a claim that a later
tripādī edit is visible to an earlier rule.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm

Only the cited masculine ghañ series with the consonant-final exception
to gha, ordinary independent case and positive cardinality. No free lyuṭ,
supplements to naming, other kṛt series, prefixes, accent or external
sandhi. The non-nominative examples below are predictions. LostNasal
treats śnam and ktvā, BanTheme finite rañj, QuestionName the stipulated
gha list and ram. Here the same winning suffix gives two different grades.
-/

namespace Panini.Whole.ColourNasal

open Batch Certified
open B054 (Affix)
open Grammar
abbrev Text := List Char

inductive Reading where
  | act | tool | place
  deriving DecidableEq

structure Input where
  scene : B015.Scene
  rank : Relations.Scale
  focus : Option Nat
  naming : Bool
  cas : B063.Case
  count : Nat

/-- One event. Its numeric token is local to each request. No focus
means the event itself is denoted. The two queries share the same focus. -/
def efficacy (x : Input) : Hire.Scene :=
  ⟨0,x.scene,x.focus.getD 0,x.rank,.other⟩

def location (x : Input) : Promotion.Event :=
  {scene := x.scene, token := 0, focus := x.focus.getD 0}

def Reads (x : Input) : Reading → Prop
  | .act => x.focus = none
  | .tool => x.focus ≠ none ∧ Hire.Best (efficacy x) ∧ ¬Promotion.Ground (location x)
  | .place => x.focus ≠ none ∧ Promotion.Ground (location x) ∧ ¬Hire.Best (efficacy x)

def construe (x : Input) : Option Reading :=
  if x.focus = none then some .act
  else match Hire.means (efficacy x), Promotion.support.base (location x) with
    | true, false => some .tool
    | false, true => some .place
    | _, _ => none

-- connects: Panini.Whole.Hire | Panini.Whole.Promotion | construe_iff | Test maximal efficacy and support at the same participant before assigning a nominal reading.
theorem construe_iff (x : Input) (r : Reading) : construe x = some r ↔ Reads x r := by
  have h : Promotion.support.base (location x) = true ↔ Promotion.Ground (location x) :=
    Promotion.support.before _
  by_cases f : x.focus = none
  · cases r <;> simp [construe,Reads,f]
  · cases m : Hire.means (efficacy x) <;> cases l : Promotion.support.base (location x) <;>
      cases r <;> simp [construe,Reads,← Hire.means_iff,← h,f,m,l]

def meaning (name : Bool) : Reading → ActionNouns.Meaning
  | .act => .action
  | .tool => .participant .instrument name
  | .place => .participant .locus name

def event (name : Bool) (r : Reading) : ActionNouns.Query :=
  ⟨{key := "rañj", sounds := "rañj", meaning := meaning name r},[], "rañj", .ghan⟩

def frame (name : Bool) (r : Reading) : InstrumentNames.Frame :=
  InstrumentNames.exampleFrame "" "rañj"
    (match r with | .act => .action | .tool => .instrument | .place => .locus) .other name

/-- The consonant-final selector checks the lexical exceptions before
choosing between the two a-exponents. Only the action uses the first grant. -/
def grant (name : Bool) (r : Reading) : Option Affix :=
  let f := frame name r
  if ActionNouns.action (event name r) then some .ghan
  else if QuestionName.competes f then some (B054.choose f.site f.topic)
  else none

-- connects: Panini.Certified.ActionNouns | Panini.Whole.QuestionName | grant_iff | Separate the action grant from the consonant-final instrument and locus rule on the derived interpretation.
theorem grant_iff (name : Bool) (r : Reading) (a : Affix) :
    grant name r = some a ↔ (r = .act ∨ name = true) ∧ a = .ghan := by
  have hal : InstrumentNames.Hal (frame name r).site :=
    (InstrumentNames.hal_correct _).mp rfl
  have win : B054.choose (frame name r).site (frame name r).topic = .ghan := by
    cases r <;> rfl
  have act : ActionNouns.action (event name r) = (r == .act) := by
    rw [Bool.eq_iff_iff,ActionNouns.exactAction.iff_spec]
    cases r <;> simp [ActionNouns.Event,event,meaning,ActionNouns.Gives,ActionNouns.Result]
  have part : QuestionName.competes (frame name r) = (name && r != .act) := by
    rw [Bool.eq_iff_iff,QuestionName.competes_iff]
    simp only [QuestionName.General,hal]
    cases r <;> simp [InstrumentNames.IL,frame,InstrumentNames.exampleFrame]
  simp only [grant,act,part,win]
  cases name <;> cases r <;> simp [eq_comm (a := a)]

abbrev Choice := Reading × Affix

def Selected (x : Input) (c : Choice) :=
  Reads x c.1 ∧ (c.1 = .act ∨ x.naming = true) ∧ c.2 = .ghan

def select (x : Input) : Option Choice := do
  let r ← construe x
  let a ← grant x.naming r
  pure (r,a)

theorem select_iff (x : Input) (c : Choice) : select x = some c ↔ Selected x c := by
  obtain ⟨r,a⟩ := c
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq,construe_iff,grant_iff,Selected]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨r,h,a,k,rfl,rfl⟩

/-! The affix log is shared by all three tests. The palatal nasal ñ on
ghañ differs from the velar nasal ṅ which could license ordinary loss. -/

def affix (a : Affix) : StemChanges.Affix :=
  {tag := if a = .ghan then .ghan else .other
   sounds := (QuestionName.heard a).data
   marks := if VerbAlternation.marked (QuestionName.suffix a) then ['Y'] else []
   secondary := true}

def nose (c : Choice) (out : Text) : StemChanges.Middle :=
  {left := ['r','a'], penult := 'n', last := 'j', following := affix c.2, out
   sense := match c.1 with | .act => .action | .tool => .instrument | .place => .location}

def whole : Text := ['r','a','n','j']
def thin : Text := ['r','a','j']

def loss (c : Choice) :=
  StemChanges.edit StemChanges.colorGhan .drop (nose c thin)

def edited (c : Choice) := if loss c then thin else whole

/-- A silent operation preserves its input only in the absence of any
licensed replacement. A failed proposal alone would be insufficient. -/
def Update (p : Text → Prop) (before after : Text) :=
  p after ∨ ((¬∃ u, p u) ∧ after = before)

theorem update_iff {p : Text → Prop} {b : Bool} {z : Text}
    (h : ∀ u, p u ↔ b = true ∧ u = z) (w v : Text) :
    Update p w v ↔ v = (if b then z else w) := by
  simp only [Update,h]
  cases b <;> simp

def Edited (c : Choice) := Update (fun u => StemChanges.ColorGhan (nose c u)) whole

theorem deleted_iff (c : Choice) (u : Text) :
    StemChanges.ColorGhan (nose c u) ↔ loss c = true ∧ u = thin := by
  rw [loss,StemChanges.exactGhan.iff_spec]
  constructor
  · intro h
    have eq : u = thin := h.2.2.2.2.2
    subst u
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h

theorem edited_iff (c : Choice) (w : Text) : Edited c w ↔ w = edited c :=
  update_iff (deleted_iff c) whole w

def raiseA (w : Text) := w.take 1 ++ ['A'] ++ w.drop 2

def trial (a : Affix) (w z : Text) : VerbAlternation.Site :=
  {left := w.take 1, trial := w[1]?.getD '?', right := w.drop 2
   a := QuestionName.suffix a, out := z}

def lengthens (a : Affix) (w : Text) :=
  VerbAlternation.penultRun (trial a w (raiseA w))

def grade (a : Affix) (w : Text) := if lengthens a w then raiseA w else w

def Graded (a : Affix) (w : Text) :=
  Update (fun z => VerbAlternation.Penult (trial a w z)) w

theorem grade_iff (a : Affix) (w z : Text) : Graded a w z ↔ z = grade a w := by
  apply update_iff (b := lengthens a w) (z := raiseA w)
  intro u
  rw [lengthens,VerbAlternation.exactPenult.iff_spec]
  constructor
  · intro h
    obtain ⟨last,e,v⟩ := h.2.2
    change w.drop 2 = [last] at e
    have eq : u = raiseA w := by
      unfold raiseA
      rw [e]
      simpa only [trial,List.append_assoc,List.cons_append,List.nil_append] using v
    subst u
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact h

/-- A real counterfactual. Testing the unedited host would suppress
vṛddhi in the first two readings. Ordinary loss cannot rescue this. -/
-- connects: Panini.Certified.StemChanges | Panini.Certified.VerbAlternation | exposure | Loss at the non-kit ghañ creates the single consonant after a required for vṛddhi.
theorem exposure {x : Input} {c : Choice} (hc : select x = some c) :
    (¬∃ u, StemChanges.RegularN (nose c u)) ∧
    lengthens c.2 whole = false ∧
    (lengthens c.2 (edited c) = true ↔ Reads x .act ∨ Reads x .tool) ∧
    (lengthens c.2 (edited c) = true ↔ ∃ u, StemChanges.ColorGhan (nose c u)) := by
  obtain ⟨r,a⟩ := c
  have sel := (select_iff _ _).mp hc
  obtain ⟨hr,_,ha⟩ := sel
  change a = .ghan at ha
  subst a
  have role := (construe_iff x r).mpr hr
  refine ⟨?_,rfl,?_,?_⟩
  · rintro ⟨u,h⟩
    have no := (StemChanges.kn_iff _).mpr h.1.2
    exact Bool.false_ne_true no
  · rw [← construe_iff,← construe_iff,role]
    cases r <;> decide
  · simp [deleted_iff]
    cases r <;> decide

def ghit (a : Affix) : RootGrades.Suffix :=
  if (Derivation.Markers.deleted (QuestionName.log a)).contains (.c (.stop .velar .voicedAsp))
  then if a = .ghan then .ghan else .otherGhit
  else .other

def edge (a : Affix) (w z : Text) : RootGrades.Edge :=
  ⟨w.dropLast,w.getLast?.getD '?',ghit a,z⟩

def stop (a : Affix) (w : Text) : Option Text :=
  let z := w.dropLast ++ [B173.velar (w.getLast?.getD '?')]
  if RootGrades.velarRun (edge a w z) then some z else none

theorem stop_iff (a : Affix) (w z : Text) :
    stop a w = some z ↔ RootGrades.Velar (edge a w z) := by
  rw [← RootGrades.exactVelar.iff_spec]
  simp [stop,RootGrades.velarRun,RootGrades.palatal,edge,eq_comm (a := z),and_assoc]

/-- Use the existing three/four-phone contact pass. In the long form
there is no nasal site. In the cluster the place is set by the new stop. -/
def Settled (u v : B163.Stem) :=
  (∃ l a stopper, u = [l,a,stopper] ∧ v = u) ∨
  (∃ l a nasal stopper output, u = [l,a,.listed nasal,.listed stopper] ∧
    Sibilants.InternalSpec (NasalPlace.contact nasal stopper) ∧
    Consonants.nasalSpec (NasalPlace.place stopper (.bare output)) ∧
    v = [l,a,.listed output,.listed stopper])

theorem settled_iff (u v : B163.Stem) : NasalPlace.close u = some v ↔ Settled u v := by
  constructor
  · intro h
    unfold NasalPlace.close at h
    split at h
    · exact .inl ⟨_,_,_,rfl,(Option.some.inj h).symm⟩
    · rename_i l a nasal stopper
      split at h
      · rename_i output hk
        obtain ⟨i,j⟩ := (NasalPlace.assimilate_iff ..).mp hk
        exact .inr ⟨l,a,nasal,stopper,output,rfl,i,j,(Option.some.inj h).symm⟩
      · contradiction
    · contradiction
  · rintro (⟨l,a,stopper,rfl,rfl⟩|⟨l,a,nasal,stopper,output,rfl,i,j,rfl⟩)
    · cases stopper <;> rfl
    · simp only [NasalPlace.close,(NasalPlace.assimilate_iff nasal stopper (.bare output)).mpr ⟨i,j⟩]

def build (c : Choice) : Option String := do
  let z ← stop c.2 (grade c.2 (edited c))
  let u ← Phonemes.readSLP? (String.mk z)
  let v ← NasalPlace.close u
  pure (Integration.Nasal.spell v ++ QuestionName.heard c.2)

def Stem (c : Choice) (s : String) :=
  ∃ w y z u v, Edited c w ∧ Graded c.2 w y ∧ RootGrades.Velar (edge c.2 y z) ∧
    Phonemes.slp u = String.mk z ∧ Settled u v ∧
    s = Integration.Nasal.spell v ++ QuestionName.heard c.2

-- connects: Panini.Certified.StemChanges | Panini.Certified.VerbAlternation | build_iff | Test the single-consonant right context on the output of semantic nasal loss.
-- connects: Panini.Certified.StemChanges | Panini.Certified.RootGrades | build_iff | Carry the conditionally exposed vowel and the surviving edge of the very same rañj into the ghit stop change.
-- connects: Panini.Grammar.Phonemes | Panini.Whole.NasalPlace | build_iff | Decode the post-velar stem with length intact and settle any remaining internal nasal against g.
theorem build_iff (c : Choice) (s : String) : build c = some s ↔ Stem c s := by
  simp only [build,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq,
    stop_iff,Phonemes.readSLP_iff,settled_iff,Stem,edited_iff,grade_iff,exists_eq_left,
    exists_and_left,eq_comm (a := s)]

def spelling (r : Reading) := if r = .place then "raṅga" else "rāga"

theorem predicts (r : Reading) : build (r,.ghan) = some (spelling r) := by
  cases r <;> rfl

theorem stem_iff (r : Reading) (s : String) :
    Stem (r,.ghan) s ↔ s = spelling r := by
  rw [← build_iff,predicts,Option.some.injEq,eq_comm]

def Domain (x : Input) :=
  0 < x.count ∧ ∃ r, Reads x r ∧ (r = .act ∨ x.naming = true)

def next (x : Input) (s : String) : Nominal.Request := ⟨s,.masc,x.cas,x.count⟩

def prepare (x : Input) : Option (Choice × Nominal.Request) :=
  if 0 < x.count then do
    let c ← select x
    let s ← build c
    pure (c,next x s)
  else none

def Ready (x : Input) (c : Choice) (m : Nominal.Request) :=
  0 < x.count ∧ Selected x c ∧ ∃ s, Stem c s ∧ m = next x s

theorem ready_iff (x : Input) (c : Choice) (m : Nominal.Request) :
    (c,m) ∈ (prepare x).toList ↔ Ready x c m := by
  by_cases pos : 0 < x.count
  · simp only [prepare,if_pos pos,Option.mem_toList,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq,select_iff,build_iff,Ready,and_iff_right pos]
    constructor
    · rintro ⟨_,h,s,g,rfl,rfl⟩
      exact ⟨h,s,g,rfl⟩
    · rintro ⟨h,s,g,rfl⟩
      exact ⟨c,h,s,g,rfl,rfl⟩
  · simp [prepare,Ready,pos]

def formation : Pass Input Choice Nominal.Request where
  accepts := Domain
  allows := Ready
  run x := (prepare x).toList
  checked := ready_iff
  progress x := by
    constructor
    · rintro ⟨pos,r,h,k⟩
      exact ⟨(r,.ghan),_,pos,⟨h,k,rfl⟩,_,(stem_iff r _).mpr rfl,rfl⟩
    · rintro ⟨c,_,pos,⟨h,k,_⟩,_⟩
      exact ⟨pos,c.1,h,k⟩

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  rintro x ⟨r,a⟩ m ⟨pos,⟨_,_,ha⟩,s,g,rfl⟩
  change a = .ghan at ha
  subst a
  rw [(stem_iff _ _).mp g]
  refine ⟨?_,pos⟩
  simp only [next,← Nominal.parse_iff,← Option.isSome_iff_exists]
  cases r <;> decide

def grammar := formation.chain (Nominal.grammar false) feeds

theorem histories (x : Input) (c : Choice) (m : Nominal.Request) (h : Nominal.History)
    (w : String) :
    ((c,m,h),w) ∈ grammar.run x ↔ Ready x c m ∧ Nominal.Licenses m h w :=
  grammar.checked _ _ _

theorem continues {x : Input} {c : Choice} {m : Nominal.Request}
    (hc : (c,m) ∈ (prepare x).toList) :
    ∃ h w, ((c,m,h),w) ∈ grammar.run x :=
  formation.continues (Nominal.grammar false) feeds hc

/-- Independent surface test using an inverse case analysis and the event
evidence. Neither the suffix nor any intermediate spelling is an input. -/
def Word (x : Input) (w : String) :=
  ∃ r n, Reads x r ∧ (r = .act ∨ x.naming = true) ∧ Nominal.Numbered x.count n ∧
    (x.cas,n) ∈ Grammar.Paradigm.analyze (spelling r) .masc w

-- connects: Panini.Certified.StemChanges | Panini.Whole.Nominal | sound_complete | The participant selected on event evidence determines which internally settled stem the case analysis must recover.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨⟨r,a⟩,m,h⟩,⟨_,⟨hr,hn,ha⟩,s,g,rfl⟩,hw⟩
    change a = .ghan at ha
    subst a
    obtain rfl := (stem_iff _ _).mp g
    obtain ⟨n,num,cell⟩ := (Nominal.inverse (next x (spelling r)) w).mp ⟨h,hw⟩
    exact ⟨r,n,hr,hn,num,cell⟩
  · rintro ⟨r,n,hr,hn,num,cell⟩
    obtain ⟨h,l⟩ := (Nominal.inverse (next x (spelling r)) w).mpr ⟨n,num,cell⟩
    have pos : 0 < x.count := by
      cases n <;> simp [Nominal.Numbered] at num <;> omega
    exact ⟨((r,.ghan),next x (spelling r),h),⟨pos,⟨hr,hn,rfl⟩,_,
      (stem_iff r _).mpr rfl,rfl⟩,l⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, Word x w := by
  simp only [← sound_complete,Pass.realizes]
  exact (grammar.progress x).trans exists_comm

/-- Finite participant and support scans followed by a single candidate,
a fixed chain of stem operations and one ordinary inflection. The second
pause realization is available only for the singular ablative. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  cases e : prepare x with
  | none => simp [grammar,Pass.chain,formation,e]
  | some p =>
    obtain ⟨c,m⟩ := p
    have ready := (ready_iff x c m).mp (by simp [e])
    have dom : Nominal.Domain m := feeds x c m ready
    obtain ⟨b,hb⟩ := dom.1
    obtain ⟨_,_,_,n,_,col,_,_⟩ := (Nominal.attachment.progress m).mp dom
    simp only [grammar,Pass.chain,formation,e,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_map,Nominal.multiplicity false m b n hb col]
    split <;> decide

def sample (focus : Option Nat) : Input :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)],locations := [(1,3)]}
   focus, rank := fun i => if i = 2 then 2 else 1, naming := true, cas := .nom, count := 1}

theorem cited :
    grammar.outputs (sample none) = ["rāgaḥ"] ∧
    grammar.outputs (sample (some 2)) = ["rāgaḥ"] ∧
    grammar.outputs (sample (some 3)) = ["raṅgaḥ"] := by
  decide +kernel

theorem predictions :
    grammar.outputs {sample (some 2) with cas := .instr} = ["rāgeṇa"] ∧
    grammar.outputs {sample (some 3) with cas := .instr} = ["raṅgeṇa"] ∧
    grammar.outputs {sample (some 3) with cas := .abl} = ["raṅgāt","raṅgād"] := by
  decide +kernel

theorem controls :
    let t := sample (some 2)
    let p := sample (some 3)
    grammar.outputs {t with naming := false} = [] ∧
    grammar.outputs {t with rank := fun i => if i = 1 then 3 else 1} = [] ∧
    grammar.outputs {p with rank := fun i => if i = 3 then 3 else 1} = [] ∧
    grammar.outputs {p with scene.locations := [(2,3)]} = [] ∧
    grammar.outputs {p with count := 0} = [] ∧
    grant true .place ≠ some .gha ∧
    QuestionName.heard .gha = QuestionName.heard .ghan ∧
    loss (.tool,.gha) = false ∧ lengthens .gha thin = false ∧
    "raṅgaḥ" ∉ grammar.outputs t ∧ "ragaḥ" ∉ grammar.outputs t ∧
    "rāgaḥ" ∉ grammar.outputs p ∧ "rāṅgaḥ" ∉ grammar.outputs p ∧
    "rañgaḥ" ∉ grammar.outputs p := by
  decide +kernel

end Panini.Whole.ColourNasal
