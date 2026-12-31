import Panini.Whole.GodsTone
import Panini.Certified.Quantity
import Panini.Grammar.Phonemes

/-!
# When does the first vowel of pāpanāpita get a high pitch?

Kāśikā 2.1.53–54 requires a fault in the capacity in which the person is
described. It places the censured term first except for pāpa and aṇaka.
The same reordered pair goes to 1.2.42 and the accent rules. Kāśikā
6.2.68 explicitly contrasts pāpa-nāpita in this construction with the
identically spelled compound of pāpasya and nāpita. Only the former
admits initial high alongside the final high of 6.1.223. Compare also
the two potter examples and aṇaka in 2.1.54.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.42.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/

Domain is the compound branch for two distinct, positive subantas in
a disparaging use, with a single possible source of censure. The topic
is the description, the other term a censure word or a distinct genitive
dependent. Only the topic can denote a craftsperson. Descriptive use
requires matching nominative slots. The genitive alternative takes
the proposals and exclusions of GenitiveJoin through GodsTone. Even
allowing the disparaging context on that alternative cannot authorize
6.2.68. The intended readings, indices of denotation and predication,
lexical analyses and genitive links come from upstream.

Use unaltered stem concatenation after internal ending loss. Both IAST
keys and SLP1 pieces come from the same phones. The result is the joined
SLP1 stem and primary pitch at each vowel before sandhi, fresh inflection
and dependent pitch. No free phrase, negative constituent, other formation
or competing accent rules, including 6.2.69, are evaluated here.
-/

namespace Panini.Whole.ChargeJoin

open Batch Certified
open CompoundPitch (Beat Pitch)
open GodsTone (Tier)

structure Support where
  id : Nat
  stem : B163.Stem
  slot : B018.Sup
  unitId : Nat
  ref : Nat
  ground : Nat

def Support.key (x : Support) := Integration.Nasal.spell x.stem
def Support.sounds (x : Support) := Grammar.Phonemes.slp x.stem
def Support.width (x : Support) := B132.nuclei x.sounds
def Support.term (x : Support) : CompoundScope.Term :=
  ⟨⟨x.id,x.key,.sup x.slot⟩,x.unitId,x.ref,x.ground,false⟩

structure Input where
  topic : Support
  other : Support
  faults : List Nat := []
  artisan : Bool := false
  gen : GodsTone.Genitive := {links := []}

inductive Order where
  | topicFirst | blameFirst | genitive
  deriving DecidableEq

def arranged (i : Input) : Order → Support × Support
  | .topicFirst => (i.topic,i.other)
  | .blameFirst | .genitive => (i.other,i.topic)

/-! The prior channel is constructed only after ordering. There is always a
first beat in the local type. A missing vowel on the input side fails the
scope check. The lexical channel is unused by these two accent rules. -/

private def flat : Beat := ⟨.low,.low⟩
private def rise : Beat := ⟨.low,.high⟩

def leftPart (x : Support) : GodsTone.Part :=
  ⟨x.term,x.sounds,flat,List.replicate (x.width - 1) flat⟩

def rightPart (x : Support) : GodsTone.Part :=
  match x.width - 1 with
  | 0 => ⟨x.term,x.sounds,rise,[]⟩
  | k+1 => ⟨x.term,x.sounds,flat,List.replicate k flat ++ [rise]⟩

def pair (i : Input) (r : Order) : GodsTone.Pair :=
  ⟨leftPart (arranged i r).1,rightPart (arranged i r).2⟩

theorem right_part (x : Support) :
    (rightPart x).term = x.term ∧ (rightPart x).slp = x.sounds ∧
    (rightPart x).tail.length = x.width - 1 ∧
    ((rightPart x).member.all.map Beat.prior) =
      List.replicate (x.width - 1) .low ++ [.high] := by
  cases h : x.width - 1 <;>
    simp [rightPart,h,GodsTone.Part.member,CompoundPitch.Member.all,
      List.replicate_succ,flat,rise]

def Scope (i : Input) :=
  i.topic.id ≠ i.other.id ∧ 0 < i.topic.width ∧ 0 < i.other.width

def inScope (i : Input) :=
  i.topic.id != i.other.id && 0 < i.topic.width && 0 < i.other.width

theorem scope_iff (i : Input) : inScope i = true ↔ Scope i := by
  simp [Scope,inScope,and_assoc]

theorem alignment (i : Input) (r : Order) (h : Scope i) :
    GodsTone.Aligned (pair i r) := by
  have sizes : 0 < (arranged i r).1.width ∧ 0 < (arranged i r).2.width := by
    cases r
    · exact h.2
    · exact ⟨h.2.2,h.2.1⟩
    · exact ⟨h.2.2,h.2.1⟩
  obtain ⟨_,snd,width,_⟩ := right_part (arranged i r).2
  simp only [GodsTone.Aligned,pair,GodsTone.Part.member,CompoundPitch.Member.all,
    List.length_cons,snd,width,leftPart,List.length_replicate]
  change (arranged i r).1.width = _ ∧ (arranged i r).2.width = _
  omega

/-! One attribution of blame. The fault grounds belong exclusively
to the second source term. Nominal agreement is checked at the input,
before projecting the common nominative case to CaseCompounds. -/

def challenge (i : Input) (first second : CaseCompounds.Slot) : CaseCompounds.Query :=
  { left := GodsTone.appraise (leftPart i.topic) [] []
    right := GodsTone.appraise (leftPart i.other) (i.faults.map CaseCompounds.Sense.fault) []
    result := .tatpurusa first second }

def matchNom (i : Input) :=
  B018.caseAt i.topic.slot == 0 && i.other.slot == i.topic.slot

def grant (i : Input) : Order → Bool
  | .topicFirst => matchNom i &&
      CaseCompounds.run .shared CaseCompounds.ordinaryFault (challenge i .left .right)
  | .blameFirst => matchNom i &&
      CaseCompounds.run .shared CaseCompounds.priorFault (challenge i .right .left)
  | .genitive => i.topic.unitId == i.other.unitId && i.topic.ref != i.other.ref &&
      GodsTone.forms (pair i .genitive) (.possession i.gen)

def Charged (i : Input) :=
  B018.caseAt i.topic.slot = 0 ∧ i.other.slot = i.topic.slot ∧
  i.topic.unitId = i.other.unitId ∧ i.topic.ref = i.other.ref ∧
  i.topic.ground ≠ i.other.ground ∧ i.topic.ground ∈ i.faults

def Fronted (i : Input) := i.other.key = "pāpa" ∨ i.other.key = "aṇaka"

def Genitive (i : Input) :=
  i.topic.unitId = i.other.unitId ∧ i.topic.ref ≠ i.other.ref ∧
  GodsTone.Formed (pair i .genitive) (.possession i.gen)

def Warrant (i : Input) : Order → Prop
  | .topicFirst => Charged i ∧ ¬ Fronted i
  | .blameFirst => Charged i ∧ Fronted i
  | .genitive => Genitive i

private theorem bySlot (f : CaseCompounds.Slot → Prop) :
    (∃ t, f t) ↔ f .left ∨ f .right := by
  constructor
  · rintro ⟨t,h⟩
    cases t
    · exact .inl h
    · exact .inr h
  · exact fun h => h.elim (fun g => ⟨.left,g⟩) (fun g => ⟨.right,g⟩)

-- connects: Panini.Certified.CaseCompounds | Panini.Whole.GodsTone | grant_iff | Select the censured or censuring member by its actual ground and lexical identity, contrasting the reverse pair's eligible genitive formation.
theorem grant_iff (i : Input) (r : Order) : grant i r = true ↔ Warrant i r := by
  cases r with
  | genitive => simp [grant,Warrant,Genitive,GodsTone.forms_iff,and_assoc]
  | topicFirst =>
    rw [grant,Bool.and_eq_true,CaseCompounds.exactFault.iff_spec]
    simp [CaseCompounds.Licenses,bySlot,CaseCompounds.Query.get,challenge,
      CaseCompounds.InFrame,CaseCompounds.Fault,CaseCompounds.Named,GodsTone.appraise,
      GodsTone.Part.key,leftPart,Support.term,matchNom,Warrant,Charged,Fronted,
      eq_comm (a := i.other.ref),and_assoc]
  | blameFirst =>
    rw [grant,Bool.and_eq_true,CaseCompounds.exactPriorFault.iff_spec]
    simp [CaseCompounds.Licenses,bySlot,CaseCompounds.Query.get,challenge,
      CaseCompounds.InFrame,CaseCompounds.PriorFault,CaseCompounds.Named,GodsTone.appraise,
      GodsTone.Part.key,leftPart,Support.term,matchNom,Warrant,Charged,Fronted,
      eq_comm (a := i.other.unitId),eq_comm (a := i.other.ground),and_assoc]

theorem exclusive (i : Input) (r s : Order) (hr : Warrant i r) (hs : Warrant i s) :
    r = s := by
  have disjoint (a : Charged i) (b : Genitive i) : False := b.2.1 a.2.2.2.1
  cases r <;> cases s
  · rfl
  · exact (hr.2 hs.2).elim
  · exact (disjoint hr.1 hs).elim
  · exact (hs.2 hr.2).elim
  · rfl
  · exact (disjoint hr.1 hs).elim
  · exact (disjoint hs.1 hr).elim
  · exact (disjoint hs.1 hr).elim
  · rfl

def choose (i : Input) : Option Order :=
  if inScope i then [Order.blameFirst,.topicFirst,.genitive].find? (grant i)
  else none

def Formed (i : Input) (r : Order) := Scope i ∧ Warrant i r

theorem choose_iff (i : Input) (r : Order) : choose i = some r ↔ Formed i r := by
  rw [choose]
  by_cases hi : Scope i
  · rw [if_pos ((scope_iff i).mpr hi)]
    constructor
    · intro h
      exact ⟨hi,(grant_iff ..).mp (List.find?_some h)⟩
    · rintro ⟨_,h⟩
      have test (s : Order) : grant i s = true ↔ s = r := by
        rw [grant_iff]
        exact ⟨fun hs => exclusive i s r hs h,fun e => e.symm ▸ h⟩
      have decides (s : Order) : grant i s = decide (s = r) := by
        rw [Bool.eq_iff_iff,test,decide_eq_true_eq]
      cases r <;> simp [List.find?,decides]
  · simp [scope_iff,hi,Formed]

/-! Derive the apposition test from the two referents of the actual
tatpuruṣa. In particular, the genitive can have identical first and
second keys to a pāpa compound and an artisan as the second member. -/

def group (p : GodsTone.Pair) : Quantity.Group :=
  ⟨some .tatpurusa,p.x.term.referent,p.y.term.referent,[]⟩

theorem common_iff (i : Input) (r : Order) :
    Quantity.karmadharaya (group (pair i r)) = true ↔ i.topic.ref = i.other.ref := by
  rw [Quantity.exactKarmadharaya.iff_spec]
  obtain ⟨e,_,_,_⟩ := right_part (arranged i r).2
  simp only [Quantity.coreferential,group,pair,e,Quantity.Group.members,
    leftPart,Support.term,List.mem_cons,List.not_mem_nil,or_false,true_and]
  cases r <;> simp [arranged,eq_comm (a := i.other.ref)]

def site (i : Input) (r : Order) : CompoundPitch.Boundary :=
  let p := pair i r
  { p.site with
    form := if Quantity.karmadharaya (group p) then .karmadharaya else .genitive
    intent := .disparagement
    secondSense := if r != .topicFirst && i.artisan then .artisan else .other }

def firstAllowed (i : Input) (r : Order) :=
  CompoundPitch.applyPitch .initial true CompoundPitch.badArtisan
    ⟨site i r,CompoundPitch.score (site i r) .initial⟩

def OptionalFirst (i : Input) (r : Order) :=
  r = .blameFirst ∧ i.other.key = "pāpa" ∧ i.artisan = true

-- connects: Panini.Certified.Quantity | Panini.Certified.CompoundPitch | first_iff | Coreference of the joined two supports is required for optional initial high even when a genitive has the same lexical keys and craft denotation.
theorem first_iff (i : Input) (r : Order) (h : Warrant i r) :
    firstAllowed i r = true ↔ OptionalFirst i r := by
  rw [firstAllowed,CompoundPitch.exactBad.iff_spec]
  simp only [CompoundPitch.Allow,CompoundPitch.realizes_iff,or_true,and_true,site,
    common_iff]
  cases r with
  | topicFirst => simp [OptionalFirst]
  | genitive => simp [OptionalFirst,show i.topic.ref ≠ i.other.ref from h.2.1]
  | blameFirst =>
    have eq : i.topic.ref = i.other.ref := h.1.2.2.2.1
    cases ha : i.artisan <;>
      simp [eq,OptionalFirst,ha,pair,arranged,GodsTone.Pair.site,GodsTone.Part.member,
        GodsTone.Part.key,leftPart,Support.term]

/-! The fallback is checked on the ordered SLP1 string. The pitch lists
offered to 6.2.68 must have that very same background on the prior channel. -/

def widthBeforeLast (i : Input) := i.topic.width + i.other.width - 1

def joined (i : Input) : Order → String
  | .topicFirst => i.topic.sounds ++ i.other.sounds
  | .blameFirst | .genitive => i.other.sounds ++ i.topic.sounds

theorem spelling (i : Input) (r : Order) : (pair i r).whole = joined i r := by
  simp only [pair,GodsTone.Pair.whole,(right_part (arranged i r).2).2.1]
  cases r <;> rfl

theorem slots (i : Input) (r : Order) (h : Scope i) :
    (pair i r).x.member.all.length + (pair i r).y.tail.length = widthBeforeLast i := by
  have a := alignment i r h
  rw [← a.1]
  simp only [pair,leftPart,(right_part (arranged i r).2).2.2.1]
  change (arranged i r).1.width + ((arranged i r).2.width - 1) = _
  cases r <;> simp only [arranged,widthBeforeLast] <;> unfold Scope at h <;> omega

theorem prior_eq (i : Input) (r : Order) :
    CompoundPitch.score (site i r) .earlier = GodsTone.last (pair i r) := by
  rw [GodsTone.last_eq]
  have left (x : Support) :
      (leftPart x).member.all.map Beat.prior =
      List.replicate (leftPart x).member.all.length .low := by
    simp [leftPart,GodsTone.Part.member,CompoundPitch.Member.all,flat,List.replicate_succ]
  obtain ⟨_,_,len,tones⟩ := right_part (arranged i r).2
  simp only [CompoundPitch.score,site,GodsTone.Pair.site,List.map_append,pair,
    left,tones,len,← List.append_assoc,List.replicate_append_replicate]

inductive Place where
  | first | last
  deriving DecidableEq

def contour (i : Input) : Place → Tier
  | .first => .high :: List.replicate (widthBeforeLast i) .low
  | .last => List.replicate (widthBeforeLast i) .low ++ [.high]

theorem first_eq (i : Input) (r : Order) (h : Scope i) :
    CompoundPitch.score (site i r) .initial = contour i .first := by
  have len := slots i r h
  simp only [CompoundPitch.score,site,GodsTone.Pair.site,GodsTone.silence_eq,
    List.length_append,contour,← len]
  simp [GodsTone.Part.member,CompoundPitch.Member.all,Nat.add_assoc,Nat.add_comm,
    Nat.add_left_comm]

theorem last_eq (i : Input) (r : Order) (h : Scope i) :
    CompoundPitch.score (site i r) .earlier = contour i .last := by
  rw [prior_eq,GodsTone.last_eq,slots i r h,contour]

theorem different (i : Input) (h : Scope i) : contour i .first ≠ contour i .last := by
  have pos : 0 < widthBeforeLast i := by
    unfold Scope at h
    unfold widthBeforeLast
    omega
  cases e : widthBeforeLast i with
  | zero => omega
  | succ n => simp [contour,e,List.replicate_succ]

abbrev Output := String × Tier
abbrev Path := Order × Place

def run (i : Input) : List (Path × Output) :=
  match choose i with
  | none => []
  | some r =>
    let p := pair i r
    if AccentRemainders.compound (GodsTone.background p) then
      let ending := ((r,Place.last),p.whole,CompoundPitch.score (site i r) .earlier)
      if firstAllowed i r then
        [((r,.first),p.whole,CompoundPitch.score (site i r) .initial),ending]
      else [ending]
    else []

def Allows (i : Input) (path : Path) (out : Output) :=
  Formed i path.1 ∧ (path.2 = .first → OptionalFirst i path.1) ∧
  out = (joined i path.1,contour i path.2)

def Domain (i : Input) := Scope i ∧ (Charged i ∨ Genitive i)

theorem chosen (i : Input) (r : Order) (e : choose i = some r) :
    run i =
     if firstAllowed i r then
       [((r,.first),joined i r,contour i .first),((r,.last),joined i r,contour i .last)]
     else [((r,.last),joined i r,contour i .last)] := by
  have h := ((choose_iff ..).mp e).1
  have ok := GodsTone.background_valid _ (alignment i r h)
  simp only [run,e,ok,if_true,first_eq i r h,last_eq i r h,spelling]

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.CompoundPitch | run_iff | The censure ground and pāpa or aṇaka priority fix the input order and hence the availability of the extra artisan contour.
-- connects: Panini.Whole.GodsTone | Panini.Certified.AccentRemainders | run_iff | Compute the ordinary final high on the reordered stem and keep it as the actual competing contour of the optional rule.
theorem run_iff (i : Input) (path : Path) (out : Output) :
    (path,out) ∈ run i ↔ Allows i path out := by
  rcases path with ⟨r,c⟩
  cases e : choose i with
  | none => simp [run,e,Allows,← choose_iff]
  | some s =>
    rw [chosen i s e]
    by_cases same : r = s
    · subst r
      have h := (choose_iff ..).mp e
      cases c <;> by_cases ok : OptionalFirst i s <;>
        simp [Allows,h,first_iff i s h.2,ok]
    · split <;> simp [Allows,← choose_iff,e,same,Ne.symm same]

theorem progress (i : Input) : Domain i ↔ ∃ path out, Allows i path out := by
  have witness (h : Scope i) (r : Order) (w : Warrant i r) :
      ∃ path out, Allows i path out :=
    ⟨(r,.last),(joined i r,contour i .last),⟨h,w⟩,by simp,rfl⟩
  constructor
  · rintro ⟨h,c | g⟩
    · by_cases b : Fronted i
      · exact witness h .blameFirst ⟨c,b⟩
      · exact witness h .topicFirst ⟨c,b⟩
    · exact witness h .genitive g
  · rintro ⟨⟨r,_⟩,_,⟨h,w⟩,_⟩
    refine ⟨h,?_⟩
    cases r with
    | topicFirst | blameFirst => exact .inl w.1
    | genitive => exact .inr w

def grammar : Pass Input Path Output where
  accepts := Domain
  allows := Allows
  run := run
  checked := run_iff
  progress := progress

/-- Forget the derivation. Initial high still recovers the fault at this
topic and the exact exceptional lexeme, excluding even a homographic
genitive. Neither the order tag nor the accent decision is assumed. -/
theorem initial_iff (i : Input) :
    (∃ word, (word,contour i .first) ∈ grammar.outputs i) ↔
      Scope i ∧ Charged i ∧ i.other.key = "pāpa" ∧ i.artisan = true := by
  simp only [Pass.realizes,grammar]
  constructor
  · rintro ⟨_,⟨r,c⟩,⟨h,w⟩,option,eq⟩
    cases c with
    | last => exact (different i h (Prod.mk.inj eq).2).elim
    | first =>
      obtain ⟨er,key,art⟩ := option rfl
      change r = .blameFirst at er
      subst r
      exact ⟨h,w.1,key,art⟩
  · rintro ⟨h,c,k,a⟩
    exact ⟨joined i .blameFirst,(.blameFirst,.first),⟨h,c,Or.inl k⟩,
      fun _ => ⟨rfl,k,a⟩,rfl⟩

/-- The order search checks at most three possibilities. All other loops
are finite traversals of phones, links, lexical entries and vowel slots.
Both actual outputs, when present, differ after discarding the trace. -/
theorem bounded (i : Input) : (run i).length ≤ 2 ∧ (grammar.outputs i).Nodup := by
  change (run i).length ≤ 2 ∧ ((run i).map Prod.snd).Nodup
  cases e : choose i with
  | none => simp [run,e]
  | some r =>
    rw [chosen i r e]
    split <;> simp [different i ((choose_iff ..).mp e).1]

/-! The two readings with exactly the same SLP1 output are generated
from distinct case slots. The accusatory reading below targets the
profession. Changing the fault to an unrelated ground blocks formation. -/

open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

private def barber : Support := ⟨11,[n,.aa,p,i,t,a],0,7,3,41⟩
private def bad : Support := ⟨12,[p,.aa,p,a],0,7,3,42⟩
private def censured : Input :=
  {topic := barber,other := bad,faults := [41],artisan := true}
private def owner : Input :=
  {censured with other := {bad with slot := 15,ref := 8},gen := {links := [(12,11)]}}

theorem barber_pair :
    grammar.outputs censured =
      [("pApanApita",[.high,.low,.low,.low,.low]),("pApanApita",[.low,.low,.low,.low,.high])] ∧
    grammar.outputs owner = [("pApanApita",[.low,.low,.low,.low,.high])] := by decide

theorem other_blame :
    run {censured with other := {bad with stem := [a,«ṇ»,a,k,a]}} =
      [((.blameFirst,.last),"aRakanApita",[.low,.low,.low,.low,.low,.high])] ∧
    run {censured with
      topic := {barber with stem := [v,ai,y,.aa,k,a,r,a,«ṇ»,a]},
      other := {bad with stem := [kh,a,s,.uu,c,i]},artisan := false} =
      [((.topicFirst,.last),"vEyAkaraRaKasUci",
        [.low,.low,.low,.low,.low,.low,.low,.high])] := by
  constructor <;> decide

theorem controls :
    run {censured with faults := [40]} = [] ∧
    run {censured with other := {bad with ref := 8}} = [] ∧
    run {censured with other := {bad with slot := 3}} = [] ∧
    run {owner with gen := {links := [(12,10)]}} = [] ∧
    run {censured with artisan := false} =
      [((.blameFirst,.last),"pApanApita",[.low,.low,.low,.low,.high])] := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

end Panini.Whole.ChargeJoin
