import Panini.Derivation.VowelQuantity
import Panini.Derivation.ActionMeaning
import Panini.Derivation.AgentNouns
import Panini.Certified.ActionNouns
import Panini.Certified.KrtFormation
import Panini.Certified.AffixCompetition
import Panini.Whole.PartJoin

/-!
# When can a derivative of bare sṛ head a genitive compound?

Kāśikā on 3.3.17, from the gloss kālāntarasthāyī through the question
sthire iti kim, gives candanasāraḥ and khadirasāraḥ, then sartā and
sārakaḥ. Nyāsa there calls this an exception to tṛc and the like,
qualifies the agent, and identifies a ṣaṣṭhīsamāsa. The first example
is spelt with a dropped syllable in that online Nyāsa transcription.
Use the Kāśikā's complete spelling. The checked 3.3.17 distinction
agrees with VowelQuantity.contrast. Its ghañ comparison alone leaves
the fate of the ordinary agent endings and of the compound open.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm

Use the general pair and the unequal-residue reading of optional
blocking. The alternatives at an enduring agent, unjoined phrases and
the ordinary bhāva reading of sāra are predictions within this scope.
The 3.3.18 examples in the Kāśikā illustrate other roots.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm

Only the genitive construction is tested. The difference between
agentive ghañ and the two other agents matters to 2.2.16. In particular
the mere fact of agency cannot be used to reject candanasāraḥ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

Assume a semantically appropriate related nominal, a supplied case
analysis and ordinary masculine or neuter short-a inflection on the
left. The genitive expresses an ordinary association. No partitive,
object competition, game, livelihood, special lexical restoration,
abuse, kin or learning relation. The head and the compound take
masculine nominative singular. Use simple contact before s, without
additional samāsānta, pitch or sentence sandhi. Return words at pause.
Sṛ is unprefixed, in the motion reading, with no measure or special
conception, disease, fish or strength reading. Only ghañ and the
3.1.133 alternatives are compared. This excludes the dispositional
kmarac and kvarap of FamiliarKrt. We supply the ordinary absence of iṭ
at the tṛc site as in the cited sartā.
-/
namespace Panini.Whole.QuantityWitness
open Batch Certified Grammar
open Coordination (Plan)
open B063 (Count)

inductive Sense where
  | action
  | agent (named : Bool) (quality : B049.Quality)
  deriving DecidableEq

inductive Ending where
  | ghan | nvul | trc
  deriving DecidableEq

def GhanSense : Sense → Prop
  | .action => True
  | .agent _ q => q = .enduring

def Agent : Sense → Prop
  | .action => False
  | .agent .. => True

def early : Sense → B049.Meaning
  | .action => .action
  | .agent n q => .participant .agent n q

def first (s : Sense) :=
  B049.nominal ⟨.sr,none⟩ (early s) none == some .ghan

theorem first_iff (s : Sense) : first s = true ↔ GhanSense s := by
  rw [first,beq_iff_eq]
  cases s with
  | action => exact iff_true_intro rfl
  | agent n q =>
    have h := (Derivation.VowelQuantity.contrast (.count 1) n q).1
    rw [(B049.enduring_sr none q n).2] at h
    exact h

def ask (s : Sense) : ActionNouns.Query :=
  let m := match s with
    | .action => ActionNouns.Meaning.action
    | .agent n _ => .participant .agent n
  let f := match s with
    | .agent _ .enduring => [ActionNouns.Feature.durable]
    | _ => []
  ⟨{key := "sṛ", sounds := "sṛ", meaning := m, facts := f},⟨[],"sṛ",.ghan⟩⟩

-- connects: Panini.Derivation.VowelQuantity | Panini.Certified.ActionNouns | agreement | The earlier ghañ gate agrees with the union of the bhāva grant and the lasting-agent grant for every naming and quality analysis.
theorem agreement (s : Sense) :
    first s = true ↔ ActionNouns.action (ask s) = true ∨
      ActionNouns.agentGrant ActionNouns.lasting (ask s) = true := by
  rw [first_iff,ActionNouns.exactAction.iff_spec,ActionNouns.exactDurable.iff_spec]
  cases s with
  | action => exact iff_of_true trivial (.inl ⟨rfl,rfl,rfl,rfl⟩)
  | agent n q =>
    cases q <;> simp [GhanSense,ask,ActionNouns.Event,ActionNouns.Agent,
      ActionNouns.LastingAgent,ActionNouns.Gives,ActionNouns.Result]

/-! Both other agents must independently survive their comparison
with the more specific grant. Compare before vu is replaced by aka. -/
def name : Ending → String
  | .ghan => "ghañ" | .nvul => "ṇvul" | .trc => "tṛc"

def ordinary (s : Sense) (a : Ending) : KrtFormation.Query :=
  let i : KrtFormation.Input := {key := "sṛ",sounds := [.c "s",.rv],gender := .m,
                                  transitive := false}
  let r := match s with
    | .agent .. => KrtFormation.Role.agent
    | .action => .action
  ⟨i,KrtFormation.assemble i r (name a)⟩

theorem ordinary_iff (s : Sense) (a : Ending) :
    KrtFormation.run KrtFormation.agents (ordinary s a) = true ↔
      Agent s ∧ a ≠ .ghan := by
  rw [KrtFormation.exactAgents.iff_spec]
  cases s <;> cases a <;> simp [ordinary,name,Agent,KrtFormation.Parses,KrtFormation.assemble]

section
open AffixCompetition

def marked : Ending → List ItMarkers.Block
  | .ghan => [.it (.c (.stop .velar .voicedAsp)) [],.sound (B008.oral .a),
              .it (.c (.stop .palatal .nasal)) []]
  | .nvul => [.it (.c (.stop .retroflex .nasal)) [],.sound (.c .v),
              .sound (B008.oral .u),.it (.c .l) []]
  | .trc => [.sound (.c (.stop .dental .voiceless)),.sound (B008.oral .vocalicR),
             .it (.c (.stop .palatal .voiceless)) []]

def rule (a : Ending) : Prescription :=
  let source : Catalog.Ref := if a = .ghan then ⟨3,3,17⟩ else ⟨3,1,133⟩
  let d : Conditions := if a = .ghan then
    [[.sense "agent",.rootClass "sṛ",.feature "persistence" "enduring"]]
    else [[.sense "agent"]]
  ⟨⟨⟨name a,source,false⟩,marked a,.direct⟩,d⟩

/-- Called only on the intersection of the agent grants. -/
def encounter : Site :=
  ⟨[],.verbal "sṛ",[.sense "agent",.rootClass "sṛ",.feature "persistence" "enduring"]⟩

def trial (a : Ending) : Contest :=
  ⟨.withParibhasas,encounter,rule .ghan,rule a,adjoin encounter (rule a).suffix⟩

theorem unequal (a : Ending) (h : a ≠ .ghan) : resolve (trial a) = true := by
  have c : Conflict encounter (rule .ghan) (rule a) := by
    apply (conflict_iff ..).mp
    cases a <;> first | contradiction | rfl
  have f : Freedom .withParibhasas (rule .ghan).suffix (rule a).suffix := by
    apply (relax_iff ..).mp
    cases a <;> first | contradiction | rfl
  exact (generalOrSpecific _ _ _ _ _ c).mpr (.inr ⟨f,(bears_iff ..).mpr rfl⟩)

end

def licenses (s : Sense) (a : Ending) :=
  if a = .ghan then first s else
    KrtFormation.run KrtFormation.agents (ordinary s a) &&
      (!first s || AffixCompetition.resolve (trial a))

def Permits (s : Sense) (a : Ending) :=
  if a = .ghan then GhanSense s else Agent s

-- connects: Panini.Certified.KrtFormation | Panini.Certified.AffixCompetition | licenses_iff | The ordinary proposals remain possible at an enduring agent through the unequal residue comparison with ghañ.
theorem licenses_iff (s : Sense) (a : Ending) :
    licenses s a = true ↔ Permits s a := by
  by_cases e : a = .ghan
  · simp [licenses,e,first_iff,Permits]
  · simp [licenses,e,ordinary_iff,unequal a e,Permits]

/-! The same short-ṛ root enters both earlier stem computations.
Use the general pair directly, outside the small sample lexicon of
AgentNouns.generals. KrtFormation above supplies the lexical grant. -/
def pair := Derivation.AgentNouns.general "" (Derivation.ActionMeaning.Root.text .sr).data

theorem pair_eq : pair = [⟨.nvul,"sAraka"⟩,⟨.trc,"sartf"⟩] :=
  (Derivation.AgentNouns.liquid_pair ['s'] "").2.2

def base : Ending → String
  | .ghan => String.mk (Derivation.ActionMeaning.member .sr .ghan)
  | .nvul => (pair[0]'(by rw [pair_eq]; decide)).slp
  | .trc => (pair[1]'(by rw [pair_eq]; decide)).slp

def stem (a : Ending) := (Derivation.AgentNouns.spell (base a)).getD ""

def citation : Ending → String
  | .ghan => "sāra" | .nvul => "sāraka" | .trc => "sartṛ"

-- connects: Panini.Derivation.ActionMeaning | Panini.Derivation.AgentNouns | radicals | Ghañ and ṇvul share the strong radical sār while tṛc has sar.
theorem radicals (a : Ending) :
    Derivation.AgentNouns.spell (base a) = some (citation a) ∧ stem a = citation a := by
  cases a <;> exact ⟨rfl,rfl⟩

structure Input where
  sense : Sense
  left : String
  gender : Paradigm.Gender
  num : Count := .sg
  cas : Option B023.Vibhakti := some .gen
  depId : Nat := 0
  headId : Nat := 1
  depRef : Nat := 0
  headRef : Nat := 1
  links : List (Nat × Nat) := [(0,1)]

def Domain (x : Input) :=
  PartJoin.Admitted x.left ∧ x.depId ≠ x.headId ∧ x.cas = some .gen ∧
    ((x.depId,x.headId) ∈ x.links ∨ (x.headId,x.depId) ∈ x.links)

def form : Ending → CompoundLimits.Formation
  | .ghan => .other | .nvul => .aka .agent | .trc => .trc

def frame (x : Input) (a : Ending) : CompoundLimits.Gen :=
  {pair := ⟨⟨x.depId,x.left,x.cas⟩,⟨x.headId,stem a,some .nom⟩,x.links⟩,
   dependentRef := x.depRef,headRef := x.headRef,formation := form a}

def plan (x : Input) (b : Bool) : Plan :=
  if b then .join .tatpurusa [x.depId,x.headId] else .separate [x.depId,x.headId]

def available (x : Input) (a : Ending) (b : Bool) :=
  (Integration.Retroflex.base? x.left).isSome &&
    (GenitiveJoin.plans (frame x a)).contains (plan x b)

def Joint (x : Input) (a : Ending) := x.headRef ≠ x.depRef ∧ a = .ghan

private theorem source (x : Input) (a : Ending) :
    PartJoin.Admitted x.left ∧ CompoundLimits.Source (frame x a) ↔ Domain x := by
  simp only [Domain,CompoundLimits.Source,Coordination.Supported,frame]
  constructor
  · rintro ⟨d,⟨i,_,_,l⟩,c⟩
    exact ⟨d,i,c,l⟩
  · rintro ⟨d,i,c,l⟩
    exact ⟨d,⟨i,⟨_,c⟩,⟨_,rfl⟩,l⟩,c⟩

theorem available_iff (x : Input) (a : Ending) (b : Bool) :
    available x a b = true ↔ Domain x ∧ (b = true → Joint x a) := by
  have adm : (Integration.Retroflex.base? x.left).isSome = true ↔ PartJoin.Admitted x.left := by
    simp [Option.isSome_iff_exists,PartJoin.Admitted,Nominal.parse_iff]
  have never : ¬ GenitiveJoin.Forced (frame x a) := by simp [GenitiveJoin.Forced,frame]
  rw [available,Bool.and_eq_true,List.contains_iff_mem,adm,← source x a,and_assoc]
  cases b with
  | false =>
    change _ ∧ GenitiveJoin.phrase (frame x a) ∈ _ ↔ _
    simp [GenitiveJoin.free_iff,never]
  | true =>
    change _ ∧ GenitiveJoin.joined (frame x a) ∈ _ ↔ _
    have ok : ¬ GenitiveJoin.Withheld (frame x a) ↔ a = .ghan := by
      cases a <;> simp [GenitiveJoin.Withheld,CompoundLimits.Listed,frame,
        (radicals _).2,form,citation]
    have bar : GenitiveJoin.Barred (frame x a) ↔ x.headRef = x.depRef := by
      cases a <;> simp [GenitiveJoin.Barred,GenitiveJoin.Present,GenitiveJoin.Place,
        CompoundLimits.Restricted,frame,form]
    simp [GenitiveJoin.join_iff,never,ok,bar,Joint]

/-! Recover both internal endings at a joined site. The genitive also
passes the retention test, which uses both actual spellings. -/

def junction (x : Input) (a : Ending) : Retention.Site :=
  {left := x.left,right := stem a,n := x.num}

def lose (x : Input) (a : Ending) (b : Bool) :=
  let place := if Quantity.extended (PartJoin.shape b) then
    RootChanges.Container.pratipadika else .external
  RootChanges.internalLuk ⟨.sup .first .sg,place,.luk⟩ &&
    (Retention.choices (junction x a)).contains none

-- connects: Panini.Whole.Retention | Panini.Certified.RootChanges | lose_iff | The internal genitive loses its ending without an aluk exception precisely when the head itself is internal.
theorem lose_iff (x : Input) (a : Ending) (b : Bool) :
    lose x a b = true ↔ b = true := by
  have r : ¬ Retention.Related (junction x a) := by
    simp [Retention.Related,junction,WordJoins.Relation]
  cases b <;>
    simp [lose,Retention.only_luk _ rfl r,RootChanges.exactInternal.iff_spec,
      RootChanges.internalSpec,Quantity.exactExtendedStem.iff_spec,Quantity.stem,PartJoin.shape]

def freeHead : Ending → List String
  | .trc => Derivation.AgentNouns.nominative ⟨.trc,base .trc⟩
  | a => PartJoin.spell (stem a) .masc .nom .sg

def spoken : Ending → String
  | .ghan => "sāraḥ" | .nvul => "sārakaḥ" | .trc => "sartā"

theorem heads (a : Ending) : freeHead a = [spoken a] := by
  cases a with
  | trc =>
    change (Derivation.AgentNouns.nNominal (['s','a','r'] ++ ['t','f']) true).filterMap
      Derivation.AgentNouns.spell = _
    rw [(Derivation.AgentNouns.n_endings _).1]
    rfl
  | ghan | nvul => rfl

private theorem admitted {l : String} (h : PartJoin.Admitted l) :
    Nominal.BaseOf (l ++ "sāra") (l ++ "sār") := by
  obtain ⟨t,eq,_,alpha⟩ := h
  have e : "sār".data = ['s','ā','r'] := rfl
  refine ⟨?_,?_,?_⟩
  · simp only [String.data_append,List.append_assoc]
    rfl
  · simp [String.data_append,e]
  · intro c hc
    simp only [String.data_append,eq,e,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at hc
    rcases hc with (u | rfl) | rfl | rfl | rfl
    · exact alpha _ u
    all_goals decide

-- connects: Panini.Whole.PartJoin | Panini.Whole.Nominal | joined | Reinflexion of the compound with derived sāra returns exactly one nominative, for any admitted left member.
theorem joined {l : String} (h : PartJoin.Admitted l) :
    PartJoin.spell (l ++ stem .ghan) .masc .nom .sg = [l ++ "sāraḥ"] := by
  have ok := (Nominal.parse_iff ..).mpr (admitted h)
  rw [(radicals _).2,PartJoin.spell,Nominal.agreement]
  change (Paradigm.derive? (l ++ "sāra") .masc .nom 1).getD [] = _
  rw [Paradigm.count_forms ok]
  change Paradigm.forms (l ++ "sār") .masc .nom .sg = _
  have tail (b : Bool) : Paradigm.tails .masc b .nom .sg = ["aḥ"] := by cases b <;> rfl
  rw [Paradigm.forms,tail,List.map_cons,List.map_nil,String.append_assoc]
  rfl

abbrev Trace := Ending × Bool

def finish (x : Input) (a : Ending) (b : Bool) : List (List String) :=
  if lose x a b then
    (PartJoin.spell (x.left ++ stem a) .masc .nom .sg).map fun w => [w]
  else
    (PartJoin.spell x.left x.gender .gen x.num).flatMap fun l =>
      (freeHead a).map fun r => [l,r]

def Licensed (x : Input) (t : Trace) :=
  Domain x ∧ Permits x.sense t.1 ∧ (t.2 = true → Joint x t.1)

/-- Independent recognition of an inflected genitive with its number.
In a compound, neither internal ending is present. -/
def Surface (x : Input) (a : Ending) (b : Bool) (ws : List String) :=
  if b then ws = [x.left ++ "sāraḥ"]
  else ∃ w, (.gen,x.num) ∈ Paradigm.analyze x.left x.gender w ∧ ws = [w,spoken a]

theorem finish_iff (x : Input) (a : Ending) (b : Bool) (ws : List String)
    (h : Licensed x (a,b)) : ws ∈ finish x a b ↔ Surface x a b ws := by
  cases b with
  | true =>
    have e : a = .ghan := (h.2.2 rfl).2
    subst a
    simp [finish,lose_iff,joined h.1.1,Surface]
  | false =>
    simp [finish,lose_iff,heads,Surface,List.mem_flatMap,PartJoin.spell_iff]

theorem one (x : Input) (a : Ending) (b : Bool) (h : Licensed x (a,b)) :
    ∃ ws, finish x a b = [ws] := by
  cases b with
  | true =>
    have e : a = .ghan := (h.2.2 rfl).2
    subst a
    simp [finish,lose_iff,joined h.1.1]
  | false =>
    obtain ⟨l,hl⟩ := PartJoin.spell_one h.1.1 x.gender .gen x.num (by decide)
    simp [finish,lose_iff,heads,hl]

def candidates : List Trace :=
  [(.ghan,false),(.ghan,true),(.nvul,false),(.nvul,true),(.trc,false),(.trc,true)]

def enabled (x : Input) (t : Trace) :=
  licenses x.sense t.1 && available x t.1 t.2

def routes (x : Input) := candidates.filter (enabled x)

theorem enabled_iff (x : Input) (t : Trace) :
    enabled x t = true ↔ Licensed x t := by
  rw [enabled,Bool.and_eq_true,licenses_iff,available_iff,Licensed,and_left_comm]

-- connects: Panini.Derivation.VowelQuantity | Panini.Whole.GenitiveJoin | routes_iff | The two agents admitted independently of ghañ lose the compound option. The enduring agent and bhāva can retain it through ghañ.
theorem routes_iff (x : Input) (t : Trace) : t ∈ routes x ↔ Licensed x t := by
  have all : t ∈ candidates := by
    rcases t with ⟨a,b⟩
    cases a <;> cases b <;> decide
  rw [routes,List.mem_filter,and_iff_right all,enabled_iff]

def run (x : Input) :=
  (routes x).flatMap fun t => (finish x t.1 t.2).map (t, ·)

def Allows (x : Input) (t : Trace) (ws : List String) :=
  Licensed x t ∧ Surface x t.1 t.2 ws

-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.PartJoin | sound_complete | The generated head and case plan control whether to recover the offered genitive from the free phrase or reinflect one compound.
theorem sound_complete (x : Input) (t : Trace) (ws : List String) :
    (t,ws) ∈ run x ↔ Allows x t ws := by
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,routes_iff]
  constructor
  · rintro ⟨u,h,v,k,rfl,rfl⟩
    exact ⟨h,(finish_iff _ _ _ _ h).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨t,h,ws,(finish_iff _ _ _ _ h).mpr k,rfl,rfl⟩

theorem continues (x : Input) (t : Trace) :
    (∃ ws, (t,ws) ∈ run x) ↔ Licensed x t := by
  constructor
  · rintro ⟨ws,h⟩
    exact ((sound_complete ..).mp h).1
  · intro h
    obtain ⟨ws,hw⟩ := one x t.1 t.2 h
    exact ⟨ws,(sound_complete ..).mpr ⟨h,(finish_iff _ _ _ _ h).mp (by simp [hw])⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ t ws, Allows x t ws := by
  simp only [← sound_complete,continues]
  constructor
  · intro d
    cases e : x.sense with
    | action => exact ⟨(.ghan,false),d,by simp [e,Permits,GhanSense],by simp⟩
    | agent n q => exact ⟨(.nvul,false),d,by simp [e,Permits,Agent],by simp⟩
  · exact fun ⟨_,h⟩ => h.1

def grammar : Pass Input Trace (List String) :=
  ⟨Domain,Allows,run,sound_complete,progress⟩

/-- Six proposals, structural scans of the input graph and spellings,
at most four retained routes and exactly one spelling for each. -/
theorem bound (x : Input) : (run x).length ≤ 4 := by
  have eq (ts : List Trace) (all : ∀ t ∈ ts, Licensed x t) :
      (ts.flatMap fun t => (finish x t.1 t.2).map (t, ·)).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons u us ih =>
      obtain ⟨w,hw⟩ := one x u.1 u.2 (all u (by simp))
      rw [List.flatMap_cons,List.length_append,List.length_map,hw,
        ih (fun t h => all t (by simp [h]))]
      simp [Nat.add_comm]
  rw [run,eq _ (fun t h => (routes_iff x t).mp h)]
  have no (a : Ending) (h : a ≠ .ghan) : enabled x (a,true) = false := by
    simp [← Bool.not_eq_true,enabled_iff,Licensed,Joint,h]
  have short : routes x =
      ([(.ghan,false),(.ghan,true),(.nvul,false),(.trc,false)] : List Trace).filter
        (enabled x) := by
    simp only [routes,candidates,List.filter_cons,no .nvul (by decide),
      no .trc (by decide),Bool.false_eq_true,if_false]
  rw [short]
  exact List.length_filter_le ..

theorem compound_iff (x : Input) :
    (∃ a ws, ((a,true),ws) ∈ run x) ↔
      Domain x ∧ x.headRef ≠ x.depRef ∧ GhanSense x.sense := by
  simp only [continues,Licensed,Joint,true_implies]
  constructor
  · rintro ⟨a,d,p,r,rfl⟩
    exact ⟨d,r,p⟩
  · rintro ⟨d,r,p⟩
    exact ⟨.ghan,d,p,r,rfl⟩

/-- A single pause word recovers the ending and the join, but the
reading can still be either the action or the enduring agent. -/
theorem one_word_iff (x : Input) (a : Ending) (b : Bool) (w : String) :
    ((a,b),[w]) ∈ run x ↔
      Domain x ∧ x.headRef ≠ x.depRef ∧ GhanSense x.sense ∧
      a = .ghan ∧ b = true ∧ w = x.left ++ "sāraḥ" := by
  rw [sound_complete]
  cases b with
  | false => simp [Allows,Surface]
  | true =>
    constructor
    · rintro ⟨⟨d,p,j⟩,e⟩
      obtain ⟨r,u⟩ := j rfl
      change a = .ghan at u
      subst a
      exact ⟨d,r,p,rfl,rfl,List.cons.inj e |>.1⟩
    · rintro ⟨d,r,p,rfl,_,rfl⟩
      exact ⟨⟨d,p,fun _ => ⟨r,rfl⟩⟩,rfl⟩

def sandal : Input :=
  {sense := .agent false .enduring,left := "candana",gender := .neuter}

def acacia : Input := {sandal with left := "khadira",gender := .masc}

/-- The Kāśikā's compounds, and its two contrastive nominatives taken
as head words. No compound is inferred from the latter citations. -/
theorem attested :
    ((.ghan,true),["candanasāraḥ"]) ∈ run sandal ∧
    ((.ghan,true),["khadirasāraḥ"]) ∈ run acacia ∧
    freeHead .trc = ["sartā"] ∧ freeHead .nvul = ["sārakaḥ"] := by
  refine ⟨(sound_complete ..).mpr ?_,(sound_complete ..).mpr ?_,heads _,heads _⟩
  · exact ⟨⟨⟨⟨"candan",(Nominal.parse_iff ..).mp rfl⟩,by decide,rfl,.inl (by decide)⟩,
      rfl,fun _ => ⟨by decide,rfl⟩⟩,rfl⟩
  · exact ⟨⟨⟨⟨"khadir",(Nominal.parse_iff ..).mp rfl⟩,by decide,rfl,.inl (by decide)⟩,
      rfl,fun _ => ⟨by decide,rfl⟩⟩,rfl⟩

/-- Predictions. Change the reading alone, preserving all occurrence,
reference, dependency, case, number and lexical evidence. -/
theorem contrasts :
    run {sandal with sense := .agent false .ordinary} =
      [((.nvul,false),["candanasya","sārakaḥ"]),((.trc,false),["candanasya","sartā"])] ∧
    run {sandal with sense := .action} =
      [((.ghan,false),["candanasya","sāraḥ"]),((.ghan,true),["candanasāraḥ"])] ∧
    (run sandal).length = 4 := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    (¬ ∃ a ws, ((a,true),ws) ∈ run {sandal with sense := .agent false .ordinary}) ∧
    (¬ ∃ a ws, ((a,true),ws) ∈ run {sandal with headRef := 0}) ∧
    run {sandal with cas := some .abl} = [] ∧
    run {sandal with links := [(0,2),(1,2)]} = [] := by
  rw [compound_iff,compound_iff]
  refine ⟨fun h => ?_,fun h => h.2.1 rfl,rfl,rfl⟩
  exact (by decide : B049.Quality.ordinary ≠ .enduring) h.2.2

end Panini.Whole.QuantityWitness
