import Panini.Whole.GatherKrt
import Panini.Whole.AgeStem
import Panini.Certified.AffixCompetition
import Panini.Certified.Absolutives
import Panini.Derivation.Markers
import Panini.Derivation.Feminine

/-!
# The object of duh and the feminine of the agent

Kāśikā 3.2.70 prescribes kap and final gh, and gives kāmadughā dhenuḥ.
Bālamanoramā and Tattvabodhinī give the paraphrase kāmaṃ dogdhi.
The intended yield is construed as a primary object. This study follows
that reading. The other direct cells are predictions, as are extensions
to other supplied combining forms. No claim that each is in use.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm

Compare 3.2.1 and 70 **within the object construction**. On that
projection 70 adds a root restriction. I apply Kāśikā's same-form
principle from 3.1.94 to the two marker-free a residues here. Its own
example compares ka with aṇ. This is a restricted application of the
principle, without asserting that 70 demands karman for every upapada.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm

The parsed k of kap excludes the otherwise well-formed light penult
guṇa. The identity of the contributor of final a then determines whether
4.1.15 supplants the ordinary ṭāp of 4.1.4. The feminine suffix survives
as grammatical information through the direct cases at pause.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.18.htm

Ordinary unprefixed duh only. The speaker supplies the event graph,
rankings of intended attainments, reference of the feminine description,
and outer direct case and number. Assume an ordinary simple first member
in its IAST combining form with final short a, i or u, internal case loss,
unchanged contact before d, no independent exception or other competitor,
a principal suffix, and no accent or external sandhi. Other roots and
other grounds for the object designation are outside this comparison.

GatherKrt supplies the object test before any hṛ-specific operation.
OfferingKrt studies Vedic vah. FixedKrt takes duh in object predication
with ṇyat. MakeKrt studies kṛ. None follows this gh replacement into
a blocked grade and the six direct cells of the feminine agent.
-/

namespace Panini.Whole.FoodKrt

open Batch Certified Derivation
open B008 (Phone oral)
open B160 (Direct Count)
open FeminineDerivations

structure Reading where
  scene : B015.Scene
  actor : Nat
  thing : Nat
  verb : Nat
  rank : Nat → Relations.Scale
  links : List (Nat × Nat)
  finite : List Nat := []
  noun : GatherKrt.Noun
  root : String
  named : Nat
  row : Direct
  number : Count

/-- The reused dependency test sees no hṛ frame or prefix. Its reference
effect list is empty so that 1.4.50 cannot supply the object. -/
def event (x : Reading) : GatherKrt.Reading :=
  {scene := x.scene, actor := x.actor, thing := x.thing, verb := x.verb,
   rank := x.rank, links := x.links, finite := x.finite, noun := x.noun,
   habitual := false}

def linked (x : Reading) := ClassMarkers.designate (GatherKrt.mention (event x))

def Goal (x : Reading) :=
  x.thing ∈ x.scene.participants ∧ Relations.Principal x.scene x.actor ∧
  0 < x.rank x.actor x.thing ∧
  ∀ y ∈ x.scene.participants, x.rank x.actor y ≤ x.rank x.actor x.thing

def Object (x : Reading) := Goal x ∧ (x.thing,x.verb) ∈ x.links

theorem linked_iff (x : Reading) : linked x = true ↔ Object x := by
  rw [linked,GatherKrt.directed]
  simp [GatherKrt.Object,event,ObjectsFromEvents.Mimics,Goal,Object]

def Context (x : Reading) :=
  x.noun.body ≠ "" ∧ x.thing ≠ x.actor ∧ x.thing ≠ x.verb ∧
  x.thing ∉ x.finite ∧ x.verb ∉ x.finite ∧ Object x ∧ x.named = x.actor

def Domain (x : Reading) := Context x ∧ x.root = "duh"

inductive Affix where | an | kap
  deriving DecidableEq

def citation : Affix → List Phone
  | .an => [oral .a,.c (.stop .retroflex .nasal)]
  | .kap => [.c (.stop .velar .voiceless),oral .a,AgeStem.pSound]

def name (a : Affix) := Markers.spell (citation a)
def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def blocks (a : Affix) := (log a).map (ItMarkers.block ∘ Markers.Event.piece)
def body (a : Affix) := Markers.spell (AffixCompetition.retained (blocks a))
def lost (a : Affix) := (Markers.spell (Markers.deleted (log a))).toList

theorem inventory (a : Affix) :
    Markers.source (log a) = citation a ∧
    ItMarkers.deletionSpec ⟨blocks a,Markers.audible (log a)⟩ ∧
    AffixCompetition.retained (blocks a) = Markers.audible (log a) ∧
    body a = "a" ∧ lost a = (if a = .kap then ['k','p'] else ['ṇ']) := by
  refine ⟨(Markers.accounting _ _).1,(ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_,?_⟩
  all_goals cases a <;> rfl

def general (x : Reading) : AgentNouns.Frame :=
  {base := .root x.root, word := x.noun.lemma,
   link := if linked x then .object else .absent,
   meaning := if x.named == x.actor then .agent else .other}

def ordinary (x : Reading) :=
  KrtQualifications.objectAn (AgentNouns.attach (general x) (name .an))

theorem ordinary_iff (x : Reading) :
    ordinary x = true ↔ Object x ∧ x.named = x.actor := by
  have t : AgentNouns.Takes (AgentNouns.attach (general x) (name .an)) "aṇ" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  rw [ordinary,KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,
    and_iff_left t]
  simp [AgentNouns.attach,general,linked_iff]

def governor (x : Reading) : Coordination.Governor :=
  ⟨⟨⟨⟨x.thing,x.noun.lemma,none⟩,⟨x.verb,x.root,none⟩,x.links⟩,x.finite⟩,
    if ordinary x then [(x.thing,x.verb)] else []⟩

def plan (x : Reading) := Coordination.Plan.join .tatpurusa [x.thing,x.verb]

def pair (x : Reading) :=
  x.noun.body != "" && x.thing != x.actor &&
    Coordination.regular ⟨governor x,plan x⟩

theorem pair_iff (x : Reading) : pair x = true ↔ Context x := by
  have edge : (x.thing,x.verb) ∈ (governor x).upapadaOf ↔
      Object x ∧ x.named = x.actor := by simp [governor,ordinary_iff]
  rw [pair,Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne,bne_iff_ne,
    Coordination.exactUpapada.iff_spec]
  change _ ∧ ((Coordination.Compatible (governor x).context ∧
    (x.thing,x.verb) ∈ (governor x).upapadaOf) ∧ plan x = plan x) ↔ _
  rw [edge]
  constructor
  · rintro ⟨⟨b,t⟩,⟨⟨d,_,u,v⟩,h⟩,_⟩
    exact ⟨b,t,d,u,v,h⟩
  · rintro ⟨b,t,d,u,v,h,r⟩
    exact ⟨⟨b,t⟩,⟨⟨d,.inl h.2,u,v⟩,h,r⟩,rfl⟩

/-- Both the unchanged radical and the proposed final substitution are
tried. SLP1 G counts as one consonant in the next pass. -/
inductive Radical where | duh | dugh
  deriving DecidableEq

def Radical.final : Radical → Char
  | .duh => 'h'
  | .dugh => 'G'

def render (xs : List Char) : String :=
  String.join (xs.map fun c => if c = 'G' then "gh" else String.singleton c)

def Radical.word (r : Radical) := render ['d','u',r.final]

def frame (x : Reading) : RecurringActs.Frame :=
  {root := x.root, actor := x.actor, nominalId := x.thing,
   u := if linked x then .nominal x.noun.lemma .object .particular else .bare,
   meaning := if x.named == x.actor then .agent else .other}

def special (x : Reading) (r : Radical) :=
  RecurringActs.milk (RecurringActs.attachAs (frame x) r.word (name .kap))

-- connects: Panini.Whole.GatherKrt | Panini.Certified.RecurringActs | special_iff | The ranking and directed dependency supply the nominal companion to the rule that also tests the proposed radical.
theorem special_iff (x : Reading) (r : Radical) :
    special x r = true ↔
      Object x ∧ x.named = x.actor ∧ x.root = "duh" ∧ r = .dugh := by
  have companion : RecurringActs.CompanionSet (frame x) ↔ Object x := by
    rw [← RecurringActs.companion_iff]
    by_cases h : Object x <;> simp [RecurringActs.companion,frame,linked_iff,h]
  have shape : RecurringActs.TakesAs
      (RecurringActs.attachAs (frame x) r.word (name .kap)) "dugh" "kap" ↔ r = .dugh := by
    simp only [RecurringActs.TakesAs,RecurringActs.formation_iff,RecurringActs.attachAs,
      RecurringActs.Decision.grant.injEq]
    cases r
    · simp [RecurringActs.build,frame,show Radical.duh.word = "duh" from rfl]
    · exact iff_of_true ⟨_,rfl,rfl⟩ rfl
  rw [special,RecurringActs.exactMilk.iff_spec,RecurringActs.MilkSpec,shape]
  change RecurringActs.Agent (frame x) ∧ RecurringActs.CompanionSet (frame x) ∧
    x.root = "duh" ∧ r = .dugh ↔ _
  rw [companion]
  have a : RecurringActs.Agent (frame x) ↔ x.named = x.actor := by
    simp [RecurringActs.Agent,frame]
  rw [a,and_left_comm]

/-! The two proposal domains have already been restricted to a confirmed
agent with object. On this domain only the lexical extra condition is left. -/

open AffixCompetition in
def rule (a : Affix) : Prescription :=
  let n := if a = .kap then 70 else 1
  let cond : Conditions := if a = .kap then [[.rootClass "duh"]] else [[]]
  ⟨⟨⟨name a,⟨3,2,n⟩,false⟩,blocks a,.direct⟩,cond⟩

def site (x : Reading) : AffixCompetition.Site :=
  ⟨[.nominal x.noun.lemma],.verbal x.root,[.rootClass x.root]⟩

open AffixCompetition in
def survives (x : Reading) (a : Affix) :=
  resolve ⟨.localRule,site x,rule .kap,rule .an,adjoin (site x) (rule a).suffix⟩

open AffixCompetition in
theorem only_kap (x : Reading) (h : x.root = "duh") (a : Affix) :
    survives x a = true ↔ a = .kap := by
  have c : Conflict (site x) (rule .kap) (rule .an) := by
    apply (conflict_iff ..).mp
    unfold site
    rw [h]
    rfl
  have no : ¬ Freedom .localRule (rule .kap).suffix (rule .an).suffix := by
    intro f
    exact f.1 ⟨[oral .a],(retained_iff ..).mp rfl,(retained_iff ..).mp rfl⟩
  rw [survives,generalOrSpecific _ _ _ _ _ c]
  simp only [no,false_and,or_false,bears_iff,adjoin,site,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,List.cons.injEq,true_and,
    and_true,AffixCompetition.Component.ending.injEq]
  cases a <;> decide

structure Base where
  member : String
  radical : Radical
  affix : Affix
  row : Direct
  number : Count
  deriving DecidableEq

def carry (x : Reading) (r : Radical) (a : Affix) : Base :=
  ⟨x.noun.lemma,if a = .an then .duh else r,a,x.row,x.number⟩

def start (x : Reading) : List (Coordination.Plan × Base) :=
  if pair x then
    ([Radical.duh,.dugh].filter (special x)).flatMap fun r =>
      ([Affix.an,.kap].filter (survives x)).map fun a => (plan x,carry x r a)
  else []

def accepted (x : Reading) : Base := ⟨x.noun.lemma,.dugh,.kap,x.row,x.number⟩

-- connects: Panini.Certified.RecurringActs | Panini.Certified.AffixCompetition | priority | Only the changed radical wins and the audible a of kap leaves no optional aṇ in this comparison.
theorem priority (x : Reading) (h : Domain x) :
    ordinary x = true ∧ special x .dugh = true ∧
    survives x .an = false ∧ start x = [(plan x,accepted x)] := by
  obtain ⟨c,r⟩ := h
  have joined := (pair_iff x).mpr c
  obtain ⟨_,_,_,_,_,o,t⟩ := c
  have g := (ordinary_iff x).mpr ⟨o,t⟩
  have f := (special_iff x .dugh).mpr ⟨o,t,r,rfl⟩
  have bad : special x .duh = false := by simp [← Bool.not_eq_true,special_iff]
  have no : survives x .an = false := by simp [← Bool.not_eq_true,only_kap x r]
  have yes := (only_kap x r .kap).mpr rfl
  refine ⟨g,f,no,?_⟩
  rw [start,if_pos joined]
  simp [bad,f,no,yes,accepted,carry]

theorem rejected (x : Reading) (h : ¬ Domain x) : start x = [] := by
  by_cases c : Context x
  · have n : x.root ≠ "duh" := fun r => h ⟨c,r⟩
    have bad (r) : special x r = false := by simp [← Bool.not_eq_true,special_iff,n]
    simp [start,bad]
  · simp [start,pair_iff,c]

def first : Pass Reading Coordination.Plan Base where
  accepts := Domain
  allows x p b := Domain x ∧ p = plan x ∧ b = accepted x
  run := start
  checked x p b := by
    by_cases h : Domain x
    · rw [(priority x h).2.2.2]
      simp [h]
    · simp [rejected x h,h]
  progress x := ⟨fun d => ⟨_,_,d,rfl,rfl⟩,fun ⟨_,_,d,_⟩ => d⟩

/-! Compare both histories at the next stage, including the rejected
general history as a diagnostic. The grade is tested before feminine
extension and sees a single final stop in the gh branch. -/

def designation (a : Affix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := lost a,out := [.ardhadhatuka]}

def marks (a : Affix) : List VerbAlternation.Mark :=
  (lost a).filterMap fun
    | 'k' => some .k | 'p' => some .p | 'ṇ' => some .nn | _ => none

def gradeSite (r : Radical) (a : Affix) : VerbAlternation.Site :=
  {left := ['d'],trial := 'u',right := [r.final],
   a := {cls := if Absolutives.assigns (designation a) .ardhadhatuka then .ardha else .other,
         text := (body a).toList,marks := marks a},
   out := ['d'] ++ B175.guna 'u' ++ [r.final]}

-- connects: Panini.Derivation.Markers | Panini.Certified.VerbAlternation | grade_iff | A well-formed guṇa replacement on a light syllable is blocked just for the history with erased k.
theorem grade_iff (r : Radical) (a : Affix) :
    VerbAlternation.internalRun (gradeSite r a) = true ↔ a = .an := by
  have cl : Absolutives.assigns (designation a) .ardhadhatuka = true := by
    apply (Absolutives.exactRemainder.iff_spec _).mpr
    exact ⟨rfl,rfl,by cases a <;> decide,rfl⟩
  have c : r.final ∈ B175.consonants := by cases r <;> decide
  have l : VerbAlternation.Light (gradeSite r a) := ⟨.inr (.inl rfl),_,c,rfl⟩
  have g : VerbAlternation.Graded (gradeSite r a) :=
    ⟨['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal,
    and_iff_left g,or_iff_left_of_imp (fun _ => l),and_iff_left l]
  have ms := (inventory a).2.2.2.2
  cases a <;> simp [VerbAlternation.Free,VerbAlternation.Verbal,gradeSite,cl,marks,ms]

def radical (r : Radical) (a : Affix) :=
  let q := gradeSite r a
  if VerbAlternation.internalRun q then render q.out else r.word

def front (m : Base) := m.member ++ radical m.radical m.affix

def nominal (m : Base) : Feminines.Stem :=
  {word := front m ++ body m.affix, suffixName := name m.affix}

def terminal (a : Affix) : Sources.Entry :=
  ⟨.suffix (name a) (body a),lost a,false,true⟩

def stronger (m : Base) :=
  Sources.twelve ⟨nominal m,[terminal m.affix],(nominal m).word,.ngip⟩

def select (m : Base) : Option B063.Stri :=
  if stronger m then some .ngip else if AgeStem.ordinary (nominal m) then some .tap else none

def ending : Affix → B063.Stri
  | .an => .ngip
  | .kap => .tap

-- connects: Panini.Certified.FeminineDerivations | Panini.Whole.AgeStem | feminine | Only aṇ has the technical identity needed to displace the default on the resulting a stem.
theorem feminine (m : Base) : select m = some (ending m.affix) := by
  have short : Feminines.Ends (nominal m) 'a' := by
    refine ⟨(front m).data,?_⟩
    change (front m ++ body m.affix).data = _
    rw [(inventory m.affix).2.2.2.1,String.data_append]
  have f : Feminines.Feminine (nominal m) := ⟨rfl,rfl⟩
  have d := (AgeStem.ordinary_iff _).mpr ⟨f,.inr short⟩
  have t (a : Affix) : Sources.gives (terminal a) ↔ a = .an := by
    rw [← Sources.counts_iff]
    cases a <;> decide
  have e : stronger m = true ↔ m.affix = .an := by
    simp [stronger,Sources.exactTwelve.iff_spec,Sources.twelveSpec,f,short,t]
  simp only [select,d,if_true,e]
  cases m.affix <;> rfl

def finish (m : Base) :=
  (select m).toList.flatMap fun s =>
    (Feminine.inflect (front m) s m.row m.number).map fun w => ((front m,s),w)

def segment (m : Base) :=
  m.member ++ (if m.affix = .kap then m.radical.word else render ['d','o',m.radical.final])

def form (m : Base) := segment m ++ Feminine.tail (ending m.affix) m.row m.number

-- connects: Panini.Certified.VerbAlternation | Panini.Derivation.Feminine | realization | The retained root vowel and the competing feminine suffix histories feed the full direct inflection.
theorem realization (m : Base) :
    finish m = [((segment m,ending m.affix),form m)] := by
  have h : front m = segment m := by
    simp only [front,segment,radical,grade_iff]
    cases m.affix <;> rfl
  rw [finish,feminine]
  simp [Feminine.inflect_eq,h,form]

def second : Pass Base (String × B063.Stri) String where
  accepts _ := True
  allows m t w := t = (segment m,ending m.affix) ∧ w = form m
  run := finish
  checked m t w := by simp [realization]
  progress _ := ⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => trivial⟩

theorem feeds : first.Feeds second := fun _ _ _ _ => trivial

def grammar := first.chain second feeds

theorem continues {x p m} (h : (p,m) ∈ start x) :
    ∃ t w, ((p,m,t),w) ∈ grammar.run x :=
  first.continues second feeds h

def Surface (x : Reading) (w : String) :=
  Domain x ∧ w = x.noun.lemma ++ "dugh" ++ Feminine.tail .tap x.row x.number

-- connects: Panini.Certified.RecurringActs | Panini.Certified.VerbAlternation | run_iff | The lexical gh replacement and the parsed marker of kap jointly fix the first and last sounds around u in the inflected base.
theorem run_iff (x : Reading) (p : Coordination.Plan) (m : Base)
    (t : String × B063.Stri) (w : String) :
    ((p,m,t),w) ∈ grammar.run x ↔
      Surface x w ∧ p = plan x ∧ m = accepted x ∧ t = (x.noun.lemma ++ "dugh",.tap) := by
  rw [grammar.checked]
  change (Domain x ∧ p = plan x ∧ m = accepted x) ∧
    (t = (segment m,ending m.affix) ∧ w = form m) ↔ _
  constructor
  · rintro ⟨⟨h,rfl,rfl⟩,e,v⟩
    exact ⟨⟨h,v⟩,rfl,rfl,e⟩
  · rintro ⟨⟨h,v⟩,rfl,rfl,e⟩
    exact ⟨⟨h,rfl,rfl⟩,e,v⟩

-- connects: Panini.Certified.RecurringActs | Panini.Derivation.Feminine | words_iff | Removing the entire trace still characterizes precisely the available case forms of the yield-giving agent.
theorem words_iff (x : Reading) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨p,m,t⟩,v⟩,h,rfl⟩
    exact ((run_iff ..).mp h).1
  · intro h
    exact ⟨((_,_,_),w),(run_iff ..).mpr ⟨h,rfl,rfl,rfl⟩,rfl⟩

theorem progress (x : Reading) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

/-- Two acyclic passes. The first scans finite event data, two radical
proposals and two suffixes. The second processes a single direct cell. -/
theorem bound (x : Reading) : (grammar.run x).length ≤ 1 := by
  change ((start x).flatMap fun z =>
    (finish z.2).map fun y => ((z.1,z.2,y.1),y.2)).length ≤ 1
  by_cases h : Domain x
  · simp [(priority x h).2.2.2,realization]
  · simp [rejected x h]

/-- For a fixed event and left member the spoken result determines the
number. Only the singular also distinguishes the two direct cases. -/
theorem recover (x : Reading) (w : String) (h : w ∈ grammar.outputs x)
    (d : Direct) (n : Count) :
    w ∈ grammar.outputs {x with row := d,number := n} ↔
    x.number = n ∧ (x.row = d ∨ x.number = .du ∨ x.number = .pl) := by
  obtain ⟨ok,rfl⟩ := (words_iff ..).mp h
  rw [words_iff,Surface,and_iff_right (show Domain {x with row := d,number := n} from ok)]
  change _ = x.noun.lemma ++ "dugh" ++ Feminine.tail .tap d n ↔ _
  rw [Feminine.cells_eq_iff]
  simp

def wish : Reading :=
  {scene := {participants := [1,2,3],controls := [(1,2),(1,3)]},
   actor := 1,thing := 2,verb := 4,
   rank := fun _ y => if y = 2 then 2 else 1,links := [(2,4)],
   noun := ⟨"kām",.a⟩,root := "duh",named := 1,row := .nom,number := .sg}

theorem examples :
    grammar.outputs wish = ["kāmadughā"] ∧
    grammar.outputs {wish with row := .acc} = ["kāmadughām"] ∧
    grammar.outputs {wish with number := .du} = ["kāmadughe"] ∧
    grammar.outputs {wish with row := .acc,number := .du} = ["kāmadughe"] ∧
    grammar.outputs {wish with number := .pl} = ["kāmadughāḥ"] ∧
    grammar.outputs {wish with row := .acc,number := .pl} = ["kāmadughāḥ"] := by
  decide

/-- The second stage alone would produce a different stem and a different
dual ending on the discarded aṇ path. That path is unreachable. -/
theorem contrast :
    let y := {wish with number := Count.du}
    finish (carry y .dugh .an) = [(("kāmadoh",.ngip),"kāmadohyau")] ∧
    "kāmadohyau" ∉ grammar.outputs y ∧ "kāmadoghe" ∉ grammar.outputs y ∧
    "kāmadughyau" ∉ grammar.outputs y := by
  decide

theorem controls :
    grammar.outputs {wish with links := [(4,2)]} = [] ∧
    grammar.outputs {wish with finite := [4]} = [] ∧
    grammar.outputs {wish with named := 2} = [] ∧
    grammar.outputs {wish with rank := fun _ y => if y = 3 then 2 else 1} = [] ∧
    grammar.outputs {wish with root := "dah"} = [] ∧
    "kāmaduhā" ∉ grammar.outputs wish ∧ "kāmadoghā" ∉ grammar.outputs wish := by
  decide

end Panini.Whole.FoodKrt
