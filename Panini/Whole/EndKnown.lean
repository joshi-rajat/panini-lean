import Panini.Whole.HymnPast
import Panini.Whole.LostStop
import Panini.Whole.KrtRole
import Panini.Whole.Nominal
import Panini.Certified.AugmentBans

/-!
# The same man as famous or merely found

Kāśikā 8.2.58 contrasts *vitto 'yaṃ manuṣyaḥ* with *vinnaḥ*.
Nyāsa specifies karmaṇi niṣṭhā. Bālamanoramā has the example of
a captured thief. Here public repute and apprehension are meanings
expressed of the selected participant, not facts inferred about him.
We require exactly one in his predication. The lists can mention
other people. Wealth, compounds, prefixes and special senses of kta
are outside this masculine fragment.

The decisive bridge is explicit in the last paragraph of Nyāsa 8.2.56.
For vid lābhe the alternative iṭ at kvasu supports the ban before
niṣṭhā. The optional nasal of 56 belongs to vid vicāraṇe. Thus a
mere finding gives nn by 42, whereas repute keeps dt by 58, before
devoicing. Follow this reading even where later accounts differ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm

Assume the analysed root vid with its lexical identity, ordinary
transitive use, supplied patient and actor, and no beginning reading.
The original unaccented affix phones are checked. HymnPast's Vedic
active comparison is independent of the ordinary kta event. The two
perfect proposals are inspected at the vas boundary, before num etc.
The vid jñāne control has no direct route here. Its separate augmented
participle is outside scope. LostStop assumes direct contact for other
roots. DebtStem concerns ṛ. Neither supplies this sense-dependent edit.

The external agreement case and cardinality are supplied. Inflect
the resulting adjective as an ordinary short-a masculine at pause.
This is a factorization by stem and ending. No earlier choice of
case, number or meaning can inspect the later consonant edit.
The nominative singulars render the commentary contrast at pause.
Other cells below are predictions, without accent or external sandhi.
-/

namespace Panini.Whole.EndKnown
open Batch Certified Derivation
abbrev Text := List Char

inductive Entry where
  | gain | knowledge
  deriving DecidableEq

def source : Entry → HymnPast.Entry
  | .gain => .obtain
  | .knowledge => .know

def key : Entry → String
  | .gain => "vid.acquire"
  | .knowledge => "vid.know"

/-- An independent past Vedic context with an agent reading. Use the
actual host after the reduplication decision and the full offered suffix. -/
def compareAt (e : Entry) : AugmentBans.Trace :=
  let w := source e
  let h := HymnPast.base w
  let p := HymnPast.code h
  let proposals := if HymnPast.licensed ⟨w,LostStop.past,.chandas,.agent⟩ then
      ([false,true].filter (HymnPast.permits w h)).map fun b =>
        p ++ (HymnPast.trial w h b).out
    else []
  ⟨.lex (key e),none,String.mk p,"vas",proposals⟩

theorem comparison (e : Entry) :
    (compareAt e).proposals =
      if e = .gain then ["vividvas".toList,"vividivas".toList]
      else ["vividvas".toList] := by
  have past : Tense.Past LostStop.past := (Tense.past_iff _).mp rfl
  have yes := (HymnPast.licensed_iff ⟨source e,LostStop.past,.chandas,.agent⟩).mpr
    ⟨past,rfl,.inl rfl⟩
  simp only [compareAt,yes,if_true,List.filter_cons,HymnPast.permits_iff,
    HymnPast.WithIt]
  cases e <;> simp [source,HymnPast.base_eq] <;> decide

def boundary (e : Entry) (s : Text) : AugmentBans.Input :=
  {AugmentBans.kta (key e) "vid" with suffix := String.mk s, traces := [compareAt e]}

def bare (e : Entry) (s : Text) :=
  AugmentBans.run AugmentBans.variableIt (AugmentBans.trial (boundary e s))

open AugmentBans in
-- connects: Panini.Whole.HymnPast | Panini.Certified.AugmentBans | bare_iff_gain | Both variants must survive on the same perfect host of the same lexical entry before they can bar a different suffix's iṭ.
theorem bare_iff_gain (e : Entry) (s : Text) : bare e s = true ↔ e = .gain := by
  rw [bare,exactVariableIt.iff_spec,VariableIt]
  have n : Nistha (boundary e s) := .inl rfl
  have ok : Bare (trial (boundary e s)) := (bare_iff _).mp rfl
  change (Nistha (boundary e s) ∧
    (∃ t ∈ [compareAt e], Varies (boundary e s) t) ∧ Bare (trial (boundary e s))) ↔ _
  have k : (compareAt e).source = (boundary e s).root := rfl
  have g : (compareAt e).governor = none := rfl
  simp only [n,ok,true_and,and_true,List.mem_singleton,exists_eq_left,Varies,
    k,g,reduceCtorEq,false_implies,implies_true,comparison]
  cases e <;> decide

structure Input where
  root : Entry
  time : Tense.Calendar
  phones : List B008.Phone
  event : Nat
  actor : Nat
  patient : Nat
  seat : KrtRole.Seat
  repute : List Nat
  capture : List Nat
  cas : B063.Case
  count : Nat

def focus (x : Input) := match x.seat with
  | .actor => x.actor
  | .patient => x.patient

def roleFrame (x : Input) : KrtRole.Frame :=
  {family := .kta .past, verb := {key := if x.root = .gain then .other else .vidKnow},
   stem := "vid", valency := .objectIntended, event := x.event,
   actor := x.actor, patient := x.patient}

def heard (x : Input) : Text := (Markers.spell (Markers.audible (LostStop.scan x.phones))).toList

def Named (x : Input) := x.patient ∈ x.repute
def Found (x : Input) := x.patient ∈ x.capture

def Eligible (x : Input) :=
  Tense.Past x.time ∧ x.seat = .patient ∧ x.phones = LostStop.taught .kta ∧
  0 < x.count ∧ ((Named x ∧ ¬Found x) ∨ (Found x ∧ ¬Named x))

def enable (x : Input) :=
  Tense.nistha {time := x.time, result := .give .kta} &&
  (KrtRole.roles (roleFrame x)).contains x.seat.denotes &&
  decide (LostStop.scan x.phones = LostStop.expected .kta) &&
  decide (0 < x.count) &&
  (x.repute.contains (focus x) != x.capture.contains (focus x))

theorem role_iff (x : Input) :
    x.seat.denotes ∈ KrtRole.roles (roleFrame x) ↔ x.seat = .patient := by
  rw [KrtRole.roles_iff]
  cases r : x.root <;> cases e : x.seat <;>
    simp [KrtRole.Meaning,KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,
      KrtRole.Seat.denotes,roleFrame,r]

-- connects: Panini.Whole.LostStop | Panini.Whole.KrtRole | enable_iff | The marked suffix is admitted only on a past event and a denotation licensed for this very seat.
theorem enable_iff (x : Input) : enable x = true ↔ Eligible x := by
  have p : Tense.nistha {time := x.time, result := .give .kta} = true ↔ Tense.Past x.time := by
    rw [Tense.exactNistha.iff_spec]
    exact ⟨fun h => h.1, fun h => ⟨h,.inl rfl⟩⟩
  simp only [enable,Bool.and_eq_true,p,List.contains_iff_mem,role_iff,decide_eq_true_eq,
    LostStop.scan_iff,Eligible,and_assoc]
  cases h : x.seat with
  | actor => simp
  | patient =>
    have q : (x.repute.contains x.patient != x.capture.contains x.patient) = true ↔
        (Named x ∧ ¬Found x) ∨ (Found x ∧ ¬Named x) := by
      simp only [Named,Found,← List.contains_iff_mem]
      cases x.repute.contains x.patient <;> cases x.capture.contains x.patient <;> decide
    simp only [focus,h,q]

def ta : Text := ['t','a']

theorem residue (x : Input) (h : enable x = true) : heard x = ta := by
  rw [heard,((enable_iff _).mp h).2.2.1]
  rfl

def site (x : Input) (s : Text) : FinalConsonants.Frame :=
  {key := if x.root = .gain then "vid.lABa" else "vid.jYAna",
   lead := ['v','i'], last := 'd', ending := LostStop.ending s,
   intervening := if bare x.root s then [] else ['i'],
   meanings := if x.repute.contains (focus x) then [.recognized] else []}

def dt (s : Text) := ['v','i','d'] ++ s
def nn (s : Text) := ['v','i','n','n'] ++ s.tail

open FinalConsonants in
def special (x : Input) (s : Text) := test (operations .vitta) ⟨site x s,dt s⟩

open FinalConsonants in
def normal (x : Input) (s : Text) := test (operations .contact) ⟨site x s,nn s⟩

def join (x : Input) (s : Text) : Option Text :=
  if special x s then some (dt s)
  else if normal x s then some (nn s) else none

open FinalConsonants in
theorem normal_iff (x : Input) : normal x ta = true ↔ x.root = .gain := by
  rw [normal,exactContact.iff_spec]
  by_cases h : x.root = .gain <;>
    simp [prescription,site,bare_iff_gain,h,authorized,contactForm,LostStop.ending,nn,ta]

open FinalConsonants in
-- connects: Panini.Certified.AugmentBans | Panini.Certified.FinalConsonants | special_iff | A reputation attributed to this patient can retain the stop only at the direct junction justified by the lexical iṭ comparison.
theorem special_iff (x : Input) (p : x.seat = .patient) :
    special x ta = true ↔ x.root = .gain ∧ Named x := by
  rw [special,exactVitta.iff_spec]
  by_cases h : x.root = .gain <;> by_cases a : x.patient ∈ x.repute <;>
    simp [prescription,site,bare_iff_gain,h,authorized,contactForm,LostStop.ending,
      dt,ta,focus,p,Named,a]

/-- Both local licenses exist. A union of their results would overgenerate. -/
theorem priority (x : Input) (e : enable x = true) (r : x.root = .gain) (a : Named x) :
    normal x (heard x) = true ∧ special x (heard x) = true ∧
    join x (heard x) = some "vidta".toList ∧ join x (heard x) ≠ some "vinna".toList := by
  rw [residue x e]
  have v := (special_iff x ((enable_iff _).mp e).2.1).mpr ⟨r,a⟩
  refine ⟨(normal_iff _).mpr r,v,?_⟩
  rw [join,if_pos v]
  exact ⟨rfl,by decide⟩

/-- Read the surviving root coda and its actual right context, in the
alphabet d,n,t,a occurring from the coda on. -/
def pronounce : Text → String
  | u :: v :: d :: rest =>
    let hard := ConsonantChoice.hardContact
      {x := LostStop.sound d, right := rest.map LostStop.sound, out := .t}
    String.mk (u :: v :: (if hard then 't' else d) :: rest)
  | w => String.mk w

open ConsonantChoice in
theorem contact :
    pronounce (dt ta) = "vitta" ∧ pronounce (nn ta) = "vinna" := by
  simp [pronounce,dt,nn,ta,exactHard.iff_spec,HardContactSpec,Car,LostStop.sound]
  all_goals rfl

def request (x : Input) (stem : String) : Nominal.Request :=
  ⟨stem,.masc,x.cas,x.count⟩

abbrev Trace := Text × Text

def prepare (x : Input) : Option (Trace × Nominal.Request) :=
  if enable x then
    let s := heard x
    (join x s).map fun w => ((s,w),request x (pronounce w))
  else none

def Domain (x : Input) := Eligible x ∧ x.root = .gain

def Admits (x : Input) (z : Trace) (m : Nominal.Request) :=
  Domain x ∧ z.1 = ['t','a'] ∧
    ((Named x ∧ z.2 = "vidta".toList ∧ m = request x "vitta") ∨
     (Found x ∧ z.2 = "vinna".toList ∧ m = request x "vinna"))

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | prepare_iff | Only the particular dt retained by the lexical reading feeds devoicing, whereas the ordinary finding has already lost both stops.
theorem prepare_iff (x : Input) (z : Trace) (m : Nominal.Request) :
    prepare x = some (z,m) ↔ Admits x z m := by
  rcases z with ⟨s,w⟩
  by_cases h : enable x = true
  · have g := (enable_iff _).mp h
    rw [prepare,if_pos h,residue x h]
    dsimp only
    rw [join]
    simp only [Admits,Domain,g,true_and]
    have v := special_iff x g.2.1
    by_cases r : x.root = .gain
    · rcases g.2.2.2.2 with ⟨u,k⟩ | ⟨u,k⟩
      · rw [if_pos (v.mpr ⟨r,u⟩)]
        change some ((ta,dt ta),request x (pronounce (dt ta))) = _ ↔ _
        rw [contact.1,show dt ta = "vidta".toList from rfl]
        simp [r,u,k,ta,eq_comm (a := s),eq_comm (a := w),eq_comm (a := m),and_assoc]
      · rw [if_neg (fun hv => k (v.mp hv).2),if_pos ((normal_iff _).mpr r)]
        change some ((ta,nn ta),request x (pronounce (nn ta))) = _ ↔ _
        rw [contact.2,show nn ta = "vinna".toList from rfl]
        simp [r,u,k,ta,eq_comm (a := s),eq_comm (a := w),eq_comm (a := m),and_assoc]
    · rw [if_neg (fun hv => r (v.mp hv).1),if_neg (mt (normal_iff x).mp r)]
      simp [r]
  · simp [prepare,h,Admits,Domain,← enable_iff]

theorem witness (x : Input) (h : Domain x) :
    ∃ z m, prepare x = some (z,m) := by
  rcases h.1.2.2.2.2 with ⟨u,_⟩ | ⟨u,_⟩
  · exact ⟨(ta,"vidta".toList),request x "vitta",
      (prepare_iff _ _ _).mpr ⟨h,rfl,.inl ⟨u,rfl,rfl⟩⟩⟩
  · exact ⟨(ta,"vinna".toList),request x "vinna",
      (prepare_iff _ _ _).mpr ⟨h,rfl,.inr ⟨u,rfl,rfl⟩⟩⟩

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Admits
  run x := (prepare x).toList
  checked x z m := by rw [Option.mem_toList,Option.mem_def,prepare_iff]
  progress x := by
    simp only [← prepare_iff]
    exact ⟨witness x,fun ⟨z,m,h⟩ => ((prepare_iff x z m).mp h).1⟩

theorem safe : formation.Feeds (Nominal.grammar false) := by
  rintro x z m h
  change Admits x z m at h
  change Nominal.Domain m
  obtain ⟨g,_,a⟩ := h
  rcases a with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact ⟨⟨"vitt",(Nominal.parse_iff _ _).mp rfl⟩,g.1.2.2.2.1⟩
  · exact ⟨⟨"vinn",(Nominal.parse_iff _ _).mp rfl⟩,g.1.2.2.2.1⟩

def grammar := formation.chain (Nominal.grammar false) safe

-- connects: Panini.Certified.FinalConsonants | Panini.Whole.Nominal | sound_complete | Transfer the surviving dental pair and every agreement feature to the full licensed inflection history.
theorem sound_complete (x : Input) (z : Trace) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((z,m,h),w) ∈ grammar.run x ↔ Admits x z m ∧ Nominal.Licenses m h w :=
  grammar.checked x (z,m,h) w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues (x : Input) (z : Trace) (m : Nominal.Request) (p : prepare x = some (z,m)) :
    ∃ h w, ((z,m,h),w) ∈ grammar.run x :=
  formation.continues _ safe ((formation.checked x z m).mpr ((prepare_iff _ _ _).mp p))

/-- Each finite list is scanned structurally. Two comparison candidates,
one surviving stem, and at most two realizations at pause. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change (((prepare x).toList.map Prod.snd).flatMap _).length ≤ 2
  cases e : prepare x with
  | none => simp
  | some p =>
    rcases p with ⟨z,m⟩
    have g : Nominal.Domain m := safe x z m ((prepare_iff _ _ _).mp e)
    obtain ⟨⟨b,l⟩,n⟩ := g
    obtain ⟨k,r⟩ := (Alternating.has_number _).mp n
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Pass.outputs,List.length_map]
    rw [Nominal.multiplicity false m b k l r]
    split <;> decide

def reputed : Input :=
  ⟨.gain,LostStop.past,LostStop.taught .kta,9,1,2,.patient,[2],[1],.nom,1⟩

def obtained : Input := {reputed with repute := [1], capture := [2]}

theorem contrast :
    grammar.outputs reputed = ["vittaḥ"] ∧ grammar.outputs obtained = ["vinnaḥ"] ∧
    grammar.outputs {reputed with cas := .instr, count := 3} = ["vittaiḥ"] ∧
    grammar.outputs {obtained with cas := .instr, count := 3} = ["vinnaiḥ"] ∧
    grammar.outputs {reputed with cas := .abl} = ["vittāt","vittād"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.run {reputed with root := .knowledge} = [] ∧
    grammar.run {reputed with seat := .actor} = [] ∧
    grammar.run {reputed with capture := [2]} = [] ∧
    grammar.run {reputed with repute := [1]} = [] ∧
    grammar.run {reputed with phones := LostStop.taught .ktavatu} = [] ∧
    grammar.run {reputed with phones := [LostStop.t,B008.oral .a]} = [] ∧
    grammar.run {reputed with time := {LostStop.past with more := [⟨7,some 1⟩]}} = [] ∧
    grammar.run {reputed with count := 0} = [] ∧
    "vinnaḥ" ∉ grammar.outputs reputed ∧ "vittaḥ" ∉ grammar.outputs obtained := by
  rw [contrast.1,contrast.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.EndKnown
