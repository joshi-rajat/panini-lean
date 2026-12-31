import Panini.Whole.GhuScope
import Panini.Whole.ObjectsFromEvents
import Panini.Whole.UniqueRow
import Panini.Whole.NearGlide

/-!
# An addressed imperative followed by a counted flower

Ordinary active loṭ, with the choices of GhuScope. The act is already
analyzed as transitive, outside special voice and case contexts. An
unprefixed direct-contact verb precedes its object in saṃhitā, with a
pause after the noun. The actor of the command is the owner of the
ranking, and only an unexpressed, distinct, positively maximal object
of this very event is admitted. The object may be dual or plural even
though the actor is singular. The expressions record semantic discharge.

Unlike the noun-first Oblation study this tests the surviving i of hi.
The actual accusative after that i either starts with another i, which
requires contraction, or with u, which permits both a glide and hiatus.
The noun's own final e in the dual is on the far side of the contact.
Output is concatenated IAST, without accent or later consonant changes.
Exclude metrical options, pluta, tātaṅ, fixed compounds, sit on the
right, incidental objects, competing cases and other orders. No claim
that these constructed utterances occur in a particular text.

* Kāśikā on the dāp exclusion and on dehi and dhehi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.20.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.119.htm
* Kāśikā on the actor's chief object and on unexpressed karman
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* Neuter readings of utpala and indīvara, supplied as ordinary stems
  https://www.bodharesearch.in/library/sections/words/utpala
  https://www.bodharesearch.in/library/sections/words/indivara
* Kāśikā and Nyāsa on different vowels, the priority of merger,
  and the optional Śākalya reading, using the Kāśikā numbering
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* For the second noun's plural compare Kāśikā on ṇatva across a vowel
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.ImperativeEnd
open Batch Certified Grammar Integration
open B063 (Count Case)
open Nominal (Numbered)

inductive Flower where
  | utpala | indivara
  deriving DecidableEq

def lemmaOf : Flower → String
  | .utpala => "utpala"
  | .indivara => "indīvara"

structure Input where
  verb : GhuScope.Input
  predicate : Nat
  scene : B015.Scene
  target : Nat
  priority : Nat → Relations.Scale
  flower : Flower
  count : Nat
  marks : List CaseAssignment.Expression := []

def actor (x : Input) := x.verb.speech.actor.id

def Linked (x : Input) :=
  x.predicate = x.verb.speech.event ∧ x.target ≠ actor x

instance (x : Input) : Decidable (Linked x) := by unfold Linked; infer_instance

def action (x : Input) : ObjectsFromEvents.Action :=
  {scene := x.scene, target := x.target, token := x.predicate,
   grounds := .effects .other (actor x) x.priority [] [],
   marks := ⟨⟨x.verb.speech.event,actor x,.agent⟩,some .ting⟩ :: x.marks}

def noun (x : Input) : Construction.Input ObjectsFromEvents.Action :=
  ⟨action x,lemmaOf x.flower,.neuter,x.count⟩

def Chief (x : Input) :=
  x.target ∈ x.scene.participants ∧ Relations.Principal x.scene (actor x) ∧
    0 < x.priority (actor x) x.target ∧
    ∀ j ∈ x.scene.participants, x.priority (actor x) j ≤ x.priority (actor x) x.target

def Free (x : Input) :=
  CaseAssignment.Unexpressed ⟨⟨x.predicate,x.target,.object⟩,x.marks⟩

def plan := ObjectsFromEvents.test.plan

-- connects: Panini.Whole.ObjectsFromEvents | Panini.Whole.Object | case_iff | The active agent mark leaves the direct object unexpressed. Only a chief object of that actor can fill the accusative row here.
theorem case_iff (x : Input) (n : Count) (c : Case) :
    plan.permits (action x) n c ↔ Chief x ∧ Free x ∧ c = .acc := by
  change (ObjectsFromEvents.Supported (action x) ∧
    Objects.plan.allows (Cases.canonical (ObjectsFromEvents.act (action x)) n c)) ↔ _
  rw [Objects.permission]
  simp [ObjectsFromEvents.Supported,ObjectsFromEvents.Mimics,ObjectsFromEvents.act,
    Objects.Allowed,Objects.Omitted,Objects.Destination,Objects.Offering,CaseAssignment.ObjectIn,
    CaseAssignment.Unexpressed,action,Chief,Free,and_assoc]

def base : Flower → String
  | .utpala => "utpal"
  | .indivara => "indīvar"

theorem accepted (f : Flower) : Retroflex.base? (lemmaOf f) = some (base f) := by
  cases f <;> rfl

theorem possible (x : Input) :
    plan.Valid (noun x) ↔ Chief x ∧ Free x ∧ 0 < x.count := by
  constructor
  · rintro ⟨_,n,c,k,h⟩
    obtain ⟨a,b,_⟩ := (case_iff x n c).mp h
    exact ⟨a,b,(Alternating.has_number _).mpr ⟨n,k⟩⟩
  · rintro ⟨a,b,k⟩
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp k
    exact ⟨⟨_,(Nominal.parse_iff _ _).mp (accepted x.flower)⟩,n,.acc,hn,
      (case_iff ..).mpr ⟨a,b,rfl⟩⟩

/-- The independent surface table is only used in proofs. -/
def tail : Flower → Count → String
  | _,.sg => "am"
  | _,.du => "e"
  | .utpala,.pl => "āni"
  | .indivara,.pl => "āṇi"

def patient (f : Flower) (n : Count) := base f ++ tail f n

theorem accusative (x : Input) (n : Count) (a : Chief x) (b : Free x)
    (k : Numbered x.count n) :
    (plan.derive false).outputs (noun x) = [patient x.flower n] := by
  have r : plan.rows (action x) (Roles.nominalCount n) = [.acc] := by
    have nd : (plan.rows (action x) (Roles.nominalCount n)).Nodup :=
      ObjectsFromEvents.test.nodup ..
    apply UniqueRow.singleton nd
    intro c
    rw [plan.exactRows,case_iff,and_iff_right a,and_iff_right b]
  rw [Construction.derive,Pass.outputs_chain]
  change ((plan.select (noun x)).map Prod.snd).flatMap (Nominal.grammar false).outputs = _
  simp only [Construction.select,noun,accepted,Option.isSome_some,if_true,
    (Nominal.column ..).mpr k,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,r,List.map_cons,List.map_nil,Nominal.agreement,Construction.Input.request,
    Paradigm.derive?,Option.bind_eq_bind,Option.some_bind,Option.getD_some]
  cases x.flower <;> cases n <;> rfl

/-! The intermediate pair contains both generated words. The two
histories keep the respective agreement and case-number decisions. -/

abbrev Pair := String × String
abbrev Records := GhuScope.Trace × Construction.Path

def Domain (x : Input) :=
  Linked x ∧ GhuScope.Domain x.verb ∧ Chief x ∧ Free x ∧ 0 < x.count

def paired (x : Input) : List (Records × Pair) :=
  if Linked x then
    (GhuScope.run x.verb).flatMap fun (p,v) =>
      ((plan.derive false).run (noun x)).map fun (h,w) => ((p,h),v,w)
  else []

def Both (x : Input) (r : Records) (y : Pair) :=
  Linked x ∧ GhuScope.Reading x.verb r.1 y.1 ∧
    plan.Selects (noun x) r.2.1 r.2.2.1 ∧ Nominal.Licenses r.2.2.1 r.2.2.2 y.2

-- connects: Panini.Whole.GhuScope | Panini.Whole.Construction | paired_iff | Both full histories concern the same event, including the actor who controls the object ranking.
theorem paired_iff (x : Input) (r : Records) (y : Pair) :
    (r,y) ∈ paired x ↔ Both x r y := by
  rcases r with ⟨p,h⟩
  rcases y with ⟨v,w⟩
  by_cases l : Linked x
  · rw [paired,if_pos l,List.mem_flatMap]
    constructor
    · rintro ⟨⟨p',v'⟩,g,q⟩
      obtain ⟨⟨h',w'⟩,t,e⟩ := List.mem_map.mp q
      change ((p',h'),v',w') = ((p,h),v,w) at e
      cases e
      exact ⟨l,(GhuScope.sound_complete ..).mp g,(plan.history_iff ..).mp t⟩
    · rintro ⟨_,g,q⟩
      refine ⟨(p,v),(GhuScope.sound_complete ..).mpr g,?_⟩
      exact List.mem_map.mpr ⟨(h,w),(plan.history_iff ..).mpr q,rfl⟩
  · simp [paired,Both,l]

def prepare : Pass Input Records Pair where
  accepts := Domain
  allows := Both
  run := paired
  checked := paired_iff
  progress x := by
    have valid : plan.Valid (noun x) ↔ ∃ h w, (plan.derive false).allows (noun x) h w :=
      (plan.derive false).progress _
    rw [Domain,GhuScope.progress,← possible,valid]
    constructor
    · rintro ⟨l,⟨p,v,g⟩,h,w,q⟩
      exact ⟨(p,h),(v,w),l,g,q⟩
    · rintro ⟨⟨p,h⟩,⟨v,w⟩,l,g,q⟩
      exact ⟨l,⟨p,v,g⟩,h,w,q⟩

def front : Labels.Root → String
  | .«ḍudāñ» => "deh"
  | .«ḍudhāñ» => "dheh"
  | .«dāp» => "dāh"
  | _ => ""

def raw (x : Input) (n : Count) : Pair :=
  (front x.verb.entry ++ "i",patient x.flower n)

theorem intermediate (x : Input) (n : Count) (d : Domain x) (k : Numbered x.count n) :
    prepare.outputs x = [raw x n] := by
  obtain ⟨l,⟨e,h⟩,a,b,_⟩ := d
  have v : (GhuScope.run x.verb).map Prod.snd = [front x.verb.entry ++ "i"] := by
    rw [GhuScope.inventory _ e]
    rcases h with u | u | u <;> rw [u] <;> rfl
  have w := accusative x n a b k
  change ((plan.derive false).run (noun x)).map Prod.snd = _ at w
  change (paired x).map Prod.snd = _
  rw [paired,if_pos l]
  have eq : ∀ (vs : List (GhuScope.Trace × String)) (ws : List (Construction.Path × String)),
      (vs.flatMap fun (p,t) => ws.map fun (s,u) => ((p,s),t,u)).map Prod.snd =
        (vs.map Prod.snd).flatMap fun t => (ws.map Prod.snd).map (t,·) := by
    intro vs ws
    simp [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  rw [eq,v,w]
  rfl

/-! Ordinary yaṇ competes at both onsets. At i+i the single long
vowel preempts the glide. Only the unlike pair reaches NearGlide's
two readings, using the onset of the actual inflected object. -/

inductive Way where
  | keep | glide | merge
  deriving DecidableEq

open Sandhi in
def contraction (sym : Sound) : Window := ⟨basic .i,basic sym,true,[ii]⟩

open Sandhi in
def proposal (sym : Sound) : Window := ⟨basic .i,basic sym,true,[basic .y,basic sym]⟩

def defaultWays (sym : Sound) : List Way :=
  if sym == .u then
    ([Near.Action.keep,.glide].filter (Near.test {} .u)).map fun a =>
      if a == .keep then .keep else .glide
  else if Sandhi.beforeVowel Sandhi.yan (proposal sym) then [.glide] else []

def resolve (sym : Sound) : List Way :=
  if Sandhi.homogeneous (contraction sym) then [.merge] else defaultWays sym

-- connects: Panini.Whole.NearGlide | Panini.Certified.Sandhi | priority | Before i the default glide proposal loses to contraction. Before u the two licensed options survive.
theorem priority :
    defaultWays .i = [.glide] ∧ resolve .i = [.merge] ∧ resolve .u = [.keep,.glide] := by
  have same : Sandhi.homogeneous (contraction .i) = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,_,.inr (.inl ⟨rfl,rfl⟩),.inr (.inl ⟨rfl,rfl⟩),rfl⟩
  have diff : Sandhi.homogeneous (contraction .u) ≠ true :=
    mt (Sandhi.exactHomogeneous.iff_spec _).mp
      (Near.never .u [Sandhi.ii])
  have glide : Sandhi.beforeVowel Sandhi.yan (proposal .i) = true :=
    (Sandhi.exactGlide.iff_spec _).mpr
      ⟨rfl,.inl (by decide),⟨.i,[Sandhi.basic .y],rfl,by decide,rfl⟩⟩
  have opt : [Near.Action.keep,.glide].filter (Near.test {} .u) = [.keep,.glide] := by
    rw [List.filter_eq_self]
    intro a _
    rw [Near.exactly]
    cases a <;> simp [Near.Allowed]
  simp [resolve,defaultWays,same,diff,opt,glide]

def spell (y : Pair) : Way → String
  | .keep => y.1 ++ y.2
  | .glide => String.mk y.1.data.dropLast ++ "y" ++ y.2
  | .merge => String.mk y.1.data.dropLast ++ "ī" ++ String.mk y.2.data.tail

def edge (y : Pair) : List (Way × String) :=
  if y.1.data.getLast? = some 'i' then
    let ways := if y.2.data.head? = some 'i' then resolve .i
      else if y.2.data.head? = some 'u' then resolve .u else []
    ways.map fun k => (k,spell y k)
  else []

def Exposed (y : Pair) :=
  y.1.data.getLast? = some 'i' ∧
    (y.2.data.head? = some 'i' ∨ y.2.data.head? = some 'u')

def Contact (y : Pair) (k : Way) (z : String) :=
  y.1.data.getLast? = some 'i' ∧
    ((y.2.data.head? = some 'i' ∧ k = .merge) ∨
      (y.2.data.head? = some 'u' ∧ (k = .keep ∨ k = .glide))) ∧ z = spell y k

theorem edge_iff (y : Pair) (k : Way) (w : String) :
    (k,w) ∈ edge y ↔ Contact y k w := by
  simp only [edge,priority.2.1,priority.2.2]
  by_cases l : y.1.data.getLast? = some 'i'
  · by_cases h : y.2.data.head? = some 'i'
    · cases k <;> simp [Contact,h,l,eq_comm (a := w)]
    · by_cases b : y.2.data.head? = some 'u'
      · cases k <;> simp [Contact,h,l,b,eq_comm (a := w)]
      · simp [Contact,h,l,b]
  · simp [Contact,l]

def join : Pass Pair Way String where
  accepts := Exposed
  allows := Contact
  run := edge
  checked := edge_iff
  progress y := by
    constructor
    · rintro ⟨l,h|h⟩
      · exact ⟨.merge,_,l,.inl ⟨h,rfl⟩,rfl⟩
      · exact ⟨.keep,_,l,.inr ⟨h,.inl rfl⟩,rfl⟩
    · rintro ⟨_,_,l,h,_⟩
      exact ⟨l,h.imp And.left And.left⟩

theorem feeds : prepare.Feeds join := by
  intro x r y h
  have d : Domain x := (prepare.progress x).mpr ⟨r,y,h⟩
  obtain ⟨n,k⟩ := (Alternating.has_number _).mp d.2.2.2.2
  have m := (prepare.realizes x y).mpr ⟨r,h⟩
  rw [intermediate x n d k,List.mem_singleton] at m
  subst y
  change Exposed (raw x n)
  cases f : x.flower <;> simp [Exposed,raw,f,patient,base,String.data_append] <;> decide

def grammar := prepare.chain join feeds

theorem continues {x : Input} {r : Records} {y : Pair} (h : (r,y) ∈ paired x) :
    ∃ k z, ((r,y,k),z) ∈ grammar.run x :=
  prepare.continues join feeds h

theorem histories (x : Input) (r : Records) (y : Pair) (k : Way) (z : String) :
    ((r,y,k),z) ∈ grammar.run x ↔ Both x r y ∧ Contact y k z :=
  grammar.checked x (r,y,k) z

/-- A merger may erase the visible evidence for two distinct i's.
Read agreement and the actual accusative citation from the history. -/
-- connects: Panini.Whole.GhuScope | Panini.Whole.Cases | recover | One certified sip belongs to the singular agent. The distinct counted object supplies the accusative citation even after the external contact.
theorem recover {x : Input} {r : Records} {y : Pair} {k : Way} {z : String}
    (h : ((r,y,k),z) ∈ grammar.run x) :
    Agreement.CertifiedChoice x.verb.speech.actor x.verb.speech.associate
      .parasmai Directive.sip ∧
    (Directive.following r.1.ending).sounds = ['h','i'] ∧
    Numbered x.count r.2.1.2 ∧ r.2.1.1 = .acc ∧
    r.2.2.2.2.1.suffix = B063.sup .acc r.2.1.2 := by
  obtain ⟨_,v,s,t⟩ := ((histories ..).mp h).1
  obtain ⟨a,b,_⟩ := GhuScope.retained_marker
    ((GhuScope.sound_complete x.verb r.1 y.1).mpr v)
  have row := ((case_iff x _ _).mp s.2.2.1).2.2
  have u : (r.2,y.2) ∈ (plan.derive false).run (noun x) :=
    (plan.history_iff ..).mpr ⟨s,t⟩
  have j := ObjectsFromEvents.test.citation u
  exact ⟨a,b,s.2.1,row,by rw [j.2.2.1,row]⟩

/-- A separate endpoint specification, independent of the spellings
inside the case, stem and contact algorithms. -/
def Reading (x : Input) (z : String) :=
  Linked x ∧ Directive.Eligible x.verb.speech ∧ GhuScope.Direct x.verb.entry ∧
  Chief x ∧ Free x ∧ ∃ n, Numbered x.count n ∧
    ((x.flower = .utpala ∧
      (z = front x.verb.entry ++ "iutpal" ++ tail .utpala n ∨
       z = front x.verb.entry ++ "yutpal" ++ tail .utpala n)) ∨
     (x.flower = .indivara ∧ z = front x.verb.entry ++ "īndīvar" ++ tail .indivara n))

def lines (b : String) (f : Flower) (n : Count) : List String :=
  match f with
  | .utpala => [b ++ "iutpal" ++ tail .utpala n,b ++ "yutpal" ++ tail .utpala n]
  | .indivara => [b ++ "īndīvar" ++ tail .indivara n]

theorem output_list (x : Input) (n : Count) (d : Domain x) (k : Numbered x.count n) :
    grammar.outputs x = lines (front x.verb.entry) x.flower n := by
  rw [grammar,Pass.outputs_chain,intermediate x n d k]
  change [raw x n].flatMap (fun y => (edge y).map Prod.snd) = _
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,raw]
  cases x.flower <;> cases n <;> cases x.verb.entry <;> rfl

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

-- connects: Panini.Whole.GhuScope | Panini.Whole.NearGlide | words_iff | A counted object at this imperative's surviving hi forces one long vowel or permits both unlike-vowel readings, including rejection of mismatched events.
theorem words_iff (x : Input) (z : String) :
    z ∈ grammar.outputs x ↔ Reading x z := by
  constructor
  · intro m
    have d := (progress x).mp (fun h => by simp [Pass.outputs,h] at m)
    obtain ⟨n,k⟩ := (Alternating.has_number _).mp d.2.2.2.2
    rw [output_list x n d k] at m
    refine ⟨d.1,d.2.1.1,d.2.1.2,d.2.2.1,d.2.2.2.1,n,k,?_⟩
    cases f : x.flower <;> simp [lines,f] at m ⊢ <;> exact m
  · rintro ⟨l,e,h,a,b,n,k,m⟩
    have d : Domain x := ⟨l,⟨e,h⟩,a,b,(Alternating.has_number _).mpr ⟨n,k⟩⟩
    rw [output_list x n d k]
    cases f : x.flower <;> simp [lines,f] at m ⊢ <;> exact m

/-- No feedback. One finite imperative, one seven-row case pass over
finite evidence and at most two continuations at the one word edge. -/
theorem bound (x : Input) :
    (grammar.run x).length ≤ 2 ∧ (grammar.outputs x).Nodup := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases d : Domain x
  · obtain ⟨n,k⟩ := (Alternating.has_number _).mp d.2.2.2.2
    rw [output_list x n d k]
    cases x.flower <;> cases n <;> cases x.verb.entry <;> decide
  · have h : grammar.run x = [] := by
      apply Classical.byContradiction
      intro ne
      exact d ((progress x).mp ne)
    simp [Pass.outputs,h]

def sample (r : Labels.Root) (f : Flower) (k : Nat) : Input :=
  {verb := ⟨r,GhuScope.order⟩,predicate := 10,
   scene := ⟨[1,2,3],[(1,2)],[],[]⟩,target := 2,
   priority := fun i j => if i = 1 ∧ j = 2 then 2 else 1,flower := f,count := k}

def two := sample .«ḍudāñ» .utpala 2
def many := sample .«ḍudhāñ» .indivara 5

theorem examples :
    grammar.outputs two = ["dehiutpale","dehyutpale"] ∧
    grammar.outputs many = ["dhehīndīvarāṇi"] ∧
    grammar.outputs (sample .«dāp» .utpala 1) = ["dāhiutpalam","dāhyutpalam"] ∧
    grammar.outputs {two with marks := [⟨⟨11,2,.object⟩,some .krt⟩]} =
      ["dehiutpale","dehyutpale"] := by
  repeat' first | exact rfl | constructor

theorem controls :
    grammar.outputs {two with predicate := 11} = [] ∧
    grammar.outputs {two with marks := [⟨⟨10,2,.object⟩,some .krt⟩]} = [] ∧
    grammar.outputs {two with priority := fun _ j => if j = 3 then 3 else 1} = [] ∧
    grammar.outputs {two with count := 0} = [] ∧
    grammar.outputs (sample .«dāṇ» .utpala 2) = [] ∧
    grammar.outputs {two with verb := ⟨.«ḍudāñ»,{GhuScope.order with actor := ⟨1,2⟩}⟩} = [] ∧
    grammar.outputs {two with verb := ⟨.«ḍudāñ»,{GhuScope.order with
      associate := some ⟨.yusmad,2,.understood⟩}⟩} = [] ∧
    "dhehyindīvarāṇi" ∉ grammar.outputs many ∧
    "dhehiindīvarāṇi" ∉ grammar.outputs many ∧
    "dhehīndīvarāni" ∉ grammar.outputs many := by
  rw [examples.2.1]
  repeat' first | exact rfl | constructor | decide

end Panini.Whole.ImperativeEnd
