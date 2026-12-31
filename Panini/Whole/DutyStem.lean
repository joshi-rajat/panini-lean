import Panini.Whole.Pass
import Panini.Certified.Relations
import Panini.Certified.KrtFormation
import Panini.Certified.AffixCompetition
import Panini.Certified.AccentRemainders
import Panini.Derivation.Markers
import Panini.Derivation.Krtya

/-!
# A load, the vehicle and what one can endure

Restrict ordinary transitive predications to bare vah (carrying) and sah
(endurance). Compare two kṛtyas, anīyar and yat. The actor, intended
theme and participant being described are token IDs for a single event.
The proposed theme must be a foremost positive aim of that independent
actor. A distinct focus must be a foremost positive means. The speaker
supplies separate rankings, with zero meaning no support. Ties on either
scale are allowed. The chosen theme identifies the one patient under
discussion. No identification of actor with theme or focus, no secondary
objects or inference of the rankings from words.

Derivation.YatSelection contrasts supplied readings within the ya series.
Here the ranked participants license the reading first. The two suffixes
can compete on sah. The audible stem and the deleted marker determine
the surviving accent on each branch. No vañc stop change, ec junction,
preverb, ṇyat, tavya variants, causative, inflection or dependent pitch.
An empty list concerns only this comparison. Output is IAST with one
independent tone per vowel. The only translation to SLP1 needed for
these stems is ī → I.

Kāśikā 1.4.42,49,54 for efficacy, intention and independence
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
Kāśikā 3.1.94–96,99,102 for distinct residues, sah of endurance and
the cart as instrument. The two anīyar stems are applications of the
general rules, separate from the cited examples of yat.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
Kāśikā 3.4.69–70 for ordinary kṛtya reference
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
Kāśikā 6.1.213,217 for the disyllabic yat override and the penult
of a sufficiently long r-marked derivative
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.DutyStem
open Batch Certified Derivation
open B008 (Phone oral)
open B132 (Pattern)

inductive Root where
  | vah | sah
  deriving DecidableEq

def Root.text : Root → String
  | .vah => "vah"
  | .sah => "sah"

structure Frame where
  root : Root
  scene : B015.Scene
  actor : Nat
  theme : Nat
  focus : Nat
  aims : Nat → Relations.Scale
  aid : Relations.Scale

def Highest (x : Frame) (rank : Relations.Scale) (n : Nat) :=
  n ∈ x.scene.participants ∧ 0 < rank n ∧
    ∀ j ∈ x.scene.participants, rank j ≤ rank n

def Transitive (x : Frame) :=
  x.actor ≠ x.theme ∧ x.actor ≠ x.focus ∧
    Relations.Principal x.scene x.actor ∧ Highest x (x.aims x.actor) x.theme

def Tool (x : Frame) := x.focus ≠ x.theme ∧ Highest x x.aid x.focus

def objectTest (x : Frame) :=
  x.actor != x.theme && x.actor != x.focus &&
    Relations.wanted ⟨⟨x.scene,x.theme,[.karman]⟩,x.actor,x.aims⟩

def toolTest (x : Frame) :=
  Relations.instrument (⟨x.scene,x.focus,[.karana]⟩,x.aid)

theorem object_iff (x : Frame) : objectTest x = true ↔ Transitive x := by
  simp [objectTest,Relations.exactGoal.iff_spec,Relations.wantedSpec,
    Relations.Maximal,Transitive,Highest,Nat.pos_iff_ne_zero,and_assoc]

theorem tool_iff (x : Frame) : toolTest x = true ↔ Highest x x.aid x.focus := by
  simp [toolTest,Relations.exactInstrument.iff_spec,Relations.instrumentSpec,
    Relations.Maximal,Highest,Nat.pos_iff_ne_zero]

inductive Reading where
  | patient | means
  deriving DecidableEq

def reading (x : Frame) : Option Reading :=
  if objectTest x then
    if x.focus = x.theme then some .patient
    else if toolTest x then some .means else none
  else none

def Evidence (x : Frame) : Reading → Prop
  | .patient => Transitive x ∧ x.focus = x.theme
  | .means => Transitive x ∧ Tool x

theorem reading_iff (x : Frame) (r : Reading) :
    reading x = some r ↔ Evidence x r := by
  cases r <;> by_cases h : x.focus = x.theme <;>
    simp [reading,object_iff,tool_iff,Evidence,Tool,h]

/-! Compare affixes only on a shared predication. The general object
prescription does not compete with an instrumental one. -/

inductive Ending where
  | yat | aniyar
  deriving DecidableEq

def teaching : Ending → List Phone
  | .yat => Krtya.taught .yat
  | .aniyar => [oral .a,.c (.stop .dental .nasal),oral .ii,.c .y,oral .a,.c .r]

def citation (a : Ending) := Markers.spell (teaching a)
def log (a : Ending) := Markers.parse (.affix false false) (teaching a)
def kept (a : Ending) := Markers.audible (log a)
def lost (a : Ending) := (Markers.spell (Markers.deleted (log a))).toList

def block : B008.Piece → ItMarkers.Block
  | .kept p => .sound p
  | .marker p => .it p []
  | .opening c v => .it (.c c) [oral v]

def blocks (a : Ending) := (log a).map (block ∘ Markers.Event.piece)

theorem accounted (a : Ending) :
    Markers.source (log a) = teaching a ∧
    ItMarkers.deletionSpec ⟨blocks a,kept a⟩ ∧
    AffixCompetition.retained (blocks a) = kept a ∧
    lost a = (if a = .yat then ['t'] else ['r']) := by
  refine ⟨(Markers.accounting _ _).1,(ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_⟩
  all_goals cases a <;> rfl

def base : Root → KrtFormation.Input
  | .vah => {key := "vah",sounds := [.c "v",.a,.c "h"]}
  | .sah => {key := "sah.endure",sounds := [.c "s",.a,.c "h"]}

def proposal (r : Root) (v : Reading) (a : Ending) : KrtFormation.Query :=
  let role := if v = .patient then KrtFormation.Role.object else .instrument
  ⟨base r,KrtFormation.assemble (base r) role (citation a)⟩

def offer (r : Root) (v : Reading) (a : Ending) :=
  let q := proposal r v a
  KrtFormation.run KrtFormation.general q ||
  KrtFormation.run (KrtFormation.listed ["śakḷ","sah.endure"] "yat") q ||
  KrtFormation.run KrtFormation.instrument q

def Available (r : Root) (v : Reading) (a : Ending) :=
  (v = .patient ∧ (a = .aniyar ∨ (r = .sah ∧ a = .yat))) ∨
  (v = .means ∧ r = .vah ∧ a = .yat)

theorem offer_iff (r : Root) (v : Reading) (a : Ending) :
    offer r v a = true ↔ Available r v a := by
  simp only [offer,Bool.or_eq_true,KrtFormation.exactGeneral.iff_spec,
    KrtFormation.exactAbility.iff_spec,KrtFormation.exactInstrument.iff_spec]
  have y : citation .yat = "yat" := rfl
  have n : citation .aniyar = "anīyar" := rfl
  cases r <;> cases v <;> cases a <;>
    simp [Available,KrtFormation.Regular,KrtFormation.Parses,proposal,
      KrtFormation.assemble,base,y,n]

def instruction (a : Ending) : AffixCompetition.Prescription :=
  let number := if a = .yat then 99 else 96
  let domain : AffixCompetition.Conditions :=
    if a = .yat then [[.rootClass "śakḷ"],[.rootClass "sah.endure"]] else [[]]
  ⟨⟨⟨citation a,⟨3,1,number⟩,false⟩,blocks a,.direct⟩,domain⟩

def site (r : Root) : AffixCompetition.Site :=
  ⟨[],.verbal (base r).key,[.rootClass (base r).key]⟩

def contest (r : Root) (a : Ending) : AffixCompetition.Contest :=
  ⟨.withParibhasas,site r,instruction .yat,instruction .aniyar,
    AffixCompetition.adjoin (site r) (instruction a).suffix⟩

theorem coexist (a : Ending) : AffixCompetition.resolve (contest .sah a) = true := by
  apply (AffixCompetition.exactCompetition.iff_spec _).mpr
  refine .inl ⟨(AffixCompetition.conflict_iff _ _ _).mp rfl,?_⟩
  cases a with
  | yat => exact .inl ((AffixCompetition.bears_iff _ _ _).mpr rfl)
  | aniyar =>
    exact .inr ⟨(AffixCompetition.relax_iff _ _ _).mp rfl,
      (AffixCompetition.bears_iff _ _ _).mpr rfl⟩

def survive (r : Root) (v : Reading) (a : Ending) :=
  offer r v a && (if offer r v .yat && offer r v .aniyar
    then AffixCompetition.resolve (contest r a) else true)

theorem survive_iff (r : Root) (v : Reading) (a : Ending) :
    survive r v a = true ↔ Available r v a := by
  simp only [survive,Bool.and_eq_true,offer_iff]
  have h : (Available r v .yat ∧ Available r v .aniyar) → r = .sah := by
    cases r <;> cases v <;> simp [Available]
  split
  · rename_i k
    simp only [Bool.and_eq_true,offer_iff] at k
    rw [h k,coexist]
    exact and_iff_left rfl
  · exact and_iff_left rfl

def grant (x : Frame) (a : Ending) :=
  (reading x).any fun v => survive x.root v a

def License (x : Frame) (a : Ending) :=
  Transitive x ∧ ((x.focus = x.theme ∧ (a = .aniyar ∨ (x.root = .sah ∧ a = .yat))) ∨
    (Tool x ∧ x.root = .vah ∧ a = .yat))

-- connects: Panini.Certified.Relations | Panini.Certified.KrtFormation | grant_iff | The actor's goal licenses ordinary suffixes. A separate maximal means licenses only the exceptional vah proposal.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.AffixCompetition | grant_iff | Both positive proposals at the sah object site survive comparison of their actual marker-free forms.
theorem grant_iff (x : Frame) (a : Ending) : grant x a = true ↔ License x a := by
  rw [grant,KrtFormation.matches_iff]
  have branches (p : Reading → Prop) : (∃ v, p v) ↔ p .patient ∨ p .means := by
    constructor
    · rintro ⟨v,h⟩
      cases v
      · exact .inl h
      · exact .inr h
    · exact fun h => h.elim (fun t => ⟨_,t⟩) (fun t => ⟨_,t⟩)
  rw [branches]
  simp [reading_iff,survive_iff,Available,Evidence,License,and_assoc,and_or_left]

def Domain (x : Frame) :=
  Transitive x ∧ (x.focus = x.theme ∨ (Tool x ∧ x.root = .vah))

theorem possible (x : Frame) : Domain x ↔ ∃ a, License x a := by
  constructor
  · rintro ⟨h,e | ⟨t,r⟩⟩
    · exact ⟨.aniyar,h,.inl ⟨e,.inl rfl⟩⟩
    · exact ⟨.yat,h,.inr ⟨t,r,rfl⟩⟩
  · rintro ⟨_,h,⟨e,_⟩ | ⟨t,r,_⟩⟩
    · exact ⟨h,.inl e⟩
    · exact ⟨h,.inr ⟨t,r⟩⟩

abbrev Issue := Root × Ending

def select : Pass Frame Ending Issue where
  accepts := Domain
  allows x a m := License x a ∧ m = (x.root,a)
  run x := ([Ending.yat,.aniyar].filter (grant x)).map fun a => (a,(x.root,a))
  checked := by
    intro x a m
    have all : a ∈ [Ending.yat,.aniyar] := by cases a <;> simp
    simp only [List.mem_map,List.mem_filter,grant_iff,Prod.mk.injEq]
    exact ⟨by rintro ⟨_,⟨_,h⟩,rfl,rfl⟩; exact ⟨h,rfl⟩,
      fun ⟨h,e⟩ => ⟨a,⟨all,h⟩,rfl,e.symm⟩⟩
  progress := by
    intro x
    rw [possible]
    exact ⟨fun ⟨a,h⟩ => ⟨a,_,h,rfl⟩,fun ⟨a,_,h,_⟩ => ⟨a,h⟩⟩

/-! The overt and lost projections of the very same suffix are carried
to the accent tests. Enumerate all vowel seats, including wrong ones. -/

def stem (m : Issue) := m.1.text ++ Markers.spell (kept m.2)

def form (m : Issue) : AccentBases.Form :=
  {base := String.mk ((stem m).toList.map fun c => if c = 'ī' then 'I' else c),
   key := m.1.text,markers := lost m.2}

def kind (a : Ending) : AccentRemainders.Derivative :=
  if lost a == ['t'] && Markers.spell (kept a) == "ya" then .yat else .other

def admits (m : Issue) (p : Pattern) :=
  let q : AccentBases.Ask := ⟨form m,p⟩
  AccentRemainders.fromYat ⟨q,kind m.2⟩ || AccentRemainders.rit q

def pattern : Ending → Pattern
  | .yat => [.udatta,.low]
  | .aniyar => [.low,.low,.udatta,.low]

def spelling (r : Root) (a : Ending) :=
  r.text ++ (if a = .yat then "ya" else "anīya")

theorem spell_eq (m : Issue) : stem m = spelling m.1 m.2 := by
  rcases m with ⟨r,a⟩
  cases a <;> rfl

-- connects: Panini.Derivation.Markers | Panini.Certified.AccentRemainders | accent_iff | The deleted t and surviving ya identify the two-vowel initial accent. Deleted r and the length of the resulting stem select the penult.
theorem accent_iff (m : Issue) (p : Pattern) :
    admits m p = true ↔ p = pattern m.2 := by
  have size : AccentBases.size (form m) = (if m.2 = .yat then 2 else 4) := by
    rcases m with ⟨r,a⟩
    cases r <;> cases a <;> rfl
  have n : B132.nuclei (form m).base = AccentBases.size (form m) := rfl
  have key : (form m).key ≠ "nO" := by
    rcases m with ⟨r,a⟩
    cases r <;> cases a <;> decide
  have cat : kind m.2 = (if m.2 = .yat then .yat else .other) := by cases m.2 <;> rfl
  have mark : (form m).markers = (if m.2 = .yat then ['t'] else ['r']) :=
    (accounted m.2).2.2.2
  have live : (form m).elided = false := rfl
  simp only [admits,Bool.or_eq_true,AccentRemainders.exactYat.iff_spec,
    AccentRemainders.exactRit.iff_spec,AccentRemainders.FromYat,AccentRemainders.Rit,
    AccentBases.Initial,AccentBases.Peak,key,mark,cat,n,size,live]
  cases m.2 <;> simp [pattern,B132.acute,B132.lows,key]

def trials (m : Issue) :=
  let vowels := AccentBases.word (form m)
  (List.range vowels.length).map fun i =>
    (B130.place .acute i vowels).map AccentBases.readTone

def colors (m : Issue) := (trials m).filter (admits m)

theorem colors_eq (m : Issue) : colors m = [pattern m.2] := by
  have f : admits m = fun p => decide (p = pattern m.2) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [accent_iff,decide_eq_true_eq]
  rw [colors,f]
  rcases m with ⟨r,a⟩
  cases r <;> cases a <;> rfl

abbrev Result := Ending × String × Pattern

def surface (m : Issue) : Result := (m.2,spelling m.1 m.2,pattern m.2)

def render : Pass Issue Unit Result where
  accepts _ := True
  allows m _ o := o = surface m
  run m := (colors m).map fun p => ((),(m.2,stem m,p))
  checked := by
    rintro m ⟨⟩ o
    simp [colors_eq,spell_eq,surface]
  progress m := ⟨fun _ => ⟨(),_,rfl⟩,fun _ => trivial⟩

theorem feeds : select.Feeds render := fun _ _ _ _ => trivial
def grammar := select.chain render feeds
def derive (x : Frame) := grammar.outputs x

theorem sequence_eq (x : Frame) :
    derive x = ([Ending.yat,.aniyar].filter (grant x)).map (fun a => surface (x.root,a)) := by
  rw [derive,grammar,Pass.outputs_chain]
  have single (m : Issue) : render.outputs m = [surface m] := by
    simp [Pass.outputs,render,colors_eq,spell_eq,surface]
  have eq : render.outputs = fun m => [surface m] := funext single
  rw [eq]
  simp [Pass.outputs,select,List.flatMap_map,Function.comp_def]
  generalize [Ending.yat,.aniyar].filter (grant x) = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

def Licensed (x : Frame) (a : Ending) (w : String) (p : Pattern) :=
  License x a ∧ w = spelling x.root a ∧ p = pattern a

-- connects: Panini.Certified.KrtFormation | Panini.Certified.AccentRemainders | complete | The same ranked theme yields both accents on sah, whereas an instrumental focus on vah admits only the yat stem with initial udātta.
theorem complete (x : Frame) (a : Ending) (w : String) (p : Pattern) :
    (a,w,p) ∈ derive x ↔ Licensed x a w p := by
  rw [sequence_eq]
  have all : a ∈ [Ending.yat,.aniyar] := by cases a <;> simp
  simp only [List.mem_map,List.mem_filter,grant_iff,surface,Prod.mk.injEq]
  exact ⟨by rintro ⟨_,⟨_,h⟩,rfl,rfl,rfl⟩; exact ⟨h,rfl,rfl⟩,
    fun ⟨h,e,k⟩ => ⟨a,⟨all,h⟩,rfl,e.symm,k.symm⟩⟩

theorem continued (x : Frame) (a : Ending) (h : License x a) :
    (a,spelling x.root a,pattern a) ∈ derive x :=
  (complete _ _ _ _).mpr ⟨h,rfl,rfl⟩

theorem progress (x : Frame) : Domain x ↔ ∃ a w p, (a,w,p) ∈ derive x := by
  rw [possible]
  exact ⟨fun ⟨a,h⟩ => ⟨a,_,_,continued x a h⟩,
    fun ⟨a,w,p,h⟩ => ⟨a,((complete x a w p).mp h).1⟩⟩

/-- The two total passes scan finite participant lists, two candidates
and at most four vowel seats per candidate. -/
theorem bound (x : Frame) :
    (derive x).length ≤ 2 ∧ ∀ m, (trials m).length ≤ 4 := by
  constructor
  · rw [sequence_eq,List.length_map]
    exact List.length_filter_le _ _
  · rintro ⟨r,a⟩
    cases r <;> cases a <;> decide

theorem vehicle_iff (x : Frame) :
    (.yat,"vahya",[.udatta,.low]) ∈ derive x ↔
      Transitive x ∧ Tool x ∧ x.root = .vah := by
  rw [complete]
  cases h : x.root <;> simp [Licensed,License,spelling,Root.text,pattern,h]

def scene (r : Root) (focus : Nat) : Frame :=
  {root := r,actor := 1,theme := 2,focus,
   scene := {participants := [1,2,3,4],controls := [(1,2),(1,3),(1,4)]},
   aims := fun i j => if i = 1 ∧ j = 2 then 3 else 0,
   aid := fun n => if n = 3 then 2 else if n = 4 then 1 else 0}

theorem contrasts :
    derive (scene .vah 2) = [(.aniyar,"vahanīya",[.low,.low,.udatta,.low])] ∧
    derive (scene .vah 3) = [(.yat,"vahya",[.udatta,.low])] ∧
    derive (scene .sah 2) = [(.yat,"sahya",[.udatta,.low]),
      (.aniyar,"sahanīya",[.low,.low,.udatta,.low])] ∧
    derive {scene .vah 4 with aid := fun _ => 1} = [(.yat,"vahya",[.udatta,.low])] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem near_misses :
    derive (scene .sah 3) = [] ∧
    derive (scene .vah 4) = [] ∧
    derive {scene .vah 3 with aid := fun _ => 0} = [] ∧
    derive {scene .vah 3 with aims := fun _ j => if j = 4 then 5 else 1} = [] ∧
    derive {scene .vah 3 with actor := 4,aims := fun _ j => if j = 2 then 1 else 0} = [] ∧
    (.yat,"vahya",[.low,.udatta]) ∉ derive (scene .vah 3) ∧
    (.aniyar,"sahanīya",[.low,.udatta,.low,.low]) ∉ derive (scene .sah 2) := by
  rw [show derive (scene .vah 3) = _ from contrasts.2.1,
    show derive (scene .sah 2) = _ from contrasts.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.DutyStem
