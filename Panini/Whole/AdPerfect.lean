import Panini.Whole.PastContext
import Panini.Whole.NearPast
import Panini.Whole.AoristStem
import Panini.Certified.Absolutives
import Panini.Certified.CompoundGender

/-!
Ordinary unprefixed agentive parasmaipada ad, third dual. The two
discourse frames are an unperceived wholly pre-today past and a
perceived past with at least one reading extending into today. No
particle, question, special tense licence, Vedic extension or independent
lexical ghas. Source, voice and event analysis are supplied.

StemReplacements.eat_results and ad_aorist start with separate tenses
and the latter supplies .ldit. Here one event determines which field
to classify and the new citation itself supplies the marker for aṅ.
We return just the focus of 6.4.98, root and immediate suffix in SLP1.
G denotes gh. The copy, aṭ, further endings, vowel junction, accent and
tripādī are outside this window. All example windows are predictions.

Kāśikā 2.4.37 gives aghasatām and explains the purpose of ḷ. At
2.4.40 it gives ādatuḥ and jakṣatuḥ. The Nyāsa at 6.4.98 admits
replacement ghas and contrasts aghasat before aṅ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
-/

namespace Panini.Whole.AdPerfect
open Certified Batch

inductive Mode where | perfect | aorist
  deriving DecidableEq

structure Input where
  source : CompoundGender.Source
  time : Tense.Calendar
  event : Nat
  count : Nat
  seen : List Nat

def narration (x : Input) : PastContext.Input :=
  ⟨x.event,[],x.time,fun _ => ⟨.p .a,[.p .d]⟩⟩

def report (x : Input) : Tense.Scene :=
  {time := x.time,event := x.event,perceptions := x.seen,result := .give .lit}

def select (x : Input) : Option Mode :=
  if Agreement.counted x.count .parasmai NearPast.Count.two.raw then
    if Tense.perfect (report x) then some .perfect
    else if x.event ∈ x.seen ∧ .aorist ∈ PastContext.select (narration x)
         then some .aorist else none
  else none

def Fits (x : Input) (m : Mode) :=
  x.count = 2 ∧ match m with
  | .perfect => x.event ∉ x.seen ∧ Tense.Earlier x.time
  | .aorist => x.event ∈ x.seen ∧ Tense.Past x.time ∧ ¬ Tense.Earlier x.time

-- connects: Panini.Whole.PastContext | Panini.Certified.Tense | select_iff | The ordinary witnessed narrative and indirect perfect can never license competing histories for this dual event.
theorem select_iff (x : Input) (m : Mode) : select x = some m ↔ Fits x m := by
  have d : Agreement.counted x.count .parasmai NearPast.Count.two.raw = true ↔
      x.count = 2 := Agreement.count_iff _ _ .prathama .dvi
  have a : PastContext.Kind.aorist ∈ PastContext.select (narration x) ↔
      Tense.Past x.time ∧ ¬ Tense.Earlier x.time := by
    rw [PastContext.select_iff]
    simp [PastContext.Licensed,PastContext.Linked,narration]
  have p : Tense.perfect (report x) = true ↔ x.event ∉ x.seen ∧ Tense.Earlier x.time := by
    rw [Tense.exactPerfect.iff_spec]
    exact and_iff_left rfl
  cases m <;> by_cases h : x.event ∈ x.seen <;>
    simp [select,d,p,a,h,Fits] <;> split <;> simp_all

def personal : Absolutives.Designation :=
  {basis := .dhatoh,personal := some (.lit,⟨.parasmai,.third,.du⟩),
   markers := [],out := [.ardhadhatuka]}

def sign : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := ['c'],out := [.ardhadhatuka]}

def classified : Mode → Bool
  | .perfect => Absolutives.overrideAt .lit personal
  | .aorist => Absolutives.assigns sign .ardhadhatuka

theorem classification (m : Mode) : classified m = true := by
  cases m
  · exact (Absolutives.exactPerfect.iff_spec _).mpr ⟨rfl,⟨_,rfl⟩,rfl⟩
  · exact (Absolutives.exactRemainder.iff_spec _).mpr ⟨rfl,rfl,by decide,rfl⟩

def bases (r : CompoundGender.Source) (m : Mode) :=
  let f := if classified m then CompoundGender.Field.ardha else .sarva
  match m with
  | .perfect => CompoundGender.rootActions .perfect ⟨r,.lit,f,.parasmai⟩
  | .aorist => CompoundGender.rootActions .aorist ⟨r,.lung,f,.parasmai⟩

open CompoundGender in
-- connects: Panini.Certified.Absolutives | Panini.Certified.CompoundGender | bases_iff | The personal override and the nonpersonal cli classification feed different obligations on the very same source.
theorem bases_iff (r : Source) (m : Mode) (s : String) :
    s ∈ bases r m ↔ r = .eat ∧ (s = "ghasḷ" ∨ m = .perfect ∧ s = "ad") := by
  cases m
  · have h := exactPerfectAd.iff_spec ⟨⟨r,.lit,.ardha,.parasmai⟩,s⟩
    simpa [bases,classification,check_iff,rootSpec,prescription,or_comm] using h
  · have h := exactAd.iff_spec ⟨⟨r,.lung,.ardha,.parasmai⟩,s⟩
    simpa [bases,classification,check_iff,rootSpec,prescription] using h

/-- The counterfactual unmarked citation has exactly the same audible base. -/
def vacant (s : String) : PastStems.Input :=
  {root := .lex (s ++ ".fromAd"),form := .vocalized [.c "gh"] .a ["s"],
   gana := .ad,current := none,next := .lung .para .third .du,
   markers := if s.toList.getLast? = some 'ḷ' then [.vocalicL] else []}

def placed (s : String) :=
  AoristStem.install (vacant s) (PastStems.trial (vacant s) .cli).out

open PastStems in
def winner (s : String) : Option PastStems.Marker :=
  if run cli (trial (vacant s) .cli) && run sic (trial (placed s) .sic) then
    if run pus (trial (placed s) .an) then some .an else some .sic
  else none

open PastStems in
-- connects: Panini.Whole.AoristStem | Panini.Certified.PastStems | priority | With the same filled cli and sound sequence only the final technical marker displaces sic.
theorem priority (s : String) :
    winner s = if s.toList.getLast? = some 'ḷ' then some .an else some .sic := by
  have c : run cli (trial (vacant s) .cli) = true :=
    (exactCli.iff_spec _).mpr ⟨⟨.para,.third,.du,rfl⟩,rfl,(shape_iff _ _ _ _ _).mp rfl⟩
  have g : run sic (trial (placed s) .sic) = true :=
    (exactSic.iff_spec _).mpr ⟨⟨⟨.para,.third,.du,rfl⟩,rfl⟩,(shape_iff _ _ _ _ _).mp rfl⟩
  have k : run pus (trial (placed s) .an) = true ↔ s.toList.getLast? = some 'ḷ' := by
    have e : Gives (trial (placed s) .an) .an := (shape_iff _ _ _ _ _).mp rfl
    have p : PadaCli (trial (placed s) .an).x .para := ⟨rfl,.inl rfl,.third,.du,rfl⟩
    rw [exactPus.iff_spec,Pus,and_iff_left e,and_iff_right p]
    change ((Group.pusadi ∈ ([] : List Group) ∧ Class.ad = .div) ∨
      Group.dyutadi ∈ ([] : List Group) ∨ It.vocalicL ∈ (vacant s).markers) ↔ _
    by_cases h : s.toList.getLast? = some 'ḷ' <;> simp [vacant,h]
  simp only [winner,c,g,Bool.true_and,if_true,k]

def frame : NearPast.Frame := ⟨.perfect,.two⟩

def radical (s : String) : Retention.Root :=
  if s = "ad" then ⟨.other,.a,[.d],.other⟩ else ⟨.other,.gh,[.a,.s],.other⟩

def transfer (s : String) : Retention.Request :=
  {NearPast.transfer .two with left := [some (radical s)]}

def adjacent (m : Mode) (s : String) : StemElisions.Affix :=
  match m with
  | .perfect =>
    {sounds := frame.changed.text.toList,tense := .lit,
     marks := if NearPast.validates frame && Retention.perfect (transfer s) then ['k'] else []}
  | .aorist =>
    match winner s with
    | some .an => {tag := .ang,sounds := ['a'],marks := ['N'],tense := .lung}
    | some .sic => {sounds := ['s'],tense := .lung}
    | _ => {sounds := []}

theorem perfect_edge (s : String) :
    adjacent .perfect s = {sounds := "atus".toList,marks := ['k'],tense := .lit} := by
  have v := (NearPast.validates_iff frame).mpr (NearPast.licensed frame)
  have k : Retention.perfect (transfer s) = true := by
    refine (Retention.exactPerfect.iff_spec _).mpr
      ⟨⟨[],radical s,rfl,?_⟩,rfl,by change Sound.p ∉ ([] : List Sound); simp,rfl⟩
    rintro ⟨pre,x,terminal,h,c,_⟩
    have rev := congrArg List.reverse h
    have mid : x = .a := by
      by_cases e : s = "ad" <;> simp [Retention.Root.tokens,radical,e] at rev <;>
        exact rev.2.1.symm
    subst x
    exact c (.head _)
  simp only [adjacent,v,k,Bool.true_and,if_true]
  rfl

def focus (s : String) (a : StemElisions.Affix) : StemElisions.Penult :=
  let g := s = "ghasḷ"
  let before := if g then ['G'] else []
  let last := if g then 's' else 'd'
  {verb := if g then .ghasFromAd else .other,left := before,middle := 'a',last := last,
   following := a,out := before ++ [last]}

open StemElisions in
theorem loss_iff (s : String) (a : Affix) :
    five (focus s a) = true ↔ s = "ghasḷ" ∧ Vowel a ∧ a.tag ≠ .ang ∧ Marked a := by
  rw [exactFive.iff_spec]
  by_cases h : s = "ghasḷ" <;> simp [Five,Lose,focus,h]

abbrev Window := String × String

def finish (m : Mode) (s : String) : Window :=
  let a := adjacent m s
  let p := focus s a
  (String.mk (if StemElisions.five p then p.out else p.old),String.mk a.sounds)

def substituted : Mode → Window
  | .perfect => ("Gs","atus")
  | .aorist => ("Gas","a")

-- connects: Panini.Certified.PastStems | Panini.Certified.StemElisions | contrast | The marked substitute loses a before kit atus but the equally vowel-initial ṅit aṅ is expressly exempt.
theorem contrast (m : Mode) : finish m "ghasḷ" = substituted m := by
  have a : adjacent .aorist "ghasḷ" =
      {tag := .ang,sounds := ['a'],marks := ['N'],tense := .lung} := by
    simp only [adjacent,priority]
    rfl
  cases m
  · have v : StemElisions.Vowel (adjacent .perfect "ghasḷ") := ⟨'a',"tus".toList,rfl,by decide⟩
    have h := (loss_iff "ghasḷ" (adjacent .perfect "ghasḷ")).mpr
      ⟨rfl,v,by rw [perfect_edge]; decide,.inl (by rw [perfect_edge]; exact .head _)⟩
    simp only [finish,h,if_true,perfect_edge]
    rfl
  · simp only [finish,loss_iff,a,ne_eq,not_true_eq_false,false_and,and_false,if_false]
    rfl

def run (x : Input) : List ((Mode × String) × Window) :=
  (select x).toList.flatMap fun m =>
    (bases x.source m).map fun s => ((m,s),finish m s)

def Evidence (x : Input) (t : Mode × String) (w : Window) :=
  Fits x t.1 ∧ x.source = .eat ∧
    ((t.2 = "ghasḷ" ∧ w = substituted t.1) ∨
     (t.1 = .perfect ∧ t.2 = "ad" ∧ w = ("ad","atus")))

-- connects: Panini.Certified.CompoundGender | Panini.Certified.StemElisions | sound_complete | The event and original root determine all and only the admissible current roots and medial-vowel outcomes.
theorem sound_complete (x : Input) (t : Mode × String) (w : Window) :
    (t,w) ∈ run x ↔ Evidence x t w := by
  rcases t with ⟨m,s⟩
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,
    Prod.mk.injEq,select_iff,bases_iff,Evidence]
  constructor
  · rintro ⟨_,h,_,⟨e,b⟩,⟨rfl,rfl⟩,rfl⟩
    refine ⟨h,e,?_⟩
    rcases b with rfl | ⟨rfl,rfl⟩
    · exact .inl ⟨rfl,contrast _⟩
    · exact .inr ⟨rfl,rfl,rfl⟩
  · rintro ⟨h,e,⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨_,h,_,⟨e,.inl rfl⟩,⟨rfl,rfl⟩,contrast _⟩
    · exact ⟨_,h,_,⟨e,.inr ⟨rfl,rfl⟩⟩,⟨rfl,rfl⟩,rfl⟩

def Domain (x : Input) := x.source = .eat ∧ ∃ m, Fits x m

theorem progress (x : Input) : Domain x ↔ ∃ t w, Evidence x t w := by
  constructor
  · rintro ⟨e,m,h⟩
    exact ⟨(m,"ghasḷ"),_,h,e,.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨t,_,h,e,_⟩
    exact ⟨e,t.1,h⟩

def grammar : Pass Input (Mode × String) Window :=
  ⟨Domain,Evidence,run,sound_complete,progress⟩

theorem recover (x : Input) (m : Mode) :
    substituted m ∈ grammar.outputs x ↔ x.source = .eat ∧ Fits x m := by
  rw [Pass.realizes]
  change (∃ t, Evidence x t (substituted m)) ↔ _
  constructor
  · rintro ⟨⟨n,s⟩,h,e,b⟩
    have k : m = n := by
      rcases b with ⟨_,k⟩ | ⟨_,_,k⟩
      · change substituted m = substituted n at k
        cases m <;> cases n <;> first | rfl | exact False.elim ((by decide : ¬ _) k)
      · cases m <;> exact False.elim ((by decide : ¬ _) k)
    exact ⟨e,k.symm ▸ h⟩
  · exact fun ⟨e,h⟩ => ⟨(m,"ghasḷ"),h,e,.inl ⟨rfl,rfl⟩⟩

/-- Finite event scans, one tense, at most two bases and one edit per base. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  cases k : select x with
  | none => simp [run,k]
  | some m =>
    simp only [run,k,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_map]
    cases h : x.source <;> cases m <;> decide

def old : Input := ⟨.eat,⟨40,30,20,⟨22,some 2⟩,[]⟩,5,2,[4]⟩
def recent : Input := {old with time := ⟨40,30,20,⟨32,some 2⟩,[]⟩,seen := [5]}

theorem windows : grammar.outputs old = [("ad","atus"),("Gs","atus")] ∧
    grammar.outputs recent = [("Gas","a")] := ⟨rfl,rfl⟩

theorem controls : Absolutives.assigns personal .ardhadhatuka = false ∧
    winner "ghas" = some .sic ∧ winner "ghasḷ" = some .an ∧
    run {old with seen := [5]} = [] ∧ run {recent with count := 1} = [] ∧
    run {old with source := .other} = [] ∧
    StemElisions.five {focus "ghasḷ" (adjacent .aorist "ghasḷ") with
      following := {(adjacent .aorist "ghasḷ") with tag := .other}} = true := by decide

end Panini.Whole.AdPerfect
