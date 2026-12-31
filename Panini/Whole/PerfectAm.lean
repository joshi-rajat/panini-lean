import Panini.Whole.PerfectAux
import Panini.Whole.TukJoin
import Panini.Whole.WeaveWitness
import Panini.Whole.CommandEdge

/-!
# Weight acquired before ām and the two lives of final m

An ordinary agentive report with one controller and at most one pronoun.
Use WeaveWitness's event and agreement selector only, in its third singular
cell. Exclude exceptional discourse cues, preverbs, derivational suffixes,
Vedic usage, pitch and pauses. Input roots are the specified primary
readings after removal of markers, before internal tuk and perfect grade.
The only ch contacts here have a preceding short vowel. Use a normalized
continuous internal clock, one tick per half mātrā.

The relevant grant in this lexicon is 3.1.36. Failure means no such ām
reading here and leaves other perfect formations open. PerfectAux starts
from different lexical grants and stops at an ending citation. Here only
its loss and auxiliary placement stage is reused. Keep t for the weight
test and resolve its place only in the audible form. At the next boundary
take the ām host as a pada, following the Nyāsa's nominal analysis and
su loss. Treat lexical voice and the four finite auxiliary allomorphs
as given. Their internal derivations and other persons are outside scope.
No additional optional consonant doubling or loss is generated.

* Kāśikā 3.2.115, the scope of the ordinary report
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* Kāśikā 3.1.36, īh in effort and ūh in reasoning, the takṣ and ṛcch
  controls. Nyāsa there on iṣ in wishing before guṇa and on uch in
  vivāsa, specifically ucchāñcakāra. The augment can supply weight even
  though weight due to liṭ itself cannot be used to displace it.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.36.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.73.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
* Kāśikā 2.4.81, īhāñcakre, ūhāñcakre, īkṣāñcakre. Nyāsa there
  follows īh through luk, su loss, kṛ, anusvāra and parasavarṇa.
  Kāśikā 1.3.63 also gives īkṣāmāsa and īkṣāmbabhūva for īkṣ in seeing.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.81.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
* Kāśikā on final m and its optional nasal correspondent. The forms
  written with ṃ and the other combinations below are predictions.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.PerfectAm

open Batch Certified
open B126 (Form Phone)
open B200 (Segment)
open GerundStem (Edge write code letter)
open RootFormation (PerfectRoute Syllable heavyAm plainRoot)
open PerfectAux (Bearer)

inductive Root where
  | strive | infer | look | leave | go | wish | hew
  deriving DecidableEq

structure Input where
  event : WeaveWitness.Report
  root : Root

def Occasion (x : Input) :=
  WeaveWitness.Occasion x.event ∧
    B018.Person.prathama = B018.agree x.event.actor.id x.event.pronoun ∧
    x.event.actor.count = 1

theorem occasion_iff (x : Input) :
    WeaveWitness.select x.event = some .sg ↔ Occasion x := by
  rw [WeaveWitness.select_iff,WeaveWitness.subject_iff]
  rfl

def edge : Root → Edge
  | .strive | .look => ⟨[],.ii⟩
  | .infer => ⟨[],.uu⟩
  | .leave => ⟨[],.p .u⟩
  | .go => ⟨[],.p .«ṛ»⟩
  | .wish => ⟨[],.p .i⟩
  | .hew => ⟨[.p .t],.p .a⟩

def tail : Root → Sound × Form
  | .strive | .infer => (.h,[])
  | .look | .hew => (.k,[.p .«ṣ»])
  | .leave | .go => (.ch,[])
  | .wish => (.«ṣ»,[])

def site (r : Root) : TukJoin.Site :=
  let ticks := if (edge r).last.short then 2 else 4
  ⟨.plain (edge r),(tail r).1,(tail r).2,false,0,0,ticks,ticks + 1⟩

def tuk (r : Root) := Sandhi.tukShort (TukJoin.offer (site r) true).site

def dental (r : Root) := decide (r = .leave ∨ r = .go)

theorem tuk_eq (r : Root) : tuk r = dental r := by
  apply Bool.eq_iff_iff.mpr
  rw [tuk,(TukJoin.tests (site r)).1]
  unfold TukJoin.Touch
  cases r <;> decide

def rest (r : Root) : Form := .p (tail r).1 :: (tail r).2
def bare (r : Root) := write ((edge r).value ++ rest r)

/-- The cluster is measured in phones. In particular ch alone occupies
one slot. The root key remains the lexical identity through insertion. -/
def syllable (r : Root) (t : Bool) : Syllable :=
  ⟨code (edge r).front,letter (edge r).last,
   code ((if t then [.p .t] else []) ++ rest r)⟩

def request (r : Root) (t : Bool) : RootFormation.Perfect :=
  {frame := ⟨plainRoot (bare r),true,.lit⟩,
   entry := if r = .go then .rcch else .other, sounds := [syllable r t]}

def route (r : Root) := PerfectRoute.periphrastic (plainRoot (bare r)) false none

def Weight (r : Root) (t : Bool) :=
  (edge r).last.long = true ∨ (tail r).2 ≠ [] ∨ t = true

theorem weight_iff (r : Root) (t : Bool) :
    RootFormation.Heavy (syllable r t) ↔ Weight r t := by
  rw [← RootFormation.weight_iff]
  unfold Weight
  cases r <;> cases t <;> decide

theorem grant_iff (r : Root) (t : Bool) (a : PerfectRoute) :
    a ∈ heavyAm (request r t) ↔
      r ≠ .hew ∧ Weight r t ∧ r ≠ .go ∧ a = route r := by
  have onset :
      RootFormation.startsIc [syllable r t] = true ↔ r ≠ .hew := by
    cases r <;> cases t <;> decide
  have link := (RootFormation.run_iff heavyAm ⟨request r t,a⟩).symm.trans
    (RootFormation.exactHeavyAm.iff_spec _)
  refine link.trans ?_
  simp only [RootFormation.heavySpec,RootFormation.PerfectContext,RootFormation.Verbal,
    request,← RootFormation.start_iff,onset,List.mem_singleton,exists_eq_left,weight_iff,
    true_or,true_and,route]
  by_cases h : r = .go <;> simp [h]

def Eligible (r : Root) :=
  r = .strive ∨ r = .infer ∨ r = .look ∨ r = .leave

-- connects: Panini.Whole.TukJoin | Panini.Certified.RootFormation | effective_iff | The dental added before ch supplies the second consonant for ām, subject to a lexical veto even after weight has changed.
theorem effective_iff (r : Root) (a : PerfectRoute) :
    a ∈ heavyAm (request r (tuk r)) ↔ Eligible r ∧ a = route r := by
  rw [grant_iff,tuk_eq,← and_assoc,← and_assoc]
  apply and_congr_left
  intro _
  unfold Eligible Weight
  cases r <;> decide

def Domain (x : Input) := Occasion x ∧ Eligible x.root

structure Joint where
  root : Root
  inserted : Bool
  bearer : Bearer
  deriving DecidableEq

def seats (r : Root) : List (PerfectRoute × Joint) :=
  (heavyAm (request r (tuk r))).flatMap fun a =>
    (PerfectAux.seats a).map fun b => (a,⟨r,tuk r,b⟩)

def enter (x : Input) :=
  if WeaveWitness.select x.event = some .sg then seats x.root else []

def Auxiliary (b : Bearer) := b = .kr ∨ b = .bhu ∨ b = .asti

def Placed (x : Input) (a : PerfectRoute) (j : Joint) :=
  Domain x ∧ a = route x.root ∧ j.root = x.root ∧
    j.inserted = dental x.root ∧ Auxiliary j.bearer

-- connects: Panini.Whole.WeaveWitness | Panini.Whole.PerfectAux | enter_iff | An independently dated third singular report licenses a new finite bearer only after the prepared root has received ām.
theorem enter_iff (x : Input) (a : PerfectRoute) (j : Joint) :
    (a,j) ∈ enter x ↔ Placed x a j := by
  rcases j with ⟨r,t,b⟩
  by_cases ok : WeaveWitness.select x.event = some .sg
  · simp only [enter,if_pos ok,seats,List.mem_flatMap,List.mem_map,effective_iff,
      PerfectAux.seats_iff,Prod.mk.injEq,Joint.mk.injEq,Placed,Domain,
      (occasion_iff x).mp ok,true_and]
    rw [tuk_eq]
    constructor
    · rintro ⟨_,⟨e,rfl⟩,_,h,rfl,rfl,rfl,rfl⟩
      exact ⟨e,rfl,rfl,rfl,h⟩
    · rintro ⟨e,rfl,rfl,rfl,h⟩
      exact ⟨route x.root,⟨e,rfl⟩,b,h,rfl,rfl,rfl,rfl⟩
  · simp [enter,ok,Placed,Domain,← occasion_iff]

def host : Pass Input PerfectRoute Joint where
  accepts := Domain
  allows := Placed
  run := enter
  checked := enter_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨_,⟨_,_,.kr⟩,h,rfl,rfl,rfl,.inl rfl⟩
    · rintro ⟨_,_,h⟩
      exact h.1

/-! The kṛ allomorph depends on the lexical middle of the host. The
other two auxiliaries have fixed active third singular forms here. -/

def Middle (r : Root) := r = .strive ∨ r = .infer ∨ r = .look

def license (r : Root) : RemainingVoices.Auxiliary :=
  let grounds : List RemainingVoices.Ground :=
    if [Root.strive,.infer,.look].contains r then [⟨0,12,.atmane,[]⟩] else []
  ⟨⟨0,[],grounds,[]⟩,.beforeAm,true,{root := .kr,test := {member := .ting 9}}⟩

theorem kr_iff (r : Root) :
    RemainingVoices.auxiliaryRun (license r) = true ↔ Middle r := by
  rw [RemainingVoices.exactAuxiliary.iff_spec]
  have slot : RemainingVoices.middle (license r).verb.test :=
    .inl ⟨9,rfl,by decide⟩
  simp only [RemainingVoices.auxiliarySpec,RemainingVoices.acceptM,RemainingVoices.vetoM,slot]
  cases r <;> simp [Middle,license,RemainingVoices.hasMiddle,RemainingVoices.valid,
    RemainingVoices.supported,and_assoc]

def verb (r : Root) : Bearer → String
  | .kr => if RemainingVoices.auxiliaryRun (license r) then "cakre" else "cakāra"
  | .bhu => "babhūva"
  | .asti => "āsa"
  | .main => ""

def Finite (r : Root) (b : Bearer) (w : String) :=
  (b = .kr ∧ ((Middle r ∧ w = "cakre") ∨ (¬Middle r ∧ w = "cakāra"))) ∨
  (b = .bhu ∧ w = "babhūva") ∨ (b = .asti ∧ w = "āsa")

theorem finite_iff (r : Root) (b : Bearer) (w : String) :
    Finite r b w ↔ Auxiliary b ∧ w = verb r b := by
  by_cases h : Middle r <;> cases b <;> simp [Finite,Auxiliary,verb,kr_iff,h]

/-- The representative of initial ā for the consonant test is a. -/
def initial (w : String) : Sound :=
  match w.toList.head? with
  | some 'c' => .c
  | some 'b' => .b
  | _ => .a

/-- None records the unchanged m. Some m requires the two sound changes. -/
abbrev Mark := Option Segment

def marks (w : String) : List Mark :=
  let onset := initial w
  if Sibilants.finalM (Meal.nasal onset) then
    (Consonants.nasalPaths (Oblation.nasalSite onset .anusvara)).map some
  else [none]

def Contact (w : String) : Mark → Prop
  | none => ¬Sibilants.FinalMSpec (Meal.nasal (initial w))
  | some z => Sibilants.FinalMSpec (Meal.nasal (initial w)) ∧
      Consonants.wordNasalSpec (Oblation.nasalSite (initial w) z)

theorem marks_iff (w : String) (m : Mark) :
    m ∈ marks w ↔ Contact w m := by
  have path (z : Segment) :
      z ∈ Consonants.nasalPaths (Oblation.nasalSite (initial w) .anusvara) ↔
      Consonants.wordNasalSpec (Oblation.nasalSite (initial w) z) := by
    rw [← Consonants.exactFinalAnusvara.iff_spec,Consonants.wordNasal,
      Bool.and_eq_true,and_iff_right (show (Oblation.nasalSite _ z).atEnd = true from rfl),
      Consonants.nasalRun,List.contains_iff]
    rfl
  by_cases h : Sibilants.FinalMSpec (Meal.nasal (initial w)) <;>
    cases m <;> simp [marks,Contact,Sibilants.exactFinalM.iff_spec,h,path]

def Hearing : Bearer → Mark → Prop
  | .kr, m => m = some .anusvara ∨ m = some (.bare .«ñ»)
  | .bhu, m => m = some .anusvara ∨ m = some (.bare .m)
  | .asti, m => m = none
  | .main, _ => False

theorem heard_iff {r : Root} {b : Bearer} {w : String} (f : Finite r b w) (m : Mark) :
    Contact w m ↔ Hearing b m := by
  have c : Sibilants.FinalMSpec (Meal.nasal .c) :=
    (Sibilants.exactFinalM.iff_spec _).mp rfl
  have lab : Sibilants.FinalMSpec (Meal.nasal .b) :=
    (Sibilants.exactFinalM.iff_spec _).mp rfl
  have a : ¬Sibilants.FinalMSpec (Meal.nasal .a) := by
    rw [← Sibilants.exactFinalM.iff_spec]
    decide
  have init : initial w = (match b with
      | .kr => Sound.c | .bhu => .b | _ => .a) := by
    rcases f with ⟨rfl,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  rcases (finite_iff ..).mp f |>.1 with rfl|rfl|rfl <;> cases m <;>
    simp [Contact,Hearing,init,c,lab,a,Consonants.wordNasalSpec,Oblation.nasalSite,
      Consonants.NasalPartner]

def notationOf : Mark → String
  | some (.bare .«ñ») => "ñ"
  | some .anusvara => "ṃ"
  | _ => "m"

def pronounce (j : Joint) :=
  if j.inserted then
    let mid := TukJoin.mid (site j.root) true
    write (TukJoin.print mid (TukJoin.record mid))
  else bare j.root

def prefixOf (j : Joint) :=
  if j.inserted then write (TukJoin.span (site j.root) true) else bare j.root

theorem pronounce_eq (j : Joint) : pronounce j = prefixOf j := by
  simp only [pronounce,prefixOf,TukJoin.printed]

def join (j : Joint) : List (Mark × String) :=
  if j.bearer = .main then [] else
    let w := verb j.root j.bearer
    (marks w).map fun m => (m,pronounce j ++ "ā" ++ notationOf m ++ w)

def Joined (j : Joint) (m : Mark) (o : String) :=
  ∃ w, Finite j.root j.bearer w ∧ Hearing j.bearer m ∧
    o = prefixOf j ++ "ā" ++ notationOf m ++ w

-- connects: Panini.Certified.RemainingVoices | Panini.Certified.Consonants | join_iff | Both possible perfect forms of kṛ begin with c. The competing bhū supplies b and allows m to reappear. The vowel of āsa leaves m unchanged.
theorem join_iff (j : Joint) (m : Mark) (o : String) :
    (m,o) ∈ join j ↔ Joined j m o := by
  have aux : j.bearer ≠ .main ↔ Auxiliary j.bearer := by
    unfold Auxiliary
    cases j.bearer <;> decide
  by_cases b : j.bearer = .main
  · simp [join,b,Joined,Finite]
  have h := (finite_iff j.root j.bearer _).mpr ⟨aux.mp b,rfl⟩
  simp only [join,if_neg b,List.mem_map,Prod.mk.injEq,marks_iff,pronounce_eq,Joined,
    finite_iff,aux.mp b,true_and,exists_eq_left]
  simp only [heard_iff h]
  constructor
  · rintro ⟨_,k,rfl,rfl⟩
    exact ⟨k,rfl⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,k,rfl,rfl⟩

def close : Pass Joint Mark String where
  accepts j := Auxiliary j.bearer
  allows := Joined
  run := join
  checked := join_iff
  progress := by
    intro j
    constructor
    · intro h
      have k : ∃ m, Hearing j.bearer m := by
        rcases h with e|e|e <;> rw [e]
        · exact ⟨some .anusvara,.inl rfl⟩
        · exact ⟨some .anusvara,.inl rfl⟩
        · exact ⟨none,rfl⟩
      obtain ⟨m,hm⟩ := k
      exact ⟨m,_,_,(finite_iff ..).mpr ⟨h,rfl⟩,hm,rfl⟩
    · rintro ⟨_,_,_,f,_⟩
      exact ((finite_iff ..).mp f).1

theorem feeds : host.Feeds close := by
  intro _ _ _ p
  exact p.2.2.2.2

def grammar := host.chain close feeds

def Reading (x : Input) (b : Bearer) (m : Mark) (o : String) :=
  Domain x ∧ Joined ⟨x.root,dental x.root,b⟩ m o

-- connects: Panini.Certified.RootFormation | Panini.Certified.Sibilants | trace_iff | The ām grant on the prepared root exposes a final m. Auxiliary placement determines whether that very m has to become anusvāra.
theorem trace_iff (x : Input) (a : PerfectRoute) (j : Joint) (m : Mark) (o : String) :
    ((a,j,m),o) ∈ grammar.run x ↔ Placed x a j ∧ Joined j m o :=
  grammar.checked x (a,j,m) o

theorem output_iff (x : Input) (o : String) :
    o ∈ grammar.outputs x ↔ ∃ b m, Reading x b m o := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,⟨r,t,b⟩,m⟩,p⟩
    change Placed x a ⟨r,t,b⟩ ∧ Joined ⟨r,t,b⟩ m o at p
    simp only [Placed] at p
    obtain ⟨⟨d,_,rfl,rfl,_⟩,j⟩ := p
    exact ⟨b,m,d,j⟩
  · rintro ⟨b,m,d,j⟩
    have aux : Auxiliary b := by
      obtain ⟨_,f,_⟩ := j
      exact ((finite_iff ..).mp f).1
    exact ⟨(route x.root,⟨x.root,dental x.root,b⟩,m),⟨d,rfl,rfl,rfl,aux⟩,j⟩

theorem continues {x : Input} {a : PerfectRoute} {j : Joint} (h : (a,j) ∈ enter x) :
    ∃ m o, ((a,j,m),o) ∈ grammar.run x := host.continues close feeds h

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem audible_iff (x : Input) (b : Bearer) (m : Mark) :
    (∃ o, ((route x.root,⟨x.root,dental x.root,b⟩,m),o) ∈ grammar.run x) ↔
      Domain x ∧ Hearing b m := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨p,_,_,n,_⟩ := (trace_iff ..).mp h
    exact ⟨p.1,n⟩
  · rintro ⟨d,n⟩
    have a : Auxiliary b := by cases b <;> simp [Auxiliary,Hearing] at n ⊢
    have f : Finite x.root b (verb x.root b) := (finite_iff ..).mpr ⟨a,rfl⟩
    exact ⟨_,(trace_iff ..).mpr ⟨⟨d,rfl,rfl,rfl,a⟩,_,f,n,rfl⟩⟩

/-- The spelling m on the host has exactly two histories. Each actual
auxiliary disambiguates them, even without seeing the lexical root. -/
theorem final_m (x : Input) (b : Bearer) (m : Mark) :
    ((∃ o, ((route x.root,⟨x.root,dental x.root,b⟩,m),o) ∈ grammar.run x) ∧
      notationOf m = "m") ↔
    Domain x ∧ ((b = .bhu ∧ m = some (.bare .m)) ∨ (b = .asti ∧ m = none)) := by
  rw [audible_iff,and_assoc]
  apply and_congr_right
  intro _
  by_cases k : m = some .anusvara
  · subst m
    cases b <;> simp [Hearing,notationOf]
  cases b <;> simp [Hearing,k] <;> intro hm <;> subst m <;> decide

/-- Only the calendar and perception evidence require unbounded input
scans, both structural. One host leads to at most three bearers and
two plus two plus one contact histories. There is no re-entry. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 5 := by
  change ((enter x).flatMap fun (a,j) =>
    (join j).map fun (m,o) => ((a,j,m),o)).length ≤ 5
  unfold enter
  split
  · cases x.root <;> decide
  · decide

theorem contrast :
    ¬RootFormation.Heavy (syllable .leave false) ∧
    RootFormation.Heavy (syllable .leave (tuk .leave)) ∧
    RootFormation.Heavy (syllable .go (tuk .go)) ∧
    heavyAm (request .leave false) = [] ∧
    route .leave ∈ heavyAm (request .leave (tuk .leave)) ∧
    heavyAm (request .go (tuk .go)) = [] := by
  simp only [← RootFormation.weight_iff]
  decide

def sample (r : Root) : Input := ⟨WeaveWitness.report 1,r⟩

theorem forms :
    grammar.outputs (sample .leave) =
      ["ucchāṃcakāra","ucchāñcakāra","ucchāṃbabhūva","ucchāmbabhūva","ucchāmāsa"] ∧
    grammar.outputs (sample .look) =
      ["īkṣāṃcakre","īkṣāñcakre","īkṣāṃbabhūva","īkṣāmbabhūva","īkṣāmāsa"] ∧
    "īhāñcakre" ∈ grammar.outputs (sample .strive) ∧
    "ūhāñcakre" ∈ grammar.outputs (sample .infer) := by
  exact ⟨rfl,rfl,by decide,by decide⟩

theorem controls :
    grammar.outputs (sample .go) = [] ∧ grammar.outputs (sample .wish) = [] ∧
    grammar.outputs (sample .hew) = [] ∧
    grammar.outputs ⟨{WeaveWitness.report 1 with seen := [8]},.leave⟩ = [] ∧
    grammar.outputs ⟨WeaveWitness.report 2,.look⟩ = [] ∧
    "ucchāñcakre" ∉ grammar.outputs (sample .leave) ∧
    "īkṣāṃāsa" ∉ grammar.outputs (sample .look) ∧
    "īkṣāmcakre" ∉ grammar.outputs (sample .look) ∧
    "īkṣāñbabhūva" ∉ grammar.outputs (sample .look) := by
  rw [forms.1,forms.2.1]
  decide

end Panini.Whole.PerfectAm
