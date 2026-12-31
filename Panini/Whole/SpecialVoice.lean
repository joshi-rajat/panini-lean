import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.ActiveChoice
import Panini.Certified.FutureActions
import Panini.Certified.RootFormation

/-!
# Two future formations and the optional active of vṛt and its neighbours

The input describes a simple unprefixed agentive verb addressed to a counted
group. The second person is fixed. The range of future times determines
whether the later-day exception to lṛṭ applies. The resulting insertion,
read with its actual lakāra, supplies the environment for 1.3.92–93.
The ordinary middle comes from the deleted anudātta vowel of each entry.
An overlapping active grant for kṛp before sya produces just one branch.

The lexical slice is bhvādi 1.861–866, including the immediately preceding
srambh as a control. The key kṛp denotes ability. The teaching forms retain
the accent of the final marker and omit the accent of the audible material.
The time range is denoted by the verb. Take the finite reading with no
obligatory participial replacement, transfer, hope, lamentation, continuity
or other special temporal condition. No desiderative, conditional, causative,
other voice grounds, homonyms or irregular agreement. The outputs keep the
technical insertion and ending separately, after ending marker loss and
ṭit edits, before iṭ, stem changes and junction. No full word is claimed.

Sources
* Dhātupāṭha, the end of the dyutādi block and its accent note
  https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.html
* Kāśikā 1.3.12 and 91–93, including the five names and the scope of ca
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* Kāśikā 3.3.13–15, especially the mixed today-or-tomorrow example
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* Kāśikā 3.1.33 and 3.4.78–80 for the two insertions and the ending edits
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
-/

namespace Panini.Whole.SpecialVoice
open Batch Certified Grammar Derivation
open B018 (Pada Vacana)
open B008 (Phone oral)
open FutureActions (Clock Future times)
open RootFormation (Formation)

inductive Entry where
  | srambh | vrt | vrdh | srdh | syand | krp
  deriving DecidableEq

def key : Entry → ActiveChoice.Dyut
  | .srambh => .srambh | .vrt => .vrt | .vrdh => .vrdh
  | .srdh => .srdh | .syand => .syand | .krp => .krp

def name : Entry → String
  | .srambh => "srambh" | .vrt => "vṛt" | .vrdh => "vṛdh"
  | .srdh => "śṛdh" | .syand => "syand" | .krp => "kṛp"

def taught : Entry → List Phone
  | .srambh => [.c .s, .c .r, oral .a, .c (.stop .labial .nasal),
                 .c (.stop .labial .voicedAsp), .v .u .anudatta true]
  | .vrt => [.c .v, oral .vocalicR, .c (.stop .dental .voiceless), .v .u .anudatta true]
  | .vrdh => [.c .v, oral .vocalicR, .c (.stop .dental .voicedAsp), .v .u .anudatta true]
  | .srdh => [.c .sh, oral .vocalicR, .c (.stop .dental .voicedAsp), .v .u .anudatta true]
  | .syand => [.c .s, .c .y, oral .a, .c (.stop .dental .nasal),
                .c (.stop .dental .voiced), .v .uu .anudatta true]
  | .krp => [.c (.stop .velar .voiceless), oral .vocalicR,
              .c (.stop .labial .voiceless), .v .uu .anudatta true]

def log (d : Entry) := Markers.parse .root (taught d)
def base (d : Entry) := Markers.spell (Markers.audible (log d))

theorem residue (d : Entry) : base d = name d := by cases d <;> rfl

structure Request where
  root : Entry
  time : Clock
  count : Nat

inductive Route where
  | simple | periphrastic
  deriving DecidableEq

def InDay (c : Clock) := ∃ w ∈ times c, w.first ≤ c.lastToday

def Dated (c : Clock) (t : Route) :=
  Future c ∧ match t with
    | .simple => InDay c
    | .periphrastic => ¬ InDay c

def Domain (x : Request) := Future x.time ∧ 0 < x.count

def host (x : Request) : FutureActions.Host := ⟨base x.root,0⟩

def specific (x : Request) :=
  FutureActions.check FutureActions.subsequentDay
    ⟨host x,x.time,host x,.grant "luṭ"⟩

def general (x : Request) :=
  FutureActions.check FutureActions.generalFuture
    ⟨host x,x.time,host x,.grant "lṛṭ"⟩

def pick (x : Request) : Option Route :=
  if specific x then some .periphrastic
  else if general x then some .simple else none

theorem date_iff (x : Request) (t : Route) :
    pick x = some t ↔ Dated x.time t := by
  have a : specific x = true ↔ Future x.time ∧ ¬ InDay x.time := by
    rw [specific,FutureActions.exactSubsequentDay.iff_spec]
    simp [FutureActions.SubsequentDay,FutureActions.fixed,FutureActions.LaterDay,InDay]
  have b : general x = true ↔ Future x.time := by
    rw [general,FutureActions.exactGeneralFuture.iff_spec]
    simp [FutureActions.GeneralFuture,FutureActions.fixed]
  classical
  cases t <;> by_cases h : Future x.time <;> by_cases j : InDay x.time <;>
    simp [pick,a,b,Dated,h,j]

theorem number_iff (k : Nat) (n : Vacana) :
    Personal.number k = some n ↔ Personal.CountFits k n := by
  have h := Personal.controller_iff ⟨0,k⟩ none .prathama n
  simpa [Personal.controller,B018.agree] using h

def lakara : Route → RootFormation.L
  | .simple => .lrt | .periphrastic => .lut

def sign : Route → RootFormation.Insert
  | .simple => .sya | .periphrastic => .tasi

def input (d : Entry) (t : Route) : RootFormation.Frame :=
  ⟨⟨base d,[]⟩,true,lakara t⟩

def expected (d : Entry) (t : Route) : Formation :=
  ⟨⟨name d,[]⟩,sign t,lakara t⟩

theorem inserted (d : Entry) (t : Route) (f : Formation) :
    f ∈ RootFormation.future (input d t) ↔ f = expected d t := by
  have h := RootFormation.exactFuture.iff_spec ⟨input d t,f⟩
  rw [RootFormation.run_iff] at h
  refine h.trans ?_
  rcases f with ⟨w,i,l⟩
  cases t <;> simp [RootFormation.futureSpec,RootFormation.Verbal,input,residue,
    expected,sign,lakara,and_left_comm,and_comm,and_assoc]

structure Site where
  root : Entry
  number : Vacana
  route : Route

/-- Read the actual output of insertion. Incoherent pairs have no continuation. -/
def read (d : Entry) (n : Vacana) (f : Formation) : Option (Formation × Site) :=
  match f.ending,f.medial with
  | .lrt,.sya => some (f,⟨d,n,.simple⟩)
  | .lut,.tasi => some (f,⟨d,n,.periphrastic⟩)
  | _,_ => none

theorem read_expected (d : Entry) (n : Vacana) (t : Route) :
    read d n (expected d t) = some (expected d t,⟨d,n,t⟩) := by cases t <;> rfl

def prepare (x : Request) :=
  (pick x).toList.flatMap fun t =>
    (Personal.number x.count).toList.flatMap fun n =>
      (RootFormation.future (input x.root t)).filterMap (read x.root n)

def Ready (x : Request) (f : Formation) (s : Site) :=
  Dated x.time s.route ∧ Personal.CountFits x.count s.number ∧
  s.root = x.root ∧ f = expected x.root s.route

-- connects: Panini.Certified.FutureActions | Panini.Certified.RootFormation | prepared | Give luṭ priority only for exclusively later times and recover its paired insertion on the same root.
theorem prepared (x : Request) (f : Formation) (s : Site) :
    (f,s) ∈ prepare x ↔ Ready x f s := by
  simp only [prepare,List.mem_flatMap,Option.mem_toList,Option.mem_def,date_iff,
    number_iff,List.mem_filterMap,inserted]
  constructor
  · rintro ⟨t,ht,n,hn,_,rfl,h⟩
    rw [read_expected,Option.some.injEq] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨ht,hn,rfl,rfl⟩
  · rcases s with ⟨d,n,t⟩
    rintro ⟨ht,hn,rfl,rfl⟩
    exact ⟨t,ht,n,hn,_,rfl,read_expected ..⟩

theorem exists_slot (x : Request) :
    Domain x ↔ ∃ t n, Dated x.time t ∧ Personal.CountFits x.count n := by
  constructor
  · rintro ⟨h,k⟩
    have a : ∃ t, Dated x.time t := by
      by_cases j : InDay x.time
      · exact ⟨.simple,h,j⟩
      · exact ⟨.periphrastic,h,j⟩
    obtain ⟨t,ht⟩ := a
    by_cases u : x.count = 1
    · exact ⟨t,.eka,ht,u⟩
    by_cases v : x.count = 2
    · exact ⟨t,.dvi,ht,v⟩
    exact ⟨t,.bahu,ht,show 3 ≤ x.count by omega⟩
  · rintro ⟨t,n,ht,hn⟩
    refine ⟨ht.1,?_⟩
    cases n <;> simp only [Personal.CountFits] at hn <;> omega

def selection : Pass Request Formation Site where
  accepts := Domain
  allows := Ready
  run := prepare
  checked := prepared
  progress x := by
    rw [exists_slot]
    exact ⟨fun ⟨t,n,h,k⟩ => ⟨_,⟨x.root,n,t⟩,h,k,rfl,rfl⟩,
      fun ⟨_,s,h,k,_⟩ => ⟨s.route,s.number,h,k⟩⟩

/-! The two grants ask for the same second-person number as the ending. -/

def slot (s : Site) : Personal.Agreement := ⟨.madhyama,s.number⟩

def ordinary (s : Site) : ItMarkers.RootSelection :=
  let a := Personal.grantSlot (slot s)
  ⟨(log s.root).map Markers.Event.piece,⟨.finite a,.tang (B009.ending a)⟩⟩

theorem ordinary_middle (s : Site) : ItMarkers.inherent (ordinary s) = true := by
  apply (ItMarkers.exactInherent.iff_spec _).mpr
  refine ⟨.inr ?_,.inr ⟨B009.ending (Personal.grantSlot (slot s)),?_,rfl⟩⟩
  · let v : B008.Vowel := match s.root with
      | .syand | .krp => .uu
      | _ => .u
    refine ⟨v,true,?_⟩
    rcases s with ⟨d,n,t⟩
    cases d <;> simp [v,ordinary,log,taught,Markers.parse_eq,B008.analyse,B008.scan,
      B008.oral,B008.slot,B008.mark,B008.openingPair]
  · exact congrArg ItMarkers.Target.finite ((B009.ending_iff _ _).mp rfl).symm

def assigned (s : Site) (p : Pada) := Agreement.make p .madhyama s.number

def proposal (s : Site) : ActiveChoice.Query :=
  {stem := .plain (.group (key s.root)),
   next := match s.route with | .simple => .sya | .periphrastic => .lut,
   candidate := .ting (assigned s .parasmai).index}

def optional (s : Site) :=
  ActiveChoice.both ActiveChoice.futureOrSan (proposal s) ||
  ActiveChoice.both ActiveChoice.extendKrp (proposal s)

def Extra (s : Site) :=
  s.root = .krp ∨ s.route = .simple ∧ s.root ≠ .srambh

open ActiveChoice in
theorem optional_iff (s : Site) : optional s = true ↔ Extra s := by
  have a : Active (proposal s) := by
    refine ⟨rfl,.inl ⟨(assigned s .parasmai).index,rfl,?_⟩⟩
    rcases s with ⟨d,n,t⟩
    change (B018.selectTing .parasmai .madhyama n).val < 9
    cases n <;> decide
  rw [optional,Bool.or_eq_true,exactFive.iff_spec,exactExtension.iff_spec,
    FutureOrSan,KrpOption]
  simp only [a,true_or,and_true]
  rcases s with ⟨d,n,t⟩
  cases t <;> cases d <;> simp [proposal,key,LastFive,Extra]

def license (s : Site) : Pada → Bool
  | .atmane => ItMarkers.inherent (ordinary s)
  | .parasmai => optional s

def voices (s : Site) := [Pada.atmane,.parasmai].filter (license s)

def Voice (s : Site) (p : Pada) := p = .atmane ∨ Extra s

-- connects: Panini.Certified.ItMarkers | Panini.Certified.ActiveChoice | voices_iff | Preserve the marker-based taṅ slot while adding the active slot only in the licensed future environment.
theorem voices_iff (s : Site) (p : Pada) : p ∈ voices s ↔ Voice s p := by
  cases p <;> simp [Voice,voices,license,ordinary_middle,optional_iff]

def mode : Route → AgreementEndings.Mode
  | .simple => .lrt | .periphrastic => .lut

def cell (s : Site) (p : Pada) : AgreementEndings.Cell :=
  ⟨mode s.route,Personal.to62 p,.madhyama,Personal.number62 s.number⟩

def Trace (s : Site) (p : Pada) (e : Agreement.Ending) :=
  Agreement.Valid p e ∧ e.person = .madhyama ∧ e.number = s.number ∧
    AgreementEndings.assignment ⟨cell s p,e.citation⟩

theorem trace_iff (s : Site) (p : Pada) (e : Agreement.Ending) :
    Trace s p e ↔ e = assigned s p := by
  constructor
  · rintro ⟨v,h,n,_⟩
    have k := Agreement.identify _ _ v
    rw [h,n] at k
    exact k
  · rintro rfl
    refine ⟨Agreement.valid ..,rfl,rfl,(AgreementEndings.exactTing.iff_spec _).mp ?_⟩
    rcases s with ⟨d,n,t⟩
    cases p <;> cases n <;> cases t <;> rfl

def text (s : Site) (p : Pada) := Markers.endingText p (Personal.slot (slot s))

open AgreementEndings in
def Exponent (s : Site) (p : Pada) (w : String) : Prop :=
  match p with
  | .parasmai => w = spell (B062.raw .para .madhyama (Personal.number62 s.number))
  | .atmane => middleSpec .thas ⟨cell s p,w⟩ ∨ middleSpec .ti ⟨cell s p,w⟩

open AgreementEndings in
theorem exponent_iff (s : Site) (p : Pada) (w : String) :
    Exponent s p w ↔ w = text s p := by
  rcases s with ⟨d,n,t⟩
  cases p with
  | parasmai => cases n <;> rfl
  | atmane =>
    rw [Exponent,← exactThas.iff_spec,← exactTi.iff_spec]
    have m : (mode t).marker = some 'ṭ' := by cases t <;> rfl
    have k : (cell ⟨d,n,t⟩ .atmane).mode.marker = some 'ṭ' := m
    have q : (cell ⟨d,n,t⟩ .atmane).pada = .atma := rfl
    simp only [middleRun,k,q,beq_self_eq_true,Bool.true_and,beq_iff_eq]
    have edit : middle (cell ⟨d,n,t⟩ .atmane) =
        (if n = .eka then Middle.thas else .ti,text ⟨d,n,t⟩ .atmane) := by
      cases t <;> cases n <;> rfl
    rw [edit]
    cases n <;> simp [eq_comm]

structure Result where
  origin : RootFormation.L
  inserted : RootFormation.Insert
  voice : Pada
  ending : String
  deriving DecidableEq

def realize (s : Site) (p : Pada) : Result :=
  ⟨lakara s.route,sign s.route,p,text s p⟩

def Reading (s : Site) (z : Result) :=
  Voice s z.voice ∧ z.origin = lakara s.route ∧ z.inserted = sign s.route ∧
  Exponent s z.voice z.ending

theorem reading_iff (s : Site) (z : Result) :
    Reading s z ↔ Voice s z.voice ∧ z = realize s z.voice := by
  cases z
  simp [Reading,exponent_iff,realize]

def deliver (s : Site) :=
  (voices s).map fun p => (assigned s p,realize s p)

-- connects: Panini.Whole.Agreement | Panini.Certified.AgreementEndings | delivered | The unique marked ending for each selected series reaches the appropriate future ṭit edit at that same person and number.
theorem delivered (s : Site) (e : Agreement.Ending) (z : Result) :
    (e,z) ∈ deliver s ↔ Reading s z ∧ Trace s z.voice e := by
  simp only [deliver,List.mem_map,Prod.mk.injEq,voices_iff,reading_iff,trace_iff]
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨⟨h,rfl⟩,rfl⟩
  · rintro ⟨⟨h,k⟩,u⟩
    exact ⟨_,h,u.symm,k.symm⟩

def inflect : Pass Site Agreement.Ending Result where
  accepts _ := True
  allows s e z := Reading s z ∧ Trace s z.voice e
  run := deliver
  checked := delivered
  progress s := by
    refine iff_of_true trivial ⟨assigned s .atmane,realize s .atmane,?_,?_⟩
    · exact (reading_iff ..).mpr ⟨.inl rfl,rfl⟩
    · exact (trace_iff ..).mpr rfl

def machine := selection.chain inflect (fun _ _ _ _ => trivial)

/-- No supplied tense, voice, insertion or ending occurs in the input. -/
def Outcome (x : Request) (z : Result) :=
  ∃ t n, Dated x.time t ∧ Personal.CountFits x.count n ∧ Reading ⟨x.root,n,t⟩ z

-- connects: Panini.Certified.ActiveChoice | Panini.Certified.AgreementEndings | complete | Resolve both future options once per voice and characterize exactly the resulting finite ending texts.
theorem complete (x : Request) (z : Result) :
    z ∈ machine.outputs x ↔ Outcome x z := by
  rw [machine,Pass.outputs_chain,List.mem_flatMap]
  constructor
  · rintro ⟨s,a,b⟩
    obtain ⟨_,ht,hn,hr,_⟩ := (selection.realizes _ _).mp a
    obtain ⟨_,hz,_⟩ := (inflect.realizes _ _).mp b
    refine ⟨s.route,s.number,ht,hn,?_⟩
    rw [← hr]
    exact hz
  · rintro ⟨t,n,ht,hn,hz⟩
    refine ⟨⟨x.root,n,t⟩,(selection.realizes ..).mpr ⟨_,ht,hn,rfl,rfl⟩,
      (inflect.realizes ..).mpr ⟨_,hz,(trace_iff ..).mpr rfl⟩⟩

theorem progress (x : Request) : machine.run x ≠ [] ↔ Domain x :=
  (machine.productive x).symm

theorem witness (x : Request) (h : Domain x) :
    ∃ z ∈ machine.outputs x, z.voice = .atmane := by
  obtain ⟨t,n,ht,hn⟩ := (exists_slot x).mp h
  exact ⟨realize ⟨x.root,n,t⟩ .atmane,
    (complete ..).mpr ⟨t,n,ht,hn,(reading_iff ..).mpr ⟨.inl rfl,rfl⟩⟩,rfl⟩

/-- Project out the intermediate tense and suffix. For vṛt, vṛdh, śṛdh
and syand a single alternative still within today can change the ending. -/
theorem active_iff (x : Request) :
    (∃ z ∈ machine.outputs x, z.voice = .parasmai) ↔
      Domain x ∧ (x.root = .krp ∨ InDay x.time ∧ x.root ≠ .srambh) := by
  constructor
  · rintro ⟨z,h,hp⟩
    obtain ⟨t,n,ht,hn,hz⟩ := (complete ..).mp h
    refine ⟨(exists_slot x).mpr ⟨t,n,ht,hn⟩,?_⟩
    have v := hz.1
    rw [hp] at v
    rcases v with b|k|⟨j,g⟩
    · contradiction
    · exact .inl k
    · change t = .simple at j
      subst t
      exact .inr ⟨ht.2,g⟩
  · rintro ⟨h,a⟩
    obtain ⟨t,n,ht,hn⟩ := (exists_slot x).mp h
    refine ⟨realize ⟨x.root,n,t⟩ .parasmai,(complete ..).mpr
      ⟨t,n,ht,hn,(reading_iff ..).mpr ⟨.inr ?_,rfl⟩⟩,rfl⟩
    rcases a with k|⟨i,g⟩
    · exact .inl k
    · cases t with
      | simple => exact .inr ⟨rfl,g⟩
      | periphrastic => exact (ht.2 i).elim

/-- The temporal checks traverse finite span lists. Date, number and
formation each give at most one result. A two-element filter runs once
on success, including when both active grants hold. No feedback edges. -/
theorem bounded (x : Request) :
    (machine.run x).length ≤ 2 ∧ (machine.outputs x).Nodup := by
  have small (s : Site) :
      (inflect.outputs s).length ≤ 2 ∧ (inflect.outputs s).Nodup := by
    cases h : optional s <;>
      simp [Pass.outputs,inflect,deliver,voices,license,ordinary_middle,h,realize]
  have b : (machine.outputs x).length ≤ 2 ∧ (machine.outputs x).Nodup := by
    rw [machine,Pass.outputs_chain]
    cases h : pick x with
    | none => simp [Pass.outputs,selection,prepare,h]
    | some t =>
      cases j : Personal.number x.count with
      | none => simp [Pass.outputs,selection,prepare,h,j]
      | some n =>
        have single : RootFormation.future (input x.root t) = [expected x.root t] := by
          cases t <;> simp only [input,residue] <;> rfl
        have one : selection.outputs x = [⟨x.root,n,t⟩] := by
          simp [Pass.outputs,selection,prepare,h,j,single,read_expected]
        rw [one,List.flatMap_singleton]
        exact small _
  exact ⟨by simpa [Pass.outputs] using b.1,b.2⟩

def later : Clock := ⟨10,0,20,⟨21,some 0⟩,[],0⟩
def mixed : Clock := {later with more := [⟨20,some 0⟩]}

theorem contrast :
    machine.outputs ⟨.vrt,mixed,1⟩ =
      [⟨.lrt,.sya,.atmane,"se"⟩,⟨.lrt,.sya,.parasmai,"si"⟩] ∧
    machine.outputs ⟨.vrt,later,1⟩ = [⟨.lut,.tasi,.atmane,"se"⟩] ∧
    machine.outputs ⟨.krp,later,1⟩ =
      [⟨.lut,.tasi,.atmane,"se"⟩,⟨.lut,.tasi,.parasmai,"si"⟩] ∧
    machine.outputs ⟨.krp,mixed,2⟩ =
      [⟨.lrt,.sya,.atmane,"āthe"⟩,⟨.lrt,.sya,.parasmai,"thas"⟩] ∧
    machine.outputs ⟨.syand,mixed,7⟩ =
      [⟨.lrt,.sya,.atmane,"dhve"⟩,⟨.lrt,.sya,.parasmai,"tha"⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    machine.outputs ⟨.srambh,mixed,2⟩ = [⟨.lrt,.sya,.atmane,"āthe"⟩] ∧
    machine.outputs ⟨.krp,{later with more := [⟨10,some 0⟩]},1⟩ = [] ∧
    machine.outputs ⟨.krp,later,0⟩ = [] ∧
    (⟨.lrt,.sya,.parasmai,"si"⟩ : Result) ∉ machine.outputs ⟨.vrt,later,1⟩ ∧
    (⟨.lut,.tasi,.atmane,"the"⟩ : Result) ∉ machine.outputs ⟨.krp,later,1⟩ := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · rw [contrast.2.1]
    decide
  · rw [contrast.2.2.1]
    decide

end Panini.Whole.SpecialVoice
