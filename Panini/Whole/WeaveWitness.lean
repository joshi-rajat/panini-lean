import Panini.Derivation.RootChange
import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Whole.RuGlide
import Panini.Whole.Visibility
import Panini.Certified.Tense
import Panini.Certified.CompoundGender
import Panini.Certified.Sandhi

/-!
# A weaving report after tantre

Ordinary unprefixed veñ in the third person, parasmaipada licensed,
no intervening material or iṭ, at sentence end. The left word is the
ordinary locative *tantre* in close contact. Its analysis is given.
One controller, ordinary cardinality and at most one associated pronoun.
The event must be wholly before today and unavailable to the speaker
through direct apprehension. Exclude exceptional discourse settings,
including denial, recollection and narrative sma, Vedic forms, pluta and
pitch. Failure means exclusion from this reading only.

Kāśikā 3.2.115, the explanation of parokṣa preceding cakāra.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm

Kāśikā 2.4.41 after ikāra uccāraṇārthaḥ, including the pakṣe clause
and the concluding retained series. Attested here are uvāya, ūyatuḥ,
ūyuḥ, ūvatuḥ, ūvuḥ and vavau, vavatuḥ, vavuḥ. At 6.1.39 the question
kiti iti kim singles out uvāya. This agrees with RootChange.paradigms.
https://sanskritvidya.com/panini/2/4/41
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.39.htm

Kāśikā 6.1.78 on e before vowels. For the three pronunciations of
final y see Kāśikā 8.3.18 and the close of the Nyāsa on 8.3.19.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm

Kāśikā 8.3.21 after pade iti kim gives *tantra utam, tantrayutam*.
This is a kta example. We use the lexical particle reading of uñ and
test the same distinction on the *finite* word, predicting tantre vavau,
tantrayuvāya and tantra uvāya. These phrases are predictions, as are
the dual and plural contexts. Compare the no-guṇa example asmā uddhara
in the opening explanation of 8.2.1. A second pass over the surface
would wrongly give *tantrovāya*.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm

The optional v internal to ūvatuḥ is not the external glide. Here
the whole following verb supplies the contact and disqualifies uñ.
This differs from the address in o, the particle studies, nominal
weavers and the vid ending comparison. We distinguish light y in the
path, keeping the same spelling as full y.
-/

namespace Panini.Whole.WeaveWitness
open Batch Certified Grammar
open B063 (Count)
open B126 (Phone)
open Derivation.RootChange (Trace Route)

structure Report where
  when_ : Tense.Calendar
  event : Nat
  actor : Personal.Party
  seen : List Nat := []
  pronoun : Option B018.Associate := none

def calendar (x : Report) : Tense.Scene :=
  {time := x.when_,event := x.event,perceptions := x.seen,result := .give .lit}

def column : Count → B018.Vacana
  | .sg => .eka | .du => .dvi | .pl => .bahu

def expand : Personal.Agreement → Option Count
  | ⟨.prathama,.eka⟩ => some .sg
  | ⟨.prathama,.dvi⟩ => some .du
  | ⟨.prathama,.bahu⟩ => some .pl
  | _ => none

def select (x : Report) : Option Count :=
  if Tense.perfect (calendar x) then
    (Personal.controller x.actor x.pronoun).bind expand
  else none

def Occasion (x : Report) := x.event ∉ x.seen ∧ Tense.Earlier x.when_

def Subject (x : Report) (n : Count) :=
  Agreement.CertifiedChoice x.actor x.pronoun .parasmai
    (Agreement.make .parasmai .prathama (column n))

theorem subject_iff (x : Report) (n : Count) :
    Subject x n ↔ B018.Person.prathama = B018.agree x.actor.id x.pronoun ∧
      Personal.CountFits x.actor.count (column n) := by
  rw [Subject,Agreement.controls]
  exact (and_iff_left rfl).trans (Personal.controller_iff ..)

-- connects: Panini.Certified.Tense | Panini.Whole.Agreement | select_iff | Apprehension and the whole time range gate the actual counted third-person ending.
theorem select_iff (x : Report) (n : Count) :
    select x = some n ↔ Occasion x ∧ Subject x n := by
  have event : Tense.perfect (calendar x) = true ↔ Occasion x := by
    rw [Tense.exactPerfect.iff_spec]
    exact and_iff_left rfl
  have dec (a : Personal.Agreement) :
      expand a = some n ↔ a = ⟨.prathama,column n⟩ := by
    rcases a with ⟨p,k⟩
    cases n <;> cases p <;> cases k <;> decide
  have chosen : Subject x n ↔
      Personal.controller x.actor x.pronoun = some ⟨.prathama,column n⟩ := by
    rw [Subject,Agreement.controls]
    exact and_iff_left rfl
  simp [select,chosen,event,Option.bind_eq_some,dec]

def Domain (x : Report) :=
  Occasion x ∧ B018.Person.prathama = B018.agree x.actor.id x.pronoun ∧ 0 < x.actor.count

theorem exists_number (x : Report) : Domain x ↔ ∃ n, select x = some n := by
  simp only [Domain,select_iff,subject_iff]
  constructor
  · rintro ⟨d,p,h⟩
    by_cases s : x.actor.count = 1
    · exact ⟨.sg,d,p,s⟩
    by_cases t : x.actor.count = 2
    · exact ⟨.du,d,p,t⟩
    exact ⟨.pl,d,p,show 3 ≤ x.actor.count by omega⟩
  · rintro ⟨n,d,p,c⟩
    refine ⟨d,p,?_⟩
    cases n <;> simp [Personal.CountFits,column] at c <;> omega

def citation : Route → String
  | .ve => "veñ"
  | r => r.raw

def baseGrant (n : Count) (r : Route) : CompoundGender.Query CompoundGender.Plan String :=
  ⟨⟨.weave,.lit,if Perfect.classes n = [.ardhadhatuka] then .ardha else .sarva,
    .parasmai⟩,citation r⟩

-- connects: Panini.Certified.CompoundGender | Panini.Derivation.RootChange | base_iff | Recover the technical citation for retained veñ before comparing licensed substitutions with the actual routes.
theorem base_iff (n : Count) (r : Route) :
    r ∈ Derivation.RootChange.routes .weave n ↔
      CompoundGender.rootSpec .weave (baseGrant n r) := by
  rw [← CompoundGender.exactWeave.iff_spec,baseGrant,
    (Derivation.RootChange.replacements n).1,(Derivation.RootChange.replacements n).2.2.2.1]
  cases r <;> decide

def Morph (n : Count) (t : Trace) :=
  t.source = .weave ∧ t.number = n ∧ CompoundGender.rootSpec .weave (baseGrant n t.route) ∧
  t.stage ∈ Derivation.RootChange.tracks t.route n ∧ t.joined ∈ t.stage.attach n ∧
  Perfect.atPause t.joined.toList = some t.surface

theorem morph_iff (n : Count) (t : Trace) :
    t ∈ Derivation.RootChange.derive .weave n ↔ Morph n t := by
  rw [Derivation.RootChange.derive_iff,Morph,base_iff]

def inflect (x : Report) : List (Count × Trace) :=
  (select x).toList.flatMap fun n => (Derivation.RootChange.derive .weave n).map (n,·)

theorem inflect_iff (x : Report) (n : Count) (t : Trace) :
    (n,t) ∈ inflect x ↔ Occasion x ∧ Subject x n ∧ Morph n t := by
  simp only [inflect,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,
    Prod.mk.injEq,morph_iff,select_iff]
  constructor
  · rintro ⟨_,⟨d,p⟩,_,h,rfl,rfl⟩
    exact ⟨d,p,h⟩
  · rintro ⟨d,p,h⟩
    exact ⟨n,⟨d,p⟩,t,h,rfl,rfl⟩

theorem nonempty (n : Count) : ∃ t, Morph n t := by
  have h : Route.ve ∈ (Derivation.RootChange.derive .weave n).map Trace.route := by
    rw [(Derivation.RootChange.branch_counts n).2]
    split <;> simp
  obtain ⟨t,m,_⟩ := List.mem_map.mp h
  exact ⟨t,(morph_iff ..).mp m⟩

def words : Pass Report Count Trace where
  accepts := Domain
  allows x n t := Occasion x ∧ Subject x n ∧ Morph n t
  run := inflect
  checked := inflect_iff
  progress := by
    intro x
    rw [exists_number]
    constructor
    · rintro ⟨n,h⟩
      obtain ⟨t,m⟩ := nonempty n
      exact ⟨n,t,((select_iff ..).mp h).1,((select_iff ..).mp h).2,m⟩
    · rintro ⟨n,_,d,p,_⟩
      exact ⟨n,(select_iff ..).mpr ⟨d,p⟩⟩

/-! The IAST initial belongs to the verbal word even in the two
contracted paths. There is no inference of lexical uñ from spelling. -/
inductive Front where | glide | short | long
  deriving DecidableEq

def Front.phone : Front → Phone
  | .glide => .p .v | .short => .p .u | .long => .uu

def onset (w : String) : Option Front :=
  match w.toList.head? with
  | some 'v' => some .glide
  | some 'u' => some .short
  | some 'ū' => some .long
  | _ => none

def predicted (n : Count) (r : Route) : Front :=
  if r = .ve then .glide else if n = .sg then .short else .long

theorem initial (n : Count) (t : Trace) (m : Morph n t) :
    t.route ≠ .vac ∧ onset t.surface = some (predicted n t.route) := by
  have h : (Derivation.RootChange.derive .weave n).all (fun z =>
      decide (z.route ≠ .vac ∧ onset z.surface = some (predicted n z.route))) = true := by
    cases n <;> decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) t ((morph_iff ..).mpr m))

def trial (f : Front) : Sandhi.Window :=
  ⟨Sandhi.basic .e,.ordinary f.phone,true,
    [Sandhi.basic .a,Sandhi.basic .y,.ordinary f.phone]⟩

def expandE (f : Front) := Sandhi.beforeVowel Sandhi.ec (trial f)

theorem expandE_iff (f : Front) : expandE f = true ↔ f ≠ .glide := by
  rw [expandE,Sandhi.exactExpansion.iff_spec,Sandhi.BeforeVowel]
  have correspond : Sandhi.MapsTo (trial f) Sandhi.ecRows :=
    ⟨.e,[Sandhi.basic .a,Sandhi.basic .y],rfl,List.mem_cons_self,rfl⟩
  rw [and_iff_right (show (trial f).connected = true from rfl),and_iff_left correspond]
  cases f
  · simp [trial,Front.phone,Sandhi.Ac,Sandhi.Short,Sandhi.Long,Sandhi.basic,
      Sandhi.aa,Sandhi.ii,Sandhi.uu,Sandhi.rr]
  · exact iff_of_true (.inl (by simp [trial,Front.phone,Sandhi.basic])) (by decide)
  · exact iff_of_true (.inr (.inl (by simp [trial,Front.phone,Sandhi.uu]))) (by decide)

/-- The same contact, explicitly with a glide from e. Only 8.3.17
would need the ru origin. None of the subsequent four tests reads it. -/
def fromE (p : Phone) (u : Bool) (y : Sibilants.Letter) (xs : List Sibilants.Letter) :=
  {Ru.stage p u y xs with sourceRu := false}

theorem origin_independent (p : Phone) (u : Bool) (y : Sibilants.Letter)
    (xs : List Sibilants.Letter) :
    let q := fromE p u y xs
    let r := Ru.stage p u y xs
    Sibilants.soften q = Sibilants.soften r ∧ Sibilants.sakalya q = Sibilants.sakalya r ∧
    Sibilants.particleU q = Sibilants.particleU r ∧
    Sibilants.allSchools q = Sibilants.allSchools r :=
  ⟨rfl,rfl,rfl,rfl⟩

def anU (f : Front) (u : Bool) :=
  Sibilants.particleU (fromE f.phone u (Sibilants.lit .y) [])

/-- Counterfactual at fixed phonetics. Only actual particle evidence
can change the optional outcomes into compulsory loss here. -/
-- connects: Panini.Certified.Sibilants | Panini.Whole.RuGlide | particle_iff | The final y of ay is exposed before either verbal u. The particle override is independent of quantity.
theorem particle_iff (f : Front) (h : f ≠ .glide) (u : Bool) :
    (anU f u = true ↔ u = true) ∧
    Ru.voices f.phone u = if u then [.lost] else [.light,.full,.lost] := by
  have z : Ru.zone (some f.phone) = .rest := by cases f <;> first | contradiction | rfl
  have b : f.phone.radical = .u := by cases f <;> first | contradiction | rfl
  constructor
  · rw [anU,(origin_independent ..).2.2.1,Sibilants.exactParticle.iff_spec]
    cases u <;> simp [Sibilants.ParticleSpec,Ru.stage,Sibilants.ABefore,Sibilants.base,
      Sibilants.Lost,b] <;> rfl
  · rw [Ru.stated _ _ (by rw [z]; decide),z,b]
    cases u <;> rfl

/-! The entire changed stretch for 8.3.19 is one y. Guṇa has to
inspect that stretch before deciding what follows the newly made a. -/
def loss : Visibility.Edit :=
  {producer := ⟨Catalog.ordinal ⟨8,3,19⟩,by decide⟩,old := [.y],new := []}

def gradeReader : Visibility.Client :=
  {observer := ⟨Catalog.ordinal ⟨6,1,87⟩,by decide⟩}

def grade (f : Front) (between : List Sound) :=
  let next := match between with
    | [] => f.phone
    | sym :: _ => Phone.p sym
  Sandhi.basicGuna ⟨Sandhi.basic .a,.ordinary next,true,[Sandhi.basic .o]⟩

-- connects: Panini.Whole.Visibility | Panini.Certified.Sandhi | no_refeeding | Deleting y leaves a and u adjacent only in the changed view. The guṇa observer must read the original y.
theorem no_refeeding (f : Front) (h : f ≠ .glide) :
    grade f (Visibility.read loss gradeReader).2 = false ∧ grade f loss.new = true := by
  have old : Visibility.Hidden loss gradeReader := by
    simp [Visibility.Hidden,Visibility.Consults,loss,gradeReader] <;> decide
  rw [Visibility.before _ _ old]
  cases f <;> first | contradiction | exact ⟨rfl,rfl⟩

abbrev Mode := Option Ru.Voice

def afterY (f : Front) (w : String) : Ru.Voice → String
  | .lost =>
    if grade f (Visibility.read loss gradeReader).2 then
      "tantro" ++ String.mk w.toList.tail
    else "tantra " ++ w
  | _ => "tantray" ++ w

def join (f : Front) (w : String) : List (Mode × String) :=
  if expandE f then (Ru.voices f.phone false).map fun v => (some v,afterY f w v)
  else [(none,"tantre " ++ w)]

/-- A relational spelling criterion, parametrized first by a sound
condition and later by the independently selected morphological route. -/
def Reads (vocalic : Prop) (w : String) : Mode → String → Prop
  | none, o => ¬vocalic ∧ o = "tantre " ++ w
  | some .lost, o => vocalic ∧ o = "tantra " ++ w
  | some .full, o | some .light, o => vocalic ∧ o = "tantray" ++ w

-- connects: Panini.Certified.Sandhi | Panini.Whole.RuGlide | join_iff | Before verbal u and ū, e expansion creates the very final y open to three pronunciations. Initial v leaves e untouched.
theorem join_iff (f : Front) (w : String) (v : Mode) (o : String) :
    (v,o) ∈ join f w ↔ Reads (f ≠ .glide) w v o := by
  by_cases h : f = .glide
  · subst f
    cases v with
    | none => simp [join,expandE_iff,Reads]
    | some v => cases v <;> simp [join,expandE_iff,Reads]
  · have a : Ru.voices f.phone false = [.light,.full,.lost] := (particle_iff f h false).2
    rw [join,if_pos ((expandE_iff f).mpr h),a]
    cases v with
    | none => simp [Reads,h]
    | some v => cases v <;> simp [Reads,h,afterY,(no_refeeding f h).1]

def contact (t : Trace) := (onset t.surface).toList.flatMap fun f => join f t.surface

def boundary : Pass Trace Mode String where
  accepts t := ∃ f, onset t.surface = some f
  allows t v o := ∃ f, onset t.surface = some f ∧ Reads (f ≠ .glide) t.surface v o
  run := contact
  checked := by
    intro t v o
    simp [contact,List.mem_flatMap,join_iff]
  progress := by
    intro t
    constructor
    · rintro ⟨f,h⟩
      by_cases v : f = .glide
      · exact ⟨none,_,f,h,fun hn => hn v,rfl⟩
      · exact ⟨some .full,_,f,h,v,rfl⟩
    · rintro ⟨_,_,f,h,_⟩
      exact ⟨f,h⟩

theorem safe : words.Feeds boundary := by
  intro _ n t h
  exact ⟨_,(initial n t h.2.2).2⟩

def grammar := words.chain boundary safe

def Admissible (x : Report) (n : Count) (t : Trace) (v : Mode) (o : String) :=
  Occasion x ∧ Subject x n ∧ Morph n t ∧ Reads (t.route = .vay) t.surface v o

theorem by_route (n : Count) (t : Trace) (m : Morph n t) (v : Mode) (o : String) :
    boundary.allows t v o ↔ Reads (t.route = .vay) t.surface v o := by
  obtain ⟨r,h⟩ := initial n t m
  have k : predicted n t.route ≠ .glide ↔ t.route = .vay := by
    cases e : t.route <;> cases n <;> first | exact (r e).elim | decide
  change (∃ f, onset t.surface = some f ∧ Reads _ _ v o) ↔ _
  simp only [h,Option.some.injEq,exists_eq_left']
  rw [propext k]

-- connects: Panini.Derivation.RootChange | Panini.Whole.RuGlide | trace_iff | Exactly the substituted vay histories feed the three pronunciations. The inner optional v and the outer y remain independent.
-- connects: Panini.Certified.Tense | Panini.Derivation.RootChange | trace_iff | Non-today parokṣa and counted agreement supply the slot for a complete weaving derivation before contact.
theorem trace_iff (x : Report) (n : Count) (t : Trace) (v : Mode) (o : String) :
    ((n,t,v),o) ∈ grammar.run x ↔ Admissible x n t v o := by
  rw [grammar,Pass.checked]
  change ((Occasion x ∧ Subject x n ∧ Morph n t) ∧ boundary.allows t v o) ↔ _
  constructor
  · rintro ⟨⟨d,s,m⟩,j⟩
    exact ⟨d,s,m,(by_route n t m v o).mp j⟩
  · rintro ⟨d,s,m,j⟩
    exact ⟨⟨d,s,m⟩,(by_route n t m v o).mpr j⟩

theorem output_iff (x : Report) (o : String) :
    o ∈ grammar.outputs x ↔ ∃ n t v, Admissible x n t v o := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,trace_iff,exists_eq_right]

theorem progress (x : Report) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues (x : Report) (n : Count) (t : Trace)
    (h : (n,t) ∈ inflect x) : ∃ v o, ((n,t,v),o) ∈ grammar.run x :=
  words.continues boundary safe h

/-- No collapsed or dead branches. An entire retained path gives one
reading and every substitution gives three, including both surfaces
of kit vay. This counts pronunciations, not orthographic variants. -/
theorem multiplicity (n : Count) (t : Trace) (m : Morph n t) :
    (contact t).length = if t.route = .vay then 3 else 1 := by
  obtain ⟨ne,h⟩ := initial n t m
  rw [contact,h]
  cases e : t.route <;> cases n <;> first | exact (ne e).elim | rfl

/-- Time and perception scans are structural. The finite passes choose
at most one count, then at most three traces, with no loop back from
the late deletion to the earlier vowel rules. -/
theorem bounded (x : Report) :
    (grammar.run x).length ≤ 7 ∧
    (grammar.run x).length = (match select x with
      | none => 0 | some .sg => 4 | some _ => 7) := by
  change ((inflect x).flatMap fun (n,t) =>
      (contact t).map fun (v,o) => ((n,t,v),o)).length ≤ 7 ∧
    ((inflect x).flatMap fun (n,t) =>
      (contact t).map fun (v,o) => ((n,t,v),o)).length = _
  unfold inflect
  cases select x with
  | none => decide
  | some n => cases n <;> decide

def report (actors : Nat) : Report :=
  {when_ := ⟨40,30,20,⟨21,some 2⟩,[]⟩,event := 8,actor := ⟨7,actors⟩}

theorem attested :
    [1,2,3].map (fun k => (words.outputs (report k)).map Trace.surface) =
    [["vavau","uvāya"],["vavatuḥ","ūyatuḥ","ūvatuḥ"],["vavuḥ","ūyuḥ","ūvuḥ"]] :=
  Derivation.RootChange.paradigms.2

theorem predictions :
    grammar.outputs (report 1) =
      ["tantre vavau","tantrayuvāya","tantrayuvāya","tantra uvāya"] ∧
    grammar.outputs (report 2) =
      ["tantre vavatuḥ","tantrayūyatuḥ","tantrayūyatuḥ","tantra ūyatuḥ",
       "tantrayūvatuḥ","tantrayūvatuḥ","tantra ūvatuḥ"] ∧
    grammar.outputs (report 4) =
      ["tantre vavuḥ","tantrayūyuḥ","tantrayūyuḥ","tantra ūyuḥ",
       "tantrayūvuḥ","tantrayūvuḥ","tantra ūvuḥ"] := by
  decide

theorem controls :
    "tantrovāya" ∉ grammar.outputs (report 1) ∧
    "tantre uvāya" ∉ grammar.outputs (report 1) ∧
    "tantrayuvāva" ∉ grammar.outputs (report 1) ∧
    "tantrayūvatuḥ" ∉ grammar.outputs (report 1) ∧
    grammar.outputs {report 1 with seen := [8]} = [] ∧
    grammar.outputs {report 1 with pronoun := some ⟨.yusmad,7,.spoken⟩} = [] ∧
    grammar.outputs {report 1 with when_ := {(report 1).when_ with more := [⟨31,some 1⟩]}} = [] ∧
    grammar.outputs (report 0) = [] := by
  rw [predictions.1]
  decide

end Panini.Whole.WeaveWitness
