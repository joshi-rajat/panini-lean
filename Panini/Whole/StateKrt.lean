import Panini.Certified.AffixCompetition
import Panini.Certified.Tense
import Panini.Whole.KrtRole
import Panini.Whole.Capacity
import Panini.Whole.Pass

/-!
# When does the agent of kta have a genitive?

KrtRole starts with an already licensed affix and its time. Here the lexical
event has one or more time alternatives. Check past niṣṭhā, present ñi,
the three productive meanings and the bare citations separately. Only a
surviving grant supplies a kta time to the role and case grammar. A past
event can still have a visible result now. Changing the event time alone
can turn rājñām into rājabhiḥ while leaving the participle unchanged.

Kāśikā on the present addition for ñi, the three senses and ca
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.187.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.188.htm
Nyāsa on the agent of mata and the lexical time reading of śīlita,
rakṣita and kānta. We follow the second explanation of the instrumental.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.67.htm
For past kta, the independent role options and the ordinary niṣṭhā bar
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm

Scope. One ordinary unprefixed root outside the special root lists of
3.4.72, without motion, ingestion, inception or independent case grounds.
The lexical analysis supplies the sense, valency, marker units, stem,
time alternatives of the root itself and previous expression records.
No stem formation is attempted. Only the citation branch tests the
supplied stem against the bare entries of AffixCompetition.quotes.
No open citation extension, special hair feature, future kaṣṭa,
neuter action noun rule or ktavatu. Retain distinct grounds even if
they yield the same case. Project the actor alone, with the intrinsic
nominal reading if already expressed. The optional word interface
uses the six alternating masculine entries at pause. There is no
compound, head inflection, iṭ, consonant change or sandhi analysis.
-/

namespace Panini.Whole.StateKrt

open Certified Batch Integration
open B063 (Case Count)
open Absolutives (Valency Denoted)
open Derivation.StemAlternation (Lexeme)

structure Input where
  time : Tense.Calendar
  root : String
  stem : String
  sense : AffixCompetition.Meaning
  valency : Valency := .objectIntended
  indicators : List String := []
  event : Nat := 0
  actor : Nat := 1
  patient : Nat := 2
  prior : List CaseAssignment.Expression := []

inductive Ground where
  | earlier | marked | sense | cited
  deriving DecidableEq

def BySense (x : Input) :=
  x.sense = .desire ∨ x.sense = .knowledge ∨ x.sense = .honour

def ByText (x : Input) := (([],x.root),x.stem) ∈ AffixCompetition.quotes

def Evidence (x : Input) : Ground → Prop
  | .earlier => Tense.Past x.time
  | .marked => Tense.Present x.time ∧ "ñi" ∈ x.indicators
  | .sense => Tense.Present x.time ∧ BySense x
  | .cited => Tense.Present x.time ∧ ByText x

def Domain (x : Input) :=
  Tense.Past x.time ∨
    (Tense.Present x.time ∧ ("ñi" ∈ x.indicators ∨ BySense x ∨ ByText x))

/-- No presumption that failure of the past test implies present time.
The role slot of the common affix frame is left unassigned. -/
def event (x : Input) : RecurringActs.Frame :=
  { root := x.root, markers := x.indicators, actor := x.actor,
    meaning := .other, time := if Tense.going x.time then .present else .unspecified }

def lexical (x : Input) : AffixCompetition.Use :=
  { f := event x, meaning := x.sense }

def check (x : Input) : Ground → Bool
  | .earlier => Tense.nistha {time := x.time, result := .give .kta}
  | .marked => RecurringActs.presentKta (RecurringActs.attach (event x) "kta")
  | .sense => AffixCompetition.expandedKta (AffixCompetition.trial (lexical x) .meaning)
  | .cited =>
    AffixCompetition.expandedKta (AffixCompetition.trial (lexical x) (.citation x.stem))

theorem current (x : Input) : (event x).time = .present ↔ Tense.Present x.time := by
  simp [event,Tense.going_iff]

theorem no_future (x : Input) : (event x).time ≠ .future := by
  unfold event
  split <;> simp

private theorem introduced (x : Input) :
    RecurringActs.Takes (RecurringActs.attach (event x) "kta") "kta" := by
  simp [RecurringActs.Takes,RecurringActs.TakesAs,RecurringActs.formation_iff,
    RecurringActs.attach,RecurringActs.attachAs]

private theorem expanded (x : Input) (r : AffixCompetition.Route) :
    AffixCompetition.expandedKta (AffixCompetition.trial (lexical x) r) = true ↔
      Tense.Present x.time ∧ AffixCompetition.Current (lexical x) r := by
  rw [AffixCompetition.exactExpandedKta.iff_spec]
  change ((_ ∧ _) ∨ ((event x).time = .future ∧ _)) ∧
    RecurringActs.Takes (RecurringActs.attach (event x) "kta") "kta" ↔ _
  simp only [introduced, and_true, no_future, false_and, or_false]
  exact and_congr (current x) Iff.rfl

-- connects: Panini.Certified.RecurringActs | Panini.Certified.AffixCompetition | grant_iff | Resolve the marked kta trials for the same lexical event and separate each present ground from the past grant.
theorem grant_iff (x : Input) (r : Ground) : check x r = true ↔ Evidence x r := by
  cases r with
  | earlier => simp [check,Tense.exactNistha.iff_spec,Tense.NisthaLaw,Evidence]
  | marked =>
    rw [check,RecurringActs.exactPresentKta.iff_spec]
    change (event x).time = .present ∧ "ñi" ∈ x.indicators ∧
      RecurringActs.Takes (RecurringActs.attach (event x) "kta") "kta" ↔ _
    simp [introduced,current,Evidence]
  | sense => exact expanded x .meaning
  | cited =>
    rw [check,expanded,Evidence]
    apply and_congr_right
    intro _
    simp [AffixCompetition.Current,AffixCompetition.Quoted,AffixCompetition.Hair,
      AffixCompetition.Further,AffixCompetition.More,AffixCompetition.antecedents,
      lexical,event,ByText]

theorem eligible (x : Input) : Domain x ↔ ∃ r, Evidence x r := by
  constructor
  · rintro (p|⟨t,m|m|m⟩)
    · exact ⟨.earlier,p⟩
    · exact ⟨.marked,t,m⟩
    · exact ⟨.sense,t,m⟩
    · exact ⟨.cited,t,m⟩
  · rintro ⟨r,h⟩
    cases r with
    | earlier => exact .inl h
    | marked => exact .inr ⟨h.1,.inl h.2⟩
    | sense => exact .inr ⟨h.1,.inr (.inl h.2)⟩
    | cited => exact .inr ⟨h.1,.inr (.inr h.2)⟩

def Ground.time : Ground → KrtRole.Time
  | .earlier => .past
  | _ => .present

abbrev Head := Input × KrtRole.Time

def grounds : List Ground := [.earlier,.marked,.sense,.cited]

def issue : Pass Input Ground Head where
  accepts := Domain
  allows x r h := Evidence x r ∧ h = (x,r.time)
  run x := (grounds.filter (check x)).map fun r => (r,x,r.time)
  checked x r h := by
    have all : r ∈ grounds := by cases r <;> decide
    simp only [List.mem_map,List.mem_filter,grant_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,a⟩,rfl,b⟩
      exact ⟨a,b.symm⟩
    · rintro ⟨a,b⟩
      exact ⟨r,⟨all,a⟩,rfl,b.symm⟩
  progress x := by simp [eligible]

def frame (h : Head) : KrtRole.Frame :=
  { family := .kta h.2, verb := {key := .other}, stem := h.1.stem,
    valency := h.1.valency, event := h.1.event, actor := h.1.actor,
    patient := h.1.patient, ending := ['t','a'], prior := h.1.prior }

/-- Role and case criteria directly on discourse data. -/
def Role (x : Input) (d : Denoted) :=
  (x.valency = .objectIntended ∧ d = .object) ∨
  (x.valency ≠ .objectIntended ∧ d = .action) ∨
  (x.valency = .intransitive ∧ (d = .agent ∨ d = .locus))

def Free (x : Input) (d : Denoted) :=
  d ≠ .agent ∧ CaseAssignment.Unexpressed ⟨⟨x.event,x.actor,.agent⟩,x.prior⟩

def Actor (x : Input) (t : KrtRole.Time) (d : Denoted) (c : Case) :=
  (Free x d ∧ (t = .present ∨ d = .locus) ∧ c = .gen) ∨
  (Free x d ∧ t ≠ .present ∧ d ≠ .locus ∧ c = .instr) ∨
  (¬Free x d ∧ c = .nom)

theorem meaning (h : Head) (d : Denoted) :
    KrtRole.Meaning (frame h) d ↔ Role h.1 d := by
  cases hv : h.1.valency <;>
    simp [KrtRole.Meaning,KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,
      KrtRole.PlaceKta,frame,hv,Role]
  all_goals cases d <;> simp

theorem row (h : Head) (d : Denoted) (c : Case) :
    KrtRole.Row (frame h) d .actor c ↔ Actor h.1 h.2 d c := by
  have f : KrtRole.Free (frame h) d .actor ↔ Free h.1 d := Iff.rfl
  have g : KrtRole.Genitive (frame h) d .actor ↔
      Free h.1 d ∧ (h.2 = .present ∨ d = .locus) := by
    rw [KrtRole.Genitive,f]
    simp [KrtRole.OpenHead,KrtRole.Restored,frame]
  have k : ¬ KrtRole.Gerundive (frame h) := by simp [KrtRole.Gerundive,frame]
  have a : Arguments.row (KrtRole.slot (frame h) .actor).role = .instr := rfl
  by_cases u : Free h.1 d <;>
    simp [KrtRole.Row,Actor,g,f,k,a,u,not_or,and_assoc]

theorem choices (h : Head) (n : Count) (d : Denoted) (c : Case) :
    (d,c) ∈ KrtRole.choices (frame h) .actor n ↔ Role h.1 d ∧ Actor h.1 h.2 d c := by
  rw [KrtRole.choices_iff,KrtRole.License,meaning,row,and_iff_right (show
    KrtRole.Present (frame h) .actor from .inl rfl)]

theorem single (h : Head) (d : Denoted) :
    ∃ c, ∀ u, Actor h.1 h.2 d u ↔ u = c := by
  by_cases f : Free h.1 d
  · by_cases g : h.2 = .present ∨ d = .locus
    · refine ⟨.gen,fun u => ?_⟩
      simp only [Actor,f,true_and,not_true_eq_false,false_and,or_false]
      rcases g with a|a <;> simp [a]
    · rw [not_or] at g
      exact ⟨.instr,fun u => by simp [Actor,f,g.1,g.2]⟩
  · exact ⟨.nom,fun u => by simp [Actor,f]⟩

def settle (n : Count) : Pass Head Denoted Case where
  accepts _ := True
  allows h d c := Role h.1 d ∧ Actor h.1 h.2 d c
  run h := KrtRole.choices (frame h) .actor n
  checked h d c := choices h n d c
  progress h := by
    have r : ∃ d, Role h.1 d := by
      by_cases v : h.1.valency = .objectIntended
      · exact ⟨.object,.inl ⟨v,rfl⟩⟩
      · exact ⟨.action,.inr (.inl ⟨v,rfl⟩)⟩
    obtain ⟨d,p⟩ := r
    obtain ⟨c,b⟩ := single h d
    exact iff_of_true trivial ⟨d,c,p,(b c).mpr rfl⟩

theorem safe (n : Count) : issue.Feeds (settle n) := fun _ _ _ _ => trivial

def pipeline (n : Count) := issue.chain (settle n) (safe n)

def readings (x : Input) (n : Count) :=
  ((pipeline n).run x).map fun ((r,_,d),c) => (r,d,c)

def Derives (x : Input) (r : Ground) (d : Denoted) (c : Case) :=
  Evidence x r ∧ Role x d ∧ Actor x r.time d c

-- connects: Panini.Certified.AffixCompetition | Panini.Whole.KrtRole | sound_complete | The time of each licensed kta, its actual denotation and prior expression jointly determine the agent's case.
theorem sound_complete (x : Input) (n : Count) (r : Ground) (d : Denoted) (c : Case) :
    (r,d,c) ∈ readings x n ↔ Derives x r d c := by
  rw [readings,List.mem_map]
  constructor
  · rintro ⟨⟨⟨_,h,_⟩,_⟩,p,e⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl⟩
    obtain ⟨⟨a,u⟩,b⟩ := ((pipeline n).checked ..).mp p
    dsimp only at u
    subst h
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨((r,(x,r.time),d),c),((pipeline n).checked ..).mpr ⟨⟨a,rfl⟩,b⟩,rfl⟩

theorem progress (x : Input) (n : Count) : readings x n ≠ [] ↔ Domain x := by
  simpa [readings] using ((pipeline n).productive x).symm

/-- Every admitted source and every valid interpretation continue. -/
theorem continues (x : Input) (n : Count) (r : Ground) (d : Denoted)
    (a : Evidence x r) (b : Role x d) : ∃ c, (r,d,c) ∈ readings x n := by
  obtain ⟨c,p⟩ := single (x,r.time) d
  exact ⟨c,(sound_complete ..).mpr ⟨a,b,(p c).mpr rfl⟩⟩

/-- The time alternatives cannot force two different prescription times. -/
theorem disjoint (t : Tense.Calendar) (p : Tense.Past t) : ¬ Tense.Present t := by
  intro h
  have a : t.first ∈ Tense.times t := List.mem_cons_self
  obtain ⟨f,e,b⟩ := p t.first a
  exact Nat.not_le.mpr b ((h t.first a).2 f e)

theorem time_iff {x : Input} {r : Ground} (h : Evidence x r) :
    r.time = .present ↔ Tense.Present x.time := by
  cases r with
  | earlier => exact iff_of_false (by decide) (disjoint _ h)
  | marked | sense | cited => exact iff_of_true rfl h.1

/-- Read back the lexical time from the case of a free actor. A genuine
locus interpretation is the exact exception to genitive as a time test. -/
theorem genitive_iff (x : Input) (n : Count) (d : Denoted) :
    (∃ r, (r,d,.gen) ∈ readings x n) ↔
      Domain x ∧ Role x d ∧ Free x d ∧ (Tense.Present x.time ∨ d = .locus) := by
  simp only [sound_complete,Derives,Actor,reduceCtorEq,
    and_true,and_false,or_false]
  constructor
  · rintro ⟨r,a,b,f,t⟩
    exact ⟨(eligible x).mpr ⟨r,a⟩,b,f,t.imp_left (time_iff a).mp⟩
  · rintro ⟨a,b,f,t⟩
    obtain ⟨r,e⟩ := (eligible x).mp a
    exact ⟨r,e,b,f,t.imp_left (time_iff e).mpr⟩

theorem instrumental_iff (x : Input) (n : Count) (d : Denoted) :
    (∃ r, (r,d,.instr) ∈ readings x n) ↔
      Tense.Past x.time ∧ Role x d ∧ Free x d ∧ d ≠ .locus := by
  simp only [sound_complete,Derives,Actor,reduceCtorEq,and_true,and_false,false_or,or_false]
  constructor
  · rintro ⟨r,e,a,f,k,b⟩
    cases r with
    | earlier => exact ⟨e,a,f,b⟩
    | marked | sense | cited => exact (k rfl).elim
  · rintro ⟨p,a,f,b⟩
    exact ⟨.earlier,p,a,f,by decide,b⟩

/-! A cardinal selects the same column for the kta decision and the
actual dependent form. The word relation tests independent analysis. -/

def formsAt (a : Lexeme) (k : Nat) (n : Count) (p : Ground × Denoted × Case) :=
  ((Alternating.grammar false).outputs ⟨a,p.2.2,k⟩).map fun w => (p.1,p.2.1,p.2.2,n,w)

def words (x : Input) (a : Lexeme) (k : Nat) :=
  (NumberCase.number? k).toList.flatMap fun n =>
    (readings x n).flatMap (formsAt a k n)

-- connects: Panini.Whole.KrtRole | Panini.Whole.Alternating | words_iff | The case licensed for this role and time reaches the alternating stem at exactly the number determined by the actor count.
theorem words_iff (x : Input) (a : Lexeme) (k : Nat) (r : Ground) (d : Denoted)
    (c : Case) (n : Count) (w : String) :
    (r,d,c,n,w) ∈ words x a k ↔
      Derives x r d c ∧ Nominal.Numbered k n ∧ (c,n) ∈ Derivation.StemAlternation.analyse a w := by
  simp only [words,List.mem_flatMap,Option.mem_toList,Option.mem_def,Nominal.column]
  constructor
  · rintro ⟨_,num,⟨_,_,_⟩,p,u⟩
    obtain ⟨y,v,e⟩ := List.mem_map.mp u
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨m,hm,hw⟩ := (Alternating.inverse ..).mp v
    obtain rfl := Construction.number_unique num hm
    exact ⟨(sound_complete ..).mp p,num,hw⟩
  · rintro ⟨h,num,hw⟩
    exact ⟨n,num,(r,d,c),(sound_complete ..).mpr h,
      List.mem_map.mpr ⟨w,(Alternating.inverse false ⟨a,c,k⟩ w).mpr ⟨n,num,hw⟩,rfl⟩⟩

theorem realizes (x : Input) (a : Lexeme) (k : Nat) (r : Ground) (d : Denoted)
    (c : Case) (n : Count) :
    (∃ w, (r,d,c,n,w) ∈ words x a k) ↔
      (r,d,c) ∈ readings x n ∧ Nominal.Numbered k n := by
  simp only [words_iff,sound_complete]
  constructor
  · rintro ⟨_,h,u,_⟩
    exact ⟨h,u⟩
  · rintro ⟨h,u⟩
    obtain ⟨t,z⟩ := Alternating.exists_form a c n
    exact ⟨t.surface,h,u,(Derivation.StemAlternation.analyse_iff ..).mpr
      ⟨t,(Alternating.history_iff ..).mpr z,rfl⟩⟩

theorem word_progress (x : Input) (a : Lexeme) (k : Nat) :
    words x a k ≠ [] ↔ Domain x ∧ 0 < k := by
  constructor
  · intro h
    obtain ⟨⟨r,d,c,n,w⟩,u⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨v,z⟩ := (realizes ..).mp ⟨w,u⟩
    exact ⟨(progress x n).mp (List.ne_nil_of_mem v),(Alternating.has_number k).mpr ⟨n,z⟩⟩
  · rintro ⟨h,t⟩
    obtain ⟨n,z⟩ := (Alternating.has_number k).mp t
    obtain ⟨⟨r,d,c⟩,v⟩ := List.exists_mem_of_ne_nil _ ((progress x n).mpr h)
    obtain ⟨w,u⟩ := (realizes x a k r d c n).mpr ⟨v,z⟩
    exact List.ne_nil_of_mem u

/-! Termination. All scans are structural on finite inputs. At most
three simultaneous grounds times three roles. Each role has exactly
one case and the one optional alternating cell is unreachable. -/

private theorem bounded_map {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (b : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := b x List.mem_cons_self
    have t := ih (fun y u => b y (List.mem_cons_of_mem _ u))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem source_bound (x : Input) : (issue.outputs x).length ≤ 3 := by
  simp only [Pass.outputs,issue,List.length_map]
  have nd := (show grounds.Nodup by decide).filter (check x)
  by_cases past : Tense.Past x.time
  · have u : grounds.filter (check x) ⊆ [.earlier] := by
      intro r hr
      have e := (grant_iff x r).mp (List.mem_filter.mp hr).2
      cases r with
      | earlier => simp
      | marked | sense | cited => exact (disjoint _ past e.1).elim
    exact Nat.le_trans (Capacity.bound_by_cover nd _ u) (by decide)
  · apply Capacity.bound_by_cover nd [.marked,.sense,.cited]
    intro r hr
    have e := (grant_iff x r).mp (List.mem_filter.mp hr).2
    cases r with
    | earlier => exact (past e).elim
    | marked | sense | cited => simp

theorem role_bound (h : Head) : (KrtRole.roles (frame h)).length ≤ 3 := by
  by_cases v : h.1.valency = .objectIntended
  · have sub : KrtRole.roles (frame h) ⊆ [.object] := by
      intro d p
      rw [KrtRole.roles_iff,meaning] at p
      simpa [Role,v] using p
    exact Nat.le_trans (Capacity.bound_by_cover (KrtRole.unique _) _ sub) (by decide)
  · apply Capacity.bound_by_cover (KrtRole.unique _) [.action,.agent,.locus]
    intro d p
    rw [KrtRole.roles_iff,meaning] at p
    rcases p with ⟨a,_⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩
    · contradiction
    all_goals simp

theorem case_bound (h : Head) (n : Count) : ((settle n).outputs h).length ≤ 3 := by
  simp only [Pass.outputs,settle,List.length_map,KrtRole.choices]
  refine Nat.le_trans (bounded_map _ _ 1 ?_) (by simpa using role_bound h)
  intro d _
  rw [List.length_map]
  obtain ⟨c,a⟩ := single h d
  have nd : ((KrtRole.plan d .actor).rows (frame h) (Grammar.Roles.nominalCount n)).Nodup := by
    have mem : KrtRole.Seat.actor ∈ KrtRole.seats (frame h) :=
      (KrtRole.seats_iff ..).mpr (.inl rfl)
    simp only [KrtRole.plan,mem,↓reduceIte]
    exact Cases.Test.nodup Dependent.test (KrtRole.facts (frame h) d .actor)
      (Grammar.Roles.nominalCount n)
  apply Capacity.bound_by_cover nd [c]
  intro u b
  rw [Construction.exactRows] at b
  exact List.mem_singleton.mpr ((a u).mp ((row h d u).mp b.2))

theorem bound (x : Input) (n : Count) : (readings x n).length ≤ 9 := by
  rw [readings,List.length_map,← List.length_map (f := Prod.snd),← Pass.outputs,
    pipeline,Pass.outputs_chain]
  exact Nat.le_trans (bounded_map _ _ 3 (fun h _ => case_bound h n))
    (Nat.mul_le_mul_right 3 (source_bound x))

theorem word_bound (x : Input) (a : Lexeme) (k : Nat) : (words x a k).length ≤ 9 := by
  unfold words
  cases e : NumberCase.number? k with
  | none => simp
  | some n =>
    simp only [Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine Nat.le_trans (bounded_map _ _ 1 ?_) (by simpa using bound x n)
    rintro ⟨r,d,c⟩ p
    have avoid : c ≠ .loc := by
      have u := ((sound_complete ..).mp p).2.2
      rintro rfl
      simp [Actor] at u
    simp [formsAt,Alternating.outputs false ⟨a,c,k⟩ n ((Nominal.column ..).mp e),
      Derivation.StemAlternation.form_count,avoid]

/-! The same attachment on either side of the reference boundary.
Only the lexical time differs. Prior expression must match this event. -/

def ongoing : Tense.Calendar := ⟨10,5,6,⟨8,some 2⟩,[]⟩
def ended : Tense.Calendar := {ongoing with first := ⟨8,some 1⟩}
def kings : Lexeme := .anStem .king

def known : Input :=
  { time := ongoing, root := "jñā", stem := "jñāta", sense := .knowledge }

def guarded : Input :=
  { time := ongoing, root := "rakṣ", stem := "rakṣita", sense := .different "guard" }

def anterior (x : Input) : Input := {x with time := ended}

theorem royal_forms :
    words known kings 3 = [(.sense,.object,.gen,.pl,"rājñām")] ∧
    words (anterior known) kings 3 = [(.earlier,.object,.instr,.pl,"rājabhiḥ")] ∧
    words guarded kings 1 = [(.cited,.object,.gen,.sg,"rājñaḥ")] ∧
    words (anterior guarded) kings 1 = [(.earlier,.object,.instr,.sg,"rājñā")] := by
  repeat' apply And.intro
  all_goals decide +kernel

def priorMark (e : Nat) : CaseAssignment.Expression := ⟨⟨e,1,.agent⟩,some .compound⟩

theorem controls :
    words {known with prior := [priorMark 0]} kings 3 =
      [(.sense,.object,.nom,.pl,"rājānaḥ")] ∧
    words {known with prior := [priorMark 1]} kings 3 = words known kings 3 ∧
    words {known with sense := .different "other"} kings 3 = [] ∧
    words {guarded with stem := "śīlita"} kings 1 = [] ∧
    words {known with time := {ongoing with more := [ended.first]}} kings 3 = [] ∧
    words known kings 0 = [] := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Dhātupāṭhavistara lists ñikṣvidā as transitive for moistening
and ñiṣvap as intransitive for sleep. With the latter reading the
citation supta supplies a second independent present ground.
https://samskrtam.info/dhatupathah.php
The bare ñ is a synthetic marker control. -/
def damp : Input :=
  { time := ongoing, root := "kṣvid", stem := "kṣviṇṇa", sense := .different "moisten",
    indicators := ["ñi","ā"] }

def sleep : Input :=
  { time := ongoing, root := "svap", stem := "supta", sense := .different "sleep",
    indicators := ["ñi"], valency := .intransitive }

theorem marker_controls :
    readings damp .sg = [(.marked,.object,.gen)] ∧
    readings (anterior damp) .sg = [(.earlier,.object,.instr)] ∧
    readings sleep .sg =
      [(.marked,.action,.gen),(.marked,.agent,.nom),(.marked,.locus,.gen),
       (.cited,.action,.gen),(.cited,.agent,.nom),(.cited,.locus,.gen)] ∧
    readings (anterior sleep) .sg =
      [(.earlier,.action,.instr),(.earlier,.agent,.nom),(.earlier,.locus,.gen)] ∧
    readings {damp with indicators := ["ñ","ā"]} .sg = [] := by
  repeat' apply And.intro
  all_goals decide +kernel

end Panini.Whole.StateKrt
