import Panini.Whole.FordSchedule
import Panini.Whole.FordLanguage

/-!
# From an evidence pool to scheduled singular utterances

FordSight derives citation triples from the event and the selected
3.3.120 reading. Only triples passing the FordContact cuts enter the
scheduler. Naming, possession, argument assignment and inflection
remain the earlier passes. Scheduling concerns only the two contacts
and the t opportunity that the glide can create.

A single FordSchools policy governs the entire pool. We enforce it as
soon as the left reading settles, possibly while the other contact
is still open. We compare this with applying that policy to the
unlabelled output of FordJoined. The scheduling preference can depend
on the citation and on both current windows. It cannot pick a nasal
or force a particular way of settling an open window.

We use the singular domain, lexical evidence, short-a condition and
Kāśikā readings of Whole.FordSight, FordContact and FordSchools. As in
FordLanguage, the two recitation parameters are comparison settings.
The language result counts only complete accepted utterances.
-/

namespace Panini.Whole.FordExecution
open Integration FordSchedule
open FordSight (Event Good spell)
open ToolRivals (Input)
open Sight (Sentence)
open FordContact (Route)

abbrev School := FordSchools.Policy
abbrev Preference := Sentence → Policy

/-- Once a choice has been recorded at the left window the teacher's
condition is already decidable, independently of the nasal outcome. -/
def keep (p : School) (s : State) : Bool :=
  match s.1 with
  | .fixed r b => FordSchools.check p (r,b)
  | _ => true

def Accepted (p : School) (s : State) : Prop :=
  ∀ r b, s.1 = .fixed r b → FordSchools.Allowed p r b

theorem keep_iff (p : School) (s : State) :
    keep p s = true ↔ Accepted p s := by
  rcases s with ⟨l,r⟩
  cases l <;> simp [keep,Accepted,FordSchools.checked]

def machine (p : School) (q : Policy) : Engine.System State Action where
  next s := ((scheduled q).next s).filter fun m => keep p m.2
  rank := (scheduled q).rank
  decreases s k t h := (scheduled q).decreases s k t (List.mem_filter.mp h).1

theorem step (p : School) (q : Policy) (s : State) (k : Action) (t : State) :
    (k,t) ∈ (machine p q).next s ↔
      (k,t) ∈ (scheduled q).next s ∧ Accepted p t := by
  rw [machine,List.mem_filter,keep_iff]

/-- No further left decision is possible once one has been written.
In particular no later right edit can undo a school exclusion. -/
theorem persistent {q : Policy} {s t : State} {k : Action}
    (m : (k,t) ∈ (scheduled q).next s) (p : School)
    (h : keep p t = true) : keep p s = true := by
  have step := (checked.moves _ _ _).mp (subset m)
  cases k with
  | inl k =>
    rcases s with ⟨l,r⟩
    cases l with
    | citation => rfl
    | ty => rfl
    | fixed => cases step.1
  | inr k =>
    have e : s.1 = t.1 := step.2
    unfold keep
    rw [e]
    exact h

theorem survives {q : Policy} {s t : State} {h : History}
    (m : Engine.Legal (scheduled q) s h t) (p : School)
    (k : keep p t = true) : keep p s = true := by
  induction m with
  | stop => exact k
  | step j _ ih => exact persistent j p (ih k)

/-! ## An open side always has a continuation -/

theorem singleton (p : School) :
    FordSchools.check p (.glide,false) = true := by
  rw [FordSchools.checked,FordSchools.conditions]
  exact ⟨.inl rfl,.inl rfl⟩

private theorem left_live (p : School) (s : State) :
    ((fromLeft s).filter fun m => keep p m.2) = [] ↔ fromLeft s = [] := by
  refine ⟨fun k => ?_,fun k => by rw [k]; rfl⟩
  rw [List.filter_eq_nil_iff] at k
  rcases s with ⟨l,r⟩
  cases l with
  | citation =>
    have m : (Sum.inl (.vowel .glide),Left.ty,r) ∈ fromLeft (.citation,r) :=
      List.mem_cons_self
    exact (k _ m rfl).elim
  | ty =>
    have m : (Sum.inl (.resolveT false),Left.fixed .glide false,r) ∈ fromLeft (.ty,r) :=
      List.mem_cons_self
    exact (k _ m (singleton p)).elim
  | fixed => rfl

private theorem right_live (p : School) (s : State) (ok : keep p s = true) :
    ((fromRight s).filter fun m => keep p m.2) = [] ↔ fromRight s = [] := by
  refine ⟨fun k => ?_,fun k => by rw [k]; rfl⟩
  rw [List.filter_eq_nil_iff] at k
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact k _ h ok

theorem stop_iff (p : School) (q : Policy) (s : State) (ok : keep p s = true) :
    (machine p q).next s = [] ↔ (scheduled q).next s = [] := by
  change ((chosen q s).filter fun m => keep p m.2) = [] ↔ chosen q s = []
  unfold chosen
  split
  · exact right_live p s ok
  split
  · exact left_live p s
  split
  · exact left_live p s
  · exact right_live p s ok

/-- Outside the admitted states the transition list is empty. That
case is unreachable from the two original citation windows. -/
theorem final_iff (p : School) (q : Policy) (s : State) :
    (machine p q).next s = [] ↔
      ¬Accepted p s ∨ ∃ r b n, s = (.fixed r b,.fixed n) := by
  rw [← keep_iff,← scheduled_stop q]
  by_cases h : keep p s = true
  · simp only [h,not_true_eq_false,false_or,stop_iff p q s h]
  · exact iff_of_true (List.eq_nil_iff_forall_not_mem.mpr (by
      rintro ⟨k,t⟩ m
      obtain ⟨j,ok⟩ := List.mem_filter.mp m
      exact h (persistent j p ok))) (.inl h)

/-- A transition on the nonpreferred side requires evidence that the
preferred side is finished. This criterion uses only the local relations. -/
def Honors (q : Policy) (s : State) : Action → Prop
  | .inl _ => q s = .left ∨ rightRules.finished s.2
  | .inr _ => q s = .right ∨ leftRules.finished s.1

theorem side (q : Policy) (s : State) (k : Action) (t : State) :
    (k,t) ∈ (scheduled q).next s ↔ rules.step s k t ∧ Honors q s k := by
  cases k with
  | inl k =>
    have leftOnly : (Sum.inl k,t) ∈ fromLeft s ↔ rules.step s (.inl k) t := by
      rw [← checked.moves]
      change _ ↔ _ ∈ fromLeft s ++ fromRight s
      simp [fromRight]
    by_cases l : left.next s.1 = []
    · have no : ¬rules.step s (.inl k) t :=
        fun m => List.ne_nil_of_mem ((leftOK.moves ..).mpr m.1) l
      simp [scheduled,chosen,l,no,fromRight]
    · cases h : q s <;> by_cases r : right.next s.2 = [] <;>
        simp [scheduled,chosen,Honors,h,l,r,← rightOK.stop,leftOnly,fromRight]
  | inr k =>
    have rightOnly : (Sum.inr k,t) ∈ fromRight s ↔ rules.step s (.inr k) t := by
      rw [← checked.moves]
      change _ ↔ _ ∈ fromLeft s ++ fromRight s
      simp [fromLeft]
    by_cases r : right.next s.2 = []
    · have no : ¬rules.step s (.inr k) t :=
        fun m => List.ne_nil_of_mem ((rightOK.moves ..).mpr m.1) r
      by_cases l : left.next s.1 = [] <;> simp [scheduled,chosen,l,r,no,fromLeft,fromRight]
    · cases h : q s <;> by_cases l : left.next s.1 = [] <;>
        simp [scheduled,chosen,Honors,h,l,r,← leftOK.stop,rightOnly,fromLeft]

def reference (p : School) (q : Policy) : Rules State Action where
  step s k t := (rules.step s k t ∧ Honors q s k) ∧ Accepted p t
  finished s := ¬Accepted p s ∨ ∃ r b n, s = (.fixed r b,.fixed n)

def correct (p : School) (q : Policy) : Implements (machine p q) (reference p q) :=
  ⟨fun s k t => by rw [step,side]; rfl,final_iff p q⟩

theorem finite (p : School) (q : Policy) (s : Nat → State) :
    ¬∀ i, ∃ k, (reference p q).step (s i) k (s (i+1)) :=
  (correct p q).no_infinite_path s

theorem valid_prefix {p : School} {q : Policy} {s t : State} {h : History}
    (m : (reference p q).Prefix s h t) (ok : Accepted p s) :
    Accepted p t := by
  induction m with
  | nil => exact ok
  | cons j _ ih => exact ih j.2

theorem initial_ok (p : School) : Accepted p start := (keep_iff ..).mp rfl

theorem continues {p : School} {q : Policy} {s : State} {h : History}
    (m : (reference p q).Prefix start h s) :
    h.length + lRank s.1 + rRank s.2 ≤ 4 ∧
    ∃ k r b n, (h ++ k,(.fixed r b,.fixed n)) ∈ Engine.runs (machine p q) start ∧
      FordSchools.Allowed p r b := by
  rw [Nat.add_assoc]
  refine ⟨(correct p q).bound m,?_⟩
  obtain ⟨k,t,f,u⟩ := (correct p q).extend m
  have ok := valid_prefix f.ends.1 (valid_prefix m (initial_ok _))
  obtain ⟨r,b,n,rfl⟩ := Or.resolve_left f.ends.2 (not_not_intro ok)
  exact ⟨k,r,b,n,u,ok r b rfl⟩

/-! ## Eager checking and retrospective checking agree -/

theorem history_iff (p : School) (q : Policy) (h : History) (t : State) :
    (h,t) ∈ Engine.runs (machine p q) start ↔
      (h,t) ∈ Engine.runs (scheduled q) start ∧ Accepted p t := by
  rw [Engine.mem_runs,Engine.mem_runs]
  have a := initial_ok p
  generalize start = s at *
  constructor
  · intro m
    induction m with
    | stop k =>
      exact ⟨.stop ((stop_iff p q _ ((keep_iff ..).mpr a)).mp k),a⟩
    | step j _ ih =>
      obtain ⟨m,ok⟩ := (step ..).mp j
      obtain ⟨k,v⟩ := ih ok
      exact ⟨.step m k,v⟩
  · rintro ⟨m,ok⟩
    induction m with
    | stop k => exact .stop ((stop_iff p q _ ((keep_iff ..).mpr ok)).mpr k)
    | step j tail ih =>
      have u := (keep_iff ..).mp (survives tail p ((keep_iff ..).mpr ok))
      exact .step ((step ..).mpr ⟨j,u⟩) (ih u ok)

private theorem prune {p : School} {q : Policy} {ms : List (Action × State)}
    (k : ∀ m ∈ ms, keep p m.2 = true →
      Engine.outcomes (machine p q) m.2 =
        (Engine.outcomes (scheduled q) m.2).filter (keep p)) :
    ((ms.filter fun m => keep p m.2).flatMap fun m =>
      Engine.outcomes (machine p q) m.2) =
    (ms.flatMap fun m => Engine.outcomes (scheduled q) m.2).filter (keep p) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have tail := ih fun e h => k e (List.mem_cons_of_mem _ h)
    by_cases h : keep p m.2 = true
    · simp only [List.filter_cons,h,if_true,List.flatMap_cons,List.filter_append,
        k m List.mem_cons_self h,tail]
    · have no : (Engine.outcomes (scheduled q) m.2).filter (keep p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t mem a
        obtain ⟨_,path⟩ := Engine.mem_outcomes.mp mem
        exact h (survives path p a)
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false,List.flatMap_cons,List.filter_append,
        no,List.nil_append,tail]

theorem retrospective (p : School) (q : Policy) (s : State) (ok : keep p s = true) :
    Engine.outcomes (machine p q) s =
      (Engine.outcomes (scheduled q) s).filter (keep p) := by
  rw [Engine.outcomes_eq (machine p q) s,Engine.outcomes_eq (scheduled q) s]
  by_cases h : (scheduled q).next s = []
  · rw [(stop_iff p q s ok).mpr h,h]
    simp [ok]
  · simp only [List.isEmpty_iff,stop_iff p q s ok,h,if_false]
    apply prune
    rintro ⟨a,t⟩ m live
    exact retrospective p q t live
termination_by (scheduled q).rank s
decreasing_by exact (scheduled q).decreases s a t m

/-! ## Linking the unlabelled string to the settled trace -/

def accepts (p : School) (e : Event) (z : String) :=
  FordSchools.check p (FordSchools.observe e.evidence.item z)

theorem fit (e : Event) (u : String) :
    FordContact.fits (spell e u) = true ↔ (u ++ "am").data.head? = some 'a' := by
  rw [FordContact.fits_iff]
  exact ⟨fun ⟨_,_,_,h⟩ => h.2.2.1,
    fun h => ⟨_,u.data,"śyati".data,FordContact.citation _,rfl,h,rfl⟩⟩

theorem written (e : Event) (u : String) (r : Route) (b : Bool) (n : Batch.B200.Segment)
    (h : FordContact.fits (spell e u) = true) :
    display (spell e u) (.fixed r b,.fixed n) = FordSchools.text e.evidence.item u r b n :=
  String.ext (display_cut
    (show FordContact.Cut (spell e u) (FordContact.initial e.evidence.item) u.data
      "śyati".data from ⟨FordContact.citation _,rfl,(fit ..).mp h,rfl⟩) _)

theorem readback (p : School) (q : Policy) (e : Event) (u : String)
    (h : FordContact.fits (spell e u) = true) {t : State}
    (m : t ∈ Engine.outcomes (scheduled q) start) :
    keep p t = accepts p e (display (spell e u) t) := by
  obtain ⟨_,path⟩ := Engine.mem_outcomes.mp m
  obtain ⟨r,b,n,rfl⟩ := (scheduled_stop ..).mp path.terminal
  rw [accepts,written e u r b n h,FordSchools.parsed]
  rfl

/-! ## The combined workflow -/

structure Record where
  citation : Sentence
  history : History
  terminal : State

def Record.word (a : Record) := display a.citation a.terminal

def process (p : School) (f : Preference) (w : Sentence) : List Record :=
  if FordContact.fits w then
    (Engine.runs (machine p (f w)) start).map fun m => ⟨w,m.1,m.2⟩
  else []

def execute (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference) :=
  (FordSight.run b xs e).flatMap (process p f)

def words (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference) :=
  (execute b xs e p f).map Record.word

/-- An admitted triple uses the same object in the naming derivation,
the singular accusative and the two exposed contacts. -/
def Admission (b : Bool) (xs : List Input) (e : Event) (w : Sentence) :=
  Good e ∧ ∃ x ∈ xs, ∃ s u, FordScene.Licenses b x s ∧ Nominal.BaseOf s u ∧
    (u ++ "am").data.head? = some 'a' ∧ w = spell e u

theorem admission_iff (b : Bool) (xs : List Input) (e : Event) (w : Sentence) :
    w ∈ FordSight.run b xs e ∧ FordContact.fits w = true ↔ Admission b xs e w := by
  rw [FordSight.exact]
  exact ⟨fun ⟨⟨a,x,h,s,u,m,d,g⟩,k⟩ =>
    ⟨a,x,h,s,u,m,d,(fit ..).mp (g ▸ k),g⟩,
    fun ⟨a,x,h,s,u,m,d,k,g⟩ => ⟨⟨a,x,h,s,u,m,d,g⟩,g.symm ▸ (fit ..).mpr k⟩⟩

theorem process_iff (p : School) (f : Preference) (w w' : Sentence)
    (h : History) (t : State) :
    ⟨w',h,t⟩ ∈ process p f w ↔
      FordContact.fits w = true ∧ w = w' ∧
        (h,t) ∈ Engine.runs (machine p (f w)) start := by
  rw [process,List.mem_ite_nil_right,List.mem_map]
  constructor
  · rintro ⟨a,⟨j,u⟩,m,e⟩
    cases e
    exact ⟨a,rfl,m⟩
  · rintro ⟨a,rfl,m⟩
    exact ⟨a,(h,t),m,rfl⟩

theorem records (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference)
    (w : Sentence) (h : History) (t : State) :
    ⟨w,h,t⟩ ∈ execute b xs e p f ↔
      Admission b xs e w ∧ (h,t) ∈ Engine.runs (machine p (f w)) start := by
  rw [execute,List.mem_flatMap,← admission_iff]
  simp only [process_iff]
  exact ⟨fun ⟨_,m,a,rfl,x⟩ => ⟨⟨m,a⟩,x⟩,fun ⟨⟨m,a⟩,x⟩ => ⟨w,m,a,rfl,x⟩⟩

-- connects: Panini.Whole.FordSchedule | Panini.Whole.FordSchools | derivation | A preferred side may run while the other is open, but each settled cluster must pass the same school test.
theorem derivation (b : Bool) (xs : List Input) (e : Event) (p : School)
    (f : Preference) (w : Sentence) (h : History) (t : State) :
    ⟨w,h,t⟩ ∈ execute b xs e p f ↔
      Admission b xs e w ∧ (reference p (f w)).Complete start h t := by
  rw [records,(correct p (f w)).exact_runs]

/-- Every admitted prefix at the chosen side can finish with a
school-licensed spelling, including the empty prefix. -/
theorem progress {b : Bool} {xs : List Input} {e : Event} {w : Sentence}
    {p : School} {f : Preference} {s : State} {h : History}
    (a : Admission b xs e w)
    (m : (reference p (f w)).Prefix start h s) :
    ∃ k r d n, ⟨w,h ++ k,(.fixed r d,.fixed n)⟩ ∈ execute b xs e p f ∧
      FordSchools.Allowed p r d ∧ (h ++ k).length ≤ 4 := by
  obtain ⟨_,k,r,d,n,u,v⟩ := continues m
  have lim := ((correct p (f w)).bound
    (((correct p (f w)).exact_runs ..).mp u).ends.1)
  exact ⟨k,r,d,n,(records ..).mpr ⟨a,u⟩,v,
    Nat.le_trans (Nat.le_add_right _ _) lim⟩

theorem initial (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference)
    (w : Sentence) :
    (∃ h t, ⟨w,h,t⟩ ∈ execute b xs e p f) ↔ Admission b xs e w := by
  constructor
  · rintro ⟨h,t,m⟩
    exact ((records ..).mp m).1
  · intro a
    obtain ⟨k,r,d,n,m,_⟩ := progress (p := p) (f := f) a (.nil (s := start))
    exact ⟨_,_,m⟩

theorem trace_iff (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference)
    (w : Sentence) (h : History) (t : State) :
    ⟨w,h,t⟩ ∈ execute b xs e p f ↔
      Admission b xs e w ∧ Engine.Legal (scheduled (f w)) start h t ∧
        accepts p e (display w t) = true := by
  rw [records,history_iff,Engine.mem_runs,← keep_iff]
  apply and_congr_right
  intro a
  apply and_congr_right
  intro m
  have k := ((admission_iff ..).mpr a).2
  obtain ⟨_,_,_,_,u,_,_,_,rfl⟩ := a
  rw [readback p _ e u k (Engine.mem_outcomes.mpr ⟨h,m⟩)]

theorem process_words (p : School) (f : Preference) (e : Event) (u : String) :
    ((process p f (spell e u)).map Record.word).Perm
      ((FordContact.join (spell e u)).filter (accepts p e)) := by
  have perm := (same_outputs (f (spell e u)) (spell e u)).filter (accepts p e)
  refine List.Perm.trans ?_ perm
  rw [process,spells]
  split
  · rename_i eligible
    rw [List.map_map,List.filter_map]
    change ((Engine.runs (machine p (f (spell e u))) start).map
      (display (spell e u) ∘ Prod.snd)).Perm _
    rw [← List.map_map]
    change ((Engine.outcomes (machine p (f (spell e u))) start).map (display (spell e u))).Perm _
    rw [retrospective _ _ _ rfl]
    have eq : (Engine.outcomes (scheduled (f (spell e u))) start).filter (keep p) =
        (Engine.outcomes (scheduled (f (spell e u))) start).filter
          (accepts p e ∘ display (spell e u)) :=
      List.filter_congr fun _ m => readback p _ e u eligible m
    rw [eq]
  · exact .refl _

private theorem combine (ws : List Sentence) (e : Event) (p : School) (f : Preference)
    (h : ∀ w ∈ ws, ∃ u, w = spell e u) :
    ((ws.flatMap (process p f)).map Record.word).Perm
      ((ws.flatMap FordContact.join).filter (accepts p e)) := by
  induction ws with
  | nil => exact .refl _
  | cons w ws ih =>
    obtain ⟨u,rfl⟩ := h w List.mem_cons_self
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,List.filter_append]
    exact (process_words p f e u).append (ih fun z j => h z (List.mem_cons_of_mem _ j))

theorem agreement (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference) :
    (words b xs e p f).Perm (FordLanguage.license b xs e p) := by
  apply combine (FordSight.run b xs e) e p f
  intro w m
  obtain ⟨_,_,_,_,u,_,_,j⟩ := (FordSight.exact ..).mp m
  exact ⟨u,j⟩

theorem surface_iff (b : Bool) (xs : List Input) (e : Event) (p : School)
    (f : Preference) (z : String) :
    z ∈ words b xs e p f ↔ Good e ∧ ∃ u, u ++ "a" ∈ FordScene.stems b xs ∧
      FordSchools.Derives p e.evidence.item u z :=
  (agreement b xs e p f).mem_iff.trans (FordLanguage.exact ..)

/-- In particular, neither accepting nor rejecting an input depends
on the scheduling preference. This includes pools with repeated analyses. -/
theorem domain (b : Bool) (xs : List Input) (e : Event) (p : School) (f : Preference) :
    (∃ z, z ∈ words b xs e p f) ↔ ∃ w, Admission b xs e w := by
  constructor
  · rintro ⟨_,m⟩
    obtain ⟨⟨w,h,t⟩,k,_⟩ := List.mem_map.mp m
    exact ⟨w,((records ..).mp k).1⟩
  · rintro ⟨w,a⟩
    obtain ⟨h,t,m⟩ := (initial b xs e p f w).mpr a
    exact ⟨_,List.mem_map.mpr ⟨⟨w,h,t⟩,m,rfl⟩⟩

-- connects: Panini.Whole.FordSchedule | Panini.Whole.FordJoined | pooled | Scheduling the two contacts with all recitation options leaves precisely the pooled outcomes with their multiplicities.
theorem pooled (b : Bool) (xs : List Input) (e : Event) (f : Preference) :
    (words b xs e FordLanguage.pooled f).Perm (FordJoined.run b xs e) := by
  apply List.Perm.trans (agreement ..)
  unfold FordLanguage.license
  apply List.Perm.of_eq
  apply List.filter_eq_self.mpr
  intro z m
  obtain ⟨_,u,k,_⟩ := (FordJoined.recovered ..).mp m
  have j := (FordContact.reader ..).mp k
  have on := ((FordContact.object_iff ..).mp j).1
  have covered := (FordSchools.covers FordLanguage.pooled e.evidence.item u on).mpr
    ⟨rfl,by decide⟩ j
  exact (List.mem_filter.mp covered).2

/-- School restrictions apply equally to the two naming readings.
Even the scheduling preferences used to compare them may differ. -/
theorem extra (xs : List Input) (e : Event) (p : School) (f g : Preference) (z : String) :
    (z ∈ words true xs e p f ∧ z ∉ words false xs e p g) ↔
      (Good e ∧ FordScene.Visible xs) ∧
        z ∈ FordSchools.run p e.evidence.item "avatār" := by
  rw [(agreement true xs e p f).mem_iff,(agreement false xs e p g).mem_iff]
  simp only [FordLanguage.license,FordSchools.run,List.mem_filter]
  constructor
  · rintro ⟨⟨b,k⟩,n⟩
    obtain ⟨v,s⟩ := (FordJoined.extra_iff xs e z).mp ⟨b,fun h => n ⟨h,k⟩⟩
    exact ⟨v,(FordContact.joined ..).mpr s,k⟩
  · rintro ⟨v,j,k⟩
    obtain ⟨m,n⟩ := (FordJoined.extra_iff xs e z).mpr ⟨v,(FordContact.joined ..).mp j⟩
    exact ⟨⟨m,k⟩,fun h => n h.1⟩

/-- Neither the number of intermediate moves nor the choice of the
next open side is part of the listener's observation. -/
-- connects: Panini.Whole.FordSight | Panini.Whole.FordLanguage | correspondence | A scheduled history from the admitted singular event exists exactly for each licensed continuous spelling.
theorem correspondence (b : Bool) (xs : List Input) (e : Event) (p : School)
    (f : Preference) (z : String) :
    (∃ w h t, Admission b xs e w ∧ (reference p (f w)).Complete start h t ∧
      display w t = z) ↔ z ∈ FordLanguage.license b xs e p := by
  rw [← (agreement b xs e p f).mem_iff,words,List.mem_map]
  constructor
  · rintro ⟨w,h,t,a,k,g⟩
    exact ⟨⟨w,h,t⟩,(derivation ..).mpr ⟨a,k⟩,g⟩
  · rintro ⟨⟨w,h,t⟩,m,g⟩
    obtain ⟨a,k⟩ := (derivation ..).mp m
    exact ⟨w,h,t,a,k,g⟩

/-! ## Controls on the evidence, first choice of side and school -/

private def cow := FordSight.sample .cow
private def citation := spell cow "avatār"
private def pool := [FordScene.river]

private def interleaved : Preference := fun _ s =>
  match s.2 with
  | .citation => .right
  | .anusvara => .left
  | .fixed _ => .right

private def twice : Record :=
  ⟨citation,
   [(.inr .convert,.citation,.anusvara),
    (.inl (.vowel .glide),.ty,.anusvara),
    (.inl (.resolveT true),.fixed .glide true,.anusvara),
    (.inr (.select .anusvara),.fixed .glide true,.fixed .anusvara)],
   (.fixed .glide true,.fixed .anusvara)⟩

theorem decision :
    twice ∈ execute true pool cow (FordSchools.linked .unrestricted) interleaved ∧
    twice.word = "gomattyavatāraṃpaśyati" ∧
    twice ∉ execute true pool cow (FordSchools.linked .sakalya) interleaved ∧
    twice ∉ execute true pool cow (FordSchools.linked .unrestricted) (fun _ _ => .left) := by
  refine ⟨?_,rfl,?_,?_⟩
  · unfold execute pool cow
    rw [FordSight.examples.1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro m
    have k := ((trace_iff ..).mp m).2.2
    exact Bool.false_ne_true k
  · intro m
    have k := ((derivation ..).mp m).2
    cases k with
    | cons j _ =>
      have bad := j.1.2
      rcases bad with h | h
      · cases h
      · obtain ⟨_,_,h⟩ := h
        cases h

theorem samples :
    words true pool cow (FordSchools.linked .sakalya) interleaved =
      ["gomatyavatāraṃpaśyati","gomatyavatārampaśyati",
       "gomatiavatāraṃpaśyati","gomatiavatārampaśyati"] ∧
    words true pool cow (FordSchools.linked .unrestricted) interleaved =
      ["gomatyavatāraṃpaśyati","gomatyavatārampaśyati",
       "gomattyavatāraṃpaśyati","gomattyavatārampaśyati"] ∧
    words false pool cow FordLanguage.pooled interleaved = [] ∧
    words true pool {cow with patient := ⟨4,1⟩} FordLanguage.pooled interleaved = [] := by
  unfold words execute pool cow
  rw [FordSight.examples.1,FordSight.examples.2.1,FordSight.examples.2.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.FordExecution
