import Panini.Whole.FordContact
import Panini.Whole.Interleave

/-!
# Scheduling the joins of gomatī + avatāram + paśyati

Use FordContact's ordinary unmarked citation domain and its local
Kāśikā readings. Only the exposed ī, the preceding t and the final m
are writable. Even in the shortest object am the initial a read by
the first contact survives the second. All other text stays in the
input frame. A trace records the successive contents and status of
the three sites. The choice to retain a sound consumes its opportunity.

On release, ty creates a new decision about t (8.4.47). Shortened
hiatus settles this side immediately. The other side must first
produce ṃ (8.3.23) before the two labial realizations (8.4.58–59).
The order across sides describes evaluation of the independent local
analyses. It makes no claim that the traditional order of unrelated
rules may be changed in arbitrary contexts. See the source notes in
Certified.Hiatus, Sandhi, Sibilants, Consonants and Whole.FordContact.
-/

namespace Panini.Whole.FordSchedule
open Integration Certified FordContact
open Batch.B200 (Segment)
open Interleave (Side)

/-! ## The left window, from tī to ty, tty or ti -/

inductive Left where
  | citation
  | ty
  | fixed (r : Route) (twice : Bool)
  deriving DecidableEq

inductive LAct where
  | vowel (r : Route)
  | resolveT (twice : Bool)
  deriving DecidableEq

def Vowel (r : Route) :=
  ¬Hiatus.ProtectionSpec (kept false) ∧
    Hiatus.DifferentSpec (proposal false r) ∧ (r = .glide → Glide)

def vowel (r : Route) :=
  !Hiatus.protection (kept false) && Hiatus.different (proposal false r) &&
    (r != .glide || Sandhi.beforeVowel Sandhi.yan (change [Sandhi.basic .y,Sandhi.basic .a]))

theorem vowel_iff (r : Route) : vowel r = true ↔ Vowel r := by
  simp only [vowel,Vowel,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,Hiatus.exactProtection.iff_spec,Hiatus.exactDifferent.iff_spec,
    glide_iff,and_assoc]
  cases r <;> simp

def followingT (r : Route) : Left :=
  if Consonants.directSite (cluster r false) then .ty else .fixed r false

theorem creates (r : Route) (b : Bool) :
    Consonants.Direct (cluster r b) ↔ r = .glide := by
  cases r <;> simp [Consonants.Direct,Consonants.Copyable,cluster,following] <;> rfl

def lNext : Left → List (LAct × Left)
  | .citation =>
      ([Route.glide,.apart].filter vowel).map fun r => (.vowel r,followingT r)
  | .ty =>
      ([false,true].filter fun b => Consonants.offer Consonants.directSite
        (cluster .glide b)).map fun b => (.resolveT b,.fixed .glide b)
  | .fixed .. => []

def leftRules : Rules Left LAct where
  step s k t := match s,k with
    | .citation,.vowel r => Vowel r ∧
        ((Consonants.Direct (cluster r false) ∧ t = .ty) ∨
         (¬Consonants.Direct (cluster r false) ∧ t = .fixed r false))
    | .ty,.resolveT b =>
        Consonants.Double Consonants.Direct (cluster .glide b) ∧ t = .fixed .glide b
    | _,_ => False
  finished t := ∃ r b, t = .fixed r b

theorem left_moves (s : Left) (k : LAct) (t : Left) :
    (k,t) ∈ lNext s ↔ leftRules.step s k t := by
  cases s <;> cases k <;>
    simp [lNext,leftRules,List.mem_map,vowel_iff,creates,
      Consonants.exactBeforeNonvowel.iff_spec,eq_comm (a := t)]
  · rename_i r
    constructor
    · rintro ⟨a,⟨_,h⟩,rfl,rfl⟩
      cases a
      · exact ⟨h,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨h,.inr ⟨by decide,rfl⟩⟩
    · rintro ⟨h,e⟩
      refine ⟨r,⟨by cases r <;> simp,h⟩,rfl,?_⟩
      cases r <;> simp at e <;> exact e
  · rename_i b
    cases b <;> simp

def lRank : Left → Nat
  | .citation => 2
  | .ty => 1
  | .fixed .. => 0

def left : Engine.System Left LAct where
  next := lNext
  rank := lRank
  decreases s k t h := by
    rw [left_moves] at h
    cases s <;> cases k <;> simp only [leftRules] at h
    · rcases h.2 with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [lRank]
    · rw [h.2]
      simp [lRank]
    all_goals contradiction

def leftOK : Implements left leftRules where
  moves := left_moves
  stop s := by
    cases s with
    | citation => exact iff_of_false (by decide) (by simp [leftRules])
    | ty => exact iff_of_false (by decide) (by simp [leftRules])
    | fixed r b => exact iff_of_true rfl ⟨r,b,rfl⟩

/-! ## The right edge distinguishes original m from restored m -/

inductive Right where
  | citation
  | anusvara
  | fixed (n : Segment)
  deriving DecidableEq

inductive RAct where
  | convert
  | select (n : Segment)
  deriving DecidableEq

def rNext : Right → List (RAct × Right)
  | .citation => if Sibilants.finalM finalM then [(.convert,.anusvara)] else []
  | .anusvara =>
    ((Consonants.nasalPaths (labial .anusvara)).filter fun n =>
      Consonants.wordNasal (labial n)).map fun n => (.select n,.fixed n)
  | .fixed _ => []

def rightRules : Rules Right RAct where
  step s k t := match s,k with
    | .citation,.convert => Sibilants.FinalMSpec finalM ∧ t = .anusvara
    | .anusvara,.select n => Consonants.nasalSpec (labial n) ∧
        Consonants.wordNasalSpec (labial n) ∧ t = .fixed n
    | _,_ => False
  finished t := ∃ n, t = .fixed n

theorem right_moves (s : Right) (k : RAct) (t : Right) :
    (k,t) ∈ rNext s ↔ rightRules.step s k t := by
  cases s <;> cases k <;>
    simp only [rightRules,rNext,List.mem_ite_nil_right,List.mem_singleton,
      Prod.mk.injEq,List.mem_map,List.mem_filter,Sibilants.exactFinalM.iff_spec,
      Consonants.exactFinalAnusvara.iff_spec,not_false_eq_true,List.not_mem_nil,
      RAct.select.injEq] <;> try simp
  rename_i n
  rw [← Consonants.exactAnusvara.iff_spec,Consonants.nasalRun,List.contains_iff_mem]
  constructor
  · rintro ⟨a,⟨h,k⟩,rfl,e⟩
    exact ⟨h,k,e.symm⟩
  · rintro ⟨h,k,e⟩
    exact ⟨n,⟨h,k⟩,rfl,e.symm⟩

def rRank : Right → Nat
  | .citation => 2
  | .anusvara => 1
  | .fixed _ => 0

def right : Engine.System Right RAct where
  next := rNext
  rank := rRank
  decreases s k t h := by
    rw [right_moves] at h
    cases s <;> cases k <;> simp only [rightRules] at h
    · rw [h.2]
      decide
    · rw [h.2.2]
      simp [rRank]
    all_goals contradiction

def rightOK : Implements right rightRules where
  moves := right_moves
  stop s := by
    cases s with
    | citation => exact iff_of_false (by decide) (by simp [rightRules])
    | anusvara => exact iff_of_false (by decide) (by simp [rightRules])
    | fixed n => exact iff_of_true rfl ⟨n,rfl⟩

abbrev State := Left × Right
abbrev Action := LAct ⊕ RAct
abbrev History := Engine.Trace State Action

def start : State := (.citation,.citation)
def all := Interleave.system left right
def rules := Interleave.rules leftRules rightRules

def checked : Implements all rules := Interleave.implements leftOK rightOK

theorem exact_runs (s : State) (h : History) (t : State) :
    (h,t) ∈ Engine.runs all s ↔ rules.Complete s h t :=
  checked.exact_runs ..

theorem no_loop (s : Nat → State) :
    ¬∀ i, ∃ k, rules.step (s i) k (s (i+1)) := checked.no_infinite_path s

theorem no_dead_end {h : History} {t : State} (m : rules.Prefix start h t) :
    h.length + lRank t.1 + rRank t.2 ≤ 4 ∧
    ∃ k u, rules.Complete t k u ∧ (h ++ k,u) ∈ Engine.runs all start := by
  rw [Nat.add_assoc]
  exact ⟨checked.bound m,checked.extend m⟩

theorem last (s : State) : all.next s = [] ↔
    ∃ r b n, s = (.fixed r b,.fixed n) := by
  rw [checked.stop]
  change ((∃ r b, s.1 = .fixed r b) ∧ ∃ n, s.2 = .fixed n) ↔ _
  constructor
  · rintro ⟨⟨r,b,e⟩,n,g⟩
    exact ⟨r,b,n,Prod.ext e g⟩
  · rintro ⟨r,b,n,rfl⟩
    exact ⟨⟨r,b,rfl⟩,n,rfl⟩

/-! ## Which histories can be shuffled? -/

def lTrace : Route → Bool → Engine.Trace Left LAct
  | .glide,b => [(.vowel .glide,.ty),(.resolveT b,.fixed .glide b)]
  | .apart,_ => [(.vowel .apart,.fixed .apart false)]

def rTrace (n : Segment) : Engine.Trace Right RAct :=
  [(.convert,.anusvara),(.select n,.fixed n)]

theorem front_glide (b : Bool) : Front false .glide b ↔
    Vowel .glide ∧ Consonants.Double Consonants.Direct (cluster .glide b) := by
  simp [Front,Vowel,creates,and_assoc]

theorem front_apart (b : Bool) : Front false .apart b ↔ Vowel .apart ∧ b = false := by
  have no : ¬Consonants.Double Consonants.Direct (cluster .apart b) :=
    fun k => by cases (creates ..).mp k.1
  simp [Front,Vowel,creates,no,and_assoc]

theorem lTrace_iff (h : Engine.Trace Left LAct) (t : Left) :
    (h,t) ∈ Engine.runs left .citation ↔
      ∃ r b, Front false r b ∧ h = lTrace r b ∧ t = .fixed r b := by
  rw [leftOK.exact_runs]
  constructor
  · intro m
    cases m with
    | done f => simp [leftRules] at f
    | @cons _ k u _ _ a rest =>
      cases k with
      | resolveT => contradiction
      | vowel r =>
        cases r with
        | apart =>
          simp [leftRules,creates] at a
          obtain ⟨vowelOK,rfl⟩ := a
          cases rest with
          | done => exact ⟨.apart,false,(front_apart _).mpr ⟨vowelOK,rfl⟩,rfl,rfl⟩
          | cons m => cases m
        | glide =>
          simp [leftRules,creates] at a
          obtain ⟨vowelOK,rfl⟩ := a
          cases rest with
          | done f => simp [leftRules] at f
          | @cons _ k v _ _ p tail =>
            cases k with
            | vowel => contradiction
            | resolveT b =>
              obtain ⟨c,rfl⟩ := p
              cases tail with
              | done => exact ⟨.glide,b,(front_glide _).mpr ⟨vowelOK,c⟩,rfl,rfl⟩
              | cons m => cases m
  · rintro ⟨r,b,k,rfl,rfl⟩
    cases r with
    | glide =>
      obtain ⟨a,p⟩ := (front_glide _).mp k
      exact .cons ⟨a,.inl ⟨(creates ..).mpr rfl,rfl⟩⟩
        (.cons ⟨p,rfl⟩ (.done ⟨_,_,rfl⟩))
    | apart =>
      obtain ⟨a,rfl⟩ := (front_apart _).mp k
      exact .cons ⟨a,.inr ⟨(fun g => by cases (creates ..).mp g),rfl⟩⟩ (.done ⟨_,_,rfl⟩)

theorem rTrace_iff (h : Engine.Trace Right RAct) (t : Right) :
    (h,t) ∈ Engine.runs right .citation ↔
      ∃ n, Nasal n ∧ h = rTrace n ∧ t = .fixed n := by
  rw [rightOK.exact_runs]
  constructor
  · intro m
    cases m with
    | done f => simp [rightRules] at f
    | @cons _ k u _ _ a rest =>
      cases k with
      | select => contradiction
      | convert =>
        obtain ⟨v,rfl⟩ := a
        cases rest with
        | done f => simp [rightRules] at f
        | @cons _ k t _ _ p tail =>
          cases k with
          | convert => contradiction
          | select n =>
            obtain ⟨c,d,rfl⟩ := p
            cases tail with
            | done => exact ⟨n,⟨v,c,d⟩,rfl,rfl⟩
            | cons m => cases m
  · rintro ⟨n,⟨a,b,d⟩,rfl,rfl⟩
    exact .cons ⟨a,rfl⟩ (.cons ⟨b,d,rfl⟩ (.done ⟨_,rfl⟩))

/-- Every admissible shuffle preserves both complete local histories.
For hiatus there are only three events. For release there are four. -/
theorem shuffle (o : List Side) (r : Route) (b : Bool) (n : Segment) :
    (∃ h, (h,(.fixed r b,.fixed n)) ∈ Engine.runs all start ∧
      Interleave.first h = lTrace r b ∧ Interleave.second h = rTrace n ∧
      Interleave.order h = o) ↔
    Front false r b ∧ Nasal n ∧ Interleave.Fits o (if r = .glide then 2 else 1) 2 := by
  rw [all,start,Interleave.all_orders leftOK rightOK,lTrace_iff,rTrace_iff]
  have len : (lTrace r b).length = if r = .glide then 2 else 1 := by cases r <;> rfl
  rw [len]
  constructor
  · rintro ⟨⟨_,_,a,_,e⟩,⟨_,d,_,g⟩,sz⟩
    cases e
    cases g
    exact ⟨a,d,sz⟩
  · rintro ⟨a,d,sz⟩
    exact ⟨⟨_,_,a,rfl,rfl⟩,⟨_,d,rfl,rfl⟩,sz⟩

/-! ## A scheduler controls only which open side to process

The preference may depend on the entire current state. The fallback
selects the remaining side when the preferred one is closed. All local
alternatives stay in the selected list of moves.
-/

abbrev Policy := State → Side

def fromLeft (s : State) : List (Action × State) :=
  (left.next s.1).map fun e => (.inl e.1,e.2,s.2)

def fromRight (s : State) : List (Action × State) :=
  (right.next s.2).map fun e => (.inr e.1,s.1,e.2)

def chosen (p : Policy) (s : State) : List (Action × State) :=
  if (left.next s.1).isEmpty then fromRight s
  else if (right.next s.2).isEmpty then fromLeft s
  else match p s with
    | .left => fromLeft s
    | .right => fromRight s

theorem subset {s : State} {m : Action × State} {p : Policy}
    (h : m ∈ chosen p s) : m ∈ all.next s := by
  change m ∈ fromLeft s ++ fromRight s
  rw [List.mem_append]
  unfold chosen at h
  split at h
  · exact .inr h
  split at h
  · exact .inl h
  split at h
  · exact .inl h
  · exact .inr h

def scheduled (p : Policy) : Engine.System State Action where
  next := chosen p
  rank := all.rank
  decreases s k t h := all.decreases s k t (subset h)

theorem stopped (p : Policy) (s : State) :
    (scheduled p).next s = [] ↔ left.next s.1 = [] ∧ right.next s.2 = [] := by
  by_cases l : left.next s.1 = [] <;> by_cases r : right.next s.2 = [] <;>
    cases q : p s <;>
    simp only [scheduled,chosen,List.isEmpty_iff,l,r,q,if_true,if_false,
      fromLeft,fromRight,List.map_eq_nil_iff] <;> simp [l,r]

theorem scheduled_stop (p : Policy) (s : State) :
    (scheduled p).next s = [] ↔ ∃ r b n, s = (.fixed r b,.fixed n) := by
  rw [← last,stopped,checked.stop,leftOK.stop,rightOK.stop]
  rfl

theorem legal {p : Policy} {s t : State} {h : History}
    (m : Engine.Legal (scheduled p) s h t) : rules.Complete s h t := by
  induction m with
  | stop k => exact .done ((checked.stop _).mp
      ((last _).mpr ((scheduled_stop ..).mp k)))
  | step k _ ih => exact .cons ((checked.moves ..).mp (subset k)) ih

/-! ## Counting each alternative once under any preference -/

private def rectangle (xs : List Left) (ys : List Right) : List State :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem distribute (xs : List Left) (ys zs : List Right) :
    (rectangle xs ys ++ rectangle xs zs).Perm (rectangle xs (ys ++ zs)) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [rectangle,List.flatMap_cons,List.map_append,List.append_assoc] at ih ⊢
    exact List.Perm.append_left _ ((List.perm_append_comm_assoc ..).trans
      (List.Perm.append_left _ ih))

private theorem splitRight {α : Type} (xs : List Left) (ys : List α)
    (f : α → List Right) :
    (ys.flatMap fun y => rectangle xs (f y)).Perm (rectangle xs (ys.flatMap f)) := by
  induction ys with
  | nil => simp [rectangle]
  | cons y ys ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (ih.append_left _).trans (distribute ..)

def ends (s : State) :=
  rectangle (Engine.outcomes left s.1) (Engine.outcomes right s.2)

private theorem partitionLeft (s : State) (k : fromLeft s ≠ []) :
    ((fromLeft s).flatMap fun e => ends e.2).Perm (ends s) := by
  have h : (left.next s.1).isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (fun e => k (by simp [fromLeft,e]))
  unfold ends
  rw [Engine.outcomes_eq left s.1,h]
  simp [fromLeft,rectangle,List.flatMap_assoc,List.flatMap_map]

private theorem partitionRight (s : State) (k : fromRight s ≠ []) :
    ((fromRight s).flatMap fun e => ends e.2).Perm (ends s) := by
  have h : (right.next s.2).isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (fun e => k (by simp [fromRight,e]))
  unfold ends
  rw [Engine.outcomes_eq right s.2,h]
  simp only [Bool.false_eq_true,if_false,fromRight,List.flatMap_map,Function.comp_def]
  exact splitRight _ _ _

private theorem partition (p : Policy) (s : State) (k : chosen p s ≠ []) :
    ((chosen p s).flatMap fun e => ends e.2).Perm (ends s) := by
  revert k
  unfold chosen
  split
  · exact partitionRight s
  split
  · exact partitionLeft s
  split
  · exact partitionLeft s
  · exact partitionRight s

private theorem permChildren {xs : List (Action × State)} {f g : State → List State}
    (k : ∀ e ∈ xs, (f e.2).Perm (g e.2)) :
    (xs.flatMap fun e => f e.2).Perm (xs.flatMap fun e => g e.2) := by
  induction xs with
  | nil => exact .refl _
  | cons e xs ih =>
    exact (k e List.mem_cons_self).append (ih fun u m => k u (List.mem_cons_of_mem _ m))

theorem preserves (p : Policy) (s : State) :
    (Engine.outcomes (scheduled p) s).Perm (ends s) := by
  rw [Engine.outcomes_eq]
  split
  · rename_i k
    obtain ⟨l,r⟩ := (stopped p s).mp (List.isEmpty_iff.mp k)
    rw [ends,Engine.outcomes_eq left s.1,Engine.outcomes_eq right s.2,l,r]
    exact .refl _
  · rename_i k
    refine (permChildren (g := ends) ?_).trans (partition p s (fun e => k
      (List.isEmpty_iff.mpr e)))
    rintro ⟨a,t⟩ m
    exact preserves p t
termination_by all.rank s
decreasing_by exact all.decreases s a t (subset m)

/-! ## Put the changing sites back into the same three citations -/

def frontText : Left → List Char
  | .citation => ['t','ī']
  | .ty => ['t','y']
  | .fixed r b => bridge r b

def edgeText : Right → Char
  | .citation => 'm'
  | .anusvara => 'ṃ'
  | .fixed n => letter n

def display (w : Sight.Sentence) (s : State) :=
  String.mk (w.1.data.dropLast.dropLast ++ (frontText s.1 ++
    (w.2.1.data.dropLast ++ edgeText s.2 :: w.2.2.data)))

/-- Splitting off the two writable pieces retains the initial a of
the object even when it coincides with the a of its final am. -/
theorem display_cut {w : Sight.Sentence} {l b t : List Char}
    (h : Cut w l b t) (s : State) :
    (display w s).data = (l ++ ['a']) ++ (frontText s.1 ++
      (b ++ ['a',edgeText s.2,'p','a'] ++ t)) := by
  obtain ⟨e,d,_,v⟩ := h
  simp only [display,e,d,v,
    List.dropLast_append_of_ne_nil (by decide : ['a','t','ī'] ≠ []),
    List.dropLast_append_of_ne_nil (by decide : ['a','m'] ≠ []),
    show ['a','t','ī'].dropLast = ['a','t'] from rfl,
    List.dropLast_append_of_ne_nil (by decide : ['a','t'] ≠ []),
    show ['a','t'].dropLast = ['a'] from rfl,show ['a','m'].dropLast = ['a'] from rfl,
    List.append_assoc,List.cons_append,List.nil_append]

def executions (w : Sight.Sentence) :=
  if fits w then Engine.runs all start else []

def spells (p : Policy) (w : Sight.Sentence) :=
  if fits w then (Engine.outcomes (scheduled p) start).map (display w) else []

/-- A full history with a prescribed order and surface recovers the
two local readings. The order can depend on which sites were created. -/
-- connects: Panini.Whole.Interleave | Panini.Whole.FordContact | ordered | Shuffles retain the two contact readings with a distinct length for the new ty site.
theorem ordered (w : Sight.Sentence) (o : List Side) (z : String) :
    (∃ h s, (h,s) ∈ executions w ∧ Interleave.order h = o ∧ display w s = z) ↔
    (∃ l u v, Cut w l u v) ∧
      ∃ r b n, Front false r b ∧ Nasal n ∧
        Interleave.Fits o (if r = .glide then 2 else 1) 2 ∧
        display w (.fixed r b,.fixed n) = z := by
  constructor
  · rintro ⟨h,s,m,rfl,rfl⟩
    obtain ⟨d,m⟩ := List.mem_ite_nil_right.mp m
    obtain ⟨lh,rh⟩ := Interleave.projects ((exact_runs ..).mp m)
    obtain ⟨r,b,a,e,x⟩ := (lTrace_iff ..).mp ((leftOK.exact_runs ..).mpr lh)
    obtain ⟨n,k,g,y⟩ := (rTrace_iff ..).mp ((rightOK.exact_runs ..).mpr rh)
    have sz := Interleave.fits h
    rw [e,g] at sz
    refine ⟨(fits_iff _).mp d,r,b,n,a,k,?_,congrArg (display w) (Prod.ext x y).symm⟩
    cases r <;> exact sz
  · rintro ⟨d,r,b,n,a,k,sz,e⟩
    obtain ⟨h,m,_,_,g⟩ := (shuffle o r b n).mpr ⟨a,k,sz⟩
    exact ⟨h,_,List.mem_ite_nil_right.mpr ⟨(fits_iff _).mpr d,m⟩,g,e⟩

/-- Any order preference preserves even the multiplicity of each spelling. -/
-- connects: Panini.Integration.Engine | Panini.Whole.FordContact | same_outputs | Every preference on open sides enumerates the same join list up to permutation.
theorem same_outputs (p : Policy) (w : Sight.Sentence) :
    (spells p w).Perm (join w) := by
  rw [spells,join]
  split
  · exact (preserves p start).map (display w)
  · exact .refl _

theorem canonical (w : Sight.Sentence) :
    spells (fun _ => .left) w = join w := by
  rw [spells,join]
  split <;> rfl

theorem exact_surface (p : Policy) (w : Sight.Sentence) (z : String) :
    z ∈ spells p w ↔ Derives w z :=
  (same_outputs p w).mem_iff.trans (join_iff w z)

theorem all_outputs (w : Sight.Sentence) (z : String) :
    (∃ h s, (h,s) ∈ executions w ∧ display w s = z) ↔ z ∈ join w := by
  rw [join_iff]
  constructor
  · rintro ⟨h,s,m,rfl⟩
    obtain ⟨⟨l,u,v,c⟩,r,b,n,a,k,_,e⟩ :=
      (ordered w (Interleave.order h) _).mp ⟨h,s,m,rfl,rfl⟩
    exact ⟨l,u,v,c,r,b,n,a,k,by rw [← e]; exact display_cut c _⟩
  · rintro ⟨l,u,v,c,r,b,n,a,k,e⟩
    let size := if r = .glide then 2 else 1
    have d : display w (.fixed r b,.fixed n) = z :=
      String.ext ((display_cut c _).trans e.symm)
    obtain ⟨h,s,m,_,g⟩ := (ordered w (Interleave.serial size 2) z).mpr
      ⟨⟨l,u,v,c⟩,r,b,n,a,k,Interleave.serial_fits ..,d⟩
    exact ⟨h,s,m,g⟩

theorem length {h : History} {s : State} (m : (h,s) ∈ Engine.runs all start) :
    (h.length = 3 ∧ s.1 = .fixed .apart false) ∨
    (h.length = 4 ∧ ∃ b, s.1 = .fixed .glide b) := by
  obtain ⟨lh,rh⟩ := Interleave.projects ((exact_runs ..).mp m)
  obtain ⟨r,b,a,e,x⟩ := (lTrace_iff ..).mp ((leftOK.exact_runs ..).mpr lh)
  obtain ⟨_,_,g,_⟩ := (rTrace_iff ..).mp ((rightOK.exact_runs ..).mpr rh)
  rw [Interleave.length h,e,g]
  cases r with
  | apart =>
    obtain ⟨_,rfl⟩ := (front_apart _).mp a
    exact .inl ⟨rfl,x⟩
  | glide => exact .inr ⟨rfl,b,x⟩

theorem counts (p : Policy) (i : Gomati.Item) :
    let w : Sight.Sentence := (i.expected,"avatāram","paśyati")
    (executions w).length = 30 ∧ (spells p w).Nodup ∧ (spells p w).length = 6 := by
  intro w
  have perm := same_outputs p w
  obtain ⟨d,l⟩ := FordContact.six i
  exact ⟨by cases i <;> rfl,perm.symm.nodup d,perm.length_eq.trans l⟩

/-! ## Replay proposed steps without searching the tree -/

def verify (s : State) : History → Bool
  | [] => (all.next s).isEmpty
  | (k,t) :: h => (all.next s).any (fun m => decide (m = (k,t))) && verify t h

theorem verify_iff (s : State) (h : History) :
    verify s h = true ↔ ∃ t, rules.Complete s h t := by
  induction h generalizing s with
  | nil =>
    rw [verify,List.isEmpty_iff,checked.stop]
    constructor
    · exact fun k => ⟨_,.done k⟩
    · rintro ⟨_,m⟩
      cases m with
      | done k => exact k
  | cons z h ih =>
    obtain ⟨k,t⟩ := z
    simp only [verify,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,exists_eq_right,checked.moves,ih]
    constructor
    · rintro ⟨m,u,r⟩
      exact ⟨u,.cons m r⟩
    · rintro ⟨_,m⟩
      cases m with
      | cons k r => exact ⟨k,_,r⟩

private def interposed : History :=
  [(.inl (.vowel .glide),.ty,.citation),
   (.inr .convert,.ty,.anusvara),
   (.inl (.resolveT true),.fixed .glide true,.anusvara),
   (.inr (.select (.bare .m)),.fixed .glide true,.fixed (.bare .m))]

private def sample : Sight.Sentence := ("gomatī","avatāram","paśyati")

theorem changes :
    verify start interposed = true ∧
    display sample start = "gomatīavatārampaśyati" ∧
    interposed.map (fun m => display sample m.2) =
      ["gomatyavatārampaśyati","gomatyavatāraṃpaśyati",
       "gomattyavatāraṃpaśyati","gomattyavatārampaśyati"] ∧
    verify start [(.inr .convert,.citation,.anusvara),
      (.inl (.vowel .apart),.fixed .apart false,.anusvara),
      (.inr (.select .anusvara),.fixed .apart false,.fixed .anusvara)] = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Premature stop, skipped conversion, duplication after short i,
an edit at both contacts in one step, repeated conversion and a
nonlabial result are all rejected. -/
theorem rejected :
    verify start (interposed.take 3) = false ∧
    verify start [(.inl (.vowel .apart),.fixed .apart false,.citation),
      (.inr (.select (.bare .m)),.fixed .apart false,.fixed (.bare .m))] = false ∧
    verify start [(.inl (.vowel .apart),.fixed .apart false,.citation),
      (.inl (.resolveT true),.fixed .apart true,.citation),
      (.inr .convert,.fixed .apart true,.anusvara),
      (.inr (.select .anusvara),.fixed .apart true,.fixed .anusvara)] = false ∧
    verify start [(.inr .convert,.fixed .apart false,.anusvara),
      (.inr (.select .anusvara),.fixed .apart false,.fixed .anusvara)] = false ∧
    verify start (interposed ++ [(.inr .convert,.fixed .glide true,.anusvara),
      (.inr (.select .anusvara),.fixed .glide true,.fixed .anusvara)]) = false ∧
    verify start (interposed.take 3 ++
      [(.inr (.select (.bare .n)),.fixed .glide true,.fixed (.bare .n))]) = false ∧
    executions ("gomatī","avatāraḥ","paśyati") = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FordSchedule
