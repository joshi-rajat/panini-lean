import Panini.Whole.GatiPrefix
import Panini.Whole.DivTests

/-!
# Placement with gati-only interveners and the case of an object

The labels have consequences in two places. Placement sees both
gati and upasarga, while 2.3.59 sees only upasarga. There is no
optional classification at div. Only case and spelling choices
remain after a successful parse of the verbal surroundings.
-/

namespace Panini.Whole.Gati.Div
open Batch Certified Cases Nouns
open B063 (Case Count)

structure Input where
  event : Nat
  verb : String
  before : List Word
  after : List Word
  text : Genitives.Register
  sense : Genitives.Sense
  argument : CaseAssignment.Argument
  relational : Bool := false

def scene (x : Input) : DivSpan.Scene :=
  ⟨x.event,x.before.map toToken,x.after.map toToken,x.text,x.sense,x.argument,x.relational⟩

def span (x : Input) : Span :=
  ⟨DivSpan.verb (scene x),x.verb,x.before,x.after⟩

def mode (x : Input) := DivSpan.register (scene x)

def Contextual (x : Input) (l r : List Result) :=
  Reading (mode x) true (left (span x)) l ∧ Reading (mode x) false (right (span x)) r

def Aligned (x : Input) :=
  x.argument.target.predicate = x.event ∧ ∃ l r, Contextual x l r

def guard (v : B017.Register) (b : Bool) (xs : List Site) :=
  v == .vedic || decide (lower xs ≤ if b then upper xs else 0)

theorem guard_iff (v : B017.Register) (b : Bool) (xs : List Site) :
    guard v b xs = true ↔ Open v b xs := by
  rw [guard,Open,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,← reason]
  refine or_congr Iff.rfl ?_
  change _ ↔ enumerate b xs ≠ []
  rw [← List.length_pos_iff,size]
  omega

def verify (x : Input) :=
  x.argument.target.predicate == x.event &&
    guard (mode x) true (left (span x)) && guard (mode x) false (right (span x))

theorem aligned (x : Input) : verify x = true ↔ Aligned x := by
  simp only [verify,Aligned,Bool.and_eq_true,beq_iff_eq,guard_iff,and_assoc,
    ← progress,full,Contextual]

def makeFrame (x : Input) (l r : List Result) :=
  { DivSpan.frame (scene x) with preverbs := prefixes (span x) l r }

-- connects: Panini.Whole.GatiPrefix | Panini.Whole.DivSpan | exact_frame | On every legal labeling the preverbs in the frame are exactly the upasarga occurrences in reading order.
theorem exact_frame {x : Input} {l r : List Result} (p : Contextual x l r) :
    makeFrame x l r = DivSpan.frame (scene x) := by
  have k := list_iff (x := span x) (reg := mode x) (DivSpan.not_kr (scene x)) ((full ..).mpr p)
  simp only [makeFrame,k,List.map_append]
  rfl

def setup (p : Test Genitives.Frame) :=
  (p.along (fun x => DivSpan.frame (scene x))).within verify Aligned aligned

def test := setup Stake.reference

def Intended (x : Input) (c : Case) :=
  x.argument.target.predicate = x.event ∧
  ∃ l r, Contextual x l r ∧ Stake.Intends (makeFrame x l r) c

theorem permits (x : Input) (n : Count) (c : Case) :
    test.plan.permits x n c ↔ Intended x c := by
  change Aligned x ∧ Stake.reference.plan.permits (DivSpan.frame (scene x)) n c ↔ _
  rw [Stake.intends]
  constructor
  · rintro ⟨⟨h,l,r,p⟩,v⟩
    exact ⟨h,l,r,p,by rw [exact_frame p]; exact v⟩
  · rintro ⟨h,l,r,p,v⟩
    rw [exact_frame p] at v
    exact ⟨⟨h,l,r,p⟩,v⟩

theorem words (s : Bool) (x : Input) (e : Entry) (k : Nat) (w : String) :
    w ∈ test.language s x e k ↔
      ∃ c, Intended x c ∧ ∃ n, Nominal.Numbered k n ∧ (e,c,n) ∈ Unknown.identify w := by
  simp only [Test.generated,Test.realized_iff,permits,Unknown.identify_iff]
  exact ⟨fun ⟨c,n,h,t,m⟩ => ⟨c,m,n,h,t⟩,fun ⟨c,m,n,h,t⟩ => ⟨c,n,h,t,m⟩⟩


theorem realizes (s : Bool) (x : Input) (e : Entry) (k : Nat) (c : Case) (w : String) :
    test.Realizes s x e k c w ↔ Intended x c ∧ Stake.Form s e k c w := by
  rw [Test.realized_iff,Stake.Form,Nouns.reverse]
  simp only [permits]
  exact ⟨fun ⟨n,h,u,z⟩ => ⟨z,n,h,u⟩,fun ⟨z,n,h,u⟩ => ⟨n,h,u,z⟩⟩

theorem available (s : Bool) (x : Input) (e : Entry) (k : Nat) (c : Case) :
    (∃ w, test.Realizes s x e k c w) ↔ e.Available ∧ 0 < k ∧ Intended x c := by
  simp only [realizes,Stake.Form,Pass.realizes]
  have eq := (inflect s).progress ⟨e,c,k⟩
  constructor
  · rintro ⟨w,j,t,b⟩
    obtain ⟨a,m⟩ := eq.mpr ⟨t,w,b⟩
    exact ⟨a,m,j⟩
  · rintro ⟨a,m,j⟩
    obtain ⟨t,w,b⟩ := eq.mp ⟨a,m⟩
    exact ⟨w,j,t,b⟩

def BothForms (s : Bool) (x : Input) (e : Entry) (k : Nat) :=
  (∃ w, test.Realizes s x e k .gen w) ∧ (∃ w, test.Realizes s x e k .acc w)

theorem pair (f : Genitives.Frame) :
    Stake.Intends f .gen ∧ Stake.Intends f .acc ↔
      Genitives.DivObject f ∧ f.preverbs ≠ [] := by
  rw [← Stake.both,Stake.Intends,Stake.Intends]
  by_cases h : Genitives.DivObject f
  · simp [h]
  · simp [Stake.Choice,h]

-- connects: Panini.Whole.GatiPrefix | Panini.Whole.CommandPair | both_forms | Distinguish verbal positions that open the optional object case from gati-only interveners in any complete span.
theorem both_forms (s : Bool) (x : Input) (e : Entry) (k : Nat) :
    BothForms s x e k ↔ e.Available ∧ 0 < k ∧ x.argument.target.predicate = x.event ∧
      DivSpan.Direct (scene x) ∧ DivSpan.Deal (scene x) ∧
      ∃ l r, Contextual x l r ∧ (Result.preverb ∈ l ∨ Result.preverb ∈ r) := by
  rw [BothForms,available,available]
  constructor
  · rintro ⟨⟨a,m,h,l,r,p,v⟩,_,_,_,l',r',p',t⟩
    rw [exact_frame p'] at t
    rw [← exact_frame p] at t
    obtain ⟨f,g⟩ := (pair _).mp ⟨v,t⟩
    rw [exact_frame p,DivSpan.special] at f
    exact ⟨a,m,h,f.1,f.2,l,r,p,(observable ((full (mode x) (span x) l r).mpr p)).mp g⟩
  · rintro ⟨a,m,h,f,g,l,r,p,z⟩
    have k := (observable ((full (mode x) (span x) l r).mpr p)).mpr z
    have j : Genitives.DivObject (makeFrame x l r) := by
      rw [exact_frame p,DivSpan.special]
      exact ⟨f,g⟩
    obtain ⟨u,t⟩ := (pair _).mpr ⟨j,k⟩
    exact ⟨⟨a,m,h,l,r,p,u⟩,a,m,h,l,r,p,t⟩


theorem input_iff (x : Input) :
    (∃ c, Intended x c) ↔ Aligned x ∧ DivSpan.Direct (scene x) := by
  have m (c : Case) : Intended x c ↔
      Aligned x ∧ Stake.Intends (DivSpan.frame (scene x)) c := by
    rw [← permits _ .sg,← Stake.intends _ .sg]
    rfl
  simp only [m,exists_and_left]
  apply and_congr_right'
  constructor
  · rintro ⟨_,⟨d,_⟩|⟨_,p,_⟩⟩
    · exact ((DivSpan.special ..).mp d).1
    · exact p
  · intro h
    by_cases d : Genitives.DivObject (DivSpan.frame (scene x))
    · obtain ⟨c,j⟩ := (Stake.possible _ .sg).mpr d
      exact ⟨c,.inl ((Stake.choice ..).mp j)⟩
    · exact ⟨.acc,.inr ⟨d,h,rfl⟩⟩

theorem progress (s : Bool) (x : Input) (e : Entry) (k : Nat) :
    (grammar test.plan s).run ⟨x,e,k⟩ ≠ [] ↔
      e.Available ∧ 0 < k ∧ Aligned x ∧ DivSpan.Direct (scene x) := by
  rw [total,Valid,Alternating.has_number,← input_iff]
  simp only [permits]
  exact and_congr_right' ⟨fun ⟨n,c,h,j⟩ => ⟨⟨n,h⟩,c,j⟩,fun ⟨⟨n,h⟩,c,j⟩ => ⟨n,c,h,j⟩⟩

theorem determined (a : Certified.Particles.Action) (h : a.root ≠ .krn)
    {xs : List Site} {l r : List Result} (k : ∀ x ∈ xs, x.action = a)
    (p : Assign xs l) (q : Assign xs r) : l = r := by
  induction xs generalizing l r with
  | nil => cases l <;> cases r <;> simp [Assign] at p q ⊢
  | cons x xs ih =>
    cases l with
    | nil => contradiction
    | cons u us =>
      cases r with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨e,f⟩ := List.forall_mem_cons.mp k
        have z : u = v := by
          apply Classical.byContradiction
          intro j
          exact h (e ▸ only_krn (x := x) (two.mp ⟨u,v,p.1,q.1,j⟩))
        exact congr (congrArg List.cons z) (ih f p.2 q.2)

theorem unique {x : Input} {l r p q : List Result}
    (u : Contextual x l r) (v : Contextual x p q) : l = p ∧ r = q := by
  have h := DivSpan.not_kr (scene x)
  have f := prepared (span x).action true ((span x).verb :: Gati.text (span x).after) (span x).before
  have k : ∀ y ∈ left (span x), y.action = (span x).action := by
    simpa only [left,List.mem_reverse] using f.2
  exact ⟨determined _ h k u.1.1 v.1.1,determined _ h (prepared _ _ _ _).2 u.2.1 v.2.1⟩

end Panini.Whole.Gati.Div
