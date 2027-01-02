import Panini.Whole.VowelDual
import Panini.Whole.VowelOrders

/-!
# What if the sounds after phale have already changed?

VowelDual identifies the number of a neuter short-a noun ending
in e when the next vowel and word are known. Here an ordinary
continuation is resolved first. This gives a set of possible replies
to the question "what sound now follows e?" We test the final
junction against those actual continuations, without inserting any
other changes. This order is a stated convention, not a conclusion
about relative priority in Sanskrit.

Use a supplied analyzed body, the two ordinary direct dual cases
and the locative singular. Before a consonant or at the end of the
string there is no vowel contact, so either surviving e stays.
The evidence is the entire joined phone sequence without accent.
-/
namespace Panini.Whole.VowelEvidence
open Batch.B126 (Form)
open Batch.B063 (Case)
open WordContact (Next Phrase oral phone)
open VowelDual (Body Direct Valid)
open VowelChain (State)

def onset (v : Form) := v.head?.bind IkChain.vowel?

def attach (xs : Body) (d : Case) (k : Nat) (v : Form) : List Phrase :=
  match onset v with
  | some z => VowelDual.runE xs d k (.other z v.tail false) {}
  | none => (VowelDual.analyses xs d k).map fun f =>
      (f.sounds.map phone ++ v).map oral

def display (xs : Body) (v : Form) :=
  (xs.map phone ++ v).map oral

def singular (v : Form) : Form :=
  match onset v with
  | none => .p .e :: v
  | some .a => .p .e :: v.tail
  | some _ => [.p .a,.p .y] ++ v

theorem emits (xs : Body) (d : Case) (k : Nat) (v : Form) (ys : Phrase) :
    ys ∈ attach xs d k v ↔ Valid xs ∧
      ((Direct d ∧ k = 2 ∧ ys = display xs (.p .e :: v)) ∨
       (d = .loc ∧ k = 1 ∧ ys = display xs (singular v))) := by
  cases h : onset v with
  | none =>
    rw [attach,h]
    simp only [List.mem_map,VowelDual.analyses_iff]
    constructor
    · rintro ⟨_,⟨a,⟨j,n,rfl⟩|⟨j,n,rfl⟩⟩,rfl⟩
      · exact ⟨a,.inl ⟨j,n,by simp [VowelDual.dualE,Pragrhya.Form.sounds,
          Pragrhya.Form.initial,Pragrhya.Form.last,display,phone]⟩⟩
      · exact ⟨a,.inr ⟨j,n,by simp [VowelDual.locE,Pragrhya.Form.sounds,
          Pragrhya.Form.initial,Pragrhya.Form.last,display,phone,singular,h]⟩⟩
    · rintro ⟨a,⟨j,n,rfl⟩|⟨j,n,rfl⟩⟩
      · exact ⟨_,⟨a,.inl ⟨j,n,rfl⟩⟩,by simp [VowelDual.dualE,Pragrhya.Form.sounds,
          Pragrhya.Form.initial,Pragrhya.Form.last,display,phone]⟩
      · exact ⟨_,⟨a,.inr ⟨j,n,rfl⟩⟩,by simp [VowelDual.locE,Pragrhya.Form.sounds,
          Pragrhya.Form.initial,Pragrhya.Form.last,display,phone,singular,h]⟩
  | some z =>
    rw [attach,h]
    have first := (VowelChain.expose ..).mp h
    cases v with
    | nil => contradiction
    | cons y tail =>
      have a : y = TimedIk.actual z := Option.some.inj first
      subst y
      rw [VowelDual.runE_iff,singular,h]
      cases z <;> simp [VowelDual.held,VowelDual.altered,WordContact.join,
        VowelDual.locE,Pragrhya.Form.initial,display,phone,Next.head,Next.onset,Next.tail]

theorem distinguish (xs : Body) (v w : Form) :
    display xs v = display xs w ↔ v = w := by
  constructor
  · intro h
    have k := congrArg (List.filterMap (·.value)) h
    have read (t : Form) : (t.map oral).filterMap (·.value) = t := by
      induction t <;> simp_all [oral]
    unfold display at k
    rw [read,read] at k
    exact List.append_cancel_left k
  · exact fun k => congrArg _ k

def hear (xs : Body) (d : Case) (k : Nat) (pool : List Form) :=
  pool.flatMap (attach xs d k)

def Clash (pool : List Form) :=
  ∃ v ∈ pool, onset v = none ∨ (.p .a :: v) ∈ pool

theorem collision (xs : Body) (v u : Form) :
    display xs (.p .e :: v) = display xs (singular u) ↔
    (onset v = none ∧ u = v) ∨ u = .p .a :: v := by
  rw [distinguish]
  cases h : onset u with
  | none =>
    rw [singular,h]
    constructor
    · intro e
      have a := (List.cons.inj e).2
      subst u
      exact .inl ⟨h,rfl⟩
    · rintro (⟨_,rfl⟩|rfl)
      · rfl
      · contradiction
  | some z =>
    cases u with
    | nil => contradiction
    | cons y t =>
      have a := Option.some.inj ((VowelChain.expose ..).mp h)
      change y = TimedIk.actual z at a
      subst y
      have no : ¬(onset v = none ∧ TimedIk.actual z :: t = v) := by
        rintro ⟨f,rfl⟩
        rw [f] at h
        contradiction
      rw [or_iff_right no,singular,h]
      cases z <;> simp [TimedIk.actual,Initial.Vowel.base,eq_comm]

-- connects: Panini.Whole.VowelDual | Panini.Whole.VowelEdge | overlap | Identify the precise loss of number information when the following sounds are uncertain.
theorem overlap (xs : Body) (pool : List Form) :
    (∃ ys, ys ∈ hear xs .nom 2 pool ∧ ys ∈ hear xs .loc 1 pool) ↔
    Valid xs ∧ Clash pool := by
  simp only [hear,List.mem_flatMap,emits]
  constructor
  · rintro ⟨ys,⟨v,m,a,k⟩,u,n,_,g⟩
    have dv : ys = display xs (.p .e :: v) := by simpa [Direct] using k
    have su : ys = display xs (singular u) := by simpa [Direct] using g
    refine ⟨a,v,m,?_⟩
    rcases (collision ..).mp (dv.symm.trans su) with ⟨f,_⟩|rfl
    · exact .inl f
    · exact .inr n
  · rintro ⟨a,v,m,f|t⟩
    · exact ⟨_,⟨v,m,a,.inl ⟨.inl rfl,trivial,rfl⟩⟩,v,m,a,
        .inr ⟨trivial,trivial,(collision ..).mpr (.inl ⟨f,rfl⟩)⟩⟩
    · exact ⟨_,⟨v,m,a,.inl ⟨.inl rfl,trivial,rfl⟩⟩,_,t,a,
        .inr ⟨trivial,trivial,(collision ..).mpr (.inr rfl)⟩⟩

/-- First finish the ordinary continuations, retaining only actual
utterances with no empty block. Then expose the left junction. -/
def following (s : State) :=
  ((VowelOrders.outputs s).filter fun t => t.all (fun v => !v.isEmpty)).map List.flatten

def Sequence (s : State) (v : Form) :=
  ∃ h t, VowelChain.rules.Complete s h t ∧ (∀ w ∈ t, w ≠ []) ∧ t.flatten = v

theorem following_iff (s : State) (v : Form) :
    v ∈ following s ↔ Sequence s v := by
  simp only [following,List.mem_map,List.mem_filter,VowelOrders.language,VowelChain.exact,
    List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,Sequence]
  exact ⟨fun ⟨t,⟨⟨h,d⟩,n⟩,f⟩ => ⟨h,t,d,n,f⟩,fun ⟨h,t,d,n,f⟩ => ⟨t,⟨⟨h,d⟩,n⟩,f⟩⟩

-- connects: Panini.Whole.VowelOrders | Panini.Whole.VowelDual | ambiguous | Test the two number readings after arbitrary legal histories of the following blocks.
theorem ambiguous (xs : Body) (s : State) :
    (∃ ys, ys ∈ hear xs .nom 2 (following s) ∧ ys ∈ hear xs .loc 1 (following s)) ↔
    Valid xs ∧ ∃ v, Sequence s v ∧ (onset v = none ∨ Sequence s (.p .a :: v)) := by
  simp only [overlap,Clash,following_iff]

private theorem lone (v : Form) : VowelOrders.outputs [v] = [[v]] := by
  simp only [VowelOrders.outputs,VowelOrders.scan.eq_def]
  rfl

private theorem pair :
    VowelOrders.outputs [[.p .i],[.p .a]] = [[[.p .y,.p .a]],[[.p .i,.p .a]]] := by
  have endScan (v : Form) : VowelOrders.scan [v] [] = [[v]] := by
    rw [VowelOrders.scan.eq_def]
    rfl
  rw [VowelOrders.outputs,VowelOrders.scan.eq_def]
  simp only [List.append_nil]
  rw [VowelOrders.scan.eq_def]
  simp only [List.append_nil]
  rw [VowelOrders.scan.eq_def]
  have e : VowelChain.edge [.p .i] [.p .a] = [[.p .y,.p .a],[.p .i,.p .a]] := rfl
  simp only [e,List.flatMap_cons,List.flatMap_nil,endScan]
  decide +kernel

theorem examples :
    let xs := VowelDual.phal
    let one : Form := [.p .i]
    let two : Form := [.p .a]
    let audible := display xs [.p .e,.p .y,.p .a]
    audible ∈ hear xs .nom 2 (following [one,two]) ∧
    audible ∈ hear xs .loc 1 (following [one,two]) ∧
    audible ∉ hear xs .nom 2 (following [one]) ∧
    audible ∉ hear xs .loc 1 (following [one]) ∧
    display xs [.p .e,.p .i] ∈ hear xs .nom 2 (following [one]) ∧
    display xs [.p .e,.p .i] ∉ hear xs .loc 1 (following [one]) ∧
    display xs [.p .e,.p .i] ∈ hear xs .loc 1 [one,[.p .a,.p .i]] := by
  dsimp only
  simp only [following,pair,lone]
  decide +kernel

end Panini.Whole.VowelEvidence
