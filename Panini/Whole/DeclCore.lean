import Panini.Whole.DeclLexicon

/-!
# Counting assignments with one overt agent and one overt object

Use the core plan of DeclLexicon. The two overt roles are a restriction
chosen for the query. The input lists the alternatives for each position
after any lexical, boundary and agreement checks. Each row either forces
one of these roles, offers a single choice of each, or avoids both.
For example, an agent and object sharing āva can trade places, whereas
the roles sharing ābhyāma do not contribute to either requirement.

The formulas count list entries. Distinct alternatives in each row give
distinct assignments. An empty row makes both counts zero. No upper bound
on the number of positions or on the width of the other rows is needed.
-/
namespace Panini.Whole.DeclCore
open Certified
open CaseAssignment (Role)
open DeclChunk (Tag)
open DeclLexicon (Fits Need Required advance)

abbrev Choices := List (List Tag)

def assignments : Choices → List (List Tag)
  | [] => [[]]
  | r :: rs =>
    let rest := assignments rs
    r.flatMap fun z => rest.map (z :: ·)

def Takes : Choices → List Tag → Prop
  | [],[] => True
  | r :: rs,z :: zs => z ∈ r ∧ Takes rs zs
  | _,_ => False

theorem mem (cs : Choices) (zs : List Tag) : zs ∈ assignments cs ↔ Takes cs zs := by
  induction cs generalizing zs with
  | nil => cases zs <;> simp [assignments,Takes]
  | cons r rs ih =>
    cases zs <;> simp [assignments,Takes,List.mem_flatMap,List.mem_map,ih]

theorem factor (cs : Choices) :
    (assignments cs).length = (cs.map List.length).foldr (· * ·) 1 := by
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    simp only [assignments,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,List.map_cons,List.foldr_cons,ih]

theorem nodup (cs : Choices) (h : ∀ r ∈ cs, r.Nodup) : (assignments cs).Nodup := by
  induction cs with
  | nil => simp [assignments]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [assignments]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro _ _
      exact List.pairwise_map.mpr ((ih b).imp fun ne e => ne (List.cons.inj e).2)
    · refine a.imp ?_
      intro z y ne p hp q hq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
      exact fun e => ne (List.cons.inj e).1

private def need (s : Need) (zs : List Tag) : Bool :=
  let rs := zs.map Tag.role
  decide (rs.count .agent = s.1.toNat ∧ rs.count .object = s.2.toNat)

private theorem need_iff (s : Need) (zs : List Tag) :
    need s zs = true ↔ Required .core s (zs.map Tag.role) := by
  simp [need,Required]

def core := need DeclLexicon.start
def selected (cs : Choices) := (assignments cs).filter core

theorem core_iff (zs : List Tag) : core zs = true ↔ Fits .core (zs.map Tag.role) :=
  need_iff _ _

theorem selected_iff (cs : Choices) (zs : List Tag) :
    zs ∈ selected cs ↔ Takes cs zs ∧ Fits .core (zs.map Tag.role) := by
  rw [selected,List.mem_filter,mem,core_iff]

theorem distinct (cs : Choices) (h : ∀ r ∈ cs, r.Nodup) : (selected cs).Nodup :=
  (nodup cs h).filter _

def Regular (r : List Tag) :=
  let rs := r.map Tag.role
  rs = [.agent] ∨ rs = [.object] ∨ rs = [.agent,.object] ∨ rs = [.object,.agent] ∨
    (.agent ∉ rs ∧ .object ∉ rs)

instance (r : List Tag) : Decidable (Regular r) := by unfold Regular; infer_instance

theorem singleton (z : Tag) : Regular [z] := by
  cases h : z.role <;> simp [Regular,h]

/-- Classify a row by availability of the two constrained roles.
The other roles are unrestricted in the last case of Regular. -/
def offers (r : List Tag) : Bool × Bool :=
  let rs := r.map Tag.role
  (rs.contains .agent,rs.contains .object)

def agents (cs : Choices) := cs.countP (fun r => offers r == (true,false))
def objects (cs : Choices) := cs.countP (fun r => offers r == (false,true))
def duals (cs : Choices) := cs.countP (fun r => offers r == (true,true))
def weight (cs : Choices) :=
  (cs.map (fun r => if offers r = (false,false) then r.length else 1)).foldr (· * ·) 1

def count (cs : Choices) :=
  if agents cs ≤ 1 ∧ objects cs ≤ 1 ∧ agents cs + objects cs + duals cs = 2 then
    weight cs * (if duals cs = 2 then 2 else 1)
  else 0

theorem add_row (r : List Tag) (rs : Choices) :
    agents (r :: rs) = agents rs + (if offers r = (true,false) then 1 else 0) ∧
    objects (r :: rs) = objects rs + (if offers r = (false,true) then 1 else 0) ∧
    duals (r :: rs) = duals rs + (if offers r = (true,true) then 1 else 0) ∧
    weight (r :: rs) = (if offers r = (false,false) then r.length else 1) * weight rs := by
  simp only [agents,objects,duals,weight,List.countP_cons,beq_iff_eq,List.map_cons,
    List.foldr_cons,and_self]

theorem free (cs : Choices) (h : ∀ r ∈ cs, Regular r) :
    (assignments cs).length = weight cs * 2 ^ duals cs := by
  rw [factor]
  induction cs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨_,_,d,w⟩ := add_row r rs
    rw [List.map_cons,List.foldr_cons,ih t,d,w,
      ← show (r.map Tag.role).length = r.length from List.length_map _]
    unfold offers
    unfold Regular at k
    rcases k with a|a|a|a|⟨a,b⟩
    · simp [a]
    · simp [a]
    · simp [a,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    · simp [a,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    · simp [List.contains_iff_mem,a,b,Nat.mul_assoc]

/-! The two Boolean components of a need record which roles remain
to be supplied. Use the same transition as the lexical reader. -/

private def tally (cs : Choices) (s : Need) :=
  ((assignments cs).filter (need s)).length

private def branch (n : Need → Nat) (s : Need) (r : Role) :=
  ((advance .core s r).map n).getD 0

private theorem extend (cs : Choices) (s : Need) (z : Tag) :
    (((assignments cs).map (z :: ·)).filter (need s)).length =
      branch (tally cs) s z.role := by
  rw [List.filter_map,List.length_map,branch]
  cases a : advance .core s z.role with
  | none =>
    have h : need s ∘ (z :: ·) = (fun _ => false) := by
      funext zs
      apply Bool.eq_iff_iff.mpr
      simp [need_iff,DeclLexicon.update .core s z.role,a]
    simp [h]
  | some t =>
    have h : need s ∘ (z :: ·) = need t := by
      funext zs
      apply Bool.eq_iff_iff.mpr
      simp [need_iff,DeclLexicon.update .core s z.role,a]
    rw [h]
    rfl

private theorem step (r : List Tag) (rs : Choices) (s : Need) :
    tally (r :: rs) s = ((r.map Tag.role).map (branch (tally rs) s)).sum := by
  rw [tally,assignments,List.filter_flatMap,List.length_flatMap]
  simp only [extend,List.map_map,Function.comp_def]

private theorem scale (w : Nat) (n : Need → Nat) (s : Need) (r : Role) :
    branch (fun t => w * n t) s r = w * branch n s r := by
  cases a : advance .core s r <;> simp [branch,a]

private theorem other (n : Need → Nat) (s : Need) (rs : List Role)
    (a : .agent ∉ rs) (b : .object ∉ rs) :
    (rs.map (branch n s)).sum = rs.length * n s := by
  have h : rs.map (branch n s) = rs.map (fun _ => n s) := by
    apply List.map_congr_left
    intro r k
    cases r with
    | agent => contradiction
    | object => contradiction
    | _ => rfl
  rw [h,List.map_const',List.sum_replicate_nat]

/-- The number of ways to fill the two distinguished roles once the
unconstrained positions have been factored out. -/
private def ways (a o d : Nat) (s : Need) :=
  if a ≤ s.1.toNat ∧ o ≤ s.2.toNat ∧ a + o + d = s.1.toNat + s.2.toNat
    then if d = 2 then 2 else 1
    else 0

private theorem agent (a o d : Nat) (s : Need) :
    branch (ways a o d) s .agent = ways (a+1) o d s := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [branch,advance,ways] <;>
    repeat' first | omega | split

private theorem object (a o d : Nat) (s : Need) :
    branch (ways a o d) s .object = ways a (o+1) d s := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [branch,advance,ways] <;>
    repeat' first | omega | split

private theorem both (a o d : Nat) (s : Need) :
    branch (ways a o d) s .agent + branch (ways a o d) s .object =
      ways a o (d+1) s := by
  rcases s with ⟨_|_,_|_⟩ <;> simp [branch,advance,ways] <;>
    repeat' first | omega | split

private theorem solve (cs : Choices) (h : ∀ r ∈ cs, Regular r) :
    tally cs = fun s => weight cs * ways (agents cs) (objects cs) (duals cs) s := by
  induction cs with
  | nil =>
    funext s
    rcases s with ⟨_|_,_|_⟩ <;> rfl
  | cons r rs ih =>
    obtain ⟨k,t⟩ := List.forall_mem_cons.mp h
    obtain ⟨a,o,d,w⟩ := add_row r rs
    funext s
    rw [step,ih t,a,o,d,w]
    unfold Regular at k
    rcases k with e|e|e|e|⟨e,f⟩
    · simp [offers,e,scale,agent]
    · simp [offers,e,scale,object]
    · simp [offers,e,scale,← Nat.mul_add,both]
    · simp [offers,e,scale,← Nat.mul_add,Nat.add_comm,both]
    · rw [other _ _ _ e f]
      simp [offers,List.contains_iff_mem,e,f,Nat.mul_assoc]

/-- Two flexible positions can exchange their roles. With one such
position, the forced role fixes the other choice. -/
theorem exact (cs : Choices) (h : ∀ r ∈ cs, Regular r) :
    (selected cs).length = count cs := by
  change tally cs DeclLexicon.start = _
  rw [solve cs h]
  simp only [ways,DeclLexicon.start,Bool.toNat_true,count]
  split <;> simp

private theorem mul_pos (a b : Nat) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  simp [Nat.pos_iff_ne_zero,Nat.mul_eq_zero,not_or]

private theorem nonempty (cs : Choices) :
    0 < (assignments cs).length ↔ ∀ r ∈ cs, r ≠ [] := by
  rw [factor]
  induction cs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.foldr_cons,mul_pos,ih,List.length_pos_iff,
      List.forall_mem_cons]

theorem possible (cs : Choices) (h : ∀ r ∈ cs, Regular r) :
    (∃ zs, Takes cs zs ∧ Fits .core (zs.map Tag.role)) ↔
      (∀ r ∈ cs, r ≠ []) ∧ agents cs ≤ 1 ∧ objects cs ≤ 1 ∧
        agents cs + objects cs + duals cs = 2 := by
  have k := nonempty cs
  rw [free cs h,mul_pos,and_iff_left (Nat.pow_pos (by decide))] at k
  simp only [← selected_iff,← List.length_pos_iff_exists_mem,exact cs h,count,← k]
  split
  · rename_i g
    rw [and_iff_left g,mul_pos]
    split <;> simp
  · rename_i g
    simp [g]

private def direct (b : String) : List Tag :=
  [⟨b,.masc,.agent,.du⟩,⟨b,.masc,.object,.du⟩]

private def indirect : Choices :=
  [[⟨"mar",.masc,.instrument,.du⟩,⟨"mar",.masc,.recipient,.du⟩,⟨"mar",.masc,.source,.du⟩],
   [⟨"śv",.masc,.recipient,.pl⟩,⟨"śv",.masc,.source,.pl⟩]]

theorem examples :
    let a : Tag := ⟨"rām",.masc,.agent,.du⟩
    let b : Tag := ⟨"śv",.masc,.object,.du⟩
    let cs := direct "rām" :: direct "śv" :: indirect
    (assignments cs).length = 24 ∧ (selected cs).length = 12 ∧ count cs = 12 ∧
    count ([a] :: direct "śv" :: indirect) = 6 ∧
    count ([a] :: [b] :: indirect) = 6 ∧
    count ([a] :: [a] :: indirect) = 0 ∧
    count ([a] :: [b] :: cs) = 0 ∧ count ([] :: cs) = 0 := by decide +kernel

/-- A row mixing an agent with a locus would allow discharge of
neither obligation. It lies outside the formula's hypotheses. -/
theorem mixed :
    let a : Tag := ⟨"rām",.masc,.agent,.du⟩
    let b : Tag := ⟨"śv",.masc,.object,.du⟩
    let r := [a,{a with role := .locus}]
    let cs := [[a],[b],r]
    ¬ Regular r ∧ (selected cs).length = 1 ∧ count cs = 0 := by
  refine ⟨?_,by decide +kernel⟩
  simp [Regular]

end Panini.Whole.DeclCore
