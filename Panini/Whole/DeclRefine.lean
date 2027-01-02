import Panini.Whole.DeclClause
import Panini.Whole.VowelReadings

/-!
# How the neuter e clauses sit in the short-a clause grammar

Compare the same unsegmented IAST string, cue and finite verb. The cells
of VowelCase.Role determine both case and number. Before atra or adhunā
the dual e retains the following a, while the locative absorbs it. Erasing
the internal phone cuts of the base leaves a DeclClause reading.

In reverse, Nominal.BaseOf allows ṃ in the base. The phone alphabet used
by VowelDual lacks that character. For the other accepted bases the
ambiguity count uses BodyCount's exact enumeration of tokenizations.
These are analyses of the spelling, with no lexical attestation assumed.
-/

namespace Panini.Whole.DeclRefine

open Batch Grammar Certified
open B063 (Count)
open DrinkGrade (Cue)
open VowelCase (Role)
open VowelClause (Sense size)
open VowelDual (Body text)
open DeclParse (Reading)
open ShortGrant (Conditions)

def nominal (q : Cue) (s : Sense) : Reading :=
  ⟨text s.body,.neuter,s.role.row,s.role.cell.2.1,q⟩

def erase (u : VowelReadings.Answer) : DeclClause.Answer :=
  (nominal u.1 u.2,u.2.action,u.2.agreement)

private theorem agreement (q : Cue) (s : Sense) :
    s.role ∈ VowelClause.roles s.count s.agreement ↔
      s.count = size s.role.cell.2.1 ∧ DeclClause.Fits (nominal q s) s.agreement := by
  rw [VowelClause.admissible]
  cases h : s.role <;>
    simp [VowelClause.Uses,DeclClause.Fits,nominal,h,Role.row,Role.cell,size,
      eq_comm (a := s.agreement)]

private theorem contact (p : String) (q : Cue) (s : Sense)
    (h : s.count = size s.role.cell.2.1) :
    VowelWritten.read (VowelAdverb.next q) p = some (text s.body,s.count) ↔
      p ∈ DeclCode.forms (text s.body) .neuter s.role.row s.role.cell.2.1 q := by
  rw [VowelWritten.candidate_iff,h]
  cases s.role <;>
    simp [Role.row,Role.cell,size,DeclCode.forms,DeclCode.core,String.append_assoc,
      eq_comm (a := p)] <;>
    cases q <;> rfl

/-- An arbitrary proposed sense includes a numerical count. Erasing it is
lossless on answers because the role already determines that count. -/
theorem listen_iff (w : String) (q : Cue) (s : Sense) :
    (q,s) ∈ VowelReadings.listen w ↔
      s.count = size s.role.cell.2.1 ∧ erase (q,s) ∈ DeclClause.read w := by
  rw [VowelReadings.listened,agreement q]
  change _ ↔ _ ∧ (nominal q s,s.action,s.agreement) ∈ DeclClause.read w
  simp only [VowelPrint.candidate,VowelPrint.key,DeclClause.read_iff,VerbTail.read_iff,
    DeclParse.exact]
  constructor
  · rintro ⟨⟨p,e,h⟩,v,k,a⟩
    exact ⟨k,p,e,⟨v,(contact p q s k).mp h⟩,a⟩
  · rintro ⟨k,p,e,⟨v,h⟩,a⟩
    exact ⟨⟨p,e,(contact p q s k).mpr h⟩,v,k,a⟩

theorem possible_iff (t : Tense.Calendar) (c : Conditions) (w : String)
    (a : FordAdverb.Request) (s : Sense) :
    VowelPrint.Possible t c w a s ↔
      a = VowelScene.plain a.cue ∧ s.count = size s.role.cell.2.1 ∧
      DeclClause.Possible t w (nominal a.cue s) s.action s.agreement := by
  rw [VowelPrint.inverse,← VowelReadings.listened,listen_iff,DeclClause.inverse]
  exact ⟨fun ⟨t',q,k,h⟩ => ⟨q,k,t',h⟩,fun ⟨q,k,t',h⟩ => ⟨t',q,k,h⟩⟩

/-- Exactly the three cells in VowelCase.Role.cell. -/
def Shared (r : Reading) := r.gender = .neuter ∧
  ((r.cas = .nom ∧ r.num = .du) ∨ (r.cas = .acc ∧ r.num = .du) ∨
    (r.cas = .loc ∧ r.num = .sg))

instance (r : Reading) : Decidable (Shared r) := by unfold Shared; infer_instance

private def restore (z : DeclClause.Answer) (xs : Body) : VowelReadings.Answer :=
  let role : Role := match z.1.cas with
    | .nom => .agent
    | .acc => .object
    | _ => .locus
  (z.1.cue,⟨xs,size z.1.num,z.2.1,z.2.2,role⟩)

/-- Recover the internal phone boundaries and the role for a reading. -/
def lifts (z : DeclClause.Answer) : List VowelReadings.Answer :=
  if Shared z.1 then (BodyCount.bodies z.1.base).map (restore z) else []

theorem distinct (z : DeclClause.Answer) : (lifts z).Nodup := by
  unfold lifts
  split
  · refine List.pairwise_map.mpr ((BodyCount.distinct _).imp ?_)
    intro x y ne e
    exact ne (congrArg (fun u : VowelReadings.Answer => u.2.body) e)
  · exact List.nodup_nil

private theorem preimage (z : DeclClause.Answer) (u : VowelReadings.Answer) :
    u ∈ lifts z ↔ u.2.count = size u.2.role.cell.2.1 ∧ erase u = z := by
  constructor
  · unfold lifts
    split
    · rename_i h
      intro hu
      obtain ⟨xs,g,rfl⟩ := List.mem_map.mp hu
      have b := (BodyCount.mem_bodies ..).mp g
      rcases z with ⟨⟨base,gender,d,m,q⟩,e,n⟩
      rcases h with ⟨hg,⟨hd,hm⟩ | ⟨hd,hm⟩ | ⟨hd,hm⟩⟩ <;>
        simp only at hg hd hm b <;> subst_vars <;> exact ⟨rfl,rfl⟩
    · simp
  · rintro ⟨k,rfl⟩
    rcases u with ⟨q,⟨xs,n,e,m,r⟩⟩
    rw [lifts,if_pos (by cases r <;> simp [Shared,erase,nominal,Role.row,Role.cell])]
    refine List.mem_map.mpr ⟨xs,(BodyCount.mem_bodies ..).mpr rfl,?_⟩
    change n = size r.cell.2.1 at k
    subst n
    cases r <;> rfl

theorem mem_lifts {w : String} {z : DeclClause.Answer} (h : z ∈ DeclClause.read w)
    (u : VowelReadings.Answer) :
    u ∈ lifts z ↔ u ∈ VowelReadings.listen w ∧ erase u = z := by
  rcases u with ⟨q,s⟩
  rw [preimage,listen_iff]
  exact ⟨fun ⟨k,e⟩ => ⟨⟨k,e.symm ▸ h⟩,e⟩,fun ⟨⟨k,_⟩,e⟩ => ⟨k,e⟩⟩

theorem known_iff {b : String} (h : Nominal.BaseOf (b ++ "a") b) :
    BodyCount.known b = true ↔ 'ṃ' ∉ b.data := by
  rw [BodyCount.known,List.all_eq_true]
  constructor
  · intro g mem
    exact (by decide : BodyCount.letter 'ṃ' ≠ true) (g _ mem)
  · intro no c hc
    have all : ∀ x ∈ Integration.Retroflex.alphabet, BodyCount.letter x = true ∨ x = 'ṃ' := by
      decide +kernel
    exact (all c (h.2.2 c hc)).resolve_right (fun e => no (e ▸ hc))

/-- Count the distinct lifts of a full reading without enumerating them. -/
theorem length {w : String} {z : DeclClause.Answer} (h : z ∈ DeclClause.read w) :
    (lifts z).length =
      if Shared z.1 ∧ 'ṃ' ∉ z.1.base.data then 2 ^ BodyCount.digraphs z.1.base else 0 := by
  have b : Nominal.BaseOf (z.1.base ++ "a") z.1.base := by
    rcases z with ⟨r,e,m⟩
    obtain ⟨_,_,g,_⟩ := (DeclClause.read_iff ..).mp h
    exact ((DeclParse.exact ..).mp g).1
  by_cases s : Shared z.1 <;> simp [lifts,s,BodyCount.length,known_iff b]

theorem image (w : String) (z : DeclClause.Answer) :
    (∃ u ∈ VowelReadings.listen w, erase u = z) ↔
      z ∈ DeclClause.read w ∧ Shared z.1 ∧ 'ṃ' ∉ z.1.base.data := by
  by_cases h : z ∈ DeclClause.read w
  · simp only [← mem_lifts h,← List.length_pos_iff_exists_mem,length h,and_iff_right h]
    split
    · rename_i k
      exact iff_of_true (Nat.pow_pos (by decide)) k
    · rename_i k
      exact iff_of_false (by decide) k
  · refine ⟨?_,fun f => (h f.1).elim⟩
    rintro ⟨⟨q,s⟩,g,rfl⟩
    exact (h ((listen_iff w q s).mp g).2).elim

/-- Existence of an older derivation of a given clause, with the cue
preserved and the same event and agreement, for arbitrary short-grant
conditions. -/
-- connects: Panini.Whole.DeclClause | Panini.Whole.VowelReadings | generated | Lift a full written clause to the neuter e analysis exactly when its cell is shared and its base can be spelled with the available phones.
theorem generated (t : Tense.Calendar) (c : Conditions) (w : String)
    (r : Reading) (e : Sight.Event) (m : Count) :
    (∃ a s, VowelPrint.Possible t c w a s ∧ erase (a.cue,s) = (r,e,m)) ↔
      DeclClause.Possible t w r e m ∧ Shared r ∧ 'ṃ' ∉ r.base.data := by
  rw [DeclClause.inverse,and_assoc,← image]
  constructor
  · rintro ⟨a,s,p,g⟩
    obtain ⟨time,h⟩ := (VowelReadings.exact t c w a.cue s).mp ⟨a,rfl,p⟩
    exact ⟨time,_,h,g⟩
  · rintro ⟨time,⟨q,s⟩,h,g⟩
    obtain ⟨a,rfl,p⟩ := (VowelReadings.exact t c w q s).mpr ⟨time,h⟩
    exact ⟨a,s,p,g⟩

/-- With a dual verb, both direct cases of phale survive. Each has
two phone analyses because ph admits a second cut. -/
theorem examples :
    let a : DeclClause.Answer := (⟨"phal",.neuter,.nom,.du,.place⟩,.see,.du)
    let b : DeclClause.Answer := (⟨"phal",.neuter,.acc,.du,.place⟩,.see,.du)
    a ∈ DeclClause.read "phaleatrapaśyataḥ" ∧ (lifts a).length = 2 ∧
    b ∈ DeclClause.read "phaleatrapaśyataḥ" ∧ (lifts b).length = 2 ∧
    VowelReadings.count "phaleatrapaśyataḥ" = 4 := by decide +kernel

/-- A shared cell alone does not imply a lift. The nominal parser
can accept saṃgat as a base even though the phone parser cannot. -/
theorem strict :
    let z : DeclClause.Answer := (⟨"saṃgat",.neuter,.acc,.du,.place⟩,.see,.sg)
    z ∈ DeclClause.read "saṃgateatrapaśyati" ∧ Shared z.1 ∧
    VowelReadings.listen "saṃgateatrapaśyati" = [] := by decide +kernel

/-- The locative ending is shared between genders in the larger grammar.
Only one of the readings lifts, even with a segmentable base. -/
example :
    let n : DeclClause.Answer := (⟨"phal",.neuter,.loc,.sg,.time⟩,.cross,.du)
    let m : DeclClause.Answer := (⟨"phal",.masc,.loc,.sg,.time⟩,.cross,.du)
    n ∈ DeclClause.read "phaledhunātarataḥ" ∧ (lifts n).length = 2 ∧
    m ∈ DeclClause.read "phaledhunātarataḥ" ∧ lifts m = [] := by decide +kernel

end Panini.Whole.DeclRefine
