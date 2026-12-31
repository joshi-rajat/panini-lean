import Panini.Whole.PariBound

/-!
# Which inputs attain the upper bounds?
-/

namespace Panini.Whole.Pari
open Batch Certified.CaseAssignment Nouns Particles
open B063 (Case Count)

def pool : Graph Edge :=
  ⟨0,((orientations .exclusion) ++ references).map (·,0)⟩

theorem pool_has {x d c} (h : Reading x d c) : Supports pool x := by
  simp [Supports,pool,all_refs,both_sides]
  exact h.imp And.left And.left

theorem monotone (g : Graph Edge) (t u : Pitch) (o : Output) :
    parse g t o ⊆ parse pool u o := by
  cases o
  rintro ⟨x,e,c,n⟩ h
  obtain ⟨_,b,k⟩ := (parses ..).mp h
  exact (parses ..).mpr ⟨pool_has b,b,k⟩

def cap (d : Bool) := if d then 4 else 24

theorem upper (g : Graph Edge) (t : Pitch) (d : Bool) (w : String) :
    (parse g t (d,w)).length ≤ cap d := by
  cases d
  · exact (limit g t w).1
  · exact (limit g t w).2.2

theorem maximal {g t d w} (m : (parse g t (d,w)).length = cap d)
    {x e c n} (b : Reading x d c) (h : (e,c,n) ∈ Unknown.identify w) : Supports g x := by
  have mem : (x,e,c,n) ∈ parse pool t (d,w) := (parses ..).mpr ⟨pool_has b,b,h⟩
  by_cases r : (x,e,c,n) ∈ parse g t (d,w)
  · exact ((parses ..).mp r).1
  have sub : (x,e,c,n) :: parse g t (d,w) ⊆ parse pool t (d,w) :=
    List.cons_subset.mpr ⟨mem,monotone ..⟩
  have z := Capacity.bound_by_cover (List.nodup_cons.mpr ⟨r,unique ..⟩) _ sub
  rw [List.length_cons,m] at z
  exact (Nat.not_succ_le_self _ (Nat.le_trans z (upper ..))).elim

def sample : Pitch := (.udatta,.anudatta)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
private theorem peak_list :
    ∀ w ∈ peaks, (parse pool sample (false,w)).length = 24 ∧
      ∀ r ∈ Unknown.identify w, r.2.1 ≠ .abl := by decide +kernel

theorem one (g : Graph Edge) (t : Pitch) (w : String) :
    (parse g t (false,w)).length = 24 ↔
      w ∈ peaks ∧ ∀ x, Refers x → Supports g x := by
  constructor
  · intro h
    have v := (limit g t w).2.1 h
    refine ⟨v,?_⟩
    have pos : 0 < (parse g t (false,w)).length := by omega
    obtain ⟨⟨y,e,c,n⟩,u⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    have j := ((parses ..).mp u).2.2
    obtain rfl := (rows u).resolve_left ((peak_list _ v).2 _ j)
    exact fun x a => maximal (d := false) h (.inr ⟨a,rfl,rfl⟩) j
  · rintro ⟨v,k⟩
    apply Nat.le_antisymm (limit ..).1
    rw [← (peak_list w v).1]
    apply Capacity.bound_by_cover (unique ..)
    rintro ⟨x,e,c,n⟩ h
    obtain ⟨_,b,j⟩ := (parses ..).mp h
    have r := b.resolve_left fun f => (peak_list w v).2 _ j f.2
    exact (parses ..).mpr ⟨k _ r.1,b,j⟩

def Regular (w : String) :=
  ∃ s n, (Entry.ordinary s .masc,.abl,n) ∈ Unknown.identify w

theorem change_gender {w s b n} (a : (Entry.ordinary s b,.abl,n) ∈ Unknown.identify w)
    (f : Grammar.Paradigm.Gender) : (Entry.ordinary s f,.abl,n) ∈ Unknown.identify w := by
  cases h : Integration.Retroflex.base? s with
  | none => simp [Unknown.identify_iff,Nouns.analyze,Grammar.Paradigm.analyze,h] at a
  | some u =>
    rw [Collision.inverse_form h] at a ⊢
    cases b <;> cases f <;> cases n <;> exact a

def four (s : String) (n : Count) : List Analysis :=
  [⟨⟨.pari,.exclusion⟩,.base⟩,⟨⟨.pari,.exclusion⟩,.other⟩].flatMap fun x : Edge =>
    [(x,.ordinary s .masc,.abl,n),(x,.ordinary s .neuter,.abl,n)]

theorem two (g : Graph Edge) (t : Pitch) (w : String) :
    (parse g t (true,w)).length = 4 ↔
      Regular w ∧ ∀ x, Excludes x → Supports g x := by
  constructor
  · intro h
    have pos : 0 < (parse g t (true,w)).length := by omega
    obtain ⟨⟨y,e,c,n⟩,u⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    obtain ⟨_,b,j⟩ := (parses ..).mp u
    obtain ⟨_,rfl⟩ := b.resolve_right fun f => Bool.noConfusion f.2.1
    refine ⟨?_,fun x a => maximal (d := true) h (.inl ⟨a,rfl⟩) j⟩
    cases e with
    | alternating _ => exact (no_alternating h j).elim
    | ordinary s _ => exact ⟨s,n,change_gender j _⟩
  · rintro ⟨⟨s,n,p⟩,v⟩
    apply Nat.le_antisymm (limit ..).2.2
    change (four s n).length ≤ _
    have dist : (four s n).Nodup := by simp [four]
    apply Capacity.bound_by_cover dist
    rintro ⟨x,e,c,m⟩ b
    simp only [four,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with a|a|a|a <;> cases a <;>
      exact (abl ..).mpr ⟨v _ ⟨rfl,rfl⟩,⟨rfl,rfl⟩,change_gender p _⟩

end Panini.Whole.Pari
