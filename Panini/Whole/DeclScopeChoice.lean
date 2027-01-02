import Panini.Whole.DeclIntervention

/-!
# When is an observation insensitive to both lexical choices?

If there is even one successful report under the strict lexical
reading, its headwords pin down the lexical test at every other
priority order. The order can affect which roles win, but cannot
change the headwords recovered from the same line.
-/

namespace Panini.Whole.DeclScopeChoice
open DeclIntervention
open DeclOrders (Rank signature)
open DeclRiverScope (Policy attach)
open DeclChain (Scene)
open DeclJointPath (Valid Follows)
open DeclInfer (Input fill)
open DeclStory (Reading)
open DeclLine (Item)
open DeclLexicon (nouns)

abbrev Key := DeclOrders.Answers × Policy

def key (h : Setting) : Key := (signature h.order,normalize h.policy)

variable {x y : Rank} {g d : Policy} {q : Input} {s : Scene} {ss : List Scene}

theorem retained (z : Reading) : attach q (normalize g) z = attach q g z := by
  obtain ⟨_|_,_|_⟩ := g <;> try rfl
  obtain ⟨a,_|⟨u,us⟩⟩ := z
  · rfl
  simp only [normalize,Bool.and_false,attach]
  split
  · rename_i h
    obtain ⟨m,k⟩ := Bool.and_eq_true_iff.mp h
    rw [DeclRiver.retained q u us k m]
  · rfl

theorem canonical :
    index x (normalize g) q s ss = index x g q s ss := by
  have e : attach q (normalize g) = attach q g := funext fun _ => retained _
  simp only [index,first,e,show (normalize g).last = g.last by rfl]

theorem identical {h t : Setting} (k : key h = key t) (w : Question) :
    index h.order h.policy w.input w.scene w.rest =
    index t.order t.policy w.input w.scene w.rest := by
  obtain ⟨e,j⟩ := Prod.mk.inj k
  rw [← canonical,← canonical (g:=t.policy),j]
  have v := DeclJointOrders.same_lines (k:=1) (m:=1) e
  have eq (r : List Scene) (b : Bool) :
      DeclJointPath.table h.order 1 w.input b r =
      DeclJointPath.table t.order 1 w.input b r := by
    induction r with
    | nil => rfl
    | cons a as ih =>
      simp only [DeclJointPath.table,DeclJointPath.options,v,ih]
  simp only [index,first,v,eq]

theorem same {h t : Setting} (k : key h = key t) (w : Question) :
    answer h w = answer t w := by
  rw [answer,answer,identical k]

theorem common {z u : Reading} {b c : Bool} (h : Valid x q b s z) (k : Valid y q c s u) :
    nouns true z.2 = nouns true u.2 := by
  obtain ⟨_,m,p⟩ := DeclReferents.within h.1 h.2.1
  obtain ⟨_,n,r⟩ := DeclReferents.within k.1 k.2.1
  rw [← m,← n]
  exact (DeclRecover.determine p r).1

theorem switch {z u : Reading} {b : Bool} (h : Valid x q false s z)
    (k : Valid y q b s u) (c : Bool) : Valid y q c s u := by
  refine ⟨?_,k.2⟩
  rw [← common h k,← DeclSupply.covered]
  have m := (DeclSupply.covered ..).mpr h.1
  cases c
  · exact m
  · exact List.Subset.trans m (DeclSupply.extends_pool _)

theorem tail {zs us : List Reading} {xs ys : List Item} {b : Bool}
    (h : Follows x q false xs ss zs) (k : Follows y q b ys ss us) (c : Bool) :
    Follows y q c ys ss us := by
  induction ss generalizing xs ys zs us with
  | nil => cases us <;> simp_all [Follows]
  | cons t ts ih =>
    cases zs with
    | nil => exact False.elim h
    | cons z zs =>
      cases us with
      | nil => exact False.elim k
      | cons u us =>
        rw [Follows] at h k ⊢
        exact ⟨k.1,switch h.2.1 k.2.1 c,ih h.2.2 k.2.2⟩

theorem move {r t : DeclChain.Report} (h : r ∈ read x strict q s ss)
    (k : t ∈ read y g q s ss) : t ∈ read y d q s ss := by
  obtain ⟨⟨p,a,z⟩,zs⟩ := r
  obtain ⟨⟨v,e,i,us⟩,ts⟩ := t
  obtain ⟨_,_,l,j⟩ := (member ..).mp h
  obtain ⟨m,u,f,t⟩ := (member ..).mp k
  refine (member ..).mpr ⟨?_,u,switch l f _,tail j t _⟩
  cases us with
  | nil => simp [DeclStory.same] at u
  | cons i' is =>
    have a := (switch l f false).1
    have b := (DeclStory.pool (fill q v) false _).mpr a
    simp only [DeclStory.same,Bool.and_eq_true,beq_iff_eq] at u
    have eq : i'.focus = v := u.1.1
    subst v
    have r := DeclRiver.retained q i' is b (by
      simpa only [DeclStory.same,Bool.and_eq_true,beq_iff_eq] using u)
    cases eg : g.sight <;> cases ed : d.sight <;> rw [eg] at m <;> first
      | exact m
      | rwa [← r]
      | rwa [r]

-- connects: Panini.Whole.DeclIntervention | Panini.Whole.DeclRecover | independent | The same linked text cannot both pass under a strict policy and discriminate lexical choices at another order.
theorem independent {w : Question} (h : answer ⟨x,strict⟩ w = true) (y : Rank) (g d : Policy) :
    answer ⟨y,g⟩ w = answer ⟨y,d⟩ w := by
  obtain ⟨_,m⟩ := (yes ..).mp h
  apply Bool.eq_iff_iff.mpr
  rw [yes,yes]
  exact ⟨fun ⟨t,k⟩ => ⟨t,move m k⟩, fun ⟨t,k⟩ => ⟨t,move m k⟩⟩

end Panini.Whole.DeclScopeChoice
