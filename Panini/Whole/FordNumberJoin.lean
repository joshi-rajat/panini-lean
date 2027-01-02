import Panini.Whole.FordNumberEdge
import Panini.Whole.FordSchools

/-!
# Reading both contacts around an accusative from one continuous spelling

Take an ordinary singular feminine possessor with unprotected final ī,
a masculine short-a accusative, and paśyati. The object base excludes
the thematic a. Its first character must represent short a, including
in formal tests with arbitrary opaque material after it. Stem validation,
case assignment, agreement and lexical competition belong upstream.

Use the contact readings documented in FordContact and FordNumberEdge.
The left edge offers ty, tty or ti. On the right the two singular nasal
realizations, the one dual diphthong and the two plural realizations of
dental n come from the inflected word. In particular the doubled plural n
is the continuous-speech prediction described in FordNumberEdge.
Take the product of the two local unions of readings. This makes no claim
that one teaching tradition endorses every combination. FordSchools
supplies a way to observe the first contact independently of the ending.
The strings are unaccented IAST with no spaces.
-/
namespace Panini.Whole.FordNumberJoin
open Batch
open B063 (Count)
open Gomati (Item)
open FordContact (Front choices initial bridge)

/-- Replace the actual citation's final t and ī by the selected contact.
The right-hand string includes the complete object base. -/
def join (i : Item) (q : FordContact.Reading) (t : String) :=
  String.mk (i.expected.data.dropLast.dropLast ++ (bridge q.1 q.2 ++ t.data))

theorem joined (i : Item) (q : FordContact.Reading) (t : String) :
    (join i q t).data = (initial i ++ ['a']) ++ (bridge q.1 q.2 ++ t.data) := by
  cases i <;> rfl

def run (i : Item) (b : String) (n : Count) : List String :=
  if b.data.head? == some 'a' then
    choices.flatMap fun q => (FordNumberEdge.run b n).map (join i q)
  else []

def Reading (i : Item) (b : String) (n : Count) (z : String) :=
  b.data.head? = some 'a' ∧
  ∃ r d t, Front false r d ∧ FordNumberEdge.Reading .unrestricted b n t ∧
    z.data = (initial i ++ ['a']) ++ (bridge r d ++ t.data)

theorem paths (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ run i b n ↔ b.data.head? = some 'a' ∧
      ∃ q ∈ choices, ∃ t ∈ FordNumberEdge.run b n, join i q t = z := by
  simp only [run,List.mem_ite_nil_right,beq_iff_eq,List.mem_flatMap,List.mem_map]

-- connects: Panini.Whole.FordContact | Panini.Whole.FordNumberEdge | run_iff | All three permitted treatments of the possessor combine with precisely the endings licensed by the accusative number.
theorem run_iff (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ run i b n ↔ Reading i b n z := by
  simp only [paths,Prod.exists,FordContact.choices_iff,FordNumberEdge.run_iff,Reading]
  constructor
  · rintro ⟨a,r,d,f,t,k,rfl⟩
    exact ⟨a,r,d,t,f,k,joined i (r,d) t⟩
  · rintro ⟨a,r,d,t,f,k,e⟩
    exact ⟨a,r,d,f,t,k,String.ext ((joined i (r,d) t).trans e.symm)⟩

/-- On the right, unrestricted generation gives exactly the union over
the doubling views. The choice on the left is still local. -/
theorem union (i : Item) (b : String) (n : Count) (z : String) :
    z ∈ run i b n ↔ b.data.head? = some 'a' ∧
      ∃ r d t s, Front false r d ∧ FordNumberEdge.Reading s b n t ∧
        z.data = (initial i ++ ['a']) ++ (bridge r d ++ t.data) := by
  rw [run_iff]
  constructor
  · rintro ⟨a,r,d,t,f,h,e⟩
    exact ⟨a,r,d,t,.unrestricted,f,h,e⟩
  · rintro ⟨a,r,d,t,s,f,h,e⟩
    exact ⟨a,r,d,t,f,(FordNumberEdge.run_iff ..).mp
      (FordNumberEdge.bySchool_subset s b n t ((FordNumberEdge.bySchool_iff ..).mpr h)),e⟩

/-! ## Determining the split from the observed string

The guessed possessor and its t cluster determine how many characters
to strip. Replaying this left contact checks even the characters skipped
by the split. The right reader validates the rest, including paśyati.
-/

theorem split (i : Item) (q : FordContact.Reading) (t : String) :
    FordContact.split (join i q t).data = (i,t.data) := by
  rw [joined,FordContact.split_inverse]

theorem observed (i : Item) (q : FordContact.Reading) (t : String) :
    FordSchools.observe i (join i q t) = q := by
  simp only [FordSchools.observe,joined,List.drop_left]
  rcases q with ⟨r,d⟩
  cases r <;> cases d <;> rfl

def read (z : String) : Option (Item × String × Count) :=
  let cut := FordContact.split z.data
  let t := String.mk cut.2
  let q := FordSchools.observe cut.1 z
  if choices.contains q && join cut.1 q t == z then
    ((FordNumberEdge.read t).filter fun p => p.1.data.head? == some 'a').map (cut.1,·)
  else none

-- connects: Panini.Whole.FordSchools | Panini.Whole.FordNumberEdge | reader | Validate the observed route and the right-hand analysis without an input lexicon, subject or number.
theorem reader (z : String) (i : Item) (b : String) (n : Count) :
    read z = some (i,b,n) ↔ z ∈ run i b n := by
  rw [paths]
  constructor
  · simp only [read,Option.ite_none_right_eq_some,Bool.and_eq_true,List.contains_iff_mem,
      beq_iff_eq,Option.map_eq_some',Option.filter_eq_some,Option.mem_def,Prod.mk.injEq]
    rintro ⟨⟨f,e⟩,p,⟨h,a⟩,rfl,rfl⟩
    exact ⟨a,_,f,_,(FordNumberEdge.reader ..).mp h,e⟩
  · rintro ⟨a,q,f,t,h,rfl⟩
    simp [read,split,observed,f,(FordNumberEdge.reader ..).mpr h,Option.filter,a]

theorem unique {i j : Item} {b c z : String} {n m : Count}
    (h : z ∈ run i b n) (g : z ∈ run j c m) :
    i = j ∧ b = c ∧ n = m := by
  have e := Option.some.inj (((reader ..).mpr h).symm.trans ((reader ..).mpr g))
  simpa using e

/-! ## Counting distinct spellings for arbitrary opaque bases -/

theorem join_injective {i : Item} {p q : FordContact.Reading} {t u : String}
    (h : join i p t = join i q u) : p = q ∧ t = u := by
  have f := congrArg (FordSchools.observe i) h
  rw [observed,observed] at f
  have g := congrArg (fun w : String => FordContact.split w.data) h
  simp only [split,Prod.mk.injEq] at g
  exact ⟨f,String.ext g.2⟩

private theorem distinct (b x y : String) (h : x ≠ y) : b ++ x ≠ b ++ y := by
  intro e
  have k := congrArg String.data e
  simp only [String.data_append] at k
  exact h (String.ext (List.append_cancel_left k))

theorem right_nodup (b : String) (n : Count) : (FordNumberEdge.run b n).Nodup := by
  rw [FordNumberEdge.run_eq]
  cases n
  · exact List.pairwise_pair.mpr (distinct b _ _ (by decide))
  · simp
  · exact List.pairwise_pair.mpr (distinct b _ _ (by decide))

/-- Changing the left reading changes the observed cluster. Within a
single reading, the split recovers the entire right-hand spelling. -/
theorem nodup (i : Item) (b : String) (n : Count) : (run i b n).Nodup := by
  unfold run
  split
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro q _
      exact List.pairwise_map.mpr ((right_nodup b n).imp
        (fun h e => h (join_injective e).2))
    · have nd : choices.Nodup := by decide +kernel
      apply nd.imp
      intro p q diff x hx y hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hy
      exact fun eq => diff (join_injective eq).1
  · exact List.nodup_nil

theorem length (i : Item) (b : String) (n : Count) (h : b.data.head? = some 'a') :
    (run i b n).length = if n = .du then 3 else 6 := by
  have front : choices = [(.glide,false),(.glide,true),(.apart,false)] := rfl
  simp only [run,h,beq_self_eq_true,if_true,front,FordNumberEdge.run_eq]
  cases n <;> rfl

theorem accepted (i : Item) (b : String) (n : Count) :
    (∃ z, z ∈ run i b n) ↔ b.data.head? = some 'a' := by
  constructor
  · rintro ⟨z,h⟩
    exact ((paths ..).mp h).1
  · intro a
    have h : 0 < (run i b n).length := by rw [length i b n a]; split <;> decide
    exact ⟨_,List.head_mem (List.length_pos_iff.mp h)⟩

/-! ## Agreement with the singular contact from three citation words

FordContact tests the initial of the *inflected* object. Exclude an
empty base here since am alone would supply its own initial a. -/

theorem singular (i : Item) (b : String) (hb : b.data ≠ []) :
    run i b .sg = FordContact.join (i.expected,b ++ "am","paśyati") := by
  have first : (b ++ "am").data.head? = b.data.head? := by
    rw [String.data_append]
    cases h : b.data with
    | nil => exact False.elim (hb h)
    | cons _ _ => rfl
  have valid : FordContact.fits (i.expected,b ++ "am","paśyati") ↔
      b.data.head? = some 'a' := by
    rw [FordContact.fits_iff]
    constructor
    · rintro ⟨_,_,_,_,_,a,_⟩
      exact first.symm.trans a
    · intro h
      exact ⟨initial i,b.data,"śyati".data,FordContact.citation i,rfl,first.trans h,rfl⟩
  have left : (b ++ "am").data.dropLast = b.data ++ ['a'] := by
    change (b.data ++ ['a','m']).dropLast = _
    rw [List.dropLast_append_of_ne_nil (by decide : ['a','m'] ≠ [])]
    rfl
  rw [run,FordContact.join]
  by_cases a : b.data.head? = some 'a'
  · rw [if_pos (beq_iff_eq.mpr a),if_pos (valid.mpr a),FordNumberEdge.run_eq]
    apply congrArg (fun f => choices.flatMap f)
    funext q
    simp only [join,left,show FordContact.nasals = [.anusvara,.bare .m] from rfl,
      List.map_cons,List.map_nil,List.append_assoc]
    rfl
  · rw [if_neg (mt beq_iff_eq.mp a),if_neg (mt valid.mp a)]

theorem spellings :
    run .cow "avatār" .du =
      ["gomatyavatāraupaśyati","gomattyavatāraupaśyati","gomatiavatāraupaśyati"] ∧
    run .cow "avatār" .pl =
      ["gomatyavatārānpaśyati","gomatyavatārānnpaśyati",
       "gomattyavatārānpaśyati","gomattyavatārānnpaśyati",
       "gomatiavatārānpaśyati","gomatiavatārānnpaśyati"] ∧
    read "vṛkṣavattyavastārampaśyati" = some (.tree,"avastār",.sg) ∧
    read "yavamatiavatāraupaśyati" = some (.barley,"avatār",.du) ∧
    read "gomattyavatārānnpaśyati" = some (.cow,"avatār",.pl) ∧
    read "gomatyaṃpaśyati" = none := by decide +kernel

/-- Both halves of the check matter. Valid tails alone cannot repair
bad initial material, and ty does not license an extra labial or ṇ. -/
theorem rejected :
    run .cow "" .sg = [] ∧ run .barley "ā" .du = [] ∧ run .tree "rām" .pl = [] ∧
    read "komatyavatārānpaśyati" = none ∧
    read "gomatīavatāraupaśyati" = none ∧
    read "gomattiavatārānnpaśyati" = none ∧
    read "gomatyāvatārānpaśyati" = none ∧
    read "gomatyavatārammpaśyati" = none ∧
    read "gomatyavatārāṇpaśyati" = none ∧
    read "gomatyavatāraupaśyanti" = none := by decide +kernel

end Panini.Whole.FordNumberJoin
