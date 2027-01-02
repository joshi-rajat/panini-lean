import Panini.Whole.DeclDigits
import Panini.Whole.DeclCapacity
import Panini.Whole.DeclEcho
import Panini.Whole.DeclFast

/-!
# The exact worst case for the unsegmented nominal region

After recovering the finite verb and the surviving adverb tail, suppose
n + 2 characters remain. Encode a reading alongside this text, with one
ternary digit per character. The first digit is fixed. The last has two
choices. To show that the other digits really suffice, work backwards.
The suffix code and the text recover the final inflection. The preceding
run of 2s gives its stem length. This also works for a medial stem whose
sole a was consumed on the left. Repeat on the shorter text.

The lower bound uses synthetic stems. This counts observable tags under
the alphabet and role model of DeclInverse. It makes no assertion about
the number of plausible analyses of a Sanskrit passage.
-/

namespace Panini.Whole.DeclBound
open Batch Certified
open DeclChunk (Tag)
open DeclDigits (code Allowed)
open DeclListen (blocks)
open B063 (Count)
open Sight (Event)
open DrinkGrade (Cue)

abbrev Digits := List (Fin 3)

inductive Packed : List Tag → List Char → Digits → Prop where
  | nil : Packed [] [] []
  | snoc {zs cs ds z s} : Packed zs cs ds → Allowed z s →
      Packed (zs ++ [z]) (cs ++ z.body.data ++ s.data)
        (ds ++ List.replicate z.body.data.length 2 ++ code z s)

variable {zs ys : List Tag} {cs rs : List Char} {ds es : Digits}

theorem prepend {z : Tag} {s : String} (a : Allowed z s) (p : Packed zs cs ds) :
    Packed (z :: zs) (z.body.data ++ s.data ++ cs)
      (List.replicate z.body.data.length 2 ++ code z s ++ ds) := by
  induction p with
  | nil => simpa only [List.append_nil] using Packed.snoc Packed.nil a
  | snoc _ g ih => simpa only [List.append_assoc,List.cons_append] using Packed.snoc ih g

def Ends (ds : Digits) := ∃ a d, ds = a ++ [d] ∧ d ≠ 2

theorem stop (p : Packed zs cs ds) : ds = [] ∨ Ends ds := by
  cases p with
  | nil => exact .inl rfl
  | @snoc xs us vs z s _ _ =>
    obtain ⟨a,d,h,k⟩ := DeclDigits.ending z s
    exact .inr ⟨vs ++ List.replicate z.body.data.length 2 ++ a,d,
      by simp only [h,List.append_assoc],k⟩

theorem same_length (p : Packed zs cs ds) : ds.length = cs.length := by
  induction p with
  | nil => rfl
  | snoc _ a ih => simp only [List.length_append,DeclDigits.length a,List.length_replicate,ih]

private theorem not_two (h : ds = [] ∨ Ends ds) (l : Digits) : ds ≠ l ++ [2] := by
  rcases h with rfl|⟨a,d,rfl,j⟩
  · simp
  · intro e
    exact j (List.cons.inj (List.append_inj_right' e rfl)).1

theorem undo (a : ds = [] ∨ Ends ds) (b : es = [] ∨ Ends es) (n m : Nat)
    (h : ds ++ List.replicate n 2 = es ++ List.replicate m 2) : ds = es ∧ n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨by simpa using h,rfl⟩
    | succ j =>
      rw [List.replicate_succ',← List.append_assoc,List.replicate_zero,List.append_nil] at h
      exact (not_two a _ h).elim
  | succ n ih =>
    cases m with
    | zero =>
      rw [List.replicate_succ',← List.append_assoc,List.replicate_zero,List.append_nil] at h
      exact (not_two b _ h.symm).elim
    | succ m =>
      rw [List.replicate_succ',List.replicate_succ',← List.append_assoc,← List.append_assoc] at h
      obtain ⟨e,k⟩ := ih m (List.append_cancel_right h)
      exact ⟨e,congrArg Nat.succ k⟩

theorem decode (p : Packed zs cs ds) (j : Packed ys rs es) (h : cs = rs) (k : ds = es) :
    zs = ys := by
  induction p generalizing ys rs es with
  | nil =>
    cases j with
    | nil => rfl
    | @snoc _ _ _ z s _ _ =>
      obtain ⟨_,_,r,_⟩ := DeclDigits.ending z s
      simp [r] at k
  | @snoc xs u v z s p a ih =>
    cases j with
    | nil =>
      obtain ⟨_,_,r,_⟩ := DeclDigits.ending z s
      simp [r] at k
    | @snoc xs' u' v' z' t j b =>
      obtain ⟨rfl,g,r,n⟩ := DeclDigits.unique a b h k
      have txt := List.append_cancel_right h
      have digits := (List.append_inj' k (by rw [DeclDigits.length a,
        DeclDigits.length b])).1
      obtain ⟨vv,len⟩ := undo (stop p) (stop j) _ _ digits
      obtain ⟨uu,bb⟩ := List.append_inj' txt len
      have z_eq : z = z' := by
        cases z; cases z'
        exact Tag.mk.injEq .. |>.mpr ⟨String.ext bb,g,r,n⟩
      rw [z_eq,ih j uu vv]

/-- Every accepted local span contributes an authorized suffix, and a
first span always includes at least one character of the base. -/
theorem chunk {m : Count} {first : Bool} {z : Tag} {u : String}
    (h : z ∈ DeclChunk.read m first u) :
    ∃ s, Allowed z s ∧ u = z.body ++ s ∧ (first = true → z.body.data ≠ []) := by
  obtain ⟨s,⟨⟨_,hb,n,k,j⟩,_⟩,e⟩ := (DeclChunk.exact _ _ _ _ 0).mp h
  obtain rfl := Construction.number_unique k (DeclChunk.number z.num)
  exact ⟨s,⟨_,j⟩,e,by rintro rfl; exact hb.2.1⟩

theorem pack {m : Count} {first : Bool} {u : String}
    (h : zs ∈ blocks m first u) :
    ∃ ds, Packed zs u.data ds ∧ (first = true → zs ≠ [] → ds.head? = some 2) := by
  induction zs generalizing first u with
  | nil =>
    obtain rfl := (DeclListen.empty ..).mp h
    exact ⟨_,Packed.nil,by simp⟩
  | cons z zs ih =>
    obtain ⟨p,t,rfl,j,k⟩ := (DeclListen.cons ..).mp h
    obtain ⟨s,a,rfl,f⟩ := chunk j
    obtain ⟨ds,d,_⟩ := ih k
    rw [String.data_append,String.data_append]
    refine ⟨_,prepend a d,?_⟩
    intro b _
    have g := f b
    cases l : z.body.data with
    | nil => exact (g l).elim
    | cons => rfl

theorem cap (m : Count) (u : String) (n : Nat) (l : u.data.length = n + 2) :
    (blocks m true u).length ≤ 2 * 3 ^ n := by
  have ne (xs : List Tag) (h : xs ∈ blocks m true u) : xs ≠ [] := by
    rintro rfl
    obtain rfl := (DeclListen.empty ..).mp h
    simp at l
  refine DeclCapacity.bound _ n (fun xs ds => Packed xs u.data ds ∧ ds.head? = some 2)
    (DeclListen.no_repeats ..) ?_ ?_ ?_
  · intro xs h
    obtain ⟨ds,p,k⟩ := pack h
    exact ⟨ds,p,k rfl (ne _ h)⟩
  · rintro xs _ d ⟨p,k⟩
    exact ⟨(same_length p).trans l,k,(stop p).resolve_left (by rintro rfl; contradiction)⟩
  · exact fun _ _ _ _ _ h k => decode h.1 k.1 rfl rfl

def print (u : String) (q : Cue) (e : Event) (m : Count) :=
  u ++ DrinkGrade.tail q ++ Sight.finite e m

theorem upper (n : Nat) (u : String) (q : Cue) (e : Event) (m : Count)
    (l : u.data.length = n + 2) :
    DeclFast.count (print u q e m) ≤ 2 * 3 ^ n := by
  have h : DeclListen.header (print u q e m) = some (u,q,e,m) :=
    (DeclListen.header_iff ..).mpr ((VerbTail.read_iff ..).mpr rfl)
  have ne : u ≠ "" := by rintro rfl; simp at l
  rw [DeclFast.exact,DeclListen.read,h]
  simpa only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    if_neg ne,List.length_map] using cap m u n l

def Legal (t : Tense.Calendar) (w : String) (r : DeclListen.Reading) :=
  DeclInverse.Realizes t w r.1 r.2.1 r.2.2.1 r.2.2.2

-- connects: Panini.Whole.DeclInverse | Panini.Whole.DeclDigits | ceiling | An arbitrary collection of distinct readings with real participant witnesses fits within the ternary bound.
theorem ceiling (t : Tense.Calendar) (n : Nat) (u : String) (q : Cue) (e : Event) (m : Count)
    (l : u.data.length = n + 2) (xs : List DeclListen.Reading) (d : xs.Nodup)
    (a : ∀ r ∈ xs, Legal t (print u q e m) r) : xs.length ≤ 2 * 3 ^ n := by
  have b := upper n u q e m l
  rw [DeclFast.exact] at b
  refine Nat.le_trans (DeclCapacity.count xs _ Eq d ?_ ?_) b
  · intro r h
    exact ⟨r,((DeclInverse.inverse ..).mp (a r h)).2,rfl⟩
  · exact fun _ _ _ _ _ h k => h.trans k.symm

-- connects: Panini.Whole.DeclEcho | Panini.Whole.DeclInverse | attained | The synthetic repeated-e family has this many different consistent readings for every choice of verb and terminal cue.
theorem attained (t : Tense.Calendar) (p : Tense.Present t)
    (n : Nat) (q : Cue) (e : Event) (m : Count) :
    ∃ u : String, u.data.length = n + 2 ∧
      ∃ xs : List DeclListen.Reading, xs.Nodup ∧ xs.length = 2 * 3 ^ n ∧
        ∀ r, r ∈ xs ↔ Legal t (print u q e m) r := by
  obtain ⟨d,l⟩ := DeclEcho.ambiguity n q e m
  refine ⟨DeclEcho.echo n,by simp [DeclEcho.echo],_,d,l,?_⟩
  rintro ⟨zs,a,b,c⟩
  exact ((DeclInverse.inverse ..).trans (and_iff_right p)).symm

end Panini.Whole.DeclBound
