import Panini.Whole.DeclLine

/-!
# Counting the written products of a fixed line

Use the repeated-mention convention and the short-a contacts of DeclLine.
The frame, roles, counts, genders, bases, adverb and verb are fixed.
Within one cell of DeclCode.core no alternative is a proper prefix of
another, even for the unequal lengths āya and āa. Thus a different
choice at the first disagreement cannot disappear against the following
spelling. We count distinct unsegmented strings. The result does not
compare different analyses of the same string.
-/

namespace Panini.Whole.DeclProduct

open Batch Grammar Certified
open B063 (Case Count)
open Paradigm (Gender)
open DrinkGrade (Cue)
open DeclLine (Frame Item Good Valid view base join add)
open DeclParty (row)
open DeclCode (core)

theorem prefix_free (l : Bool) (g : Gender) (d : Case) (n : Count) :
    ∀ s ∈ core l g d n, ∀ u ∈ core l g d n,
      List.IsPrefix s.data u.data → s = u := by
  cases l <;> cases g <;> cases d <;> cases n <;> decide +kernel

theorem recover {l : Bool} {g : Gender} {d : Case} {n : Count}
    {b s u t v : String} (hs : s ∈ core l g d n) (hu : u ∈ core l g d n)
    (e : b ++ s ++ t = b ++ u ++ v) : s = u ∧ t = v := by
  have a := congrArg String.data e
  simp only [String.data_append,List.append_assoc] at a
  have k := List.append_cancel_left a
  have same : s = u := by
    rcases List.prefix_or_prefix_of_prefix
      (show List.IsPrefix s.data (s.data ++ t.data) from ⟨_,rfl⟩)
      (show List.IsPrefix u.data (s.data ++ t.data) from ⟨_,k.symm⟩) with h|h
    · exact prefix_free l g d n _ hs _ hu h
    · exact (prefix_free l g d n _ hu _ hs h).symm
  subst u
  exact ⟨rfl,String.ext (List.append_cancel_left k)⟩

private def number (k : Nat) : Count := if k = 1 then .sg else if k = 2 then .du else .pl

private theorem numbered {k : Nat} (h : 0 < k) : Nominal.Numbered k (number k) := by
  unfold number
  split
  · assumption
  split
  · assumption
  exact show 3 ≤ k by omega

/-- A plural nominative, locative or neuter accusative supplies one
independent binary choice. -/
def doubles (x : Item) : Bool :=
  let d := row x.role
  decide (number x.focus.count = .pl ∧
    (d = .loc ∨ d = .nom ∨ (x.gender = .neuter ∧ d = .acc)))

private def choices (first : Bool) (x : Item) :=
  core (Nominal.scan (base first x)) x.gender (row x.role) (number x.focus.count)

private theorem width (first : Bool) (x : Item) :
    (choices first x).length = 2 ^ (if doubles x then 1 else 0) := by
  rw [choices,(DeclCode.small ..).2]
  simp only [doubles,decide_eq_true_eq]
  split <;> rfl

private theorem singleton {α : Type} {xs : List α} (h : xs.Nodup) (x : α)
    (k : ∀ y, y ∈ xs ↔ y = x) : xs = [x] := by
  cases xs with
  | nil => exact (List.not_mem_nil ((k _).mpr rfl)).elim
  | cons y ys =>
    obtain rfl := (k y).mp List.mem_cons_self
    have t : ys = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      exact (List.nodup_cons.mp h).1 ((k z).mp (List.mem_cons_of_mem _ hz) ▸ hz)
    rw [t]

/-- The actual plan selects one request and its pre-contact derivation
returns exactly one result, before expanding the contact alternatives. -/
private theorem expand (v : DeclParty.View) (b : String) (g : Gender)
    (t : B126.Form) (n : Count) (hv : DeclParty.Coherent v)
    (hb : Nominal.BaseOf (b ++ "a") b) (hn : Nominal.Numbered v.focus.count n) :
    DeclOpen.run v b g t =
      (core (Nominal.scan b) g (row v.role) n).map (fun s => b ++ s ++ Ru.spell t) := by
  have rows : Arguments.simple.plan.rows (DeclParty.context v) (Roles.nominalCount n) =
      [row v.role] :=
    singleton (Arguments.simple.nodup ..) _ fun d =>
      (Arguments.simple.plan.exactRows ..).trans (DeclParty.permits v hv n d)
  let req : Nominal.Request := ⟨b ++ "a",g,row v.role,v.focus.count⟩
  have one : Arguments.simple.plan.select (DeclParty.input v (b ++ "a") g) =
      [((row v.role,n),req)] := by
    rw [Construction.select]
    simp only [DeclParty.input,(Nominal.parse_iff ..).mpr hb,(Nominal.column ..).mpr hn,
      Option.toList_some,List.flatMap_singleton,rows]
    rfl
  rw [DeclOpen.run,if_pos ((DeclParty.fits_iff ..).mpr hv),one,List.flatMap_singleton]
  change DeclOpen.inflect req t = _
  rw [DeclOpen.inflect,DeclBefore.run_eq req b n hb hn,List.flatMap_singleton]
  simp only [req,DeclOpen.contacts,List.map_map,Function.comp_def,String.append_assoc]

private theorem add_eq {f : Frame} {first : Bool} {x : Item} {t : String}
    (h : Good f first x) (ht : BodyCount.known t = true) :
    add f first x t = (choices first x).map fun s => x.body ++ s ++ t := by
  have g : (first || BodyCount.known x.body) = true := by
    cases first
    · exact h.2.2 rfl
    · rfl
  obtain ⟨z,p⟩ := Option.isSome_iff_exists.mp ((DeclPhones.exists_iff ..).mpr ht)
  rw [add,if_pos g,p,Option.toList_some,List.flatMap_singleton,
    expand _ _ _ _ _ h.1 h.2.1 (numbered h.1.2.1)]
  simp only [DeclPhones.spell p,List.map_map,Function.comp_def,DeclLine.remove_a]
  rfl

private theorem step {f : Frame} {first : Bool} {x : Item}
    (h : Good f first x) (ts : List String) (nd : ts.Nodup)
    (ok : ∀ t ∈ ts, BodyCount.known t = true) :
    (ts.flatMap (add f first x)).Nodup ∧
    (ts.flatMap (add f first x)).length = (choices first x).length * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨u,k⟩ := ih nd fun v g => ok v (List.mem_cons_of_mem _ g)
    rw [List.flatMap_cons,add_eq h (ok t List.mem_cons_self)]
    constructor
    · refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr
        ((DeclCode.small ..).1.imp ?_),u,?_⟩
      · intro a b ne e
        have l := congrArg String.data e
        simp only [String.data_append] at l
        exact ne (String.ext (List.append_cancel_left (List.append_cancel_right l)))
      · intro a ha b hb e
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
        obtain ⟨v,hv,m⟩ := List.mem_flatMap.mp hb
        rw [add_eq h (ok v (List.mem_cons_of_mem _ hv))] at m
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
        exact ne ((recover hs hr e).2.symm ▸ hv)
    · rw [List.length_append,List.length_map,k,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem product {f : Frame} {first : Bool} {xs : List Item} (q : Cue)
    (h : Valid f first xs) :
    (join f q first xs).Nodup ∧
      (join f q first xs).length = 2 ^ (xs.filter doubles).length := by
  induction xs generalizing first with
  | nil => simp [join]
  | cons x xs ih =>
    rw [Valid] at h
    obtain ⟨nd,k⟩ := ih h.2
    rw [join]
    obtain ⟨d,l⟩ := step h.1 _ nd fun _ ht => DeclLine.encoded ((DeclLine.exact ..).mp ht)
    refine ⟨d,?_⟩
    rw [l,width,k]
    cases hd : doubles x <;> simp [hd,Nat.pow_succ,Nat.mul_comm]

/-- Test the input conditions directly, without enumerating any junctions. -/
def ok (f : Frame) : Bool → List Item → Bool
  | _,[] => true
  | first,x :: xs =>
    DeclParty.fits (view f x) &&
    (Integration.Retroflex.base? (base first x ++ "a") == some (base first x)) &&
    (first || BodyCount.known x.body) && ok f false xs

theorem ok_iff (f : Frame) (first : Bool) (xs : List Item) :
    ok f first xs = true ↔ Valid f first xs := by
  induction xs generalizing first with
  | nil => simp [ok,Valid]
  | cons x xs ih =>
    cases first <;> simp [ok,Valid,Good,DeclParty.fits_iff,Nominal.parse_iff,ih,and_assoc]

def count (f : Frame) (first : Bool) (xs : List Item) :=
  if ok f first xs then 2 ^ (xs.filter doubles).length else 0

theorem join_size (f : Frame) (q : Cue) (first : Bool) (xs : List Item) :
    (join f q first xs).Nodup ∧ (join f q first xs).length = count f first xs := by
  unfold count
  split
  · rename_i h
    exact product q ((ok_iff ..).mp h)
  · rename_i h
    have e : join f q first xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w m
      exact h ((ok_iff ..).mpr ((DeclLine.progress ..).mp (List.ne_nil_of_mem m)))
    simp [e]

private theorem verb {t : Tense.Calendar} {id k : Nat} (e : Sight.Event)
    (p : Tense.Present t) (n : Count) (h : Nominal.Numbered k n) :
    VowelVerb.run e t id k = [Sight.finite e n] := by
  have m : VowelVerb.technical e.root n ∈ PresentGrade.run (VowelVerb.request e t id k) :=
    (VowelVerb.before ..).mpr ⟨p,n,h,(VowelVerb.technical_iff ..).mpr rfl⟩
  have l := Nat.le_antisymm (PresentGrade.bound _) (List.length_pos_of_mem m)
  obtain ⟨u,a⟩ := List.length_eq_one_iff.mp l
  rw [a,List.mem_singleton] at m
  rw [VowelVerb.run,a,← m,List.flatMap_singleton,VowelVerb.at_pause,VowelVerb.listed]
  rfl

def total (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request)
    (t : Tense.Calendar) :=
  if FordAdverb.Suitable a ∧ Tense.going t = true ∧ ok f true (x :: xs) = true
  then 2 ^ ((x :: xs).filter doubles).length else 0

-- connects: Panini.Whole.DeclLine | Panini.Whole.VowelVerb | run_size | The real adverb and agreement checks preserve every independent spelling once, or reject the entire line.
theorem run_size (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request)
    (e : Sight.Event) (t : Tense.Calendar) :
    (DeclLine.run f x xs a e t).Nodup ∧
      (DeclLine.run f x xs a e t).length = total f x xs a t := by
  unfold total
  split
  · rename_i h
    obtain ⟨ha,ht,hx⟩ := h
    have good := (ok_iff ..).mp hx
    obtain ⟨nd,k⟩ := product a.cue good
    rw [Valid] at good
    have p : 0 < f.actor.count := good.1.1.1
    rw [DeclLine.run,DeclContact.right_eq,if_pos ha,List.flatMap_singleton,
      verb e ((Tense.going_iff ..).mp ht) _ (numbered p),List.flatMap_singleton,
      List.length_map,k]
    refine ⟨List.pairwise_map.mpr (nd.imp ?_),rfl⟩
    intro b c ne eq
    have l := congrArg String.data eq
    simp only [String.data_append] at l
    exact ne (String.ext (List.append_cancel_right l))
  · rename_i h
    have empty : DeclLine.run f x xs a e t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w m
      obtain ⟨ha,ht,p,_,_,_,k⟩ := (DeclLine.complete ..).mp m
      exact h ⟨ha,(Tense.going_iff ..).mpr ht,(ok_iff ..).mpr
        ((DeclLine.progress f a.cue ..).mp (List.ne_nil_of_mem ((DeclLine.exact ..).mpr k)))⟩
    simp [empty]

theorem bound (f : Frame) (x : Item) (xs : List Item) (a : FordAdverb.Request)
    (e : Sight.Event) (t : Tense.Calendar) :
    (DeclLine.run f x xs a e t).length ≤ 2 ^ (xs.length + 1) := by
  rw [(run_size ..).2,total]
  split
  · exact Nat.pow_le_pow_right Nat.zero_lt_two (List.length_filter_le doubles (x :: xs))
  · exact Nat.zero_le _

/-- Repeated mentions of aśva in the locative plural. Each internal
initial a has already been supplied to the word on its left. -/
def sampleFrame : Frame := ⟨4,⟨1,1⟩⟩

def horses (first : Bool) : Item :=
  ⟨⟨2,3⟩,.locus,if first then "aśv" else "śv",.masc⟩

private theorem horses_ok (k : Nat) :
    ok sampleFrame true (horses true :: List.replicate k (horses false)) = true := by
  have rest : ok sampleFrame false (List.replicate k (horses false)) = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,ok,ih]
      decide
  rw [ok,rest]
  decide

theorem sharp (k : Nat) (q : Cue) (e : Sight.Event) (t : Tense.Calendar)
    (p : Tense.Present t) :
    (DeclLine.run sampleFrame (horses true) (List.replicate k (horses false))
      (VowelScene.plain q) e t).length = 2 ^ (k + 1) := by
  rw [(run_size ..).2,total,if_pos ⟨VowelScene.genuine q,
    (Tense.going_iff ..).mpr p,horses_ok k⟩]
  have h (b : Bool) : doubles (horses b) = true := by rfl
  simp [List.filter_replicate,h]

private def now : Tense.Calendar := ⟨7,4,2,⟨4,some 3⟩,[]⟩

example :
    DeclLine.run sampleFrame (horses true) [] (VowelScene.plain .place) .see now =
      ["aśveṣvatrapaśyati","aśveṣuatrapaśyati"] ∧
    total sampleFrame (horses true) [{horses false with role := .instrument},horses false]
      (VowelScene.plain .time) now = 4 ∧
    total sampleFrame (horses true) (List.replicate 19 (horses false))
      (VowelScene.plain .time) now = 1048576 ∧
    total sampleFrame (horses true) [{horses false with body := "saṃg"}]
      (VowelScene.plain .place) now = 0 ∧
    total sampleFrame (horses true) [] (VowelScene.plain .place) {now with now := 8} = 0 := by
  decide +kernel

end Panini.Whole.DeclProduct
