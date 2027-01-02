import Panini.Whole.VowelChain

/-!
# What survives an arbitrary finite prefix of vowel resolution?

Use the unprotected, untagged contacts of Whole.VowelReader and the
blocking convention of Whole.VowelChain. Count ordinary B126 phones,
so a diphthong is one vowel and ar is a vowel and a consonant.
A shortened hiatus counts as two vowels even if the first was already
short. The two possible reasons for shortening give the same accounting.

Read each edit from the position recorded in the history, both current
source blocks and the joined block. A new contact can differ from the
original one at that division. The classification below uses the vowel
families and the chosen spelling, without inspecting total lengths or
vowel counts. No claim about later consonantal operations, including
glide loss, or unrecorded boundaries inside a block is made.
-/

namespace Panini.Whole.VowelSafety
open Batch.B126 (Form Phone)
open VowelChain (State History Step rules)
open Initial (Vowel)
open TimedIk (actual)
open VowelReader (family regular table)

/-- A liquid grade is ar or al. Glide covers yaṇ, including r and l.
Expansion is the ay, av, āy, āv series. -/
inductive Edit where
  | merge | liquid | glide | expand | hiatus
  deriving DecidableEq, Repr

def kind (x z : Vowel) (regularChosen : Bool) : Edit :=
  if !regularChosen then .hiatus else
  match x with
  | .a | .«ā» => if family z = 3 then .liquid else .merge
  | .e | .o => if z = .a then .merge else .expand
  | .ai | .au => .expand
  | _ => if family x = family z then .merge else .glide

def Edit.loss : Edit → Bool
  | .merge | .liquid | .glide => true
  | .expand | .hiatus => false

def phones (s : State) : Nat := s.flatten.length
def vowels (s : State) : Nat := IkChain.vowels s.flatten
def consonants (s : State) : Form := s.flatten.filter fun p => !p.vowel
def inert (s : State) := s.filter fun v => IkChain.vowels v == 0

/-- Extract the observed edit. A missing index or a nonvowel contact
is not assigned an edit. Legality is supplied by the separate step
relation, which also checks the contents of the resulting block. -/
def observe (s : State) (k : Nat) (t : State) : Option Edit := do
  let l ← s[k]?
  let r ← s[k+1]?
  let out ← t[k]?
  let x ← l.getLast?.bind IkChain.vowel?
  let z ← r.head?.bind IkChain.vowel?
  return kind x z (out == l.dropLast ++ regular x z ++ r.tail)

def changes : State → History → List Edit
  | _,[] => []
  | s,(k,t) :: hs => (observe s k t).toList ++ changes t hs

/-! ## Local accounting against every licensed spelling -/

def fits (x z : Vowel) (mid : Form) : Bool :=
  let e := kind x z (mid == regular x z)
  mid.length + (if e = .merge then 1 else 0) == 2 + (if e = .expand then 1 else 0) &&
    IkChain.vowels mid + (if e.loss then 1 else 0) == 2

set_option maxHeartbeats 1800000 in
private theorem row (x : Vowel) :
    VowelReader.vowels.all (fun z => (table (x,z)).all (fits x z)) = true := by
  cases x <;> decide +kernel

-- connects: Panini.Whole.VowelChain | Panini.Whole.VowelReader | local_counts | Every licensed realization at a contact agrees with the frame size and the vowel change predicted from its source vowels and spelling.
theorem local_counts {x z : Vowel} {mid : Form} {h : VowelEdge.History}
    (m : VowelEdge.Allows (VowelReader.request (x,z)) h (mid.map WordContact.oral)) :
    let e := kind x z (mid == regular x z)
    mid.length + (if e = .merge then 1 else 0) = 2 + (if e = .expand then 1 else 0) ∧
    IkChain.vowels mid + (if e.loss then 1 else 0) = 2 := by
  have wide : z ∈ VowelReader.vowels := by cases z <;> decide
  have a := List.all_eq_true.mp (row x) z wide
  have b := List.all_eq_true.mp a mid ((VowelChain.spell ..).mpr ⟨h,m⟩)
  simpa only [fits,Bool.and_eq_true,beq_iff_eq] using b

private theorem recorded (p q : State) (l r out : Form) (x z : Vowel)
    (g : VowelChain.Adjacent l r x z) :
    observe (p ++ l :: r :: q) p.length (p ++ out :: q) =
      some (kind x z (out == l.dropLast ++ regular x z ++ r.tail)) := by
  have left := (VowelChain.expose ..).mpr g.1
  have right := (VowelChain.expose ..).mpr g.2
  simp [observe,List.getElem?_append_right,Nat.add_sub_cancel_left,left,right]

private theorem spelled (l r mid : Form) (x z : Vowel) :
    (l ++ mid ++ r == l ++ regular x z ++ r) = (mid == regular x z) := by
  rw [Bool.eq_iff_iff]
  simp

structure Balance (s : State) (es : List Edit) (t : State) : Prop where
  width : phones t + es.count .merge = phones s + es.count .expand
  nuclei : vowels t + es.countP Edit.loss = vowels s
  order : List.Sublist (consonants s) (consonants t)
  unchanged : inert t = inert s

private theorem frame (p q : State) (l r mid : Form) (x z : Vowel) (e : Edit)
    (w : mid.length + (if e = .merge then 1 else 0) = 2 + (if e = .expand then 1 else 0))
    (v : IkChain.vowels mid + (if e.loss then 1 else 0) = 2) :
    Balance (p ++ (l ++ [actual x]) :: (actual z :: r) :: q) [e]
      (p ++ (l ++ mid ++ r) :: q) := by
  have pos : 0 < IkChain.vowels mid := by split at v <;> omega
  unfold IkChain.vowels at pos v
  constructor
  · simp only [phones,List.flatten_append,List.flatten_cons,List.length_append,
      List.length_cons,List.length_nil,List.count_cons,List.count_nil,beq_iff_eq]
    omega
  · simp only [vowels,IkChain.vowels,List.flatten_append,List.flatten_cons,List.countP_append,
      List.countP_cons,List.countP_nil,IkChain.vowel,if_true]
    omega
  · simp only [consonants,List.flatten_append,List.flatten_cons,List.filter_append,
      List.filter_cons,IkChain.vowel,Bool.not_true,Bool.false_eq_true,if_false,
      List.filter_nil,List.append_nil,List.append_assoc]
    apply List.Sublist.append_left
    apply List.Sublist.append_left
    exact List.sublist_append_right ..
  · have a : IkChain.vowels (l ++ [actual x]) ≠ 0 := by
      simp [IkChain.vowels,List.countP_cons,IkChain.vowel]
    have b : IkChain.vowels (actual z :: r) ≠ 0 := by
      simp [IkChain.vowels,List.countP_cons,IkChain.vowel]
    have c : IkChain.vowels (l ++ mid ++ r) ≠ 0 := by
      simp only [IkChain.vowels,List.countP_append]
      omega
    simp only [inert,List.filter_append,List.filter_cons,beq_iff_eq,a,b,c,if_false]

theorem one {s t : State} {k : Nat} (h : Step s k t) :
    ∃ e, observe s k t = some e ∧ Balance s [e] t := by
  obtain ⟨p,l,r,q,out,rfl,rfl,rfl,x,z,adj,mid,g,m,rfl⟩ := h
  have recd := recorded p q l r (l.dropLast ++ mid ++ r.tail) x z adj
  rw [spelled] at recd
  refine ⟨_,recd,?_⟩
  obtain ⟨w,v⟩ := local_counts m
  obtain ⟨l',rfl⟩ := List.getLast?_eq_some_iff.mp adj.1
  obtain ⟨r',rfl⟩ := List.head?_eq_some_iff.mp adj.2
  simpa using frame p q l' r' mid x z (kind x z (mid == regular x z)) w v

/-! ## Unbounded prefixes, including histories that stop early -/

theorem Balance.append {s t u : State} {a b : List Edit}
    (h : Balance s a t) (k : Balance t b u) : Balance s (a ++ b) u := by
  obtain ⟨w,v,hc,hi⟩ := h
  obtain ⟨w',v',kc,ki⟩ := k
  refine ⟨?_,?_,hc.trans kc,ki.trans hi⟩
  · rw [List.count_append,List.count_append]
    omega
  · rw [List.countP_append]
    omega

/-- This also covers all intermediate results during an execution.
Every recorded division accounts for exactly one edit. -/
theorem accounting {s t : State} {h : History} (p : rules.Prefix s h t) :
    (changes s h).length = h.length ∧ Balance s (changes s h) t := by
  induction p with
  | nil =>
    exact ⟨rfl,by simp [changes],by simp [changes],List.Sublist.refl _,rfl⟩
  | cons step _ ih =>
    obtain ⟨e,j,b⟩ := one step
    simp only [changes,j,Option.toList_some]
    exact ⟨by simp [ih.1],b.append ih.2⟩

/-- In particular, empty blocks can neither be introduced nor removed.
All the other blocks with no vowel are preserved in order as well. -/
theorem nonempty {s t : State} {h : History} (p : rules.Prefix s h t) :
    ([] ∉ t ↔ [] ∉ s) := by
  have blank (xs : State) : [] ∈ inert xs ↔ [] ∈ xs := by
    simp [inert,IkChain.vowels]
  rw [← blank,← blank s,(accounting p).2.unchanged]

theorem bounds {s t : State} {h : History} (p : rules.Prefix s h t) :
    phones s - h.length ≤ phones t ∧ phones t ≤ phones s + h.length ∧
    vowels s - h.length ≤ vowels t ∧ vowels t ≤ vowels s := by
  obtain ⟨l,w,v,_,_⟩ := accounting p
  have m : (changes s h).count .merge ≤ (changes s h).length := List.count_le_length
  have e : (changes s h).count .expand ≤ (changes s h).length := List.count_le_length
  have a : (changes s h).countP Edit.loss ≤ (changes s h).length := List.countP_le_length
  omega

theorem conserved {s t : State} {h : History} (p : rules.Prefix s h t) :
    vowels t = vowels s ↔ ∀ e ∈ changes s h, e = .expand ∨ e = .hiatus := by
  have v := (accounting p).2.nuclei
  have zero : vowels t = vowels s ↔ (changes s h).countP Edit.loss = 0 := by omega
  rw [zero,List.countP_eq_zero]
  exact forall_congr' fun e => forall_congr' fun _ => by cases e <;> decide

theorem lost {s t : State} {h : History} (p : rules.Prefix s h t) :
    vowels t < vowels s ↔
      ∃ e ∈ changes s h, e = .merge ∨ e = .liquid ∨ e = .glide := by
  have v := (accounting p).2.nuclei
  have pos : vowels t < vowels s ↔ 0 < (changes s h).countP Edit.loss := by omega
  rw [pos,List.countP_pos_iff]
  exact exists_congr fun e => and_congr_right fun _ => by cases e <;> decide

theorem same_width {s t : State} {h : History} (p : rules.Prefix s h t) :
    phones t = phones s ↔ (changes s h).count .merge = (changes s h).count .expand := by
  have v := (accounting p).2.width
  omega

-- connects: Panini.Whole.VowelChain | Panini.Whole.Ranked | finished | The frame invariant for every finite prefix applies to every terminal history enumerated by the ranked engine.
theorem finished {s t : State} {h : History} (p : (h,t) ∈ VowelChain.run s) :
    (changes s h).length = h.length ∧ Balance s (changes s h) t :=
  accounting ((VowelChain.exact ..).mp p).ends.1

/-! ## Why use the divisions for termination?

In i + a the optional hiatus leaves even the flattened spelling
unchanged, although the open division has been resolved. The ordinary
glide loses a vowel in the same number of phones. In e + i the phone
count increases. These are controls on sound blocks, with no additional
lexical analysis. -/

private def ia : State := [[.p .i],[.p .a]]
private def hiatus : State := [[.p .i,.p .a]]
private def glide : State := [[.p .y,.p .a]]

theorem unchanged_pair :
    Step ia 0 hiatus ∧ Step ia 0 glide ∧ ia.flatten = hiatus.flatten ∧
    phones ia = phones glide ∧ vowels ia = vowels glide + 1 ∧
    observe ia 0 hiatus = some .hiatus ∧ observe ia 0 glide = some .glide :=
  ⟨(VowelChain.moves_iff ..).mp (by decide),(VowelChain.moves_iff ..).mp (by decide),
    rfl,rfl,rfl,rfl,rfl⟩

/-- Even an arbitrary combination of these two counts cannot strictly
decrease along all legal steps. -/
theorem no_rank (f : Nat → Nat → Nat) :
    ¬ ∀ s k t, Step s k t → f (phones t) (vowels t) < f (phones s) (vowels s) := by
  intro h
  exact Nat.lt_irrefl (f 2 2) (h ia 0 hiatus unchanged_pair.1)

private def start : State := [[.p .e],[.p .i],[.p .i]]
private def middle : State := [[.p .a,.p .y,.p .i],[.p .i]]
private def finalBlock : State := [[.p .a,.p .y,.ii]]
private def path : History := [(0,middle),(0,finalBlock)]

/-- The opposite changes of width cancel while the second edit still
consumes one vowel. It acts on the output of the first join. -/
theorem cancellation :
    (path,finalBlock) ∈ VowelChain.run start ∧
    changes start path = [.expand,.merge] ∧
    phones middle = phones start + 1 ∧ phones finalBlock = phones start ∧
    vowels middle = vowels start ∧ vowels finalBlock + 1 = vowels start := by
  refine ⟨(VowelChain.exact ..).mpr ?_,rfl,rfl,rfl,rfl,rfl⟩
  exact .cons ((VowelChain.moves_iff ..).mp (by decide))
    (.cons ((VowelChain.moves_iff ..).mp (by decide))
      (.done ((VowelChain.stopped _).mp rfl)))

end Panini.Whole.VowelSafety
