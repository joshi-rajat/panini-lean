import Panini.Whole.VowelDual

/-!
# Recovering an unknown body and number from a joined e

Use the regular neuter short-a analysis and contacts of VowelDual.
The evidence is the whole sequence of Hiatus letters. The following
word is given, or in the second reader chosen between atra and iha.
The body is an arbitrary sequence of Pragrhya phones and must pass
the same stem check as in VowelDual. We never invert an IAST string,
where several letters can spell one phone.

Look back from the known tail of the second word. Before short a
the contrast is e a against e, so the last exposed sound decides.
Elsewhere compare e V and a y V, looking just before the vowel.
These tests work independently of the length of the unknown body.
The number determines the cut. Recheck the whole candidate, including
the continuation and all letter features, with VowelDual.read.
The direct dual cases remain indistinguishable.

See VowelDual.runE_iff for the nominal analysis, 1.1.11 and 6.1.125,
and PlainEc for 6.1.78 and 6.1.109. Stop before later glide loss or
changes inside the following word. No inference of a lexicon, accent,
register or arbitrary second word from the phrase.
-/

namespace Panini.Whole.VowelTail

open Batch
open WordContact (Next Phrase oral phone join)
open Pragrhya (Phone)
open ShortGrant (Conditions)
open VowelDual (Body Direct Valid held altered runE runE_iff)

def unphone : B126.Phone → Phone
  | .p sound => .listed sound
  | .aa => .longA | .ii => .longI | .uu => .longU | .rr => .longR

theorem unphone_phone (p : Phone) : unphone (phone p) = p := by cases p <;> rfl

theorem phone_unphone (p : B126.Phone) : phone (unphone p) = p := by cases p <;> rfl

theorem phone_injective {p q : Phone} (h : phone p = phone q) : p = q := by
  simpa only [unphone_phone] using congrArg unphone h

def encode (xs : Body) : Phrase := xs.map (oral ∘ phone)

/-- Tentative inverse only. The final validation enforces oral phones. -/
def extract (ys : Phrase) : Body := ys.filterMap fun y => y.value.map unphone

theorem extract_encode (xs : Body) : extract (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [extract,encode,oral,unphone_phone] at ih ⊢; exact ih

theorem faithful {xs zs : Body} (h : encode xs = encode zs) : xs = zs := by
  simpa only [extract_encode] using congrArg extract h

def count (n : Next) (ys : Phrase) : Nat :=
  let edge := ys.reverse.drop n.tail.length
  if n.head = .a then
    if edge.head? = some (oral n.onset) then 2 else 1
  else
    if edge.tail.head? = some (oral (.p .e)) then 2 else 1

private theorem edge (n : Next) (p : Phrase) :
    (p ++ n.tail.map oral).reverse.drop n.tail.length = p.reverse := by
  rw [List.reverse_append]
  have l : (n.tail.map oral).reverse.length = n.tail.length := by simp
  exact l ▸ List.drop_left

theorem count_held (n : Next) (xs : Body) :
    count n (held xs (.listed .e) n) = 2 := by
  simp only [count,held,join,edge]
  simp [phone]

theorem count_altered (n : Next) (xs : Body) :
    count n (altered xs n) = 1 := by
  simp only [count,altered,join,edge]
  by_cases a : n.head = .a <;> simp [a,Next.onset,TimedIk.actual,Initial.Vowel.base,oral]

theorem separate (xs zs : Body) (n : Next) :
    held xs (.listed .e) n ≠ altered zs n := by
  intro eq
  have k := congrArg (count n) eq
  rw [count_held,count_altered] at k
  contradiction

def ending (n : Next) (k : Nat) : Phrase :=
  if k = 2 then held [] (.listed .e) n else altered [] n

theorem held_eq (xs : Body) (n : Next) :
    held xs (.listed .e) n = encode xs ++ ending n 2 := by
  simp [encode,ending,held,join,Pragrhya.Form.initial]

theorem altered_eq (xs : Body) (n : Next) :
    altered xs n = encode xs ++ ending n 1 := by
  simp [encode,ending,altered,join,VowelDual.locE,Pragrhya.Form.initial]

def cut (n : Next) (ys : Phrase) : Body × Nat :=
  let k := count n ys
  (extract (ys.take (ys.length - (ending n k).length)),k)

private theorem cut_eq {n : Next} {ys : Phrase} {xs : Body} {k : Nat}
    (hc : count n ys = k) (hw : ys = encode xs ++ ending n k) :
    cut n ys = (xs,k) := by
  simp only [cut,hc]
  simp only [hw,List.length_append,Nat.add_sub_cancel,List.take_left,extract_encode]

theorem cut_held (xs : Body) (n : Next) : cut n (held xs (.listed .e) n) = (xs,2) :=
  cut_eq (count_held n xs) (held_eq xs n)

theorem cut_altered (xs : Body) (n : Next) : cut n (altered xs n) = (xs,1) :=
  cut_eq (count_altered n xs) (altered_eq xs n)

def read (n : Next) (ys : Phrase) : Option (Body × Nat) :=
  let proposal := cut n ys
  if VowelDual.read proposal.1 n ys = some proposal.2 then some proposal else none

theorem round_trip {xs : Body} {d : B063.Case} {k : Nat} {n : Next}
    {c : Conditions} {ys : Phrase} (h : ys ∈ runE xs d k n c) :
    read n ys = some (xs,k) := by
  have check := (VowelDual.reader xs n ys c k).mpr ⟨d,h⟩
  have found : cut n ys = (xs,k) := by
    rcases (runE_iff ..).mp h with ⟨_,⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩⟩
    · exact cut_held ..
    · exact cut_altered ..
  simp [read,found,check]

-- connects: Panini.Whole.VowelDual | Panini.Whole.WordContact | read_iff | The decisive phone identifies the suffix width and exact oral serialization recovers the unknown inflectional body.
theorem read_iff (n : Next) (ys : Phrase) (xs : Body) (k : Nat) (c : Conditions) :
    read n ys = some (xs,k) ↔ ∃ d, ys ∈ runE xs d k n c := by
  constructor
  · simp only [read,Option.ite_none_right_eq_some,Option.some.injEq]
    rintro ⟨check,h⟩
    rw [h] at check
    exact (VowelDual.reader xs n ys c k).mp check
  · rintro ⟨_,h⟩
    exact round_trip h

theorem reject_iff (n : Next) (ys : Phrase) (c : Conditions) :
    read n ys = none ↔ ∀ xs d k, ys ∉ runE xs d k n c := by
  constructor
  · intro h xs d k found
    rw [round_trip found] at h
    contradiction
  · intro no
    cases h : read n ys with
    | none => rfl
    | some pair =>
      obtain ⟨xs,k⟩ := pair
      obtain ⟨d,e⟩ := (read_iff n ys xs k c).mp h
      exact (no xs d k e).elim

def Cell (d : B063.Case) (k : Nat) := (Direct d ∧ k = 2) ∨ (d = .loc ∧ k = 1)

theorem cell_iff (n : Next) (ys : Phrase) (xs : Body) (d : B063.Case)
    (k : Nat) (c : Conditions) :
    ys ∈ runE xs d k n c ↔ read n ys = some (xs,k) ∧ Cell d k := by
  rw [read_iff n ys xs k c]
  constructor
  · intro h
    refine ⟨⟨_,h⟩,?_⟩
    rcases (runE_iff ..).mp h with ⟨_,⟨a,b,_⟩|⟨a,b,_⟩⟩
    · exact .inl ⟨a,b⟩
    · exact .inr ⟨a,b⟩
  · rintro ⟨⟨d',h⟩,cell⟩
    rw [runE_iff] at h ⊢
    refine ⟨h.1,?_⟩
    rcases h.2 with ⟨_,rfl,g⟩|⟨_,rfl,g⟩ <;>
      rcases cell with ⟨a,k⟩|⟨a,k⟩ <;> first | contradiction | exact .inl ⟨a,k,g⟩ | exact .inr ⟨a,k,g⟩

/-- The only surviving case ambiguity is the direct dual. -/
theorem overlap (n : Next) (xs zs : Body) (d e : B063.Case) (k l : Nat)
    (c c' : Conditions) :
    (∃ ys, ys ∈ runE xs d k n c ∧ ys ∈ runE zs e l n c') ↔
      xs = zs ∧ k = l ∧ Valid xs ∧ Cell d k ∧ Cell e k := by
  constructor
  · rintro ⟨ys,h,t⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((round_trip h).symm.trans (round_trip t)))
    exact ⟨rfl,rfl,((runE_iff ..).mp h).1,((cell_iff ..).mp h).2,((cell_iff ..).mp t).2⟩
  · rintro ⟨rfl,rfl,valid,a,b⟩
    have one : ∃ ys, ys ∈ runE xs d k n c := by
      rcases a with ⟨u,rfl⟩|⟨u,rfl⟩
      · exact ⟨_,(runE_iff ..).mpr ⟨valid,.inl ⟨u,rfl,rfl⟩⟩⟩
      · exact ⟨_,(runE_iff ..).mpr ⟨valid,.inr ⟨u,rfl,rfl⟩⟩⟩
    obtain ⟨ys,h⟩ := one
    exact ⟨ys,h,(cell_iff ..).mpr ⟨round_trip h,b⟩⟩

/-! ## With the following word also unknown between atra and iha

The final a is shared, but r and h survive in the respective tails.
The full check still rejects a false guess from this one phone. -/

inductive Place where
  | atra | iha
  deriving DecidableEq

def Place.word : Place → Next
  | .atra => VowelDual.atra
  | .iha => .other .i [.p .h,.p .a] false

def which (ys : Phrase) : Place :=
  if ys.reverse.tail.head? = some (oral (.p .r)) then .atra else .iha

private theorem identify (p : Place) (before : Phrase) :
    which (before ++ p.word.tail.map oral) = p := by
  cases p <;> simp [which,Place.word,VowelDual.atra,Next.tail,oral]

theorem heard {xs : Body} {d : B063.Case} {k : Nat} {p : Place}
    {c : Conditions} {ys : Phrase} (h : ys ∈ runE xs d k p.word c) :
    which ys = p := by
  rcases (runE_iff ..).mp h with ⟨_,⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩ <;> exact identify p _

def locate (ys : Phrase) : Option (Place × Body × Nat) :=
  let p := which ys
  (read p.word ys).map (p,·)

theorem locate_iff (ys : Phrase) (p : Place) (xs : Body) (k : Nat) (c : Conditions) :
    locate ys = some (p,xs,k) ↔ ∃ d, ys ∈ runE xs d k p.word c := by
  constructor
  · intro e
    obtain ⟨t,h,k'⟩ := Option.map_eq_some'.mp e
    change (which ys,t) = (p,xs,k) at k'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k'
    exact (read_iff _ _ _ _ c).mp h
  · rintro ⟨d,h⟩
    simp [locate,heard h,round_trip h]

theorem locate_reject (ys : Phrase) (c : Conditions) :
    locate ys = none ↔ ∀ (p : Place) xs d k, ys ∉ runE xs d k p.word c := by
  constructor
  · intro h p xs d k e
    rw [(locate_iff ys p xs k c).mpr ⟨d,e⟩] at h
    contradiction
  · intro no
    cases h : locate ys with
    | none => rfl
    | some pair =>
      obtain ⟨p,xs,k⟩ := pair
      obtain ⟨d,e⟩ := (locate_iff ys p xs k c).mp h
      exact (no p xs d k e).elim

open VowelDual (phal atra)

example :
    locate ([.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .a].map oral) =
      some (.atra,phal,2) ∧
    locate ([.p .ph,.p .a,.p .l,.p .e,.p .t,.p .r,.p .a].map oral) =
      some (.atra,phal,1) ∧
    locate ([.p .ph,.p .a,.p .l,.p .e,.p .i,.p .h,.p .a].map oral) =
      some (.iha,phal,2) ∧
    locate ([.p .ph,.p .a,.p .l,.p .a,.p .y,.p .i,.p .h,.p .a].map oral) =
      some (.iha,phal,1) := by decide

/-- Even where the candidate number is plausible, an empty stem,
damaged continuation, impossible contact, non-oral body or absent
phone must not be accepted. -/
example :
    locate (held [] (.listed .e) atra) = none ∧
    locate ([.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .i].map oral) = none ∧
    locate ([.p .ph,.p .a,.p .l,.p .a,.p .y,.p .a,.p .t,.p .r,.p .a].map oral) = none ∧
    read atra (WordContact.nasal (.p .i) :: altered phal atra) = none ∧
    read atra ({value := none} :: altered phal atra) = none := by decide

end Panini.Whole.VowelTail
