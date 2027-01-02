import Panini.Whole.WordContact
import Panini.Certified.Sandhi
import Panini.Whole.ContinueO

/-!
# The open ec contact in connected speech

The scope is one ordinary unprotected pada-final e, o, ai or au and
the first ordinary vowel of the next word. The input alphabet is
Initial.Vowel, including long ā, ī, ū and ṝ separately. Output is the
**entire replacement of the two positions**, in the same phone
inventory as WordContact. For other left vowels the empty list is a
failure indicator. No in-scope reading is empty.

Use the Kāśikā readings of 6.1.78 and 6.1.109 in Certified.Sandhi.
The later provision takes priority in precisely the two contacts e + a
and o + a. The expansion is tested on the original pair even there.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/

The designation and protection decisions are upstream. Assume no
lexical, morphological or Vedic overrides. Stop at the replacement
before subsequent y or v loss. No pluta, accent, nasalization or
orthographic notation of avagraha is modeled.
-/

namespace Panini.Whole.PlainEc
open Certified
open Initial (Vowel)
open Batch.B126 (Phone Form)
open TimedIk (actual)

/-! ## Independent description of the two possible edits -/

def Expansion (x z : Vowel) (ys : Form) : Prop :=
  (x = .e  ∧ ys = [.p .a,.p .y,actual z]) ∨
  (x = .o  ∧ ys = [.p .a,.p .v,actual z]) ∨
  (x = .ai ∧ ys = [.aa,.p .y,actual z]) ∨
  (x = .au ∧ ys = [.aa,.p .v,actual z])

def Merges (x z : Vowel) : Prop := (x = .e ∨ x = .o) ∧ z = .a

def Reading (x z : Vowel) (ys : Form) : Prop :=
  (Merges x z ∧ ys = [actual x]) ∨ (¬ Merges x z ∧ Expansion x z ys)

/-! ## Two independent proposals on the same visible pair -/

def window (x z : Vowel) (ys : Form) : Sandhi.Window :=
  ⟨.ordinary (actual x),.ordinary (actual z),true,ys.map .ordinary⟩

def expand (x z : Vowel) (ys : Form) : Bool :=
  Sandhi.beforeVowel Sandhi.ec (window x z ys)

def joint (x z : Vowel) (ys : Form) : Bool :=
  Sandhi.endEng {w := window x z ys,padaEnd := true}

theorem expand_iff (x z : Vowel) (ys : Form) :
    expand x z ys = true ↔ Expansion x z ys := by
  rw [expand,Sandhi.exactExpansion.iff_spec]
  simp only [Sandhi.BeforeVowel,window,TimedIk.before,true_and,Sandhi.MapsTo,
    Sandhi.Letter.base,TimedIk.sound,Option.some.injEq]
  have field (u v : Phone) :
      ys.map Sandhi.Letter.ordinary = [.ordinary u,.ordinary v,.ordinary (actual z)] ↔
      ys = [u,v,actual z] := TimedIk.faithful ys [u,v,actual z]
  cases x <;> simp [Sandhi.ecRows,Vowel.base,Sandhi.basic,Sandhi.aa,field,Expansion]

theorem joint_iff (x z : Vowel) (ys : Form) :
    joint x z ys = true ↔ Merges x z ∧ ys = [actual x] := by
  have eng : Sandhi.Eng (.ordinary (actual x)) ↔ x = .e ∨ x = .o := by
    cases x <;> simp [Sandhi.Eng,Sandhi.Letter.base,TimedIk.sound,Vowel.base]
  have short : Sandhi.Letter.ordinary (actual z) = Sandhi.basic .a ↔ z = .a := by
    cases z <;> decide
  have field : ys.map Sandhi.Letter.ordinary = [.ordinary (actual x)] ↔
      ys = [actual x] := TimedIk.faithful ys [actual x]
  rw [joint,Sandhi.exactEndEng.iff_spec]
  simp only [Sandhi.EndEng,window,eng,short,field,true_and,Merges,and_assoc]

/-- Place the original second phone immediately after the two new
segments. Its radical alone would lose quantity. -/
def candidate (x z : Vowel) : Form :=
  Batch.B126.ecExpansion x.base ++ [actual z]

private theorem table (x z : Vowel) (ys : Form) :
    Expansion x z ys ↔ x ∈ [.e,.o,.ai,.au] ∧ ys = candidate x z := by
  cases x <;> simp [Expansion,candidate,Vowel.base,Batch.B126.ecExpansion]

theorem proposed (x z : Vowel) :
    expand x z (candidate x z) = true ↔ x ∈ [.e,.o,.ai,.au] := by
  rw [expand_iff,table,and_iff_left rfl]

theorem overlap (x z : Vowel) :
    ((∃ ys, expand x z ys = true) ∧ ∃ us, joint x z us = true) ↔ Merges x z := by
  constructor
  · rintro ⟨_,us,h⟩
    exact ((joint_iff ..).mp h).1
  · intro h
    have dom : x ∈ [.e,.o,.ai,.au] := by
      rcases h.1 with rfl|rfl <;> decide
    exact ⟨⟨_,(proposed x z).mpr dom⟩,_,(joint_iff ..).mpr ⟨h,rfl⟩⟩

def run (x z : Vowel) : Form :=
  let wide := candidate x z
  if expand x z wide then
    if joint x z [actual x] then [actual x] else wide
  else []

theorem run_iff (x z : Initial.Vowel) (a : x ∈ [.e,.o,.ai,.au]) (ys : Batch.B126.Form) :
    run x z = ys ↔ Reading x z ys := by
  have h : joint x z [actual x] = true ↔ Merges x z := by rw [joint_iff,and_iff_left rfl]
  simp only [run,(proposed x z).mpr a,if_true,Reading,table,a,true_and,← h]
  split <;> rename_i e <;> simp [e] <;> exact eq_comm

theorem progress (x z : Vowel) (a : x ∈ [.e,.o,.ai,.au]) :
    ∃ ys, Reading x z ys ∧ ∀ us, Reading x z us → us = ys := by
  exact ⟨run x z,(run_iff x z a _).mp rfl,fun _ h => ((run_iff x z a _).mpr h).symm⟩

theorem outside (x z : Vowel) (h : x ∉ [.e,.o,.ai,.au]) : run x z = [] := by
  simp [run,proposed,h]

/-- A locally licensed expansion is displaced exactly when there is
an actual competing proposal, even if the proposed expansion already
ends in the correct right-hand vowel. -/
theorem priority (x z : Vowel) (ys : Form) (h : expand x z ys = true) :
    run x z ≠ ys ↔ ∃ us, joint x z us = true := by
  have v := (expand_iff ..).mp h
  have a := ((table ..).mp v).1
  have diff : ys ≠ [actual x] := by
    rcases v with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  simp [ne_eq,run_iff x z a,Reading,diff,v,joint_iff]

theorem lengths (x z : Vowel) (a : x ∈ [.e,.o,.ai,.au]) :
    ((run x z).length = 1 ↔ Merges x z) ∧
    ((run x z).length = 3 ↔ ¬ Merges x z) ∧
    (¬ Merges x z → (run x z).getLast? = some (actual z)) := by
  rcases (run_iff x z a _).mp rfl with ⟨h,t⟩|⟨h,g⟩
  · simp [h,t]
  · rcases g with ⟨_,t⟩|⟨_,t⟩|⟨_,t⟩|⟨_,t⟩ <;> simp [h,t]

/-! ## Recovering both source vowels

A one-phone output records the consumed a implicitly. In a three-phone
output, the length of the first vowel distinguishes e/o from ai/au,
and the glide distinguishes the members of each pair. Recheck the
whole span so that a displaced ay + a or av + a cannot be read back.
This inverse assumes the span boundaries are given. -/

private def guess : Form → Option (Vowel × Vowel)
  | [.p .e] => some (.e,.a)
  | [.p .o] => some (.o,.a)
  | [.p .a,.p .y,y] => (IkChain.vowel? y).map (Vowel.e,·)
  | [.p .a,.p .v,y] => (IkChain.vowel? y).map (Vowel.o,·)
  | [.aa,.p .y,y] => (IkChain.vowel? y).map (Vowel.ai,·)
  | [.aa,.p .v,y] => (IkChain.vowel? y).map (Vowel.au,·)
  | _ => none

def read (ys : Form) : Option (Vowel × Vowel) :=
  (guess ys).bind fun p => if run p.1 p.2 == ys then some p else none

private theorem decoded {x z : Vowel} {ys : Form} (h : Reading x z ys) :
    x ∈ [.e,.o,.ai,.au] ∧ guess ys = some (x,z) := by
  have v : IkChain.vowel? (actual z) = some z := (IkChain.vowel_iff ..).mpr rfl
  rcases h with ⟨⟨l,rfl⟩,rfl⟩ | ⟨_,g⟩
  · rcases l with rfl | rfl <;> exact ⟨by decide,rfl⟩
  · rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [guess,v]

-- connects: Panini.Whole.IkChainSites | Panini.Certified.Sandhi | read_iff | The actual surviving phone recovers its full vowel quantity and the priority check excludes displaced expansions.
theorem read_iff (ys : Form) (x z : Vowel) :
    read ys = some (x,z) ↔ Reading x z ys := by
  constructor
  · intro h
    obtain ⟨p,g,r⟩ := Option.bind_eq_some.mp h
    simp only [Option.ite_none_right_eq_some,beq_iff_eq,Option.some.injEq] at r
    obtain ⟨f,rfl⟩ := r
    have a : x ∈ [.e,.o,.ai,.au] := by
      apply Classical.byContradiction
      intro bad
      have e : ys = [] := f.symm.trans (outside x z bad)
      rw [e] at g
      contradiction
    exact (run_iff x z a ys).mp f
  · intro h
    obtain ⟨a,k⟩ := decoded h
    simp only [read,k,Option.some_bind,(run_iff x z a ys).mpr h,beq_self_eq_true,if_true]

theorem unique_sources {x z v w : Vowel} {ys : Form}
    (h : Reading x z ys) (k : Reading v w ys) : x = v ∧ z = w :=
  Prod.mk.inj (Option.some.inj (((read_iff ..).mpr h).symm.trans ((read_iff ..).mpr k)))

/-! ## Comparison with the word-level vocative derivation

ContinueO independently determines whether the o boundary is exposed,
and may also offer a protected branch before iti. Compare only its
ordinary branch, retaining both the left body and the right tail. -/

theorem o_contact (n : ProtectedO.Next) :
    (run .o (ContinueO.right n).head).map Sandhi.Letter.ordinary =
      ProtectedO.Contact n false := by
  have short : run .o .a = [.p .o] :=
    (run_iff _ _ (by decide) _).mpr (.inl ⟨⟨.inr rfl,rfl⟩,rfl⟩)
  have other : run .o .i = [.p .a,.p .v,.p .i] :=
    (run_iff _ _ (by decide) _).mpr
      (.inr ⟨fun h => Vowel.noConfusion h.2,.inr (.inl ⟨rfl,rfl⟩)⟩)
  cases n <;> simp only [ContinueO.right,WordContact.Next.head,short,other] <;> rfl

-- connects: Panini.Whole.ContinueO | Panini.Certified.Sandhi | agreement | The ordinary contact agrees with the specialized o derivation exactly on the open branch, including the untouched material of both words.
theorem agreement (q : ProtectedO.Request) (ys : List Sandhi.Letter) :
    (false,ys) ∈ ContinueO.derive q ↔
      ProtectedO.Domain q ∧ ProtectedO.particle q.source = false ∧
      ys = q.body.map Sandhi.Letter.ordinary ++
        (run .o (ContinueO.right q.next).head).map Sandhi.Letter.ordinary ++ q.next.tail := by
  rw [ContinueO.checked,o_contact]
  rfl

theorem controls :
    expand .e .a [.p .a,.p .y,.p .a] = true ∧
    run .e .a = [.p .e] ∧ read [.p .a,.p .y,.p .a] = none ∧
    run .o .a = [.p .o] ∧ read [.p .a,.p .v,.p .a] = none ∧
    run .e .«ā» = [.p .a,.p .y,.aa] ∧ run .o .«ṝ» = [.p .a,.p .v,.rr] ∧
    run .ai .a = [.aa,.p .y,.p .a] ∧ run .au .a = [.aa,.p .v,.p .a] ∧
    read [.aa,.p .v,.ii] = some (.au,.«ī») ∧
    read [.p .a,.p .y,.p .k] = none ∧ read [.p .o,.p .a] = none := by decide

end Panini.Whole.PlainEc
