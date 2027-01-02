import Panini.Whole.ShortGrant

/-!
# Śākalya at any exposed vowel ending

Use the actual quantities on both sides of one non-pluta word boundary.
Under the reading in Certified.Hiatus, 6.1.127 compares families with
the ṛ–ḷ supplement and excludes sit and obligatory compounds. The
independent 6.1.128 admits every ak ending before short ṛ or ḷ, even
in a compound or within one family. The Bālamanoramā gives sapta
ṛṣīṇām. Both grants require an ordinary designation and respect
the obligatory Vedic āṅ treatment of 6.1.126.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.128.htm

This pass concerns shortened hiatus. An ordinary edit left pending by
WordContact still needs its own rule. Special preverb readings such as
6.1.91 and additional Vedic permissions are outside this pass.
-/

namespace Panini.Whole.VowelShort
open Certified WordContact
open Pragrhya (Form)
open TimedIk (actual)
open ShortGrant (Conditions Reason ask grants reasons)

def Ground (x : Initial.Vowel) (n : Next) (c : Conditions) : Reason → Prop
  | .dissimilar => x.base ∈ decode .i 2 ∧
      Initial.savarnaWithVarttika x.base n.head.base = false ∧
      Sound.s ∉ c.markers ∧ c.fixed = false
  | .liquid => x.base ∈ decode .a 2 ∧ (n.head = .«ṛ» ∨ n.head = .«ḷ»)

private theorem different_iff (x z : Initial.Vowel) :
    (¬ Hiatus.Same (oral (actual x)) (oral (actual z))) ↔
      Initial.savarnaWithVarttika x.base z.base = false := by
  change _ ↔ Opening.comparable (true,x.base,z.base) = false
  rw [← Bool.not_eq_true,Opening.exactKin.iff_spec]
  unfold Hiatus.Same
  cases x <;> cases z <;> decide +kernel

private theorem ik (x : Initial.Vowel) :
    Hiatus.Ik (oral (actual x)) ↔ x.base ∈ decode .i 2 := by
  simp [Hiatus.Ik,Hiatus.base,oral,TimedIk.sound,decode_iK]

private theorem ak (x : Initial.Vowel) :
    Hiatus.Ak (oral (actual x)) ↔ x.base ∈ decode .a 2 := by
  have members : decode .a 2 = [.a,.i,.u,.«ṛ»,.«ḷ»] := by decide
  simp [Hiatus.Ak,Hiatus.base,oral,TimedIk.sound,members]

theorem grants_iff (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (r : Reason) :
    grants w n c .plain r = true ↔ ¬ VedicAng w n ∧ Ground x n c r := by
  have vowel : Hiatus.Vowel (oral (phone w.last)) := by
    rw [h]
    refine ⟨_,rfl,?_⟩
    rw [TimedIk.sound,← decode_aC]
    exact Initial.base_mem_aC x
  have active : Hiatus.OnRoute (ask w n c .plain) :=
    ⟨⟨rfl,vowel,next_vowel n,rfl⟩,rfl,.inl ⟨rfl,rfl⟩⟩
  have ok : Hiatus.Options (ask w n c .plain).s := .inl ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  simp only [grants,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,special_iff]
  apply and_congr Iff.rfl
  cases r with
  | dissimilar =>
    rw [Hiatus.exactDifferent.iff_spec,Hiatus.DifferentSpec,and_iff_right active]
    simp only [and_iff_left ok]
    change (Hiatus.Ik (oral (phone w.last)) ∧
      ¬ Hiatus.Same (oral (phone w.last)) (oral (actual n.head)) ∧
      Sound.s ∉ c.markers ∧ c.fixed = false) ↔ _
    rw [h,ik,different_iff]
    rfl
  | liquid =>
    rw [Hiatus.exactBeforeR.iff_spec,Hiatus.BeforeRSpec,and_iff_right active]
    simp only [and_iff_left ok]
    change (Hiatus.Ak (oral (phone w.last)) ∧
      (some (actual n.head) = some (.p .«ṛ») ∨ some (actual n.head) = some (.p .«ḷ»)) ∧
      false = false) ↔ _
    simp [h,ak,ShortGrant.liquid_iff,Ground]

-- connects: Panini.Certified.Opening | Panini.Certified.Hiatus | reasons_iff | The designation clauses and the joint liquid class determine which shortening grants reach a word boundary.
theorem reasons_iff (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (r : Reason) :
    r ∈ reasons w n c ↔ Entitled w n .plain ∧ ¬ VedicAng w n ∧ Ground x n c r := by
  have rmem : r ∈ [Reason.dissimilar,.liquid] := by cases r <;> decide
  rw [ShortGrant.reasons]
  split
  · rename_i k
    rw [List.mem_filter,grants_iff _ _ _ x h,and_iff_right rmem,
      and_iff_right ((ShortGrant.enabled ..).mp k)]
  · rename_i k
    simp [mt (ShortGrant.enabled ..).mpr k]

/-- Recover the earlier seven-vowel test on its original domain. -/
theorem ik_ground (x : TimedIk.Left) (n : Next) (c : Conditions) (r : Reason) :
    Ground x.vowel n c r ↔ ShortGrant.Ground x n c r := by
  have i : x.vowel.base ∈ decode .i 2 := TimedIk.ik x
  have a : x.vowel.base ∈ decode .a 2 := List.mem_cons_of_mem Sound.a i
  cases r <;> simp [Ground,ShortGrant.Ground,i,a,TimedIk.sameFamily,Opening.comparable]

theorem a_iff (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (left : x.base = .a) (r : Reason) :
    r ∈ reasons w n c ↔ Entitled w n .plain ∧ ¬ VedicAng w n ∧
      r = .liquid ∧ (n.head = .«ṛ» ∨ n.head = .«ḷ») := by
  rw [reasons_iff w n c x h]
  have yes : Sound.a ∈ decode .a 2 := by decide
  have no : Sound.a ∉ decode .i 2 := by decide
  cases r <;> simp [Ground,left,yes,no]

/-- The projected base really is short whenever the option is licensed.
This matters for ec, whose bases still represent long vowels. -/
theorem realization (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (r : Reason) (a : r ∈ reasons w n c) :
    (Batch.B126.Phone.p x.base).short = true ∧
    ShortGrant.short w n = join w n [oral (.p x.base),oral n.onset] := by
  have g := ((reasons_iff w n c x h r).mp a).2.2
  constructor
  · rw [Batch.B126.Phone.short,List.contains_iff_mem]
    cases r with
    | dissimilar => exact List.mem_cons_of_mem .a g.1
    | liquid => exact g.1
  · rw [ShortGrant.short,h]
    simp [Hiatus.shorten,Hiatus.base,oral,TimedIk.sound]

theorem short_eq (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (r : Reason) (a : r ∈ reasons w n c) :
    ShortGrant.short w n = join w n [oral (.p x.base),oral n.onset] :=
  (realization w n c x h r a).2

theorem ec_excluded (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (ec : x.base ∈ decode .e 4) :
    reasons w n c = [] ∧ ShortGrant.answers w n c = surfaces w n := by
  have none : reasons w n c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r a
    have s := (realization w n c x h r a).1
    have l : (Batch.B126.Phone.p x.base).long = true := List.contains_iff_mem.mpr ec
    have both := (Batch.B126.vowel_quantity (.p x.base)).2
    simp [s,l] at both
  exact ⟨none,by simp [ShortGrant.answers,none]⟩

theorem answers_iff (w : Form) (n : Next) (c : Conditions) (x : Initial.Vowel)
    (h : phone w.last = actual x) (ys : Phrase) :
    ys ∈ ShortGrant.answers w n c ↔ Spells w n ys ∨
      (Entitled w n .plain ∧ ¬ VedicAng w n ∧ (∃ r, Ground x n c r) ∧
        ys = join w n [oral (.p x.base),oral n.onset]) := by
  rw [ShortGrant.answers_iff,ShortGrant.result,List.mem_append,surfaces_iff]
  apply or_congr Iff.rfl
  constructor
  · intro m
    split at m
    · contradiction
    rename_i ne
    obtain ⟨r,a⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨e,v,g⟩ := (reasons_iff w n c x h r).mp a
    exact ⟨e,v,⟨r,g⟩,(List.mem_singleton.mp m).trans (short_eq w n c x h r a)⟩
  · rintro ⟨e,v,⟨r,g⟩,rfl⟩
    have a := (reasons_iff w n c x h r).mpr ⟨e,v,g⟩
    rw [if_neg (List.ne_nil_of_mem a),List.mem_singleton,short_eq w n c x h r a]

/-- The compound reading of sapta ṛṣīṇām retains both vowels.
Only the shortening branch has a realization at this stage. -/
theorem sapta :
    let w : Form := .word [.listed .s,.listed .a,.listed .p,.listed .t] (.listed .a) {}
    let n : Next := .other .«ṛ» [.p .«ṣ»,.ii,.p .«ṇ»,.aa,.p .m] false
    reasons w n {fixed := true} = [.liquid] ∧
    ShortGrant.answers w n {fixed := true} =
      [[oral (.p .s),oral (.p .a),oral (.p .p),oral (.p .t),oral (.p .a),
        oral (.p .«ṛ»),oral (.p .«ṣ»),oral .ii,oral (.p .«ṇ»),oral .aa,oral (.p .m)]] :=
  by decide

theorem liquid_boundaries :
    let w : Form := .word [] .longA {}
    let n : Next := .other .«ḷ» [] false
    let c : Conditions := {markers := [.s], fixed := true}
    reasons w n c = [.liquid] ∧
    ShortGrant.answers w n c = [[oral (.p .a),oral (.p .«ḷ»)]] ∧
    reasons w (.other .«ṝ» [] false) {} = [] ∧
    reasons (.particle [] .longA) n {} = [] ∧
    reasons (.word [] .longR {}) n {} = [.liquid] ∧
    reasons (.word [] (.listed .au) {}) n {} = [] := by decide

end Panini.Whole.VowelShort
