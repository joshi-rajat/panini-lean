import Panini.ElevenOrder
import Panini.Derivation.ThirdH
import Panini.Derivation.TwelveLayout

/-!
# Single occurrences in every competitor shorter than 58 sounds

At eleven cuts the capacity for duplicates is quite uneven. In particular
duplicating every voiceless stop exhausts all fifteen repeats, leaving
every vowel single and thereby forcing a third copy of three glides.
-/

namespace Panini.Exceptional
open Derivation.ElevenLayout Derivation.TwelveLayout
variable {xs : List Sound} {ms : List Nat}

private theorem join {a b : List Sound} (ha : Many xs a) (hb : Many xs b) :
    Many xs (a ++ b) := by
  intro x hx
  exact (List.mem_append.mp hx).elim (ha x) (hb x)

private theorem one {x : Sound} (hx : ¬ Single xs x) : Many xs [x] := by
  intro item hy
  obtain rfl := List.mem_singleton.mp hy
  exact hx

private theorem unique_in (ok : Represents xs ms) (short : xs.length ≤ 57)
    (a : List Sound) {b : List Sound} (extra : Many xs b)
    (nd : (a ++ b).Nodup) (len : 16 ≤ (a ++ b).length) :
    ∃ x ∈ a, Single xs x := by
  apply Classical.byContradiction
  intro none
  have m : Many xs a := fun x hx sx => none ⟨x,hx,sx⟩
  have := multibudget ok.realizes nd (List.nodup_nil (α := Sound))
    (join m extra) (by simp [Third])
  omega

private theorem forced (ok : Represents xs ms) (few : ms.length ≤ 11) :
    ∃ glide ∈ [Sound.y,.l], Many xs [Sound.h,.v,.r,glide] := by
  obtain ⟨glide,hg,ng⟩ : ∃ glide ∈ [Sound.y,.l], ¬ Single xs glide := by
    rcases yl_repeat ok few with h|h
    · exact ⟨.y, by decide, h⟩
    · exact ⟨.l, by decide, h⟩
  refine ⟨glide,hg,?_⟩
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact h_must_repeat ok.realizes
  · exact vr_repeat ok few (by decide)
  · exact vr_repeat ok few (by decide)
  · exact ng

private theorem two_stops (ok : Represents xs ms) (few : ms.length ≤ 11) :
    ∃ pair ∈ [[Sound.k,.p],[.c,.«ṭ»]], Many xs pair := by
  rcases stops_repeat ok few with kp|ctt
  · exact ⟨[.k,.p], by decide, kp⟩
  · refine ⟨[.c,.«ṭ»], by decide, fun x hx => ctt x ?_⟩
    simp at hx ⊢
    exact hx.imp_right Or.inl

theorem outer (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 57) :
    (∃ x ∈ decode .a 4, Single xs x) ∧ (∃ x ∈ decode .jh 10, Single xs x) := by
  obtain ⟨glide,hg,mg⟩ := forced ok few
  obtain ⟨pair,hp,mp⟩ := two_stops ok few
  have rep := join mg mp
  have plus := join (one (jh_repeats ok few)) rep
  have cert : ∀ glide ∈ [Sound.y,.l], ∀ pair ∈ [[Sound.k,.p],[.c,.«ṭ»]],
      (decode .a 4 ++ ([Sound.jh] ++ ([Sound.h,.v,.r,glide] ++ pair))).Nodup ∧
      16 ≤ (decode .a 4 ++ ([Sound.jh] ++ ([Sound.h,.v,.r,glide] ++ pair))).length ∧
      (decode .jh 10 ++ ([Sound.h,.v,.r,glide] ++ pair)).Nodup ∧
      16 ≤ (decode .jh 10 ++ ([Sound.h,.v,.r,glide] ++ pair)).length := by decide
  obtain ⟨a,b,c,d⟩ := cert _ hg _ hp
  exact ⟨unique_in ok short _ plus a b, unique_in ok short _ rep c d⟩

private theorem vowel_cost (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 57) {ds : List Sound} (extra : Many xs ds)
    (nd : ds.Nodup) (len : 13 ≤ ds.length) : ∃ x ∈ decode .a 4, ¬ Single xs x := by
  apply Classical.byContradiction
  intro none
  have all : ∀ x ∈ decode .a 4, Single xs x :=
    fun x hx => Classical.byContradiction fun ns => none ⟨x,hx,ns⟩
  have budget := multibudget ok.realizes nd (ts := [.y,.v,.r]) (by decide)
    extra (plain_triples ok few all)
  simp only [List.length_cons, List.length_nil] at budget
  omega

theorem voiceless (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 57) : ∃ x ∈ decode .kh 12, Single xs x := by
  obtain ⟨glide,hg,mg⟩ := forced ok few
  apply Classical.byContradiction
  intro none
  have vs : Many xs (decode .kh 12) := fun x hx sx => none ⟨x,hx,sx⟩
  have extra := join vs (join (one (jh_repeats ok few)) mg)
  have cert : ∀ glide ∈ [Sound.y,.l],
      (decode .kh 12 ++ ([Sound.jh] ++ [Sound.h,.v,.r,glide])).Nodup ∧
      13 ≤ (decode .kh 12 ++ ([Sound.jh] ++ [Sound.h,.v,.r,glide])).length ∧
      ∀ x ∈ decode .a 4, ([x] ++ (decode .kh 12 ++ ([Sound.jh] ++ [Sound.h,.v,.r,glide]))).Nodup := by decide
  obtain ⟨nd,len,c⟩ := cert glide hg
  obtain ⟨x,hx,ns⟩ := vowel_cost ok few short extra nd len
  have budget := multibudget ok.realizes (c _ hx) (List.nodup_nil (α := Sound))
    (join (one ns) extra) (by simp [Third])
  have h : (decode .kh 12).length = 10 := rfl
  simp only [List.length_append, h, List.length_cons, List.length_nil] at budget
  omega

private theorem three_extra (ok : Represents xs ms) (few : ms.length ≤ 11)
    {sib vl : Sound} (hs : sib ∈ decode .«ś» 13) (hk : vl ∈ decode .kh 12)
    (ss : Single xs sib) (sk : Single xs vl) :
    ∃ t ∈ [[Sound.k,.p,.bh],[.c,.«ṭ»,.t]], Many xs t := by
  by_cases sfirst : xs.idxOf sib < xs.idxOf vl
  · exact ⟨[.c,.«ṭ»,.t], by decide, reverse_ctt ok few hs hk ss sk sfirst⟩
  have ne : xs.idxOf sib ≠ xs.idxOf vl := by
    intro same
    have here := idx_occurs_of_mem (covers_sounds ok.realizes sib)
    rw [same] at here
    have eq : sib = vl := Option.some.inj
      (here.symm.trans (idx_occurs_of_mem (covers_sounds ok.realizes vl)))
    have dis : ∀ z ∈ decode .«ś» 13, z ∉ decode .kh 12 := by decide
    exact dis vl (eq ▸ hs) hk
  have bh := forward_bh ok few hs hk ss sk (by omega)
  rcases stops_repeat ok few with hp|ht
  · exact ⟨[.k,.p,.bh], by decide, join hp (one bh)⟩
  · exact ⟨[.c,.«ṭ»,.t], by decide, ht⟩

/-- If all nine members of yaM repeat, we need fifteen distinct repeated
sounds and an additional copy of h, already sixteen extra positions. -/
theorem middle (ok : Represents xs ms) (few : ms.length ≤ 11)
    (short : xs.length ≤ 57) : ∃ x ∈ decode .y 7, Single xs x := by
  apply Classical.byContradiction
  intro none
  have mm : Many xs (decode .y 7) := fun x hx sx => none ⟨x,hx,sx⟩
  have base := join mm (join (one (h_must_repeat ok.realizes)) (one (jh_repeats ok few)))
  obtain ⟨pair,hp,mp⟩ := two_stops ok few
  have extra := join base mp
  have cert : ∀ pair ∈ [[Sound.k,.p],[.c,.«ṭ»]],
      ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ pair).Nodup ∧
      13 ≤ ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ pair).length ∧
      (decode .«ś» 13 ++ ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ pair)).Nodup ∧
      16 ≤ (decode .«ś» 13 ++ ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ pair)).length := by decide
  obtain ⟨nd,len,sd,slen⟩ := cert _ hp
  obtain ⟨x,hx,nx⟩ := vowel_cost ok few short extra nd len
  obtain ⟨sib,hs,ss⟩ := unique_in ok short _ extra sd slen
  obtain ⟨⟨vow,hv,sv⟩,⟨vd,hj,sj⟩⟩ := outer ok few short
  obtain ⟨vl,hk,sk⟩ := voiceless ok few short
  have high := Derivation.ThirdH.third_h ok few hv hj hk hs sv sj sk ss
  have three : Third xs [.h] := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact high
  obtain ⟨tail,ht,mt⟩ := three_extra ok few hs hk ss sk
  have finish : ∀ x ∈ decode .a 4, ∀ tail ∈ [[Sound.k,.p,.bh],[.c,.«ṭ»,.t]],
      ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ ([x] ++ tail)).Nodup ∧
      15 ≤ ((decode .y 7 ++ ([Sound.h] ++ [Sound.jh])) ++ ([x] ++ tail)).length := by decide
  obtain ⟨nd',len'⟩ := finish x hx tail ht
  have := multibudget ok.realizes nd' (by decide : [Sound.h].Nodup)
    (join base (join (one nx) mt)) three
  simp only [List.length_cons,List.length_nil] at this
  omega

-- coverage: 1.1.71 | dichotomy | At most eleven cuts and 57 sounds still force a single representative in each of four classes and hence one of two orders.
-- connects: Panini.Orientation | Panini.Derivation.ThirdH | dichotomy | A third h rules out the only small budget with no single member of yaM. The four representatives then satisfy the interval order lemma.
theorem dichotomy (ok : Represents xs ms) (few : ms.length ≤ 11) (short : xs.length ≤ 57) :
    ∃ vowel mid voiced vl : Sound, vowel ∈ decode .a 4 ∧ mid ∈ decode .y 7 ∧
      voiced ∈ decode .jh 10 ∧ vl ∈ decode .kh 12 ∧
      Single xs vowel ∧ Single xs mid ∧ Single xs voiced ∧ Single xs vl ∧
        ((xs.idxOf vowel < xs.idxOf mid ∧ xs.idxOf mid < xs.idxOf voiced ∧ xs.idxOf voiced < xs.idxOf vl) ∨
        (xs.idxOf vowel > xs.idxOf mid ∧ xs.idxOf mid > xs.idxOf voiced ∧ xs.idxOf voiced > xs.idxOf vl)) := by
  obtain ⟨⟨vowel,hv,sv⟩,⟨voiced,hj,sj⟩⟩ := outer ok few short
  obtain ⟨vl,hk,sk⟩ := voiceless ok few short
  obtain ⟨mid,hm,sm⟩ := middle ok few short
  exact ⟨vowel,mid,voiced,vl,hv,hm,hj,hk,sv,sm,sj,sk,
    Orientation.order ok.realizes hv hm hj hk sv sm sj sk⟩

end Panini.Exceptional
