import Panini.Whole.DeclEcho

/-!
# Varying the first character of the repeated-e test

The first nominal supplies its own initial character, so its base must
be nonempty and its spelling uses the alphabet of Integration.Retroflex.
Even ṃ qualifies here. Compare the first row of the chart with DeclEcho
at every cut. The suffix rows are shared, including the stricter phone
test on medial bases. The strings remain synthetic scanner tests.
-/

namespace Panini.Whole.DeclRepeat

open Batch Grammar
open B063 (Count)
open DeclChunk (Tag)
open Integration.Retroflex (alphabet)

/-- Every successful nonempty input begins with a character of the
first nominal's base. -/
theorem initial {m : Count} {c : Char} {cs : List Char} {zs : List Tag}
    (h : zs ∈ DeclListen.blocks m true (String.mk (c :: cs))) : c ∈ alphabet := by
  cases zs with
  | nil => exact (List.cons_ne_nil _ _ (congrArg String.data ((DeclListen.empty ..).mp h))).elim
  | cons z zs =>
    obtain ⟨w,t,e,g,_⟩ := (DeclListen.cons ..).mp h
    obtain ⟨s,⟨⟨_,b,_⟩,_⟩,rfl⟩ := (DeclChunk.exact _ _ _ _ 0).mp g
    change Nominal.BaseOf (z.body ++ "a") z.body at b
    apply b.2.2
    have eq := congrArg String.data e
    simp only [String.data_append] at eq
    cases p : z.body.data with
    | nil => exact (b.2.1 p).elim
    | cons d ds =>
      rw [p] at eq
      exact List.mem_cons.mpr (.inl (List.cons.inj eq).1)

private theorem one (m : Count) (c : Char) :
    DeclChunk.read m true (String.mk [c]) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z h
  obtain ⟨_,⟨⟨_,b,_⟩,_⟩,_⟩ := (DeclChunk.exact _ _ _ _ 0).mp h
  have a : 0 < z.body.data.length := List.length_pos_iff.mpr b.2.1
  obtain ⟨k,hk,e⟩ := DeclChunk.width h
  have p : 0 < k := (by decide : ∀ j ∈ DeclParse.widths, 0 < j) k hk
  change 1 = z.body.data.length + k at e
  omega

theorem pair (m : Count) {b : String} (hb : Nominal.BaseOf (b ++ "a") b) :
    (DeclChunk.read m true (b ++ "e")).length = 2 := by
  have both (g : Paradigm.Gender) :
      ⟨b,g,.locus,.sg⟩ ∈ DeclChunk.read m true (b ++ "e") := by
    apply (DeclChunk.exact _ _ _ _ 0).mpr
    exact ⟨"e",⟨⟨(DeclChunk.coherent ..).mpr (by simp),hb,.sg,DeclChunk.number .sg,
      List.mem_cons_self⟩,by simp⟩,rfl⟩
  refine DeclEcho.two (DeclChunk.nodup ..) (a := ⟨b,.masc,.locus,.sg⟩)
    (b := ⟨b,.neuter,.locus,.sg⟩) (by simp) ?_
  rintro ⟨s,g,r,n⟩
  constructor
  · intro h
    obtain ⟨hs,hr,hn⟩ := DeclEcho.locative h
    simp only at hs hr hn
    subst_vars
    cases g <;> simp
  · rintro (h|h) <;> rw [h] <;> exact both _

private theorem width (m : Count) (c : Char) (hc : c ∈ alphabet) (i : Nat) :
    (DeclChunk.read m true (String.mk (c :: List.replicate i 'e'))).length =
      if i = 0 then 0 else 2 := by
  cases i with
  | zero => simp [one]
  | succ i =>
    rw [List.replicate_succ',if_neg (Nat.succ_ne_zero _)]
    rw [show String.mk (c :: (List.replicate i 'e' ++ ['e'])) =
      String.mk (c :: List.replicate i 'e') ++ "e" by rfl]
    exact pair m (b := String.mk (c :: List.replicate i 'e')) (DeclEcho.base_ok c hc i)

theorem length (m : Count) (c : Char) (hc : c ∈ alphabet) (n : Nat) :
    (DeclListen.blocks m true (String.mk (c :: List.replicate (n+1) 'e'))).length =
      2 * 3 ^ n := by
  rw [← DeclEcho.blocks m n]
  let cs := List.replicate (n+1) 'e'
  change (DeclChart.read (DeclChunk.read m) true (c :: cs)).length =
    (DeclChart.read (DeclChunk.read m) true ('t' :: cs)).length
  rw [DeclEcho.sum,DeclEcho.sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [DeclEcho.cut,cs,List.take_replicate,width m c hc,width m 't' (by decide)]

theorem count (m : Count) (c : Char) (n : Nat) :
    (DeclListen.blocks m true (String.mk (c :: List.replicate (n+1) 'e'))).length =
      if c ∈ alphabet then 2 * 3 ^ n else 0 := by
  split
  · rename_i hc
    exact length m c hc n
  · rename_i hc
    exact List.length_eq_zero_iff.mpr
      (List.eq_nil_iff_forall_not_mem.mpr fun _ h => hc (initial h))

example :
    (DeclListen.blocks .du true "ṃeee").length = 18 ∧
    (DeclListen.blocks .pl true "eeee").length = 18 ∧
    DeclListen.blocks .sg true "?eee" = [] := by decide +kernel

end Panini.Whole.DeclRepeat
