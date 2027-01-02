import Panini.Whole.DeclCode

/-!
# Recovering an unknown short-a base before atra or adhunā

Work with the comparison table of DeclCode and exact IAST spelling.
The two cues have different final vowels. After cancelling the cue,
the only proper suffix inclusion is o at the end of ebhyo. The cut
can therefore move by ebhy, changing a dative or ablative plural to
a masculine nominative singular. Compare Collision for aḥ and ebhyaḥ
at pause.

For a fixed cut we give the remaining gender and case classes separately
in each number. In both kinds of ambiguity one common spelling implies
that the complete lists agree. These are statements about the table for
arbitrary strings. The stem check on the example concerns spelling alone.
-/

namespace Panini.Whole.DeclAmbiguity
open Batch Grammar
open B063 (Case Count)
open Paradigm (Gender)
open DrinkGrade (Cue tail)
open DeclCode (core forms form_iff)

/-- A shared direct ending is represented by a nominative when it
distinguishes gender. The singular ama shared across genders uses
the accusative. Oblique cases never distinguish gender here. -/
inductive Group where
  | nom (g : Gender)
  | acc
  | oblique (c : Case)
  deriving DecidableEq

def group (g : Gender) : Case → Count → Group
  | .nom,.sg => if g = .masc then .nom .masc else .acc
  | .acc,.sg => .acc
  | .nom,.du | .acc,.du | .nom,.pl => .nom g
  | .acc,.pl => if g = .neuter then .nom .neuter else .acc
  | .dat,.du | .abl,.du => .oblique .instr
  | .loc,.du => .oblique .gen
  | .abl,.pl => .oblique .dat
  | c,_ => .oblique c

private def representative : Group → Gender × Case
  | .nom g => (g,.nom)
  | .acc => (.masc,.acc)
  | .oblique c => (.masc,c)

private theorem reduce (live : Bool) (g : Gender) (c : Case) (n : Count) :
    core live g c n =
      core live (representative (group g c n)).1 (representative (group g c n)).2 n := by
  cases g <;> cases c <;> cases n <;> rfl

/-- Include both values of the retroflexion scan. Only the spelling,
number and group are needed to test proper suffix inclusion. -/
private def inventory : List (String × Count × Group) :=
  [("o",.sg,.nom .masc),("ama",.sg,.acc),
   ("enā",.sg,.oblique .instr),("eṇā",.sg,.oblique .instr),("āyā",.sg,.oblique .dat),
   ("āda",.sg,.oblique .abl),("asyā",.sg,.oblique .gen),("e",.sg,.oblique .loc),
   ("āva",.du,.nom .masc),("ea",.du,.nom .neuter),
   ("ābhyāma",.du,.oblique .instr),("ayora",.du,.oblique .gen),
   ("āya",.pl,.nom .masc),("āa",.pl,.nom .masc),("āna",.pl,.acc),
   ("ānya",.pl,.nom .neuter),("ānia",.pl,.nom .neuter),
   ("āṇya",.pl,.nom .neuter),("āṇia",.pl,.nom .neuter),
   ("aira",.pl,.oblique .instr),("ebhyo",.pl,.oblique .dat),
   ("ānāma",.pl,.oblique .gen),("āṇāma",.pl,.oblique .gen),
   ("eṣva",.pl,.oblique .loc),("eṣua",.pl,.oblique .loc)]

private theorem covers (live : Bool) (g : Gender) (c : Case) (n : Count) :
    ∀ s ∈ core live g c n, (s,n,group g c n) ∈ inventory := by
  cases live <;> cases g <;> cases c <;> cases n <;> decide +kernel

private theorem suffixes :
    ∀ x ∈ inventory, ∀ y ∈ inventory, x.1.data.isSuffixOf y.1.data = true →
      x = y ∨ (x.1 = "o" ∧ y.1 = "ebhyo") := by
  decide +kernel

theorem short (live : Bool) (g : Gender) (c : Case) (n : Count) :
    "o" ∈ core live g c n ↔ g = .masc ∧ c = .nom ∧ n = .sg := by
  cases live <;> cases g <;> cases c <;> cases n <;> decide

theorem long (live : Bool) (g : Gender) (c : Case) (n : Count) :
    "ebhyo" ∈ core live g c n ↔ (c = .dat ∨ c = .abl) ∧ n = .pl := by
  cases live <;> cases g <;> cases c <;> cases n <;> decide

private theorem cancel {x y s : String} (h : x ++ s = y ++ s) : x = y := by
  have e := congrArg String.data h
  simp only [String.data_append] at e
  exact String.ext (List.append_cancel_right e)

theorem cue {x y : String} {q q' : Cue} (h : x ++ tail q = y ++ tail q') :
    q = q' ∧ x = y := by
  have e := congrArg (fun w : String => w.data.getLast?) h
  simp only [String.data_append,List.getLast?_append] at e
  have k : q = q' := by
    cases q <;> cases q'
    · rfl
    · exact ((by decide : some 'a' ≠ some 'ā') e).elim
    · exact ((by decide : some 'ā' ≠ some 'a') e).elim
    · rfl
  subst q'
  exact ⟨rfl,cancel h⟩

theorem factor (b b' : String) :
    b ++ "ebhyo" = b' ++ "o" ↔ b ++ "ebhy" = b' := by
  have e : b ++ "ebhy" ++ "o" = b ++ "ebhyo" := by rw [String.append_assoc]; rfl
  rw [← e]
  exact ⟨cancel,fun h => by rw [h]⟩

/-- The first argument is the shorter lexical base. Its gender is free. -/
def Shift (b : String) (c : Case) (n : Count)
    (b' : String) (g' : Gender) (c' : Case) (n' : Count) :=
  b ++ "ebhy" = b' ∧ (c = .dat ∨ c = .abl) ∧ n = .pl ∧
    g' = .masc ∧ c' = .nom ∧ n' = .sg

def Match (b : String) (g : Gender) (c : Case) (n : Count)
    (b' : String) (g' : Gender) (c' : Case) (n' : Count) :=
  (b = b' ∧ n = n' ∧ group g c n = group g' c' n') ∨
    Shift b c n b' g' c' n' ∨ Shift b' c' n' b g c n

variable {b b' w : String} {g g' : Gender} {c c' : Case} {n n' : Count} {q q' : Cue}

instance : Decidable (Shift b c n b' g' c' n') := by unfold Shift; infer_instance

instance : Decidable (Match b g c n b' g' c' n') := by unfold Match; infer_instance

private theorem align {s t : String}
    (hs : s ∈ core (Nominal.scan b) g c n) (ht : t ∈ core (Nominal.scan b') g' c' n')
    (e : b ++ s = b' ++ t) (sub : s.data <:+ t.data) :
    (b = b' ∧ n = n' ∧ group g c n = group g' c' n') ∨
    Shift b' c' n' b g c n := by
  have h := suffixes _ (covers _ _ _ _ s hs) _ (covers _ _ _ _ t ht)
    (List.isSuffixOf_iff_suffix.mpr sub)
  rcases h with eq|⟨hs',ht'⟩
  · obtain ⟨rfl,k⟩ := Prod.mk.inj eq
    exact .inl ⟨cancel e,Prod.mk.inj k⟩
  · change s = "o" at hs'
    change t = "ebhyo" at ht'
    subst s t
    obtain ⟨cases',count⟩ := (long ..).mp ht
    exact .inr ⟨(factor ..).mp e.symm,cases',count,(short ..).mp hs⟩

theorem classify (h : w ∈ forms b g c n q) (k : w ∈ forms b' g' c' n' q') :
    q = q' ∧ Match b g c n b' g' c' n' := by
  obtain ⟨s,hs,p⟩ := (form_iff ..).mp h
  obtain ⟨t,ht,r⟩ := (form_iff ..).mp k
  obtain ⟨hq,e⟩ := cue (p.trans r.symm)
  refine ⟨hq,?_⟩
  have x := congrArg String.data e
  simp only [String.data_append] at x
  have i : s.data <:+ b'.data ++ t.data := ⟨b.data,x⟩
  rcases List.suffix_or_suffix_of_suffix i (List.suffix_append _ _) with l|l
  · exact (align hs ht e l).imp id Or.inr
  · rcases align ht hs e.symm l with ⟨a,d,f⟩|j
    · exact .inl ⟨a.symm,d.symm,f.symm⟩
    · exact .inr (.inl j)

theorem shift_forms (h : Shift b c n b' g' c' n') (g : Gender) (q : Cue) :
    forms b g c n q = [b ++ "ebhyo" ++ tail q] ∧
    forms b' g' c' n' q = [b ++ "ebhyo" ++ tail q] := by
  obtain ⟨e,d,rfl,rfl,rfl,rfl⟩ := h
  constructor
  · rcases d with rfl|rfl <;> rfl
  · rw [(factor ..).mpr e]
    rfl

theorem equal (h : Match b g c n b' g' c' n') (q : Cue) :
    forms b g c n q = forms b' g' c' n' q := by
  rcases h with ⟨rfl,rfl,k⟩|a|a
  · rw [forms,forms,reduce _ g c n,reduce _ g' c' n,k]
  · obtain ⟨p,r⟩ := shift_forms a g q
    exact p.trans r.symm
  · obtain ⟨p,r⟩ := shift_forms a g' q
    exact r.trans p.symm

theorem alternative_iff (h : w ∈ forms b g c n q)
    (b' : String) (g' : Gender) (c' : Case) (n' : Count) (q' : Cue) :
    w ∈ forms b' g' c' n' q' ↔ q = q' ∧ Match b g c n b' g' c' n' := by
  constructor
  · exact classify h
  · rintro ⟨rfl,k⟩
    exact (equal k q) ▸ h

theorem overlap_iff (b : String) (g : Gender) (c : Case) (n : Count) (q : Cue)
    (b' : String) (g' : Gender) (c' : Case) (n' : Count) (q' : Cue) :
    (∃ w, w ∈ forms b g c n q ∧ w ∈ forms b' g' c' n' q') ↔
    q = q' ∧ Match b g c n b' g' c' n' := by
  constructor
  · rintro ⟨_,h,k⟩
    exact classify h k
  · rintro ⟨rfl,h⟩
    obtain ⟨w,p⟩ := List.length_pos_iff_exists_mem.mp (DeclCode.sizes b g c n q).2.1
    exact ⟨w,p,(equal h q) ▸ p⟩

theorem forms_eq_iff (b : String) (g : Gender) (c : Case) (n : Count) (q : Cue)
    (b' : String) (g' : Gender) (c' : Case) (n' : Count) (q' : Cue) :
    forms b g c n q = forms b' g' c' n' q' ↔
    q = q' ∧ Match b g c n b' g' c' n' := by
  constructor
  · intro h
    obtain ⟨w,p⟩ := List.length_pos_iff_exists_mem.mp (DeclCode.sizes b g c n q).2.1
    exact classify p (h ▸ p)
  · rintro ⟨rfl,h⟩
    exact equal h q

/-- On changing the base or number, even the shared spelling is forced. -/
theorem different (ne : b ≠ b' ∨ n ≠ n') :
    (w ∈ forms b g c n q ∧ w ∈ forms b' g' c' n' q') ↔ q = q' ∧
      ((Shift b c n b' g' c' n' ∧ w = b ++ "ebhyo" ++ tail q) ∨
       (Shift b' c' n' b g c n ∧ w = b' ++ "ebhyo" ++ tail q)) := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨rfl,m⟩ := classify h k
    refine ⟨rfl,?_⟩
    rcases m with ⟨eq,x,_⟩|a|a
    · exact (ne.elim (fun t => t eq) (fun t => t x)).elim
    · rw [(shift_forms a g q).1,List.mem_singleton] at h
      exact .inl ⟨a,h⟩
    · rw [(shift_forms a g' q).1,List.mem_singleton] at k
      exact .inr ⟨a,k⟩
  · rintro ⟨rfl,⟨a,rfl⟩|⟨a,rfl⟩⟩
    · obtain ⟨x,y⟩ := shift_forms a g q
      simp [x,y]
    · obtain ⟨x,y⟩ := shift_forms a g' q
      simp [x,y]

theorem longer (b : String) : b ≠ b ++ "ebhy" := by
  intro h
  have k := congrArg (fun t : String => t.data.length) h
  simp only [String.data_append,List.length_append] at k
  change b.data.length = b.data.length + 4 at k
  omega

theorem base_iff_count (h : w ∈ forms b g c n q) (k : w ∈ forms b' g' c' n' q') :
    b = b' ↔ n = n' := by
  rcases (classify h k).2 with ⟨p,t,_⟩|⟨rfl,_,rfl,_,_,rfl⟩|⟨rfl,_,rfl,_,_,rfl⟩
  · exact iff_of_true p t
  · exact iff_of_false (longer _) (by decide)
  · exact iff_of_false (Ne.symm (longer _)) (by decide)

/-- The spelling restriction for short-a stems cannot by itself
exclude the second analysis. -/
theorem extend (h : Nominal.BaseOf (b ++ "a") b) :
    Nominal.BaseOf (b ++ "ebhy" ++ "a") (b ++ "ebhy") := by
  refine ⟨rfl,?_,?_⟩
  · rw [String.data_append]
    exact List.append_ne_nil_of_left_ne_nil h.2.1 _
  · have ok : ∀ x ∈ "ebhy".data, x ∈ Integration.Retroflex.alphabet := by decide
    intro x p
    rw [String.data_append,List.mem_append] at p
    exact p.elim (h.2.2 x) (ok x)

theorem collision (h : Nominal.BaseOf (b ++ "a") b) (g : Gender) (q : Cue)
    (d : c = .dat ∨ c = .abl) :
    Nominal.BaseOf (b ++ "ebhy" ++ "a") (b ++ "ebhy") ∧ b ≠ b ++ "ebhy" ∧
    forms b g c .pl q = [b ++ "ebhyo" ++ tail q] ∧
    forms (b ++ "ebhy") .masc .nom .sg q = [b ++ "ebhyo" ++ tail q] :=
  ⟨extend h,longer _,shift_forms ⟨rfl,d,rfl,rfl,rfl,rfl⟩ g q⟩

/-- The second stem devebhya is a synthetic spelling control. -/
theorem example_collision :
    Nominal.BaseOf "deva" "dev" ∧ Nominal.BaseOf "devebhya" "devebhy" ∧
    forms "dev" .masc .dat .pl .place = ["devebhyotra"] ∧
    forms "devebhy" .masc .nom .sg .place = ["devebhyotra"] ∧
    forms "dev" .masc .abl .pl .time = ["devebhyodhunā"] ∧
    forms "devebhy" .masc .nom .sg .time = ["devebhyodhunā"] := by
  have h : Nominal.BaseOf "deva" "dev" := (Nominal.parse_iff ..).mp (by decide)
  obtain ⟨v,_,a,b⟩ := collision (b := "dev") (c := .dat) h .masc .place (.inl rfl)
  obtain ⟨_,_,x,y⟩ := collision (b := "dev") (c := .abl) h .masc .time (.inr rfl)
  exact ⟨h,v,a,b,x,y⟩

end Panini.Whole.DeclAmbiguity
