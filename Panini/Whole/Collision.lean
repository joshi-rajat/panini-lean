import Panini.Whole.Unknown

/-!
# Exactly when two different ordinary short-a stems can coincide

Treat the spelling interface as an open class. An apparent stem may
have no lexical attestation. The only proper suffix overlap in these
two inventories is aḥ at the end of ebhyaḥ. We prove the converse too.
-/

namespace Panini.Whole.Collision
open Grammar Integration Batch Nouns
open B063 (Case Count)
open Paradigm (Gender)

def inventory : List String := ["aḥ","am","au","e","āḥ","ān","āni","āṇi",
  "ena","eṇa","āya","āt","ād","asya","ābhyām","ayoḥ","aiḥ","ebhyaḥ","ānām","āṇām","eṣu"]

theorem covers (g : Gender) (live : Bool) (c : Case) (n : Count) :
    ∀ a ∈ Paradigm.tails g live c n, a ∈ inventory := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

private theorem overlap : ∀ a ∈ inventory, ∀ b ∈ inventory,
    a.data.isSuffixOf b.data = true → a = b ∨ (a = "aḥ" ∧ b = "ebhyaḥ") := by
  decide +kernel

theorem suffix {a b : String} (ha : a ∈ inventory) (hb : b ∈ inventory)
    (h : a.data <:+ b.data) : a = b ∨ (a = "aḥ" ∧ b = "ebhyaḥ") :=
  overlap a ha b hb (List.isSuffixOf_iff_suffix.mpr h)

theorem endings {x y a b : String} (ha : a ∈ inventory) (hb : b ∈ inventory)
    (h : x ++ a = y ++ b) (ne : x ≠ y) :
    (a = "aḥ" ∧ b = "ebhyaḥ") ∨ (b = "aḥ" ∧ a = "ebhyaḥ") := by
  have e := congrArg String.data h
  simp only [String.data_append] at e
  have diff : a ≠ b := by
    rintro rfl
    exact ne (congrArg String.mk (List.append_cancel_right e))
  have l : a.data <:+ y.data ++ b.data := ⟨x.data,e⟩
  rcases List.suffix_or_suffix_of_suffix l (List.suffix_append _ _) with left|right
  · exact .inl ((suffix ha hb left).resolve_left diff)
  · exact .inr ((suffix hb ha right).resolve_left (Ne.symm diff))

theorem small (g : Gender) (live : Bool) (c : Case) (n : Count) :
    "aḥ" ∈ Paradigm.tails g live c n ↔ g = .masc ∧ c = .nom ∧ n = .sg := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

theorem large (g : Gender) (live : Bool) (c : Case) (n : Count) :
    "ebhyaḥ" ∈ Paradigm.tails g live c n ↔ (c = .dat ∨ c = .abl) ∧ n = .pl := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

/-- The first analysis has the longer lexical prefix. -/
def Pattern (x : String) (g : Gender) (c : Case) (n : Count)
    (y : String) (d : Case) (m : Count) (w : String) :=
  x = y ++ "ebhy" ∧ w = y ++ "ebhyaḥ" ∧ g = .masc ∧ c = .nom ∧ n = .sg ∧
    (d = .dat ∨ d = .abl) ∧ m = .pl

theorem factor (x y : String) :
    x ++ "aḥ" = y ++ "ebhyaḥ" ↔ x = y ++ "ebhy" := by
  have decomp : y ++ "ebhyaḥ" = y ++ "ebhy" ++ "aḥ" := by
    rw [String.append_assoc]
    rfl
  rw [decomp]
  constructor
  · intro h
    have e := congrArg String.data h
    rw [String.data_append, String.data_append (y ++ "ebhy") "aḥ"] at e
    exact congrArg String.mk (List.append_cancel_right e)
  · rintro rfl
    rfl

theorem witness {x y g c n d m w} (h : Pattern x g c n y d m w) (j : Gender) :
    w ∈ Paradigm.forms x g c n ∧ w ∈ Paradigm.forms y j d m := by
  obtain ⟨eq,rfl,hg,hc,hn,hd,hm⟩ := h
  exact ⟨List.mem_map.mpr ⟨"aḥ",(small _ _ _ _).mpr ⟨hg,hc,hn⟩,(factor x y).mpr eq⟩,
    List.mem_map.mpr ⟨"ebhyaḥ",(large _ _ _ _).mpr ⟨hd,hm⟩,rfl⟩⟩

theorem classification {x y : String} (ne : x ≠ y) (g j : Gender) (c d : Case)
    (n m : Count) (w : String) :
    (w ∈ Paradigm.forms x g c n ∧ w ∈ Paradigm.forms y j d m) ↔
    Pattern x g c n y d m w ∨ Pattern y j d m x c n w := by
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨a,ha,ea⟩ := List.mem_map.mp l
    obtain ⟨b,hb,eb⟩ := List.mem_map.mp r
    have e : x ++ a = y ++ b := ea.trans eb.symm
    rcases endings (covers g _ c n a ha) (covers j _ d m b hb) e ne with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨hg,hc,hn⟩ := (small _ _ _ _).mp ha
      exact .inl ⟨(factor _ _).mp e,eb.symm,hg,hc,hn,(large _ _ _ _).mp hb⟩
    · obtain ⟨hj,hd,hm⟩ := (small _ _ _ _).mp hb
      exact .inr ⟨(factor _ _).mp e.symm,ea.symm,hj,hd,hm,(large _ _ _ _).mp ha⟩
  · rintro (h|h)
    · exact witness h j
    · exact (witness h g).symm


theorem inverse_form {stem b : String} (h : Retroflex.base? stem = some b)
    (g : Gender) (c : Case) (n : Count) (w : String) :
    (Entry.ordinary stem g,c,n) ∈ Unknown.identify w ↔ w ∈ Paradigm.forms b g c n := by
  rw [Unknown.identify_iff]
  simp [analyze,Paradigm.analyze,h,Paradigm.mem_search_iff]

theorem distinct_bases {s t x y : String}
    (hs : Retroflex.base? s = some x) (ht : Retroflex.base? t = some y)
    (ne : s ≠ t) : x ≠ y := by
  rintro rfl
  exact ne (congrArg String.mk
    ((Retroflex.accepted_iff.mp hs).1.trans (Retroflex.accepted_iff.mp ht).1.symm))

-- connects: Panini.Whole.Unknown | Panini.Grammar.Paradigm | collision_iff | Across different ordinary short-a stems the sole possible collision in the inverse is the masculine first singular versus fourth or fifth plural, with the specified displacement of the stem boundary.
theorem collision_iff {s t x y : String}
    (hs : Retroflex.base? s = some x) (ht : Retroflex.base? t = some y)
    (ne : s ≠ t) (g j : Gender) (c d : Case) (n m : Count) (w : String) :
    ((Entry.ordinary s g,c,n) ∈ Unknown.identify w ∧
     (Entry.ordinary t j,d,m) ∈ Unknown.identify w) ↔
    Pattern x g c n y d m w ∨ Pattern y j d m x c n w := by
  rw [inverse_form hs,inverse_form ht,classification (distinct_bases hs ht ne)]

/-- With known number the ordinary stem spelling is recoverable even
without gender and case. Homonymous lexical entries remain possible. -/
theorem known_number {s t : String} {g j : Gender} {c d : Case} {n : Count} {w : String}
    (a : (Entry.ordinary s g,c,n) ∈ Unknown.identify w)
    (b : (Entry.ordinary t j,d,n) ∈ Unknown.identify w) : s = t := by
  apply Decidable.byContradiction
  intro ne
  cases hs : Retroflex.base? s with
  | none => simp [Unknown.identify_iff,analyze,Paradigm.analyze,hs] at a
  | some x =>
    cases ht : Retroflex.base? t with
    | none => simp [Unknown.identify_iff,analyze,Paradigm.analyze,ht] at b
    | some y =>
      have p := (collision_iff hs ht ne _ _ _ _ _ _ _).mp ⟨a,b⟩
      rcases p with ⟨_,_,_,_,e,_,f⟩ | ⟨_,_,_,_,e,_,f⟩ <;>
        exact Count.noConfusion (e.symm.trans f)

-- connects: Panini.Whole.Nouns | Panini.Whole.Unknown | known_count | A single known cardinal count forces the same ordinary stem spelling in any pair of complete derivations, even with two different cases, genders or site conventions.
theorem known_count {s t : String} {g j : Gender} {c d : Case} {k : Nat}
    {w : String} {u v : Bool}
    (a : w ∈ (inflect u).outputs ⟨.ordinary s g,c,k⟩)
    (b : w ∈ (inflect v).outputs ⟨.ordinary t j,d,k⟩) : s = t := by
  obtain ⟨n,hn,an⟩ := (Nouns.reverse _ _ _).mp a
  obtain ⟨m,hm,bm⟩ := (Nouns.reverse _ _ _).mp b
  obtain rfl := Construction.number_unique hn hm
  exact known_number ((Unknown.identify_iff _ _ _ _).mpr an) ((Unknown.identify_iff _ _ _ _).mpr bm)

theorem sample :
    Unknown.identify "devebhyaḥ" = [
      (.ordinary "devebhya" .masc,.nom,.sg),
      (.ordinary "deva" .masc,.dat,.pl),(.ordinary "deva" .masc,.abl,.pl),
      (.ordinary "deva" .neuter,.dat,.pl),(.ordinary "deva" .neuter,.abl,.pl)] ∧
    Unknown.identify "rājabhiḥ" = [(.alternating (.anStem .king),.instr,.pl)] ∧
    Unknown.identify "pathaḥ" = [(.ordinary "patha" .masc,.nom,.sg),
      (.alternating (.inStem .road),.acc,.pl),(.alternating (.inStem .road),.abl,.sg),
      (.alternating (.inStem .road),.gen,.sg)] := by decide +kernel

end Panini.Whole.Collision
