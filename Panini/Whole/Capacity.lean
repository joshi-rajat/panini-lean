import Panini.Whole.Collision

/-!
# Bounding ambiguity with no dictionary filter

For an ordinary form, any matching ending determines a set of at
most six possible cuts and grammatical readings. Group aḥ and ebhyaḥ
together because of their proper overlap. Every word involving one
of the six further entries belongs to a finite, separately checked set.
-/

namespace Panini.Whole.Capacity
open Batch Grammar Integration Nouns Unknown
open B063 (Case Count)
open Paradigm (Cell Gender)

def key (s : String) : String := if s = "ebhyaḥ" then "aḥ" else s

abbrev Code := Nat × Gender × Cell

def both (k : Nat) (c : Case) (n : Count) : List Code :=
  [(k,.masc,c,n),(k,.neuter,c,n)]

def codes : String → List Code
  | "aḥ" => [(2,.masc,.nom,.sg)] ++ both 6 .dat .pl ++ both 6 .abl .pl
  | "am" => [(2,.neuter,.nom,.sg)] ++ both 2 .acc .sg
  | "au" => [(2,.masc,.nom,.du),(2,.masc,.acc,.du)]
  | "e" => [(1,.neuter,.nom,.du),(1,.neuter,.acc,.du)] ++ both 1 .loc .sg
  | "āḥ" => [(2,.masc,.nom,.pl)]
  | "ān" => [(2,.masc,.acc,.pl)]
  | "āni" | "āṇi" => [(3,.neuter,.nom,.pl),(3,.neuter,.acc,.pl)]
  | "ena" | "eṇa" => both 3 .instr .sg
  | "āya" => both 3 .dat .sg
  | "āt" | "ād" => both 2 .abl .sg
  | "asya" => both 4 .gen .sg
  | "ābhyām" => both 6 .instr .du ++ both 6 .dat .du ++ both 6 .abl .du
  | "ayoḥ" => both 4 .gen .du ++ both 4 .loc .du
  | "aiḥ" => both 3 .instr .pl
  | "ānām" | "āṇām" => both 4 .gen .pl
  | "eṣu" => both 3 .loc .pl
  | _ => []

theorem covers (g : Gender) (live : Bool) (c : Case) (n : Count) :
    ∀ t ∈ Paradigm.tails g live c n, (t.data.length,g,c,n) ∈ codes (key t) := by
  cases g <;> cases live <;> cases c <;> cases n <;> decide +kernel

theorem limit : ∀ t ∈ Collision.inventory, (codes (key t)).length ≤ 6 ∧
    ((codes (key t)).length = 6 → t = "ābhyām") := by decide +kernel

def Fits (w a : String) := a ∈ Collision.inventory ∧ a.data <:+ w.data

theorem same {w a b : String} (ha : Fits w a) (hb : Fits w b) : key a = key b := by
  rcases List.suffix_or_suffix_of_suffix ha.2 hb.2 with h|h
  · rcases Collision.suffix ha.1 hb.1 h with e|⟨e,f⟩
    · rw [e]
    · rw [e,f]; rfl
  · rcases Collision.suffix hb.1 ha.1 h with e|⟨e,f⟩
    · rw [e]
    · rw [e,f]; rfl

def read (w : String) (k : Code) : Reading :=
  (.ordinary (restore w k.1) k.2.1,k.2.2)

theorem represent {s g c n w} (h : (Entry.ordinary s g,c,n) ∈ identify w) :
    ∃ a, Fits w a ∧ (Entry.ordinary s g,c,n) ∈ (codes (key a)).map (read w) := by
  cases hs : Retroflex.base? s with
  | none => simp [identify_iff,analyze,Paradigm.analyze,hs] at h
  | some b =>
    rw [Collision.inverse_form hs] at h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    refine ⟨a,⟨Collision.covers g _ c n _ ha,?_⟩,List.mem_map.mpr
      ⟨_,covers g _ c n _ ha,?_⟩⟩
    · exact ⟨b.data,(String.data_append _ _).symm⟩
    · simp [read,restores hs]

theorem bound_by_cover {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (u : List α) (h : l ⊆ u) : l.length ≤ u.length := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have mem := h List.mem_cons_self
    have le : l ⊆ u.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (h (List.mem_cons_of_mem _ hb))
    have k := ih hl _ le
    rw [List.length_erase_of_mem mem] at k
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega


theorem open_bound (w : String)
    (none : ∀ r c n, (Entry.alternating r,c,n) ∉ identify w) :
    (identify w).length ≤ 6 ∧
    ((identify w).length = 6 → ∃ s b, Retroflex.base? s = some b ∧ w = b ++ "ābhyām") := by
  by_cases hl : identify w = []
  · simp [hl]
  obtain ⟨⟨e,c,n⟩,hw⟩ := List.exists_mem_of_ne_nil _ hl
  cases e with
  | alternating r => exact (none r c n hw).elim
  | ordinary s g =>
    obtain ⟨a,ha,_⟩ := represent hw
    have subset : identify w ⊆ (codes (key a)).map (read w) := by
      rintro ⟨e,d,m⟩ h
      cases e with
      | alternating r => exact (none r d m h).elim
      | ordinary t j =>
        obtain ⟨b,hb,k⟩ := represent h
        rw [same ha hb]
        exact k
    have le := bound_by_cover (l := identify w) (nodup _) _ subset
    rw [List.length_map] at le
    obtain ⟨cap,only⟩ := limit _ ha.1
    refine ⟨Nat.le_trans le cap,?_⟩
    intro full
    have eq := only (by omega)
    cases hs : Retroflex.base? s with
    | none => simp [identify_iff,analyze,Paradigm.analyze,hs] at hw
    | some b =>
      rw [Collision.inverse_form hs] at hw
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
      have hfit : Fits (b ++ t) t :=
        ⟨Collision.covers _ _ _ _ _ ht,⟨b.data,(String.data_append _ _).symm⟩⟩
      have ke := same hfit ha
      have eq' := (limit t hfit.1).2 (by rw [ke]; omega)
      exact ⟨s,b,hs,by rw [eq']⟩

def obliques (s : String) : List Reading :=
  [.masc,.neuter].flatMap fun (g : Gender) =>
    [(.ordinary s g,.instr,.du),(.ordinary s g,.dat,.du),(.ordinary s g,.abl,.du)]

theorem six_obliques {s b : String} (h : Retroflex.base? s = some b) :
    6 ≤ (identify (b ++ "ābhyām")).length := by
  have subset : obliques s ⊆ identify (b ++ "ābhyām") := by
    intro r hr
    simp only [obliques,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hr
    obtain ⟨g,_,rfl|rfl|rfl⟩ := hr
    all_goals
      rw [Collision.inverse_form h]
      simp only [Paradigm.forms,Paradigm.tails,Paradigm.endings,Nominal.table_agrees]
      cases g <;> cases (Retroflex.nasalAfter b == 'R') <;> exact List.mem_cons_self
  have nd : (obliques s).Nodup := by simp [obliques]
  exact bound_by_cover nd _ subset
end Panini.Whole.Capacity
