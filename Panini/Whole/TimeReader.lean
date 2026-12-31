import Panini.Whole.Reader
import Panini.Whole.TimePhrase

/-!
# What the combined time expression determines

For the three adverbs a single unspaced spelling determines the noun
stem, the count of actions and the grammatical number of periods.
Exactly the dual loses the direct-versus-relational distinction.
-/

namespace Panini.Whole.Repetition
open Batch
open B063 (Count)
open Derivation.KrtCases (Numeral)

structure Key where
  relation : Bool
  periods : Count
  times : Numeral
  deriving DecidableEq

def keys := [false,true].flatMap fun r =>
  [Count.sg,.du,.pl].flatMap fun n =>
    [Numeral.two,.three,.five].map (Key.mk r n)

def reader : Reader Key where
  keys := keys
  covered := by
    rintro ⟨r,n,m⟩
    cases r <;> cases n <;> cases m <;> decide
  table live key := account live key.relation key.periods key.times

def Compatible (u v : Key) :=
  u.periods = v.periods ∧ u.times = v.times ∧ (u.relation = v.relation ∨ u.periods = .du)

instance (u v : Key) : Decidable (Compatible u v) := by unfold Compatible; infer_instance

theorem symmetric (u v : Key) (h : Compatible u v) : Compatible v u :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.imp Eq.symm (fun e => h.1.symm.trans e)⟩

set_option maxHeartbeats 1100000 in
theorem separated : reader.Separated Compatible := by
  unfold Reader.Separated
  decide +kernel

theorem same (u v : Key) (h : Compatible u v) (b : String) :
    reader.writes b u = reader.writes b v := by
  rcases u with ⟨r,n,m⟩
  rcases v with ⟨l,j,f⟩
  change n = j ∧ m = f ∧ (r = l ∨ n = .du) at h
  rcases h with ⟨rfl,rfl,rfl|rfl⟩
  · rfl
  · cases r <;> cases l <;> cases m <;> rfl

theorem recover {s t w : String} {u v : Key} (h : (s,u) ∈ reader.parse w) :
    (t,v) ∈ reader.parse w ↔ s = t ∧ Compatible u v := by
  rw [Reader.parse_iff] at h ⊢
  constructor
  · exact reader.separate symmetric separated h
  · rintro ⟨rfl,m⟩
    obtain ⟨b,hb,p⟩ := h
    exact ⟨b,hb,by rwa [← same u v m]⟩

-- connects: Panini.Whole.TimePhrase | Panini.Whole.Reader | roundtrip | Test a recovered interpretation against the original time locus and the counted events.
theorem roundtrip (s broad rel : Bool) (q : Phrase) (w : String) :
    w ∈ generate s broad rel q ↔ Ready q ∧
      ∃ n, Nominal.Numbered q.periods n ∧
        (q.stem,⟨rel,n,q.numeral⟩) ∈ reader.parse w := by
  rw [phrase_iff]
  simp only [Reader.parse_iff,Reader.Analysis]
  exact and_congr_right' ⟨fun ⟨b,n,h,p,m⟩ => ⟨n,p,b,h,m⟩,
    fun ⟨n,p,b,h,m⟩ => ⟨b,n,h,p,m⟩⟩

theorem determines {s t broad broad' rel rel' : Bool} {q q' : Phrase} {w : String}
    (a : w ∈ generate s broad rel q) (b : w ∈ generate t broad' rel' q') :
    q.stem = q'.stem ∧ q.numeral = q'.numeral ∧
      q.events.length = q'.events.length ∧
      (∃ n, Nominal.Numbered q.periods n ∧ Nominal.Numbered q'.periods n) ∧
      (rel = rel' ∨ q.periods = 2 ∧ q'.periods = 2) := by
  obtain ⟨p,n,hn,ha⟩ := (roundtrip ..).mp a
  obtain ⟨f,m,hm,hb⟩ := (roundtrip ..).mp b
  obtain ⟨x,y,l,k⟩ := (recover ha).mp hb
  change n = m at y
  change rel = rel' ∨ n = .du at k
  change q.numeral = q'.numeral at l
  subst m
  refine ⟨x,l,p.1.2.2.2.2.1.trans ((congrArg Numeral.value l).trans f.1.2.2.2.2.1.symm),
    ⟨n,hn,hm⟩,?_⟩
  rcases k with a|rfl
  · exact .inl a
  · exact .inr ⟨hn,hm⟩

theorem both_iff {s broad rel : Bool} {q : Phrase} {w : String}
    (a : w ∈ generate s broad rel q) (t broad' : Bool) :
    w ∈ generate t broad' (!rel) q ↔ q.periods = 2 := by
  constructor
  · intro b
    rcases (determines a b).2.2.2.2 with h|h
    · cases rel <;> contradiction
    · exact h.1
  · intro h
    obtain ⟨r,n,e,k⟩ := (roundtrip ..).mp a
    obtain rfl := Construction.number_unique e (show Nominal.Numbered q.periods .du from h)
    exact (roundtrip ..).mpr ⟨r,.du,h,(recover k).mpr ⟨rfl,rfl,rfl,.inr rfl⟩⟩


def swap (u : Key) := {u with relation := !u.relation}

theorem limit {s w : String} {u : Key} (h : (s,u) ∈ reader.parse w) :
    (reader.parse w).length = if u.periods = .du then 2 else 1 := by
  split
  · rename_i a
    have cover : reader.parse w ⊆ [(s,u),(s,swap u)] := by
      rintro ⟨t,v⟩ m
      obtain ⟨rfl,b,d,_⟩ := (recover h).mp m
      rcases u with ⟨r,n,j⟩
      rcases v with ⟨l,f,k⟩
      change n = f at b
      change j = k at d
      subst f k
      cases r <;> cases l <;> simp [swap]
    have lower : [(s,u),(s,swap u)] ⊆ reader.parse w := by
      intro y m
      simp at m
      rcases m with rfl|rfl
      · exact h
      · exact (recover h).mpr ⟨rfl,rfl,rfl,.inr a⟩
    have d : [(s,u),(s,swap u)].Nodup := by
      rcases u with ⟨r,n,j⟩
      cases r <;> simp [swap]
    exact Nat.le_antisymm (Capacity.bound_by_cover (reader.distinct w) _ cover)
      (Capacity.bound_by_cover d _ lower)
  · rename_i a
    have only : reader.parse w = [(s,u)] := by
      refine UniqueRow.singleton (reader.distinct w) ?_
      rintro ⟨t,v⟩
      rw [recover h]
      rcases u with ⟨r,n,j⟩
      rcases v with ⟨l,f,k⟩
      change n ≠ .du at a
      simp [Compatible,a,eq_comm,and_assoc,and_left_comm,and_comm]
    rw [only]
    rfl

theorem size : reader.index.length = 29 ∧ (reader.index.map Prod.snd).eraseDups.length = 25 :=
  by decide +kernel

end Panini.Whole.Repetition
