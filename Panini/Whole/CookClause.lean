import Panini.Whole.CookBoundary
import Panini.Whole.EndToEnd

/-!
# From a directed cooking event to the joined four-word utterance

All three counts are unbounded. A zero count, a missing participant,
an unsupported instigation or a wrong expression record cannot yield
a result. Every number and series admitted by this reading has a
complete continuation. The three pre-pause histories can also be
checked directly, without searching the lists of nominal derivations.
-/

namespace Panini.Whole.Cooking
open Batch Grammar Integration Nominal
open B063 (Count)
open Frame (Limb spells Proper proper_iff nouns)

structure Input where
  a : Event
  movers : Nat
  cooks : Nat
  foods : Nat

def Valid (x : Input) := Domain x.a ∧ 0 < x.movers ∧ 0 < x.cooks ∧ 0 < x.foods

def Reads (x : Input) (r : Reading) :=
  Domain x.a ∧ Numbered x.movers r.i ∧ Numbered x.cooks r.j ∧ Numbered x.foods r.k ∧
    Permits x.a r.p

def readings (x : Input) : List Reading :=
  if admit x.a then
    (NumberCase.number? x.movers).toList.flatMap fun i =>
    (NumberCase.number? x.cooks).toList.flatMap fun j =>
    (NumberCase.number? x.foods).toList.flatMap fun k =>
    (series x.a (Frame.column i)).map fun p => ⟨i,j,k,p⟩
  else []

theorem read_iff (x : Input) (r : Reading) : r ∈ readings x ↔ Reads x r := by
  rcases r with ⟨i,j,k,p⟩
  unfold readings
  split <;> rename_i h <;> simp [Reads,← admitted,h,← column,Option.mem_def,series_iff]
  constructor
  · rintro ⟨_,a,_,b,_,c,_,d,rfl,rfl,rfl,rfl⟩
    exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨i,a,j,b,k,c,p,d,rfl,rfl,rfl,rfl⟩

private theorem has_number (k : Nat) : 0 < k ↔ ∃ n, Numbered k n := by
  simp only [← column]
  have h := (NumberCase.count_iff k).1
  cases e : NumberCase.number? k <;> simp [e] at h ⊢ <;> omega

theorem has_reading (x : Input) : Valid x ↔ ∃ r, Reads x r := by
  simp only [Valid,has_number]
  constructor
  · rintro ⟨d,⟨i,h⟩,⟨j,k⟩,⟨l,m⟩⟩
    by_cases f : Benefits x.a
    · exact ⟨⟨i,j,l,.atmane⟩,d,h,k,m,f⟩
    · exact ⟨⟨i,j,l,.parasmai⟩,d,h,k,m,.inl f⟩
  · rintro ⟨r,d,h,k,m,_⟩
    exact ⟨d,⟨r.i,h⟩,⟨r.j,k⟩,⟨r.k,m⟩⟩

structure History where
  reading : Reading
  first : Limb
  second : Limb
  third : Limb
  finite : String

def runFor (s : Bool) (x : Input) (r : Reading) :=
  ((nouns s).run (causer x.a x.movers)).flatMap fun u =>
  ((nouns s).run (worker x.a x.cooks)).flatMap fun v =>
  ((nouns s).run (foodItem x.a x.foods)).flatMap fun z =>
  (verb r.p r.i).flatMap fun t =>
  (join (spells u) (spells v) (spells z) t).map fun w => (History.mk r u v z t,w)

def run (s : Bool) (x : Input) := (readings x).flatMap (runFor s x)

def Legal (x : Input) (h : History) (w : String) :=
  Reads x h.reading ∧ Proper (causer x.a x.movers) h.first ∧
  Proper (worker x.a x.cooks) h.second ∧ Proper (foodItem x.a x.foods) h.third ∧
  h.finite = table h.reading.p h.reading.i ∧ w ∈ reference h.reading

private theorem spells_eq {s : Bool} {u : Noun} {l : Limb} {w : String}
    (e : spell s u = [w]) (h : Proper u l) : spells l = w := by
  have t : spells l ∈ spell s u := List.mem_map_of_mem ((proper_iff _ _ _).mpr h)
  rwa [e,List.mem_singleton] at t

theorem joined {x : Input} {r : Reading} (a : Reads x r)
    {u v z : Limb} (b : Proper (causer x.a x.movers) u)
    (c : Proper (worker x.a x.cooks) v) (d : Proper (foodItem x.a x.foods) z) :
    join (spells u) (spells v) (spells z) (table r.p r.i) = reference r := by
  obtain ⟨f,g,j⟩ := noun_forms false a.1 a.2.1 a.2.2.1 a.2.2.2.1
  rw [spells_eq f b,spells_eq g c,spells_eq j d,surface]

theorem exact_run (s : Bool) (x : Input) (h : History) (w : String) :
    (h,w) ∈ run s x ↔ Legal x h w := by
  rcases h with ⟨r,u,v,z,t⟩
  simp only [run,runFor,List.mem_flatMap,read_iff,proper_iff,built,List.mem_singleton,
    List.mem_map,Prod.mk.injEq,History.mk.injEq,Legal]
  constructor
  · rintro ⟨_,a,_,b,_,c,_,d,_,rfl,_,e,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨a,b,c,d,rfl,by rwa [joined a b c d] at e⟩
  · rintro ⟨a,b,c,d,rfl,e⟩
    exact ⟨r,a,u,b,v,c,z,d,_,rfl,w,by rwa [joined a b c d],⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem projected (s : Bool) {x : Input} {r : Reading} (h : Reads x r) :
    (runFor s x r).map Prod.snd = reference r := by
  obtain ⟨a,b,c⟩ := noun_forms s h.1 h.2.1 h.2.2.1 h.2.2.2.1
  calc
    _ = (spell s (causer x.a x.movers)).flatMap fun u =>
        (spell s (worker x.a x.cooks)).flatMap fun v =>
        (spell s (foodItem x.a x.foods)).flatMap fun z =>
        (verb r.p r.i).flatMap (join u v z) := by
      simp [runFor,spell,List.map_flatMap,List.flatMap_map,Function.comp_def]
    _ = reference r := by simp [a,b,c,built,surface]

theorem continues (s : Bool) {x : Input} {r : Reading} (h : Reads x r) {w : String}
    (m : w ∈ reference r) : ∃ t, (t,w) ∈ run s x ∧ t.reading = r := by
  rw [← projected s h,List.mem_map] at m
  obtain ⟨⟨t,_⟩,a,rfl⟩ := m
  refine ⟨t,List.mem_flatMap.mpr ⟨r,(read_iff _ _).mpr h,a⟩,?_⟩
  simp only [runFor,List.mem_flatMap,List.mem_map,Prod.mk.injEq] at a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := a
  rfl

theorem progress (x : Input) : Valid x ↔ ∃ t w, Legal x t w := by
  rw [has_reading]
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ (exists_word r)
    obtain ⟨t,k,_⟩ := continues true h m
    exact ⟨t,w,(exact_run _ _ _ _).mp k⟩
  · rintro ⟨t,_,a,_⟩
    exact ⟨t.reading,a⟩

def clause (s : Bool) : Pass Input History String :=
  ⟨Valid,Legal,run s,exact_run s,progress⟩

theorem produces (s : Bool) (x : Input) (w : String) :
    w ∈ (clause s).outputs x ↔ ∃ r, Reads x r ∧ w ∈ reference r := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨t,a,_,_,_,_,b⟩
    exact ⟨t.reading,a,b⟩
  · rintro ⟨r,h,m⟩
    obtain ⟨t,k,_⟩ := continues s h m
    exact ⟨t,(exact_run _ _ _ _).mp k⟩

def replay (s : Bool) (x : Input) (h : History) (w : String) :=
  (readings x).contains h.reading &&
  Frame.checkedNoun s (causer x.a x.movers) h.first &&
  Frame.checkedNoun s (worker x.a x.cooks) h.second &&
  Frame.checkedNoun s (foodItem x.a x.foods) h.third &&
  (verb h.reading.p h.reading.i).contains h.finite &&
  (join (spells h.first) (spells h.second) (spells h.third) h.finite).contains w

-- connects: Panini.Whole.EndToEnd | Panini.Whole.CookBoundary | replay_iff | Replay three actual pre-pause histories and the selected finite word, then test their joins.
theorem replay_iff (s : Bool) (x : Input) (h : History) (w : String) :
    replay s x h w = true ↔ (h,w) ∈ run s x := by
  simp only [replay,Bool.and_eq_true,List.contains_iff,Frame.checked_iff,read_iff,
    built,List.mem_singleton,exact_run,Legal,and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => and_congr_right fun c =>
    and_congr_right fun d => and_congr_right fun e => ?_
  rw [e,joined a b c d]

def Evidence (s : Bool) (x : Input) (h : History) (w : String) :=
  let r := h.reading
  Legal x h w ∧ replay s x h w = true ∧
  B015.causative x.a.inner .pac x.a.mover x.a.cook x.a.mover = [[.kartr,.hetu]] ∧
  B015.causative x.a.inner .pac x.a.mover x.a.cook x.a.cook = [[.kartr]] ∧
  (∀ t, ¬Causee.Offered (base x.a) t) ∧
  Agreement.CertifiedChoice ⟨x.a.mover,x.movers⟩ none (Personal.from12 r.p) (marked r.p r.i) ∧
  Edits ∧ Replacements r.p r.i ∧ (r.i = .sg → Short) ∧ (r.i = .pl → Long)

-- connects: Panini.Whole.Conjugate | Panini.Whole.ThreeNouns | certified | Tie the instigator’s agreement to three noun histories, a benefit-sensitive finite series and the joined output.
theorem certified (s : Bool) (x : Input) (h : History) (w : String) :
    (h,w) ∈ run s x ↔ Evidence s x h w := by
  constructor
  · intro a
    have l := (exact_run _ _ _ _).mp a
    obtain ⟨b,c,d⟩ := designations _ l.1.1
    exact ⟨l,(replay_iff _ _ _ _).mpr a,b,c,d,(person _ _ _ _).mpr l.1.2.1,
      edited.1,replacements _ _,fun _ => paths.1,fun _ => paths.2⟩
  · exact fun t => (exact_run _ _ _ _).mpr t.1

end Panini.Whole.Cooking
