import Panini.Whole.Command
import Panini.Whole.Unknown

/-!
# Read an unsegmented command from its right edge

The lexicon is open on the left. Test the endings with the verb
attached. A valid match must also recover a well-formed short-a
stem and pass its own retroflexion scan.
-/

namespace Panini.Whole.Oblation
open Batch Directive Nominal Integration
open B063 (Count)

structure Key where
  role : Role
  number : Count
  verb : Verb
  deriving Repr, DecidableEq

def keys : List Key :=
  [Role.direct,.offering].flatMap fun r =>
    [Count.sg,.du,.pl].flatMap fun n =>
      [Verb.say,.repeatAfter,.send].map (Key.mk r n)

def candidates (k : Key) :=
  Unknown.unique ([false,true].flatMap (fun x => account x k.role k.number k.verb))

def labels := keys.flatMap fun k => (candidates k).map (k,·)



theorem listed (k : Key) : k ∈ keys := by
  rcases k with ⟨r,n,v⟩
  cases r <;> cases n <;> cases v <;> decide

theorem included (k : Key) (x : Bool) {t : String} (h : t ∈ account x k.role k.number k.verb) :
    (k,t) ∈ labels := by
  refine List.mem_flatMap.mpr ⟨k,listed k,List.mem_map.mpr ⟨t,?_,rfl⟩⟩
  rw [candidates,Unknown.mem_unique]
  exact List.mem_flatMap.mpr ⟨x,by cases x <;> decide,h⟩

theorem size : keys.length = 18 ∧ labels.length = 33 := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem noOverlap : ∀ a ∈ labels, ∀ b ∈ labels,
    a.2.data.isSuffixOf b.2.data = true → a = b := by
  decide +kernel

theorem split {k j : Key} {b d w : String}
    (p : w ∈ spellings b k.role k.number k.verb) (q : w ∈ spellings d j.role j.number j.verb) :
    b = d ∧ k = j := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp p
  obtain ⟨y,hy,e⟩ := List.mem_map.mp q
  have u := included k (scan b) hx
  have v := included j (scan d) hy
  have g := congrArg String.data e
  simp only [String.data_append] at g
  have a : y.data <:+ b.data ++ x.data := ⟨d.data,g⟩
  have eq : (k,x) = (j,y) := by
    rcases List.suffix_or_suffix_of_suffix a (List.suffix_append _ _) with l|r
    · exact (noOverlap _ v _ u (List.isSuffixOf_iff_suffix.mpr l)).symm
    · exact noOverlap _ u _ v (List.isSuffixOf_iff_suffix.mpr r)
  cases eq
  exact ⟨String.ext (List.append_cancel_right g.symm),rfl⟩

def parse (w : String) :=
  Unknown.unique <| labels.filterMap fun (k,t) => do
    guard (t.data.isSuffixOf w.data)
    let stem := Unknown.restore w t.data.length
    let b ← Retroflex.base? stem
    guard (w ∈ spellings b k.role k.number k.verb)
    return (stem,k)

def Analysis (w stem : String) (k : Key) :=
  ∃ b, BaseOf stem b ∧ w ∈ spellings b k.role k.number k.verb

theorem parse_iff (w stem : String) (k : Key) :
    (stem,k) ∈ parse w ↔ Analysis w stem k := by
  rw [parse,Unknown.mem_unique,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,t⟩,_,h⟩
    let s := Unknown.restore w t.data.length
    change (do guard (t.data.isSuffixOf w.data)
               let b ← Retroflex.base? s
               guard (w ∈ spellings b j.role j.number j.verb)
               return (s,j)) = some (stem,k) at h
    cases he : Retroflex.base? s <;> simp [he,guard] at h
    rename_i b
    by_cases a : t.data <:+ w.data
    · by_cases v : w ∈ spellings b j.role j.number j.verb
      · simp [a,v] at h
        exact h.1 ▸ h.2 ▸ (show Analysis w s j from ⟨b,(Nominal.parse_iff ..).mp he,v⟩)
      · simp [a,v] at h
        contradiction
    · simp [a] at h
      contradiction
  · rintro ⟨b,h,m⟩
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp m
    have v := (Nominal.parse_iff ..).mpr h
    have r := Unknown.restores v t
    refine ⟨(k,t),included k (scan b) p,?_⟩
    simp [r,v,guard,List.isSuffixOf_iff_suffix,String.data_append,m]


theorem determined {w stem other : String} {k j : Key}
    (a : Analysis w stem k) (c : Analysis w other j) : stem = other ∧ k = j := by
  obtain ⟨b,hb,m⟩ := a
  obtain ⟨d,hd,p⟩ := c
  obtain ⟨rfl,rfl⟩ := split m p
  exact ⟨String.ext (hb.1.trans hd.1.symm),rfl⟩

theorem only (w stem : String) (k : Key) :
    parse w = [(stem,k)] ↔ Analysis w stem k := by
  constructor
  · intro h
    rw [← parse_iff,h]
    exact List.mem_cons_self
  · intro a
    apply UniqueRow.singleton (Unknown.nodup _)
    rintro ⟨s,j⟩
    change (s,j) ∈ parse w ↔ _
    rw [parse_iff,Prod.mk.injEq]
    exact ⟨fun p => determined p a,fun ⟨e,f⟩ => e.symm ▸ f.symm ▸ a⟩

-- connects: Panini.Whole.Command | Panini.Whole.Unknown | roundtrip | The whole command can be read without stem, number or verb, then tested against the original event.
theorem roundtrip (s first : Bool) (q : Input) (w : String) :
    w ∈ outputs s first q ↔ Ready q.facts ∧
      ∃ n r, Numbered q.count n ∧ Means q.facts r ∧
        parse w = [(q.stem,⟨r,n,q.facts.verb⟩)] := by
  rw [complete,Reading]
  simp only [only,Analysis]
  exact and_congr_right' ⟨fun ⟨b,n,r,h,e,f,v⟩ => ⟨n,r,e,f,b,h,v⟩,
    fun ⟨n,r,e,f,b,h,v⟩ => ⟨b,n,r,h,e,f,v⟩⟩

theorem same {s t f g : Bool} {q q' : Input} {w : String}
    (a : w ∈ outputs s f q) (c : w ∈ outputs t g q') :
    q.stem = q'.stem ∧ q.facts.verb = q'.facts.verb ∧
    (Offering q.facts ↔ Offering q'.facts) ∧
    ∃ n, Numbered q.count n ∧ Numbered q'.count n := by
  obtain ⟨_,n,r,h,m,p⟩ := (roundtrip ..).mp a
  obtain ⟨_,k,j,e,l,u⟩ := (roundtrip ..).mp c
  have d := p.symm.trans u
  simp only [List.cons.injEq,Prod.mk.injEq,Key.mk.injEq,and_true] at d
  obtain ⟨eq,rfl,rfl,v⟩ := d
  refine ⟨eq,v,?_,n,h,e⟩
  cases r <;> simp only [Means] at m l <;> simp [m,l]

end Panini.Whole.Oblation
