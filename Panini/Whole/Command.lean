import Panini.Whole.CommandEdge
import Panini.Whole.EndToEnd
import Panini.Whole.UniqueRow

/-!
# A continuous command with its unexpressed object

The input includes a lexically supplied ordinary neuter in short a,
together with its cardinal reading. Reject malformed requests even when
the verb alone would be usable. Retain the pre-pause noun derivation
and the imperative trace, including the choice of boundary spelling.
-/

namespace Panini.Whole.Oblation
open Batch Directive Nominal Integration Construction
open B063 (Case Count)

structure Input where
  facts : Event
  stem : String
  count : Nat

def noun (q : Input) : Construction.Input Event := ⟨q.facts,q.stem,.neuter,q.count⟩

def Ready (i : Event) := Participants i ∧ Eligible i.speech ∧ Free i

def Means (i : Event) : Role → Prop
  | .direct => ¬Offering i
  | .offering => Offering i

theorem one (i : Event) : ∃ r, Means i r := by
  by_cases p : Offering i
  · exact ⟨.offering,p⟩
  · exact ⟨.direct,p⟩

theorem rows {i : Event} {r : Role} (f : Free i) (a : Means i r) (n : Count) :
    test.plan.rows i (Grammar.Roles.nominalCount n) = [cas r] := by
  apply UniqueRow.singleton (test.nodup ..)
  intro c
  rw [test.plan.exactRows,governs,and_iff_right f]
  cases r <;> simp only [Means] at a <;> simp [CaseFor,a,cas]

def tails (s : Bool) (q : Input) := (test.plan.before s).run (noun q)

theorem tail_list {q : Input} {b : String} {n : Count} {r : Role}
    (hb : BaseOf q.stem b) (hn : Numbered q.count n) (f : Free q.facts)
    (a : Means q.facts r) (s : Bool) :
    (tails s q).map Prod.snd = [⟨b,underlying .neuter (cas r) n⟩] := by
  change (test.plan.before s).outputs (noun q) = _
  rw [test.plan.before_outputs s _ b n hb hn]
  simp [noun,rows f a]

theorem admitted {q : Input} {s : Bool} {t : Before} {z : Tail} (h : (t,z) ∈ tails s q) :
    (∃ b, BaseOf q.stem b) ∧ Numbered q.count t.1.2 ∧ Free q.facts := by
  have v := ((test.plan.before_iff ..).mp h).1
  exact ⟨v.1,v.2.1,((governs ..).mp v.2.2.1).1⟩

structure Trace where
  number : Count
  verbal : Directive.Trace
  verb : String
  nominal : Before
  left : Tail

def contact (n : Count) (z : Tail) (v : String) :=
  (edge n (Grammar.Paradigm.nasal (scan z.base) z.text) v).map (z.base ++ ·)

def generate (s first : Bool) (q : Input) :=
  if registered q.facts then
    (NumberCase.number? q.count).toList.flatMap fun n =>
      (verbs first q.facts.speech q.facts.verb).flatMap fun (p,v) =>
        (tails s q).flatMap fun (t,z) =>
          (contact n z v).map fun w => (Trace.mk n p v t z,w)
  else []

def Licenses (s : Bool) (q : Input) (t : Trace) (w : String) :=
  Participants q.facts ∧ Numbered q.count t.number ∧ Eligible q.facts.speech ∧
    t.verbal = (hi false,finalSlot q.facts.verb) ∧ t.verb = target q.facts.verb ∧
    Evidence.prefixOK test s (noun q) t.nominal t.left = true ∧
    w ∈ contact t.number t.left t.verb

-- connects: Panini.Whole.CommandVerb | Panini.Whole.EndToEnd | trace_iff | Replay the noun history on the same input as the imperative, without interpreting the noun as a pause form.
theorem trace_iff (s first : Bool) (q : Input) (t : Trace) (w : String) :
    (t,w) ∈ generate s first q ↔ Licenses s q t w := by
  rcases t with ⟨n,p,v,m,z⟩
  unfold generate
  split
  · rename_i h
    have a := (people ..).mp h
    simp only [List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,column,
      Prod.mk.injEq,Trace.mk.injEq,Licenses,spells_iff,Evidence.prefix_iff,
      tails,a,true_and]
    constructor
    · rintro ⟨_,hn,⟨_,_⟩,h1,⟨_,_⟩,hm,_,hc,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
      obtain ⟨e,hv,hw⟩ := (spells_iff ..).mp h1
      exact ⟨hn,e,hv,hw,hm,hc⟩
    · rintro ⟨hn,e,hv,hw,hm,hc⟩
      exact ⟨n,hn,(p,v),(spells_iff ..).mpr ⟨e,hv,hw⟩,(m,z),hm,w,hc,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  · rename_i h
    simp [Licenses,← people,h]


def outputs (s first : Bool) (q : Input) := (generate s first q).map Prod.snd

def spellings (b : String) (r : Role) (n : Count) (v : Verb) :=
  (account (scan b) r n v).map (b ++ ·)

theorem inventory {q : Input} {b : String} {n : Count} {r : Role}
    (hb : BaseOf q.stem b) (hn : Numbered q.count n) (f : Ready q.facts)
    (a : Means q.facts r) (s first : Bool) :
    outputs s first q = spellings b r n q.facts.verb := by
  have v := spells first q.facts.speech q.facts.verb f.2.1
  have z := tail_list hb hn f.2.2 a s
  have p : contact n ⟨b,underlying .neuter (cas r) n⟩ (target q.facts.verb) =
      spellings b r n q.facts.verb := by
    unfold contact spellings
    exact congrArg (List.map (b ++ ·)) (junction (scan b) r n q.facts.verb)
  rw [outputs,generate,if_pos ((people _).mpr f.1),(column ..).mpr hn,v]
  simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_flatMap,List.map_map,Function.comp_def,List.map_id_fun']
  rw [← p]
  simpa [List.flatMap_map] using
    congrArg (List.flatMap (fun a => contact n a (target q.facts.verb))) z

def Reading (q : Input) (w : String) :=
  Ready q.facts ∧ ∃ b n r, BaseOf q.stem b ∧ Numbered q.count n ∧ Means q.facts r ∧
    w ∈ spellings b r n q.facts.verb

-- connects: Panini.Whole.Oblation | Panini.Whole.CommandEdge | complete | Characterize the continuous command, including rejection of invalid contexts, zero counts and unsupported stems.
theorem complete (s first : Bool) (q : Input) (w : String) :
    w ∈ outputs s first q ↔ Reading q w := by
  constructor
  · intro h
    obtain ⟨⟨t,_⟩,x,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,k,e,_,_,ok,_⟩ := (trace_iff ..).mp x
    obtain ⟨⟨b,hb⟩,_,f⟩ := admitted ((Evidence.prefix_iff ..).mp ok)
    obtain ⟨r,m⟩ := one q.facts
    have g : Ready q.facts := ⟨a,e,f⟩
    rw [inventory hb k g m s first] at h
    exact ⟨g,b,t.number,r,hb,k,m,h⟩
  · rintro ⟨g,b,n,r,hb,hn,m,h⟩
    rwa [inventory hb hn g m s first]

def Domain (q : Input) := Ready q.facts ∧ (∃ b, BaseOf q.stem b) ∧ 0 < q.count

theorem inhabited (b : String) (r : Role) (n : Count) (v : Verb) :
    spellings b r n v ≠ [] := by
  simp only [spellings,List.map_eq_nil_iff]
  cases r <;> cases n <;> cases v <;> simp [account]

theorem total (s first : Bool) (q : Input) :
    outputs s first q ≠ [] ↔ Domain q := by
  constructor
  · intro h
    obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨g,b,n,_,hb,hn,_⟩ := (complete ..).mp m
    exact ⟨g,⟨b,hb⟩,(Alternating.has_number _).mpr ⟨n,hn⟩⟩
  · rintro ⟨g,⟨b,hb⟩,k⟩
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp k
    obtain ⟨r,m⟩ := one q.facts
    rw [inventory hb hn g m s first]
    exact inhabited _ _ _ _

def grammar (s first : Bool) : Pass Input Trace String where
  accepts := Domain
  allows := Licenses s
  run := generate s first
  checked := trace_iff s first
  progress := by
    intro q
    rw [← total s first,outputs,ne_eq,List.map_eq_nil_iff]
    simp only [← trace_iff s first]
    exact ⟨fun h => by obtain ⟨⟨t,w⟩,e⟩ := List.exists_mem_of_ne_nil _ h; exact ⟨t,w,e⟩,
      fun ⟨_,_,e⟩ => List.ne_nil_of_mem e⟩

end Panini.Whole.Oblation
