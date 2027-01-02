import Panini.Whole.DeclLine
import Panini.Whole.SightCriterion

/-!
# Reversing the roles of two fixed participants in a continuous line

As in Sight, keep both mentions in place. Fix two parties, their
ordinary short-a entries, their cardinal counts, the event and its
time. Either party can supply the one prior expression of the agent.
The other is the object. Include the same licensed adverb in each
reading. The only observation is one unsegmented IAST string from
DeclLine, including its final present verb.

The first body precedes its thematic a. The second body is stored
after its initial short a and before its thematic a, as in DeclLine.
Only the second body needs the DeclPhones check. No assumption that
the two names have different spellings, that the second body starts
with a consonant, or that the first contact has a known width.

The result is for the ordinary word contacts and paused finite verb
of DeclLine. It precedes any further phonological changes. See
CaseAssignment on expression and the object, CaseOptions on the first
case, and DeclOpen on the vowel, sibilant and stop junctions. As in
SightCriterion, the readings test structural ambiguity independently
of lexical plausibility or discourse.
-/

namespace Panini.Whole.DeclPair
open Batch Grammar Certified
open Personal (Party)
open Paradigm (Gender)
open B063 (Case Count)
open Sight (Side)
open Nominal (BaseOf Numbered)
open DeclCode (core)

structure Name where
  party : Party
  body : String
  gender : Gender

structure Scene where
  event : Nat
  action : Sight.Event
  time : Tense.Calendar
  first : Name
  second : Name
  adverb : FordAdverb.Request

def Scene.secondBase (x : Scene) := "a" ++ x.second.body

def who (x : Scene) : Side → Name
  | .first => x.first
  | .second => x.second

def frame (x : Scene) (a : Side) : DeclLine.Frame := ⟨x.event,(who x a).party⟩

def mention (x : Scene) (a j : Side) : DeclLine.Item :=
  let p := who x j
  ⟨p.party,if j = a then .agent else .object,p.body,p.gender⟩

def run (x : Scene) (a : Side) : List String :=
  DeclLine.run (frame x a) (mention x a .first) [mention x a .second]
    x.adverb x.action x.time

def analyses (x : Scene) (w : String) :=
  [Side.first,.second].filter fun a => (run x a).contains w

theorem reads (x : Scene) (w : String) (a : Side) :
    a ∈ analyses x w ↔ w ∈ run x a := by
  have h : a ∈ [Side.first,.second] := by cases a <;> decide
  simp [analyses,h]

def Valid (x : Scene) :=
  FordAdverb.Suitable x.adverb ∧ Tense.Present x.time ∧
  x.first.party.id ≠ x.second.party.id ∧
  0 < x.first.party.count ∧ 0 < x.second.party.count ∧
  BaseOf (x.first.body ++ "a") x.first.body ∧
  BaseOf (x.secondBase ++ "a") x.secondBase ∧ BodyCount.known x.second.body = true

private theorem valid_iff (x : Scene) (a : Side) :
    Valid x ↔ FordAdverb.Suitable x.adverb ∧ Tense.Present x.time ∧
      DeclLine.Good (frame x a) true (mention x a .first) ∧
      DeclLine.Good (frame x a) false (mention x a .second) := by
  cases a <;> simp [Valid,DeclLine.Good,DeclParty.Coherent,DeclLine.view,DeclLine.base,
    frame,mention,who,Scene.secondBase,ne_comm,and_assoc,and_left_comm,and_comm]

private theorem segment (f : DeclLine.Frame) (first : Bool) (i : DeclLine.Item) (s : String) :
    DeclLine.Segment f first i s ↔ DeclLine.Good f first i ∧
      ∃ n, Numbered i.focus.count n ∧
        s ∈ core (Nominal.scan (DeclLine.base first i)) i.gender (DeclParty.row i.role) n :=
  ⟨fun ⟨⟨g,b,h⟩,p⟩ => ⟨⟨g,b,p⟩,h⟩,fun ⟨⟨g,b,p⟩,h⟩ => ⟨⟨g,b,h⟩,p⟩⟩

private theorem label (x : Scene) (a j : Side) :
    DeclParty.row (mention x a j).role = Sight.role a j := by
  cases a <;> cases j <;> rfl

def front (x : Scene) (a : Side) :=
  core (Nominal.scan x.first.body) x.first.gender (Sight.role a .first)

def back (x : Scene) (a : Side) :=
  core (Nominal.scan x.secondBase) x.second.gender (Sight.role a .second)

def phrase (x : Scene) (s u : String) :=
  x.first.body ++ s ++ (x.second.body ++ u ++ DrinkGrade.tail x.adverb.cue)

def agreement : Side → Count → Count → Count
  | .first,m,_ => m
  | .second,_,n => n

private theorem agrees (x : Scene) (a : Side) (m n : Count)
    (i : Numbered x.first.party.count m) (j : Numbered x.second.party.count n) :
    Numbered (frame x a).actor.count (agreement a m n) := by
  cases a
  · exact i
  · exact j

theorem run_iff (x : Scene) (a : Side) (w : String) :
    w ∈ run x a ↔ Valid x ∧ ∃ m n s u,
      Numbered x.first.party.count m ∧ Numbered x.second.party.count n ∧
      s ∈ front x a m ∧ u ∈ back x a n ∧
      w = phrase x s u ++ Sight.finite x.action (agreement a m n) := by
  rw [run,DeclLine.complete,valid_iff x a]
  simp only [DeclLine.Pieces,segment,label,VerbTail.read_iff]
  constructor
  · rintro ⟨ha,ht,p,k,hk,rfl,s,t,⟨g,m,i,l⟩,⟨u,v,⟨h,n,j,r⟩,rfl,rfl⟩,rfl⟩
    obtain rfl := Construction.number_unique hk (agrees x a m n i j)
    exact ⟨⟨ha,ht,g,h⟩,m,n,s,u,i,j,l,r,rfl⟩
  · rintro ⟨⟨ha,ht,g,h⟩,m,n,s,u,i,j,l,r,rfl⟩
    exact ⟨ha,ht,_,_,agrees x a m n i j,rfl,s,_,⟨g,m,i,l⟩,
      ⟨u,_,⟨h,n,j,r⟩,rfl,rfl⟩,rfl⟩

private theorem occupied (v : Bool) (g : Gender) (d : Case) (n : Count) :
    ∃ s, s ∈ core v g d n := by
  apply List.length_pos_iff_exists_mem.mp
  rw [(DeclCode.small ..).2]
  split <;> decide

theorem progress (x : Scene) (a : Side) : Valid x ↔ ∃ w, w ∈ run x a := by
  constructor
  · intro h
    obtain ⟨m,i⟩ := (Alternating.has_number _).mp h.2.2.2.1
    obtain ⟨n,j⟩ := (Alternating.has_number _).mp h.2.2.2.2.1
    obtain ⟨s,l⟩ : ∃ s, s ∈ front x a m := occupied ..
    obtain ⟨u,r⟩ : ∃ u, u ∈ back x a n := occupied ..
    exact ⟨_,(run_iff ..).mpr ⟨h,m,n,s,u,i,j,l,r,rfl⟩⟩
  · rintro ⟨w,k⟩
    exact ((run_iff ..).mp k).1

/-- In particular the shorter of the two masculine nominative
plurals cannot be a prefix of the accusative. Check both possible
directions of containment and both retroflexion environments. -/
theorem direct (v : Bool) (g : Gender) (n : Count) :
    ∀ s ∈ core v g .nom n, ∀ u ∈ core v g .acc n,
      List.IsPrefix s.data u.data ∨ List.IsPrefix u.data s.data →
        s = u ∧ (n = .du ∨ g = .neuter) := by
  cases v <;> cases g <;> cases n <;> decide +kernel

private theorem align {v : Bool} {g : Gender} {n : Count} {s u : String}
    (hs : s ∈ core v g .nom n) (hu : u ∈ core v g .acc n)
    (b p q : String) (e : b ++ s ++ p = b ++ u ++ q) :
    s = u ∧ p = q ∧ (n = .du ∨ g = .neuter) := by
  have j := congrArg String.data e
  simp only [String.data_append,List.append_assoc] at j
  have k := List.append_cancel_left j
  have pr := List.prefix_or_prefix_of_prefix (List.prefix_append s.data p.data)
    (show List.IsPrefix u.data (s.data ++ p.data) from ⟨q.data,k.symm⟩)
  obtain ⟨rfl,h⟩ := direct v g n s hs u hu pr
  exact ⟨rfl,String.ext (List.append_cancel_left k),h⟩

/-- Even the cut between the two contacts is forced by equality
of the unsegmented strings. It is not supplied to the comparison. -/
theorem cuts (x : Scene) {m n : Count} {s t u v : String}
    (hs : s ∈ front x .first m) (ht : t ∈ back x .first n)
    (hu : u ∈ front x .second m) (hv : v ∈ back x .second n)
    (e : phrase x s t = phrase x u v) :
    s = u ∧ t = v ∧ (m = .du ∨ x.first.gender = .neuter) ∧
      (n = .du ∨ x.second.gender = .neuter) := by
  obtain ⟨eq,k,a⟩ := align (v := Nominal.scan x.first.body) (g := x.first.gender)
    (n := m) (s := s) (u := u) hs hu x.first.body
    (x.second.body ++ t ++ DrinkGrade.tail x.adverb.cue)
    (x.second.body ++ v ++ DrinkGrade.tail x.adverb.cue) e
  obtain ⟨eq',_,b⟩ := align (v := Nominal.scan x.secondBase) (g := x.second.gender)
    (n := n) (s := v) (u := t) hv ht x.second.body _ _ k.symm
  exact ⟨eq,eq'.symm,a,b⟩

def Reversible (x : Scene) :=
  ∃ n, Numbered x.first.party.count n ∧ Numbered x.second.party.count n ∧
    (n = .du ∨ x.first.gender = .neuter) ∧ (n = .du ∨ x.second.gender = .neuter)

theorem necessary {x : Scene} {w : String}
    (a : w ∈ run x .first) (b : w ∈ run x .second) : Reversible x := by
  obtain ⟨_,m,n,s,t,i,j,hs,ht,e⟩ := (run_iff ..).mp a
  obtain ⟨_,m',n',u,v,i',j',hu,hv,f⟩ := (run_iff ..).mp b
  have em := Construction.number_unique i i'
  have en := Construction.number_unique j j'
  subst m' n'
  obtain ⟨same,_,num⟩ := (VerbTail.unique ..).mp (e.symm.trans f)
  change m = n at num
  subst n
  exact ⟨m,i,j,(cuts x hs ht hu hv same).2.2⟩

private theorem syncretic (v : Bool) (g : Gender) (n : Count)
    (h : n = .du ∨ g = .neuter) : core v g .nom n = core v g .acc n := by
  rcases h with rfl | rfl
  · rfl
  · cases n <;> rfl

/-- Once the criterion holds, every licensed pronunciation admits
the other reading, including any optional contacts. -/
theorem interchange {x : Scene} (h : Reversible x) (w : String) :
    w ∈ run x .first ↔ w ∈ run x .second := by
  obtain ⟨k,i,j,l,r⟩ := h
  have eq (a : Side) : w ∈ run x a ↔ Valid x ∧ ∃ s u,
      s ∈ front x a k ∧ u ∈ back x a k ∧ w = phrase x s u ++ Sight.finite x.action k := by
    rw [run_iff]
    have num : agreement a k k = k := by cases a <;> rfl
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨m,n,s,u,f,g,b,c,d⟩
      have hm := Construction.number_unique f i
      have hn := Construction.number_unique g j
      subst m n
      rw [num] at d
      exact ⟨s,u,b,c,d⟩
    · rintro ⟨s,u,b,c,d⟩
      exact ⟨k,k,s,u,i,j,b,c,by rw [num]; exact d⟩
  have fst : front x .first k = front x .second k := syncretic _ _ _ l
  have snd : back x .second k = back x .first k := syncretic _ _ _ r
  rw [eq,eq,fst,snd]

theorem reversal (x : Scene) (w : String) :
    analyses x w = [.first,.second] ↔ w ∈ run x .first ∧ Reversible x := by
  have eq : analyses x w = [.first,.second] ↔ w ∈ run x .first ∧ w ∈ run x .second := by
    rw [← reads,← reads]
    unfold analyses
    cases f : (run x .first).contains w <;> cases g : (run x .second).contains w <;> simp [f,g]
  rw [eq]
  exact ⟨fun ⟨a,b⟩ => ⟨a,necessary a b⟩,fun ⟨a,h⟩ => ⟨a,(interchange h w).mp a⟩⟩

-- connects: Panini.Whole.DeclLine | Panini.Whole.VerbTail | criterion | The finite word fixes agreement and the direct cases force both boundaries even in a continuous spelling.
theorem criterion (x : Scene) :
    (∃ w, analyses x w = [.first,.second]) ↔ Valid x ∧ Reversible x := by
  simp only [reversal,exists_and_right,← progress]

def paused (x : Scene) : Sight.Scene :=
  ⟨x.event,x.action,x.time,
    ⟨x.first.party.id,.ordinary (x.first.body ++ "a") x.first.gender,x.first.party.count⟩,
    ⟨x.second.party.id,.ordinary (x.secondBase ++ "a") x.second.gender,x.second.party.count⟩⟩

private theorem available (b : String) (g : Gender) :
    Nouns.Entry.Available (.ordinary (b ++ "a") g) ↔ BaseOf (b ++ "a") b := by
  constructor
  · rintro ⟨p,k⟩
    obtain rfl := DeclReading.unique k
    exact k
  · exact fun h => ⟨_,h⟩

-- connects: Panini.Whole.SightCriterion | Panini.Whole.DeclLine | preserves | Under the adverb and second-body checks the two role readings exist together just when they did at separate pauses.
theorem preserves (x : Scene) :
    (∃ w, analyses x w = [.first,.second]) ↔
      FordAdverb.Suitable x.adverb ∧ BodyCount.known x.second.body = true ∧
      ∃ v, Sight.analyses (paused x) v = [.first,.second] := by
  have rev : Reversible x ↔
      (x.first.party.count = 2 ∧ x.second.party.count = 2 ∨
        x.first.gender = .neuter ∧ x.second.gender = .neuter ∧
          Sight.SameNumber (paused x).first (paused x).second) := by
    constructor
    · rintro ⟨n,i,j,l,r⟩
      by_cases e : n = .du
      · subst n
        exact .inl ⟨i,j⟩
      · exact .inr ⟨l.resolve_left e,r.resolve_left e,n,i,j⟩
    · rintro (⟨i,j⟩ | ⟨l,r,n,i,j⟩)
      · exact ⟨.du,i,j,.inl rfl,.inl rfl⟩
      · exact ⟨n,i,j,.inr l,.inr r⟩
  rw [criterion,rev,Sight.criterion]
  simp only [Valid,Sight.Ambiguous,Sight.Domain,paused,available,Sight.Neuter]
  simp only [and_assoc,and_left_comm,and_comm]


/-- Rāma and aśva in that fixed order, with either role assignment. -/
def rama (m n : Nat) : Scene :=
  ⟨9,.see,⟨7,4,2,⟨4,some 3⟩,[]⟩,
    ⟨⟨1,m⟩,"rām",.masc⟩,⟨⟨2,n⟩,"śv",.masc⟩,FordAdverb.here⟩

def neuters (m n : Nat) : Scene :=
  {rama m n with first := ⟨⟨1,m⟩,"mitr",.neuter⟩, second := ⟨⟨2,n⟩,"paty",.neuter⟩}

theorem examples :
    analyses (rama 1 1) "rāmośvamatrapaśyati" = [.first] ∧
    analyses (rama 1 1) "rāmamaśvotrapaśyati" = [.second] ∧
    analyses (rama 2 2) "rāmāvaśvāvatrapaśyataḥ" = [.first,.second] ∧
    analyses (neuters 3 5) "mitrāṇyapatyānyatrapaśyanti" = [.first,.second] ∧
    analyses (neuters 3 5) "mitrāṇiapatyāniatrapaśyanti" = [.first,.second] ∧
    analyses (neuters 1 5) "mitramapatyānyatrapaśyati" = [.first] ∧
    analyses (neuters 1 5) "mitramapatyānyatrapaśyanti" = [.second] := by decide +kernel

theorem controls :
    analyses (rama 2 2) "rāmāvaśvāvatrapaśyati" = [] ∧
    analyses (rama 1 1) "rāmoaśvamatrapaśyati" = [] ∧
    analyses (rama 1 1) "rāmo śvamatrapaśyati" = [] ∧
    run (rama 0 1) .second = [] ∧
    run {rama 1 1 with second := ⟨⟨1,1⟩,"śv",.masc⟩} .first = [] ∧
    run {rama 1 1 with adverb := {FordAdverb.here with connected := false}} .first = [] := by
  decide +kernel

end Panini.Whole.DeclPair
