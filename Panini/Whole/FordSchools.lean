import Panini.Whole.FordContact

/-!
# Joining with one fixed reading policy

FordContact takes the union of three treatments of the first boundary.
Here we decide the availability of Śākalya's 6.1.127 option once, before
seeing whether the output will have y. We also fix the doubling view
before that choice. Both settings stay fixed across a set of readings.

The two Śākalya prescriptions support a joint test. Release at 6.1.127
still allows ordinary yaṇ, but 8.4.51 then requires a single t. The
alternative shortened i never makes a consonant cluster. The separate
restrictions attributed to Śākaṭāyana (8.4.50) and the ācāryas (8.4.52)
test cluster size and the preceding vowel respectively. Neither is
triggered by a-t-y-a. See Certified.Hiatus and Certified.Consonants
for the source readings and links.

The other combinations below are model cases. In particular, disabling
the optional hiatus when studying another doubling view makes no claim
that its teachers rejected the hiatus. We give results for both settings.
There is no additional school parameter at m + p in the certified rules.
We keep the citation, vocabulary and internal-spelling assumptions of
FordContact, including its restriction to initial short a.
-/

namespace Panini.Whole.FordSchools
open Certified
open Batch.B200 (Doubling Segment)
open Gomati (Item)
open FordContact (Route Reading)

structure Policy where
  hiatus : Bool
  doubling : Doubling

/-- Use the two Śākalya provisions together, or leave both out.
The latter is a comparison model with the specified doubling rule. -/
def linked (d : Doubling) : Policy := ⟨decide (d = .sakalya),d⟩

def site (p : Policy) (r : Route) (b : Bool) : Consonants.CopySite :=
  {FordContact.cluster r b with teacher := p.doubling}

def Allowed (p : Policy) (r : Route) (b : Bool) :=
  let q := site p r b
  ¬Hiatus.ProtectionSpec (FordContact.kept false) ∧
  (if p.hiatus then Hiatus.DifferentSpec (FordContact.proposal false r) else r = .glide) ∧
  (r = .glide → FordContact.Glide) ∧
  (Consonants.Double Consonants.Direct q ∨ Consonants.Single .triple q ∨
   Consonants.Single .all q ∨ Consonants.Single .long q ∨
   (¬Consonants.Direct q ∧ b = false))

def check (p : Policy) (v : Reading) :=
  let q := site p v.1 v.2
  !Hiatus.protection (FordContact.kept false) &&
    (if p.hiatus then Hiatus.different (FordContact.proposal false v.1)
     else decide (v.1 = .glide)) &&
    (v.1 != .glide || Sandhi.beforeVowel Sandhi.yan
      (FordContact.change [Sandhi.basic .y,Sandhi.basic .a])) &&
    (Consonants.offer Consonants.directSite q || Consonants.keepOne .all q ||
      (!Consonants.directSite q && !v.2))

/-- The vowel immediately before t is short a. The next two positions
are y,a or i,a. Thus neither of the other school restrictions can be the
reason for retaining a singleton here. -/
theorem exclusions (p : Policy) (r : Route) (b : Bool) :
    ¬Consonants.Single .triple (site p r b) ∧ ¬Consonants.Single .long (site p r b) := by
  rw [← Consonants.exactThree.iff_spec,← Consonants.exactLong.iff_spec]
  rcases p with ⟨h,d⟩
  cases d <;> cases r <;> exact ⟨Bool.false_ne_true,Bool.false_ne_true⟩

private theorem direct (p : Policy) (r : Route) (b : Bool) :
    Consonants.directSite (site p r b) = true ↔ Consonants.Direct (site p r b) := by
  cases r <;>
    simp [Consonants.Direct,Consonants.Copyable,site,FordContact.cluster,FordContact.following] <;>
    rfl

-- connects: Panini.Certified.Hiatus | Panini.Certified.Consonants | checked | Hold the doubling view fixed even on the release branch of the optional hiatus.
theorem checked (p : Policy) (r : Route) (b : Bool) :
    check p (r,b) = true ↔ Allowed p r b := by
  obtain ⟨s,l⟩ := exclusions p r b
  simp only [check,Allowed,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,Hiatus.exactProtection.iff_spec,FordContact.glide_iff,
    Consonants.exactBeforeNonvowel.iff_spec,Consonants.exactSakalya.iff_spec,
    direct,s,l,false_or,or_assoc,and_assoc]
  cases h : p.hiatus <;> cases r <;> simp [Hiatus.exactDifferent.iff_spec]

def Conditions (p : Policy) (r : Route) (b : Bool) :=
  (r = .glide ∨ p.hiatus = true) ∧
  (b = false ∨ (r = .glide ∧ p.doubling ≠ .sakalya))

theorem conditions (p : Policy) (r : Route) (b : Bool) :
    Allowed p r b ↔ Conditions p r b := by
  rw [← checked,Conditions]
  rcases p with ⟨a,d⟩
  cases a <;> cases d <;> cases r <;> cases b <;> decide +kernel

theorem ordinary {p : Policy} {r : Route} {b : Bool} (h : Allowed p r b) :
    FordContact.Front false r b := by
  obtain ⟨_,s|⟨g,_⟩⟩ := (conditions ..).mp h
  · exact (FordContact.possibilities ..).mpr ⟨rfl,.inr s⟩
  · exact (FordContact.possibilities ..).mpr ⟨rfl,.inl g⟩

/-! ## Recover the actual first contact from an unlabelled output

The parser sees the subject identity and the sound string. It receives
neither a proposed yaṇ history nor a count of copies. -/

def observe (i : Item) (z : String) : Reading :=
  let s := z.data.drop (FordContact.initial i ++ ['a']).length
  let b := s.take 2 == ['t','t']
  let c := (s.drop (if b then 2 else 1)).head?
  (if c == some 'i' then .apart else .glide, b)

def text (i : Item) (u : String) (r : Route) (b : Bool) (n : Segment) :=
  String.mk ((FordContact.initial i ++ ['a']) ++ (FordContact.bridge r b ++
    (u.data ++ ['a',FordContact.letter n,'p','a'] ++ "śyati".data)))

theorem parsed (i : Item) (u : String) (r : Route) (b : Bool) (n : Segment) :
    observe i (text i u r b n) = (r,b) := by
  simp only [observe,text,List.drop_left]
  cases r <;> cases b <;> rfl

def run (p : Policy) (i : Item) (u : String) :=
  (FordContact.join (i.expected,u ++ "am","paśyati")).filter fun z => check p (observe i z)

def Derives (p : Policy) (i : Item) (u z : String) :=
  (u ++ "am").data.head? = some 'a' ∧
    ∃ r b n, Allowed p r b ∧ FordContact.Nasal n ∧ z = text i u r b n

-- connects: Panini.Whole.FordContact | Panini.Certified.Consonants | run_iff | Recover the cluster and check the singleton restriction without disturbing either object-final nasal.
theorem run_iff (p : Policy) (i : Item) (u z : String) :
    z ∈ run p i u ↔ Derives p i u z := by
  rw [run,List.mem_filter,FordContact.object_iff]
  constructor
  · rintro ⟨⟨a,r,b,n,_,m,e⟩,q⟩
    have t : z = text i u r b n := String.ext e
    rw [t,parsed,checked] at q
    exact ⟨a,r,b,n,q,m,t⟩
  · rintro ⟨a,r,b,n,h,m,rfl⟩
    rw [parsed,checked]
    exact ⟨⟨a,r,b,n,ordinary h,m,rfl⟩,h⟩

/-! ## Comparing policies on each spelling

The last parameter selects the nasal, false for ṃ and true for m.
No theorem below presupposes a preference for either. -/

def nasal (m : Bool) : Segment := if m then .bare .m else .anusvara

def form (i : Item) (u : String) (r : Route) (b m : Bool) := text i u r b (nasal m)

theorem survives (p : Policy) (i : Item) (u : String)
    (a : (u ++ "am").data.head? = some 'a') (r : Route) (b m : Bool) :
    form i u r b m ∈ run p i u ↔ Conditions p r b := by
  rw [form,run_iff,← conditions]
  constructor
  · rintro ⟨_,s,c,n,h,_,e⟩
    have o := congrArg (observe i) e
    rw [parsed,parsed,Prod.mk.injEq] at o
    obtain ⟨rfl,rfl⟩ := o
    exact h
  · intro h
    refine ⟨a,r,b,_,h,?_,rfl⟩
    rw [FordContact.labials]
    cases m <;> simp [nasal]

/-- A complete inclusion test, with a counterexample for each failed
implication supplied by the shortened i or doubled t, respectively. -/
theorem inclusion (p q : Policy) (i : Item) (u : String)
    (a : (u ++ "am").data.head? = some 'a') :
    run p i u ⊆ run q i u ↔
    (p.hiatus = true → q.hiatus = true) ∧
    (p.doubling ≠ .sakalya → q.doubling ≠ .sakalya) := by
  constructor
  · intro h
    constructor
    · intro v
      have w := (survives q i u a .apart false false).mp
        (h ((survives p i u a .apart false false).mpr ⟨.inr v,.inl rfl⟩))
      exact w.1.resolve_left (by decide)
    · intro v
      have w := (survives q i u a .glide true false).mp
        (h ((survives p i u a .glide true false).mpr ⟨.inl rfl,.inr ⟨rfl,v⟩⟩))
      exact (w.2.resolve_left (by decide)).2
  · rintro ⟨hv,hc⟩ z h
    obtain ⟨_,r,b,n,k,f,g⟩ := (run_iff ..).mp h
    obtain ⟨s,t⟩ := (conditions ..).mp k
    refine (run_iff ..).mpr ⟨a,r,b,n,(conditions ..).mpr ⟨s.imp_right hv,?_⟩,f,g⟩
    exact t.imp_right fun ⟨e,d⟩ => ⟨e,hc d⟩

theorem linked_variants (d : Doubling) (i : Item) (u : String)
    (a : (u ++ "am").data.head? = some 'a') (m : Bool) :
    form i u .glide false m ∈ run (linked d) i u ∧
    (form i u .glide true m ∈ run (linked d) i u ↔ d ≠ .sakalya) ∧
    (form i u .apart false m ∈ run (linked d) i u ↔ d = .sakalya) := by
  simp [survives _ i u a,Conditions,linked]

theorem incompatible (d : Doubling) (i : Item) (u : String)
    (a : (u ++ "am").data.head? = some 'a') (m n : Bool) :
    ¬(form i u .glide true m ∈ run (linked d) i u ∧
      form i u .apart false n ∈ run (linked d) i u) := by
  rintro ⟨x,y⟩
  exact ((linked_variants d i u a m).2.1.mp x) ((linked_variants d i u a n).2.2.mp y)

/-- The union recovers all the original spellings, including both
possible readings of m before p for every first junction. -/
theorem union (d : Doubling) (hd : d ≠ .sakalya) (i : Item) (u z : String) :
    z ∈ run (linked .sakalya) i u ∨ z ∈ run (linked d) i u ↔
    z ∈ FordContact.join (i.expected,u ++ "am","paśyati") := by
  constructor
  · rintro (h|h) <;> exact (List.mem_filter.mp h).1
  · intro h
    obtain ⟨a,r,b,n,g,m,e⟩ := (FordContact.object_iff ..).mp h
    rcases ((FordContact.possibilities ..).mp g).2 with rfl|rfl
    · refine .inr ((run_iff ..).mpr ⟨a,_,_,n,(conditions ..).mpr ?_,m,String.ext e⟩)
      exact ⟨.inl rfl,.inr ⟨rfl,hd⟩⟩
    · refine .inl ((run_iff ..).mpr ⟨a,_,_,n,(conditions ..).mpr ?_,m,String.ext e⟩)
      exact ⟨.inr rfl,.inl rfl⟩

theorem count (p : Policy) (i : Item) :
    (run p i "avatār").Nodup ∧ (run p i "avatār").length =
      2 + (if p.hiatus then 2 else 0) + (if p.doubling = .sakalya then 0 else 2) := by
  refine ⟨(FordContact.six i).1.filter _,?_⟩
  rcases p with ⟨h,d⟩
  cases i <;> cases h <;> cases d <;> decide +kernel

theorem four (d : Doubling) (i : Item) :
    (run (linked d) i "avatār").Nodup ∧ (run (linked d) i "avatār").length = 4 := by
  rw [(count ..).2]
  exact ⟨(count ..).1,by cases d <;> decide⟩

/-- Enabling both kinds of marked outputs at once requires combining
the hiatus option with a doubling policy other than Śākalya's. -/
theorem covers (p : Policy) (i : Item) (u : String)
    (a : (u ++ "am").data.head? = some 'a') :
    FordContact.join (i.expected,u ++ "am","paśyati") ⊆ run p i u ↔
      p.hiatus = true ∧ p.doubling ≠ .sakalya := by
  have h : FordContact.join (i.expected,u ++ "am","paśyati") ⊆ run p i u ↔
      run (linked .sakalya) i u ⊆ run p i u ∧
      run (linked .unrestricted) i u ⊆ run p i u := by
    constructor
    · intro t
      exact ⟨fun _ k => t (List.mem_filter.mp k).1,fun _ k => t (List.mem_filter.mp k).1⟩
    · rintro ⟨s,d⟩ z g
      exact ((union .unrestricted (by decide) i u z).mpr g).elim (@s z) (@d z)
  rw [h,inclusion _ _ i u a,inclusion _ _ i u a]
  simp [linked]

theorem controls :
    run (linked .sakalya) .cow "avatār" =
      ["gomatyavatāraṃpaśyati","gomatyavatārampaśyati",
       "gomatiavatāraṃpaśyati","gomatiavatārampaśyati"] ∧
    run (linked .unrestricted) .cow "avatār" =
      ["gomatyavatāraṃpaśyati","gomatyavatārampaśyati",
       "gomattyavatāraṃpaśyati","gomattyavatārampaśyati"] ∧
    run ⟨false,.sakalya⟩ .tree "avastār" =
      ["vṛkṣavatyavastāraṃpaśyati","vṛkṣavatyavastārampaśyati"] ∧
    run ⟨true,.unrestricted⟩ .barley "avatār" =
      FordContact.join ("yavamatī","avatāram","paśyati") ∧
    "gomattyavatāraṃpaśyati" ∈ run ⟨false,.sakatayana⟩ .cow "avatār" ∧
    "gomattyavatārampaśyati" ∈ run ⟨false,.teachers⟩ .cow "avatār" ∧
    run (linked .sakalya) .cow "rām" = [] := by
  decide +kernel

end Panini.Whole.FordSchools
