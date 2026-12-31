import Panini.Whole.GroupCount
import Panini.Whole.ParticleCase
import Panini.Whole.PrePause
import Panini.Whole.PairBoundary
import Panini.Whole.KharContinue

/-!
# A plant dvandva as a landmark or the original gift before prati

GroupCount ends at pause with a supplied case. Here the two populations
have no external case. Their joint expression is the identified landmark
or the earlier gift for which something else is returned. The very same
postposed prati first governs the inflection, then supplies its phonetic
neighbor. The two uses can be told apart from the joined phrase, even
when the analysis of the plants as a unit or as members is also unknown.

Kāśikā on the two ca readings and the grain example vrīhiyava
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
On vṛkṣaṃ prati and the distinction between original and return gift
(1.4.90 and 1.4.92 in the project's numbering)
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.91.htm
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/तृतीयः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.11.htm
The ordinary fifth-case branch is available alongside optional tasi
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.44.htm
Kāśikā on the three consonant paths
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm

Assume GroupCount's lexical classes, disjoint populations, ordinary
count readings, genders, order, unchanged inner junction and admissible
whole-stem scan. The two inner case labels are paraphrase evidence.
Group IDs and role links are supplied, with no competing kāraka demand.
Take a single contiguous prati, ordinary inflection without tasi, no
accent, optional consonant doubling or adjacent clause material. The
worked phrases combine attested patterns and are generated examples.
-/

namespace Panini.Whole.GroupRole
open Batch Certified Grammar
open B028 (Reading)
open B063 (Case Count)
open Grammar.Paradigm (Gender)

inductive Scene where
  | flash (landmark : Nat)
  | returnGift (earlier returned : Nat)
  deriving DecidableEq

structure Input where
  plants : GroupCount.Plants
  first : Coordination.Word
  last : Coordination.Word
  firstGender : B028.Gender
  lastGender : Gender
  left : Nat
  right : Nat
  stated : Option Nat := none
  groupId : Nat
  scene : Scene
  close : Bool := true

/-- Project the pre-inflection data. The structural outer slot of the old
interface is erased by the projection in `dependent`. -/
def pair (x : Input) : GroupCount.Input :=
  {plants := x.plants, first := x.first, last := x.last,
   firstGender := x.firstGender, lastGender := x.lastGender,
   left := x.left, right := x.right, stated := x.stated}

def Linked (x : Input) :=
  x.close = true ∧ match x.scene with
    | .flash k => x.groupId = k
    | .returnGift k u => x.groupId = k ∧ k ≠ u

def linked (x : Input) := x.close && match x.scene with
  | .flash k => x.groupId == k
  | .returnGift k u => x.groupId == k && k != u

theorem linked_iff (x : Input) : linked x = true ↔ Linked x := by
  cases h : x.scene <;> simp [linked,Linked,h]

def Domain (x : Input) := Linked x ∧ GroupCount.Source (pair x)

def edge : Scene → Particles.Edge
  | .flash _ => ⟨⟨.prati,.reference .landmark⟩,.base⟩
  | .returnGift .. => ⟨⟨.prati,.exchange .returnGift⟩,.base⟩

def row : Scene → Case
  | .flash _ => .acc
  | .returnGift .. => .abl

theorem governed (s : Scene) (n : Count) (c : Case) :
    Particles.choose.plan.permits (edge s) n c ↔ c = row s := by
  rw [Particles.governs]
  cases s <;> simp [edge,Particles.Active,Particles.names,Particles.external,
    B017.candidates,B017.referenceParticles,Particles.prediction,row]

theorem unique_row (s : Scene) (n : Count) :
    Particles.choose.plan.rows (edge s) (Roles.nominalCount n) = [row s] := by
  have test (c : Case) :
      Particles.choose.accept (Cases.canonical (edge s) n c) = decide (c = row s) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Particles.choose.agrees]
    exact governed s n c
  change Cases.allCases.filter (fun c =>
    Particles.choose.accept (Cases.canonical (edge s) (Cases.count (Roles.nominalCount n)) c)) = _
  simp only [Cases.back,test]
  cases s <;> rfl

def dependent (s : Scene) (q : Nominal.Request) : Construction.Input Particles.Edge :=
  ⟨edge s,q.stem,q.gender,q.count⟩

theorem fresh_case (x : Input) (r : Reading) (c : Case) :
    dependent x.scene (GroupCount.request {pair x with outer := c} r) =
      dependent x.scene (GroupCount.request (pair x) r) := rfl

def inflect (s : Scene) (q : Nominal.Request) :=
  (Particles.choose.plan.before false).outputs (dependent s q)

def inputTail (x : Input) (r : Reading) (b : String) : Nominal.Tail :=
  ⟨b,Nominal.underlying (GroupCount.agreement (pair x) r)
    (row x.scene) (GroupCount.column (pair x) r)⟩

-- connects: Panini.Whole.GroupCount | Panini.Whole.ParticleCase | inflection | The actual number of the chosen plant reading enters the prati test and gives one pre-pause ending in the governed case.
theorem inflection (x : Input) (r : Reading) (b : String)
    (h : GroupCount.Source (pair x)) (hb : Nominal.BaseOf (GroupCount.stem (pair x)) b) :
    inflect x.scene (GroupCount.request (pair x) r) = [inputTail x r b] := by
  unfold inflect
  rw [Construction.before_outputs _ _ _ b (GroupCount.column (pair x) r)
    hb (GroupCount.numbered _ _ h)]
  unfold dependent
  rw [unique_row]
  rfl

/-- Keep the result of the count and gender trial only on the two
admitted dependency types. The call to the case grammar uses the
admitted request's own stem, gender and count. -/
def prepare (x : Input) (r : Reading) : List Nominal.Tail :=
  if linked x then
    (GroupCount.branch (pair x) r).flatMap fun z => inflect x.scene z.2
  else []

def Admitted (x : Input) (r : Reading) :=
  Domain x ∧ GroupCount.ReadingOK (pair x) r

theorem prepared (x : Input) (r : Reading) (a : Admitted x r) (b : String)
    (hb : Nominal.BaseOf (GroupCount.stem (pair x)) b) :
    prepare x r = [inputTail x r b] := by
  have yes := (GroupCount.offered_iff (pair x) r).mpr ⟨a.1.2,a.2⟩
  simp only [prepare,(linked_iff x).mpr a.1.1,if_true,GroupCount.branch_eq,yes,
    List.flatMap_singleton,inflection _ _ _ a.1.2 hb]

theorem blocked (x : Input) (r : Reading) (a : ¬ Admitted x r) :
    prepare x r = [] := by
  unfold prepare
  split
  · rename_i h
    have no : ¬ GroupCount.offered (pair x) r = true := by
      intro yes
      obtain ⟨p,q⟩ := (GroupCount.offered_iff ..).mp yes
      exact a ⟨⟨(linked_iff x).mp h,p⟩,q⟩
    rw [GroupCount.branch_eq,if_neg no]
    rfl
  · rfl

theorem base_exists {x : Input} (d : Domain x) :
    ∃ b, Nominal.BaseOf (GroupCount.stem (pair x)) b :=
  d.2.2.2.2.2.2.2.2

-- connects: Panini.Whole.GroupCount | Panini.Whole.PrePause | prepare_iff | Preserve all and only licensed interpretations through case assignment and ending resolution without applying pause.
theorem prepare_iff (x : Input) (r : Reading) (t : Nominal.Tail) :
    t ∈ prepare x r ↔ Admitted x r ∧
      ∃ b, Nominal.BaseOf (GroupCount.stem (pair x)) b ∧ t = inputTail x r b := by
  constructor
  · intro h
    have a : Admitted x r := Classical.byContradiction fun u => by
      rw [blocked x r u] at h
      contradiction
    obtain ⟨b,hb⟩ := base_exists a.1
    rw [prepared x r a b hb,List.mem_singleton] at h
    exact ⟨a,b,hb,h⟩
  · rintro ⟨a,b,hb,rfl⟩
    rw [prepared x r a b hb]
    exact List.mem_singleton_self _

/-! ## The phonetic neighbor is the governing particle itself. -/

def prati : B126.Form := [.p .p,.p .r,.p .a,.p .t,.p .i]
def neighbor := prati.map B126.Phone.radical

open ConsonantChoice in
def dental :=
  (voice .t).toList.flatMap fun mid =>
    if finalVoiced {x := .t,right := neighbor,out := mid} then
      [Sound.t,.d].filter fun z => hardContact {x := mid,right := neighbor,out := z}
    else []

open ConsonantChoice in
theorem dental_iff (z : Sound) :
    z ∈ dental ↔ ∃ mid, FinalVoicedSpec {x := .t,right := neighbor,out := mid} ∧
      HardContactSpec {x := mid,right := neighbor,out := z} := by
  have p : voice .t = some .d := rfl
  have only (mid : Sound) :
      FinalVoicedSpec {x := .t,right := neighbor,out := mid} ↔ mid = .d := by
    simp [FinalVoicedSpec,Voice]
  have carOnly : HardContactSpec {x := .d,right := neighbor,out := z} → z = .t := by
    intro h
    simpa [Car] using h.2
  simp only [dental,p,Option.toList_some,List.flatMap_singleton,
    exactFinalVoiced.iff_spec,only,if_true,List.mem_filter,exactHard.iff_spec,
    exists_eq_left]
  exact and_iff_right_of_imp fun h => by simp [carOnly h]

def nasal (u : String) :=
  ([B200.Segment.anusvara,.bare .m].filter Pairs.nasalTest).map fun z =>
    u ++ (if z = .anusvara then "ṃ" else "m") ++ Ru.spell prati

theorem both_nasals (u : String) :
    nasal u = [u ++ "ṃ" ++ "prati",u ++ "m" ++ "prati"] := by
  have a := (Pairs.nasal_iff _).mpr ((Pairs.both_nasals .anusvara).mpr (.inl rfl))
  have m := (Pairs.nasal_iff _).mpr ((Pairs.both_nasals (.bare .m)).mpr (.inr rfl))
  simp only [nasal,List.filter_cons,a,m,if_true]
  rfl

def policy : Khar.Edge.Policy := ⟨Ru.chosen,Khar.tie⟩
def breath (u : String) :=
  (Khar.Edge.grammar policy).outputs {body := u, right := prati}

theorem both_breaths (u : String) :
    breath u = [u ++ "a" ++ "ḥ" ++ "prati",u ++ "a" ++ "ḫ" ++ "prati"] := by
  have h : Khar.Edge.next {body := u,right := prati} = some ⟨.p .p,some (.p .r)⟩ := rfl
  rw [breath,Khar.Edge.hard _ h]
  rfl

/-- Only the ending is inspected. The actual input tails reaching
the s branch end in as. Preserve the rest of the stem separately. -/
def attach (u : String) : List String :=
  match u.data.reverse with
  | 's' :: 'a' :: rest => breath (String.mk rest.reverse)
  | 'm' :: rest => nasal (String.mk rest.reverse)
  | 't' :: rest => dental.map fun z =>
      String.mk (rest.reverse ++ [B175.code z]) ++ Ru.spell prati
  | _ => [u ++ Ru.spell prati]

def finish (t : Nominal.Tail) :=
  (attach (Nominal.writes (Nominal.scan t.base) t.text)).map (t.base ++ ·)

/-- Independent inventory of joined endings. The coordinate gender
is the gender of the last member. Singular cases never depend on it. -/
def endings (live : Bool) (g : Gender) : Scene → Count → List String
  | .flash _, .sg => ["aṃprati","amprati"]
  | .flash _, .du => [if g = .masc then "auprati" else "eprati"]
  | .flash _, .pl =>
    [if g = .masc then "ānprati" else if live then "āṇiprati" else "āniprati"]
  | .returnGift .., .sg => ["ātprati"]
  | .returnGift .., .du => ["ābhyāṃprati","ābhyāmprati"]
  | .returnGift .., .pl => ["ebhyaḥprati","ebhyaḫprati"]

-- connects: Panini.Whole.PairBoundary | Panini.Whole.KharContinue | junction | The two p-initial nasal realizations move from singular to dual when the same particle switches uses, and the plural ablative gives both breaths before pr.
theorem junction (live : Bool) (g : Gender) (s : Scene) (n : Count) :
    attach (Nominal.writes live (Nominal.underlying g (row s) n)) =
      endings live g s n := by
  have a : attach "am" = ["aṃprati","amprati"] := both_nasals "a"
  have b : attach "ābhyām" = ["ābhyāṃprati","ābhyāmprati"] := both_nasals "ābhyā"
  have c : attach "ebhyas" = ["ebhyaḥprati","ebhyaḫprati"] := both_breaths "ebhy"
  have d : attach "āt" = ["ātprati"] := by
    have k : dental = [.t] := by
      have t : Sound.t ∈ dental := (dental_iff _).mpr
        ⟨.d,(ConsonantChoice.exactFinalVoiced.iff_spec _).mp rfl,
          (ConsonantChoice.exactHard.iff_spec _).mp rfl⟩
      have one : dental.length = 1 := rfl
      obtain ⟨out,h⟩ := List.length_eq_one_iff.mp one
      rw [h,List.mem_singleton] at t
      exact h.trans (by rw [t])
    change dental.map (fun z => String.mk (['ā'] ++ [B175.code z]) ++ Ru.spell prati) = _
    rw [k]
    rfl
  cases s <;> cases n <;> cases g <;> cases live <;>
    first | exact a | exact b | exact c | exact d | rfl

def forms (x : Input) (r : Reading) (b : String) :=
  (endings (Nominal.scan b) x.lastGender x.scene (GroupCount.column (pair x) r)).map (b ++ ·)

theorem deliver (x : Input) (r : Reading) (b : String) :
    finish (inputTail x r b) = forms x r b := by
  simp only [finish,inputTail,junction,forms]
  cases r
  · cases x.scene <;> rfl
  · rfl

def branch (x : Input) (r : Reading) := (prepare x r).flatMap finish

def Licensed (x : Input) (r : Reading) (w : String) :=
  Admitted x r ∧ ∃ b, Nominal.BaseOf (GroupCount.stem (pair x)) b ∧ w ∈ forms x r b

theorem branch_iff (x : Input) (r : Reading) (w : String) :
    w ∈ branch x r ↔ Licensed x r w := by
  rw [branch,List.mem_flatMap]
  constructor
  · rintro ⟨t,ht,hw⟩
    obtain ⟨a,b,hb,rfl⟩ := (prepare_iff ..).mp ht
    rw [deliver] at hw
    exact ⟨a,b,hb,hw⟩
  · rintro ⟨a,b,hb,hw⟩
    exact ⟨_,(prepare_iff ..).mpr ⟨a,b,hb,rfl⟩,by rwa [deliver]⟩

def run (x : Input) :=
  [Reading.collective,.coordinate].flatMap fun r =>
    (branch x r).map fun w => (r,w)

-- connects: Panini.Whole.GroupCount | Panini.Whole.ParticleCase | sound_complete | Both the default landmark and overriding original-gift interpretation of prati carry every eligible group reading to exactly its continuous phrase spellings.
theorem sound_complete (x : Input) (r : Reading) (w : String) :
    (r,w) ∈ run x ↔ Licensed x r w := by
  have both : r ∈ [Reading.collective,.coordinate] := by cases r <;> decide
  unfold run
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s,_,h⟩
    obtain ⟨u,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (branch_iff ..).mp m
  · intro h
    exact ⟨r,both,List.mem_map.mpr ⟨w,(branch_iff ..).mpr h,rfl⟩⟩

theorem continues (x : Input) (r : Reading) :
    (∃ w, (r,w) ∈ run x) ↔ Admitted x r := by
  constructor
  · rintro ⟨w,h⟩
    exact ((sound_complete ..).mp h).1
  · intro h
    obtain ⟨b,hb⟩ := base_exists h.1
    have ne : forms x r b ≠ [] := by
      unfold forms
      cases x.scene <;> cases GroupCount.column (pair x) r <;> simp [endings]
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨w,(sound_complete ..).mpr ⟨h,b,hb,hw⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ r w, Licensed x r w := by
  constructor
  · intro h
    obtain ⟨r,_,_,a,_⟩ := (GroupCount.progress _).mp h.2
    obtain ⟨w,hw⟩ := (continues x r).mpr ⟨h,a⟩
    exact ⟨r,w,(sound_complete ..).mp hw⟩
  · rintro ⟨_,_,a,_⟩
    exact a.1

def grammar : Pass Input Reading String :=
  ⟨Domain,Licensed,run,sound_complete,progress⟩

theorem productive (x : Input) : run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-! ## Cardinalities and recovery in continuous speech -/

def width : Scene → Reading → Nat
  | .flash _, .collective | .returnGift .., .coordinate => 2
  | _, _ => 1

def accepts (x : Input) (r : Reading) :=
  linked x && GroupCount.offered (pair x) r

theorem accepts_iff (x : Input) (r : Reading) :
    accepts x r = true ↔ Admitted x r := by
  rw [accepts,Bool.and_eq_true,linked_iff,GroupCount.offered_iff,Admitted,Domain,and_assoc]

theorem size (x : Input) (r : Reading) :
    (branch x r).length = if accepts x r then width x.scene r else 0 := by
  split
  · rename_i yes
    have a := (accepts_iff ..).mp yes
    obtain ⟨b,hb⟩ := base_exists a.1
    rw [branch,prepared x r a b hb,List.flatMap_singleton,deliver,forms,List.length_map]
    cases x.scene <;> cases r <;> simp only [GroupCount.column,width]
    all_goals first | rfl | split <;> rfl
  · rename_i no
    rw [branch,blocked x r (mt (accepts_iff ..).mpr no)]
    rfl

/-- Two interpretation trials, at most one gender, governed case and
pre-pause tail per trial. The trial with two spellings switches as the
role changes. The finite passes never send a contact back to inflection. -/
theorem bound (x : Input) :
    (run x).length ≤ 3 ∧ ((run x).length = 3 ↔
      Admitted x .collective ∧ Admitted x .coordinate) := by
  simp only [run,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil,Nat.add_zero,size,← accepts_iff]
  cases accepts x .collective <;> cases accepts x .coordinate <;> cases x.scene <;>
    simp [width]

private theorem common (live : Bool) (g : Gender) (s t : Scene) (n k : Count) :
    ((endings live g s n).any fun u => (endings live g t k).contains u) =
      (row s == row t && n == k) := by
  cases s <;> cases t <;> cases n <;> cases k <;> cases g <;> cases live <;> rfl

private theorem cancel (b u v : String) (h : b ++ u = b ++ v) : u = v := by
  have e := congrArg String.data h
  simp only [String.data_append] at e
  exact congrArg String.mk (List.append_inj_right e rfl)

/-- For the same plant analysis, the joined string identifies the
governed case *and* the surviving interpretation. No claim that it
identifies the discourse entities themselves. -/
theorem recover {x y : Input} (same : pair x = pair y) {r s : Reading} {w : String}
    (p : (r,w) ∈ run x) (q : (s,w) ∈ run y) :
    row x.scene = row y.scene ∧ r = s := by
  obtain ⟨_,a,ha,pa⟩ := (sound_complete ..).mp p
  obtain ⟨_,b,hb,pb⟩ := (sound_complete ..).mp q
  rw [← same] at hb
  have ab : a = b :=
    Option.some.inj (((Nominal.parse_iff ..).mpr ha).symm.trans ((Nominal.parse_iff ..).mpr hb))
  subst b
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp pa
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp pb
  have uv := cancel a u v (eu.trans ev.symm)
  subst v
  have genders : x.lastGender = y.lastGender := congrArg GroupCount.Input.lastGender same
  rw [← genders,← same] at hv
  have h := common (Nominal.scan a) x.lastGender x.scene y.scene
    (GroupCount.column (pair x) r) (GroupCount.column (pair x) s)
  have eq := h.symm.trans (List.any_eq_true.mpr ⟨u,hu,List.contains_iff_mem.mpr hv⟩)
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at eq
  refine ⟨eq.1,?_⟩
  have k := eq.2
  cases r <;> cases s <;> simp only [GroupCount.column] at k <;>
    first | rfl | split at k <;> contradiction

/-- A pause spelling cannot in general be concatenated with prati.
The collective ablative loses its voiced alternative before p. -/
-- connects: Panini.Whole.GroupCount | Panini.Certified.ConsonantChoice | pause_obstruction | A valid isolated ād has no continuation by simple concatenation, whereas āt is obtained after jaś and car.
theorem pause_obstruction (x : Input) (b : String)
    (a : Admitted x .collective) (hb : Nominal.BaseOf (GroupCount.stem (pair x)) b)
    (k : row x.scene = .abl) :
    GroupCount.Realized {pair x with outer := .abl} .collective (b ++ "ād") ∧
    (.collective,b ++ "ātprati") ∈ run x ∧
    (.collective,b ++ "ādprati") ∉ run x := by
  have e : branch x .collective = [b ++ "ātprati"] := by
    rw [branch,prepared x _ a b hb,List.flatMap_singleton,deliver,forms]
    cases h : x.scene <;> rw [h] at k
    · contradiction
    · rfl
  have wrong : b ++ "ādprati" ≠ b ++ "ātprati" :=
    fun h => (by decide : "ādprati" ≠ "ātprati") (cancel _ _ _ h)
  rw [GroupCount.realized_iff,sound_complete,sound_complete,← branch_iff,
    ← branch_iff,e,List.mem_singleton,List.mem_singleton]
  refine ⟨⟨a.1.2,a.2,b,hb,?_⟩,rfl,wrong⟩
  change b ++ "ād" ∈ Paradigm.forms b .neuter .abl .sg
  rw [Paradigm.forms,Paradigm.tails,(Paradigm.ablative_pause _).2.2]
  cases (Integration.Retroflex.nasalAfter b == 'R') <;>
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

def grain : Input :=
  {plants := .grain,first := ⟨7,"vrīhi",some .nom⟩,last := ⟨8,"yava",some .nom⟩,
   firstGender := .masc,lastGender := .masc,left := 4,right := 6,
   groupId := 10,scene := .flash 10}

def gift : Input := {grain with scene := .returnGift 10 12}

theorem witness :
    grammar.outputs grain = ["vrīhiyavaṃprati","vrīhiyavamprati","vrīhiyavānprati"] ∧
    grammar.outputs gift = ["vrīhiyavātprati","vrīhiyavebhyaḥprati","vrīhiyavebhyaḫprati"] ∧
    grammar.outputs {grain with left := 1,right := 1} = ["vrīhiyavauprati"] ∧
    grammar.outputs {gift with left := 1,right := 1} =
      ["vrīhiyavābhyāṃprati","vrīhiyavābhyāmprati"] := by decide +kernel

theorem controls :
    grammar.outputs {grain with stated := some 10} = ["vrīhiyavānprati"] ∧
    grammar.outputs {grain with stated := some 9} = [] ∧
    grammar.outputs {gift with scene := .returnGift 12 10} = [] ∧
    grammar.outputs {gift with scene := .returnGift 10 10} = [] ∧
    grammar.outputs {grain with close := false} = [] ∧
    "vrīhiyavādprati" ∉ grammar.outputs gift ∧
    "vrīhiyavānprati" ∉ grammar.outputs gift := by decide +kernel

end Panini.Whole.GroupRole
