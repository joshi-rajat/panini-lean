import Panini.Certified.Coordination
import Panini.Certified.LexicalNumber
import Panini.Whole.Nominal

/-!
# One stand of plants or its members?

For a coordinated pair of tree, grass or grain designations, recover
the readings before assigning a grammatical count. Two populations can
be presented either as one collection or by enumeration. One of each
does not meet the population condition. A recited combination such as
darbha-śara has a specific prescription. An overt **exact** quantity
of the constituents is a subsequent restriction on the incoming set.

* Kāśikā on the two joint ca senses, including plakṣanyagrodhau
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
* Kāśikā and Nyāsa on the precise recitation, including darbhaśara
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.11.htm
* The population proviso and its contrasts in the same lexical families
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
* The subsequent restriction acts on what was eligible for unit treatment
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm
* Gender of the whole, according to the reading actually retained
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm

Scope is the joined branch of a joint expression with two ordered,
nonsynonymous, specific designations of the indicated common class.
Both designate disjoint sets of concrete plants, one of each or at least
three of each, with ordinary source number. This leaves no independent
generic intention under 2.4.6. No single-survivor, other exceptional
gender, approximate numeral, or interpretation of the numeral itself.
Exact quantity always means the combined cardinality of the member
referents, even when the unqualified expression permits a collective.
The words carry their analyzed nominal supports. The external case is
assigned separately. Membership in a plant class, the lexical genders,
the legitimacy of member order and the unchanged internal junction are
supplied, with no extra compound suffix. Use only ordinary short-a
finals where the Whole.Nominal whole-stem nasal scan is appropriate.
This is an analysis of inflection at pause, without accent. Rejection
excludes this route alone.
-/

namespace Panini.Whole.GroupCount

open Batch Certified
open B028 (Reading)
open Grammar.Paradigm (Gender)

inductive Plants where
  | tree | grass | grain

def family : Plants → LexicalNumber.Family
  | .tree => .tree
  | .grass => .grass
  | .grain => .grain

structure Input where
  plants : Plants
  first : Coordination.Word
  last : Coordination.Word
  firstGender : B028.Gender
  lastGender : Gender
  left : Nat
  right : Nat
  stated : Option Nat := none
  outer : B063.Case := .nom

def stem (x : Input) := x.first.key ++ x.last.key
def total (x : Input) := x.left + x.right
def Populations (x : Input) := 3 ≤ x.left ∧ 3 ≤ x.right
def Recited (x : Input) := stem x ∈ CompoundGender.gavashva

/-- An overt amount must match the two sets. Mere knowledge of both
cardinalities in the analysis does not count as expressing the amount. -/
def Source (x : Input) :=
  (∃ c, x.first.vibhakti = some c ∧ x.last.vibhakti = some c) ∧
  x.first.id ≠ x.last.id ∧ x.first.key ≠ x.last.key ∧
  x.first.key ≠ "" ∧ x.last.key ≠ "" ∧
  ((x.left = 1 ∧ x.right = 1) ∨ Populations x) ∧
  (x.stated = none ∨ x.stated = some (total x)) ∧
  ∃ b, Nominal.BaseOf (stem x) b

def ReadingOK (x : Input) : Reading → Prop
  | .collective => x.stated = none ∧ (Recited x ∨ Populations x)
  | .coordinate => x.stated ≠ none ∨ ¬Recited x

def amount (x : Input) : Reading → Nat
  | .collective => 1
  | .coordinate => total x

def agreement (x : Input) : Reading → Gender
  | .collective => .neuter
  | .coordinate => x.lastGender

def request (x : Input) (r : Reading) : Nominal.Request :=
  ⟨stem x,agreement x r,x.outer,amount x r⟩

def Analysis (x : Input) (r : Reading) (q : Nominal.Request) :=
  Source x ∧ ReadingOK x r ∧ q = request x r

/-! ## The two members supply both lexical and occurrence evidence. -/

def term (p : Plants) (w : Coordination.Word) (n : Nat) : LexicalNumber.Term :=
  {key := .other w.key, family := family p, individuals := true,
   population := decide (3 ≤ n)}

def group (x : Input) : LexicalNumber.Group :=
  ⟨.dvandva,term x.plants x.first x.left,term x.plants x.last x.right,[]⟩

def citation (x : Input) : CompoundGender.Citation :=
  ⟨.dvandva,stem x,if total x = 2 then .dual else .plural⟩

def fixed (x : Input) := CompoundGender.check (CompoundGender.citedActions .fixed)
  ⟨citation x,.collective⟩

def optional (x : Input) := CompoundGender.check LexicalNumber.option ⟨group x,.collective⟩

theorem fixed_iff (x : Input) : fixed x = true ↔ Recited x := by
  rw [fixed,CompoundGender.exactGavashva.iff_spec]
  simp [CompoundGender.fixedSpec,citation,Recited,← List.mem_iff_append]

theorem optional_iff (x : Input) : optional x = true ↔ Populations x := by
  rw [optional,LexicalNumber.exactChoices.iff_spec]
  cases h : x.plants <;>
    simp [LexicalNumber.Options,LexicalNumber.Named,LexicalNumber.pair,
      LexicalNumber.RelatedGroup,LexicalNumber.terms,LexicalNumber.Usable,
      LexicalNumber.Pop,group,term,family,h,Populations,and_assoc]

/-- An enumeration remains possible by ordinary coordination when
neither collective prescription applies. -/
def incoming (x : Input) : List Reading :=
  if fixed x then [.collective]
  else if optional x then [.collective,.coordinate] else [.coordinate]

-- connects: Panini.Certified.CompoundGender | Panini.Certified.LexicalNumber | incoming_iff | The recited junction defeats the class option, while one of each lacks the population license.
theorem incoming_iff (x : Input) :
    (.collective ∈ incoming x ↔ Recited x ∨ Populations x) ∧
    (.coordinate ∈ incoming x ↔ ¬Recited x) := by
  cases f : fixed x <;> cases o : optional x <;>
    simp [incoming,← fixed_iff,← optional_iff,f,o]

def qualify (x : Input) : List Reading :=
  match x.stated with
  | none => incoming x
  | some k =>
    if .collective ∈ incoming x then
      CompoundGender.countActions .exactAmount ⟨.dvandva,incoming x,.exactAmount k⟩
    else incoming x

theorem qualified_iff (x : Input) (r : Reading) : r ∈ qualify x ↔ ReadingOK x r := by
  unfold qualify
  cases e : x.stated with
  | none =>
    cases r <;> simp [ReadingOK,e,(incoming_iff x).1,(incoming_iff x).2]
  | some k =>
    by_cases h : .collective ∈ incoming x
    · simp only [if_pos h]
      have gate := CompoundGender.exactCount.iff_spec
        ⟨⟨.dvandva,incoming x,.exactAmount k⟩,r⟩
      rw [CompoundGender.check_iff] at gate
      rw [gate]
      cases r <;> simp [CompoundGender.countSpec,← List.mem_iff_append,h,ReadingOK,e]
    · have off : ¬Recited x := fun p => h ((incoming_iff x).1.mpr (.inl p))
      have yes := (incoming_iff x).2.mpr off
      cases r <;> simp [ReadingOK,e,h,yes]

def joint (x : Input) (r : Reading) :=
  Coordination.coordinate
    ⟨⟨[x.first,x.last],some (if r = .collective then .samahara else .itaretara)⟩,
      .join .dvandva [x.first.id,x.last.id]⟩

def supported (x : Input) (r : Reading) :=
  joint x r && x.first.vibhakti == x.last.vibhakti &&
  x.first.id != x.last.id && x.first.key != x.last.key &&
  x.first.key != "" && x.last.key != "" &&
  ((x.left == 1 && x.right == 1) || (decide (3 ≤ x.left) && decide (3 ≤ x.right))) &&
  (x.stated == none || x.stated == some (total x)) &&
  (Integration.Retroflex.base? (stem x)).isSome

theorem supported_iff (x : Input) (r : Reading) : supported x r = true ↔ Source x := by
  have shared :
      (joint x r = true ∧ x.first.vibhakti = x.last.vibhakti) ↔
        ∃ c, x.first.vibhakti = some c ∧ x.last.vibhakti = some c := by
    unfold joint
    rw [Coordination.exactCoordination.iff_spec]
    cases r <;> cases a : x.first.vibhakti <;> cases b : x.last.vibhakti <;>
      simp [Coordination.coordinateSpec,Coordination.Many,Coordination.Choice,a,b,eq_comm]
  simp only [supported,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Option.isSome_iff_exists,Nominal.parse_iff,shared,Source,Populations,
    and_assoc]

def offered (x : Input) (r : Reading) := supported x r && (qualify x).contains r

-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundGender | offered_iff | Nominal supports and the ca sense of the surviving interpretation are checked on the two occurrences whose amount is qualified.
theorem offered_iff (x : Input) (r : Reading) :
    offered x r = true ↔ Source x ∧ ReadingOK x r := by
  rw [offered,Bool.and_eq_true,supported_iff,List.contains_iff_mem,qualified_iff]

/-! ## Compute the available gender from the retained construction. -/

def liftGender : Gender → B028.Gender
  | .neuter => .neuter
  | .masc => .masc

def grants (x : Input) (r : Reading) (g : Gender) : Bool :=
  match r with
  | .collective =>
    CompoundGender.check LexicalNumber.genderChoices
      ⟨⟨.aggregate,.shortA,false⟩,⟨liftGender g,false⟩⟩
  | .coordinate =>
    CompoundGender.check LexicalNumber.copyLast
      ⟨⟨.enumerate,.other,false,[x.firstGender,liftGender x.lastGender]⟩,liftGender g⟩

theorem grants_iff (x : Input) (r : Reading) (g : Gender) :
    grants x r g = true ↔ g = agreement x r := by
  cases r with
  | collective =>
    rw [grants,LexicalNumber.exactAggregate.iff_spec]
    cases g <;> simp [LexicalNumber.GenderChoices,liftGender,agreement]
  | coordinate =>
    rw [grants,LexicalNumber.exactFinal.iff_spec]
    have last (a b c : B028.Gender) :
        (∃ y ys, [a,b] = (y :: ys) ++ [c]) ↔ c = b := by
      constructor
      · rintro ⟨y,ys,h⟩
        have z : [a,b].getLast? = some c := List.getLast?_eq_some_iff.mpr ⟨y :: ys,h⟩
        exact (Option.some.inj z).symm
      · rintro rfl
        exact ⟨a,[],rfl⟩
    simp only [LexicalNumber.Copies,last,agreement]
    cases h : x.lastGender <;> cases g <;> simp [liftGender]

def branch (x : Input) (r : Reading) : List (Reading × Nominal.Request) :=
  if offered x r then
    ([Gender.neuter,.masc].filter (grants x r)).map fun g =>
      (r,⟨stem x,g,x.outer,amount x r⟩)
  else []

theorem branch_eq (x : Input) (r : Reading) :
    branch x r = if offered x r then [(r,request x r)] else [] := by
  unfold branch
  split
  · have test (g : Gender) : grants x r g = decide (g = agreement x r) := by
      rw [Bool.eq_iff_iff,grants_iff,decide_eq_true_eq]
    cases h : agreement x r <;> simp [List.filter,test,h,request]
  · rfl

def choose (x : Input) := branch x .collective ++ branch x .coordinate

theorem choose_iff (x : Input) (r : Reading) (q : Nominal.Request) :
    (r,q) ∈ choose x ↔ Analysis x r q := by
  have mem (s : Reading) :
      (r,q) ∈ branch x s ↔ r = s ∧ offered x s = true ∧ q = request x s := by
    rw [branch_eq]
    split <;> simp_all
  rw [choose,List.mem_append,mem,mem,offered_iff,offered_iff]
  cases r <;> simp [Analysis,and_assoc]

theorem progress (x : Input) : Source x ↔ ∃ r q, Analysis x r q := by
  constructor
  · intro h
    by_cases a : x.stated = none
    · by_cases b : Recited x
      · exact ⟨.collective,_,h,⟨a,.inl b⟩,rfl⟩
      · exact ⟨.coordinate,_,h,.inr b,rfl⟩
    · exact ⟨.coordinate,_,h,.inl a,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def interpretation : Pass Input Reading Nominal.Request :=
  ⟨Source,Analysis,choose,choose_iff,progress⟩

theorem enough (x : Input) (h : Source x) : 2 ≤ total x := by
  rcases h.2.2.2.2.2.1 with ⟨l,r⟩ | ⟨l,r⟩ <;> unfold total <;> omega

theorem feeds : interpretation.Feeds (Nominal.grammar false) := by
  rintro x r q ⟨h,_,rfl⟩
  change Nominal.Domain (request x r)
  refine ⟨h.2.2.2.2.2.2.2,?_⟩
  have bound := enough x h
  cases r <;> simp only [request,amount] <;> omega

abbrev Trace := Reading × Nominal.Request × Nominal.History
def grammar : Pass Input Trace String :=
  interpretation.chain (Nominal.grammar false) feeds

def Licenses (x : Input) (t : Trace) (w : String) :=
  Analysis x t.1 t.2.1 ∧ Nominal.Licenses t.2.1 t.2.2 w

-- connects: Panini.Certified.LexicalNumber | Panini.Whole.Nominal | sound_complete | The selected reading supplies both grammatical count and gender to the full inflection history of the joined stem.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ grammar.run x ↔ Licenses x t w :=
  grammar.checked x t w

theorem productive (x : Input) : grammar.run x ≠ [] ↔ Source x :=
  (grammar.productive x).symm

theorem continues (x : Input) (r : Reading) (q : Nominal.Request)
    (h : Analysis x r q) : ∃ t w, ((r,q,t),w) ∈ grammar.run x :=
  interpretation.continues (Nominal.grammar false) feeds ((choose_iff x r q).mpr h)

/-! ## Cardinalities, termination and visible contrasts -/

def column (x : Input) : Reading → B063.Count
  | .collective => .sg
  | .coordinate => if total x = 2 then .du else .pl

theorem numbered (x : Input) (r : Reading) (h : Source x) :
    Nominal.Numbered (amount x r) (column x r) := by
  cases r with
  | collective => rfl
  | coordinate =>
    have lo := enough x h
    simp only [amount,column]
    split <;> simp only [Nominal.Numbered] <;> omega

def words (x : Input) (r : Reading) :=
  if offered x r then (Nominal.grammar false).outputs (request x r) else []

theorem outputs (x : Input) :
    grammar.outputs x = words x .collective ++ words x .coordinate := by
  rw [grammar,Pass.outputs_chain]
  change ((choose x).map Prod.snd).flatMap _ = _
  rw [choose,branch_eq,branch_eq]
  cases a : offered x .collective <;> cases b : offered x .coordinate <;>
    simp [words,a,b]

theorem word_count (x : Input) (r : Reading) :
    (words x r).length =
      if offered x r then if r = .collective ∧ x.outer = .abl then 2 else 1 else 0 := by
  unfold words
  split
  · rename_i hr
    have h := ((offered_iff x r).mp hr).1
    obtain ⟨b,hb⟩ := h.2.2.2.2.2.2.2
    rw [Pass.outputs,List.length_map,
      Nominal.multiplicity false _ b (column x r) hb (numbered x r h)]
    cases r <;> simp [request,column]
    split <;> simp
  · rfl

/-- Two fixed reading trials and two gender tests per admitted reading.
All imported computations are total. Only a collective ablative can
have a second pause spelling. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 3 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,outputs,List.length_append,
    word_count,word_count]
  simp only [true_and,not_false_eq_true,reduceCtorEq,false_and,if_false]
  cases offered x .collective <;> cases offered x .coordinate <;>
    by_cases h : x.outer = .abl <;> simp [h]

def Realized (x : Input) (r : Reading) (w : String) :=
  ∃ q h, ((r,q,h),w) ∈ grammar.run x

-- connects: Panini.Whole.Nominal | Panini.Grammar.Paradigm | realized_iff | Project the complete history to the spellings of exactly the gender and grammatical column determined by the constituent counts.
theorem realized_iff (x : Input) (r : Reading) (w : String) :
    Realized x r w ↔ Source x ∧ ReadingOK x r ∧
      ∃ b, Nominal.BaseOf (stem x) b ∧ w ∈
        Grammar.Paradigm.forms b (agreement x r) x.outer (column x r) := by
  have spell (hs : Source x) (b : String) (hb : Nominal.BaseOf (stem x) b) :
      (∃ h, Nominal.Licenses (request x r) h w) ↔
        w ∈ Grammar.Paradigm.forms b (agreement x r) x.outer (column x r) := by
    rw [← Nominal.words false,Nominal.agreement]
    simp [Grammar.Paradigm.derive?,request,(Nominal.parse_iff _ _).mpr hb,
      (Nominal.column _ _).mpr (numbered x r hs)]
  constructor
  · rintro ⟨q,h,hw⟩
    obtain ⟨⟨hs,hr,hq⟩,hn⟩ := (sound_complete x (r,q,h) w).mp hw
    obtain ⟨b,hb⟩ := hs.2.2.2.2.2.2.2
    refine ⟨hs,hr,b,hb,(spell hs b hb).mp ⟨h,?_⟩⟩
    change q = request x r at hq
    subst q
    exact hn
  · rintro ⟨hs,hr,b,hb,hw⟩
    obtain ⟨h,hn⟩ := (spell hs b hb).mpr hw
    exact ⟨_,h,(sound_complete x (r,request x r,h) w).mpr ⟨⟨hs,hr,rfl⟩,hn⟩⟩

open Grammar.Paradigm (tails)

private theorem noCommonTail (live : Bool) (g : Gender) (c : B063.Case) (n : B063.Count)
    (h : n ≠ .sg) :
    ((tails .neuter live c .sg).any fun t => (tails g live c n).contains t) = false := by
  cases n with
  | sg => contradiction
  | du | pl => cases live <;> cases g <;> cases c <;> decide +kernel

/-- At the same external case the number change survives pause, even
if the lexical final already has neuter gender. -/
theorem distinct (x : Input) (w : String) :
    Realized x .collective w → ¬Realized x .coordinate w := by
  rw [realized_iff,realized_iff]
  rintro ⟨_,_,a,ha,ca⟩ ⟨_,_,b,hb,cb⟩
  have same : a = b :=
    Option.some.inj (((Nominal.parse_iff _ _).mpr ha).symm.trans
      ((Nominal.parse_iff _ _).mpr hb))
  subst b
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp ca
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp cb
  have e : a ++ u = a ++ v := eu.trans ev.symm
  have d := congrArg String.data e
  simp only [String.data_append] at d
  have uv : u = v := congrArg String.mk (List.append_inj_right d rfl)
  subst v
  have different : column x .coordinate ≠ .sg := by
    simp only [column]
    split <;> decide
  have no := noCommonTail (Integration.Retroflex.nasalAfter a == 'R')
    x.lastGender x.outer (column x .coordinate) different
  have conflict : ((tails .neuter (Integration.Retroflex.nasalAfter a == 'R') x.outer .sg).any
      fun t => (tails x.lastGender (Integration.Retroflex.nasalAfter a == 'R')
        x.outer (column x .coordinate)).contains t) = true :=
    List.any_eq_true.mpr ⟨u,hu,List.contains_iff_mem.mpr hv⟩
  exact Bool.false_ne_true (no.symm.trans conflict)

/-! The same kuśa and kāśa supports give three different nominative
forms. The exact ten is a restriction experiment on the commentary
pair. The explicit numeral itself is outside the output. -/

def grasses : Input :=
  {plants := .grass,first := ⟨7,"kuśa",some .nom⟩,last := ⟨8,"kāśa",some .nom⟩,
   firstGender := .masc,lastGender := .masc,left := 4,right := 6}

def recitation : Input :=
  {grasses with first := ⟨7,"darbha",some .nom⟩,last := ⟨8,"śara",some .nom⟩}

theorem contrasts :
    grammar.outputs grasses = ["kuśakāśam","kuśakāśāḥ"] ∧
    grammar.outputs {grasses with left := 1,right := 1} = ["kuśakāśau"] ∧
    grammar.outputs {grasses with stated := some 10} = ["kuśakāśāḥ"] ∧
    grammar.outputs recitation = ["darbhaśaram"] ∧
    grammar.outputs {grasses with outer := .abl} =
      ["kuśakāśāt","kuśakāśād","kuśakāśebhyaḥ"] := by decide +kernel

theorem controls :
    grammar.outputs {grasses with stated := some 9} = [] ∧
    grammar.outputs {grasses with first.vibhakti := none} = [] ∧
    grammar.outputs {grasses with first.id := 8} = [] ∧
    grammar.outputs {grasses with last.key := "kuśa"} = [] ∧
    grammar.outputs {grasses with last.key := "kāśī"} = [] := by decide +kernel

end Panini.Whole.GroupCount
