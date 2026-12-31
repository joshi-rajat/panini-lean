import Panini.Whole.GenitiveJoin
import Panini.Whole.EndingSources
import Panini.Whole.CompoundEnd
import Panini.Certified.Sandhi

/-!
# How ardha changes position and what happens at the two junctions

The Kāśikā calls 2.2.2 an exception to genitive compounding. Use this
reading, including the one-whole condition, in preference to the later
discussion questioning the need for a separate rule. Compare the
Bālamanoramā on 2.2.2 for grāmārdha. The amount of an ordinary masculine
portion need not be half. A malformed *neuter* half analysis cannot
fall back to this different lexical sense.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.2.htm

We take two linked subantas, the whole in the genitive, with distinct
part and whole referents, both quantities strictly positive in the same
units. The equal-part reading admits five whole stems. The ordinary
masculine reading is restricted to the two cited settlements. The same
two occurrences feed both proposals. The separate plan records their
input order, without claims about the linearization of free phrases.

For the joined branch take ordinary loss of the internal case endings
as given, no following derivation, no other samāsānta or exceptional
junctions. Kāśikā 5.4.100–101 connects the half construction to nau
and khārī. Use the long ī option in the Bālamanoramā's unaffixed
ardhakhārī. Ṭac triggers the ordinary bha edit and marker deletion.
The two vowel contacts in scope are au + a and a + a. We output SLP1
stems before inflection. We make no claim about gender of the result,
accent, other part terms, dvigu, or external sandhi.
https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

namespace Panini.Whole.HalfJoin
open Certified Coordination
open Batch.B022 (Gender)
open Batch.B023 (Vibhakti)

inductive Noun where
  | boat | measure | pepper | village | city
  deriving DecidableEq

def citation : Noun → String
  | .boat => "nau" | .measure => "khārī" | .pepper => "pippalī"
  | .village => "grāma" | .city => "nagara"

def slp : Noun → String
  | .boat => "nO" | .measure => "KArI" | .pepper => "pippalI"
  | .village => "grAma" | .city => "nagara"

structure Input where
  part : Word
  id : Nat
  noun : Noun
  cas : Option Vibhakti
  links : List (Nat × Nat)
  partRef : Nat
  wholeRef : Nat
  source : Option Nat
  wholes : List Nat
  gender : Gender
  amount : Nat
  remaining : Nat

def whole (i : Input) : Word := ⟨i.id,citation i.noun,i.cas⟩
def pair (i : Input) : Pair := ⟨i.part,whole i,i.links⟩
def partition (i : Input) : Partition :=
  ⟨pair i,i.source,i.wholes,i.gender,i.amount,i.remaining⟩

def gen (i : Input) : CompoundLimits.Gen :=
  {pair := ⟨whole i,i.part,i.links⟩, dependentRef := i.wholeRef, headRef := i.partRef}

def Context (i : Input) : Prop :=
  Supported (pair i) ∧ i.cas = some .gen ∧ i.part.key = "ardha" ∧
  i.wholeRef ≠ i.partRef ∧ i.source = some i.wholeRef ∧ i.wholes = [i.wholeRef] ∧
  0 < i.amount ∧ 0 < i.remaining

def Equal (i : Input) := i.gender = .neuter ∧ i.amount = i.remaining
def Ordinary (i : Input) :=
  i.gender = .masculine ∧ (i.noun = .village ∨ i.noun = .city)

def Domain (i : Input) := Context i ∧ (Equal i ∨ Ordinary i)

def unjoined (i : Input) := Plan.separate [i.part.id,i.id]
def direct (i : Input) := Plan.join .tatpurusa [i.part.id,i.id]
def reversePlan (i : Input) := Plan.join .tatpurusa [i.id,i.part.id]

theorem default_iff (i : Input) :
    reversePlan i ∈ GenitiveJoin.plans (gen i) ↔
      (Supported (pair i) ∧ i.cas = some .gen) ∧ i.wholeRef ≠ i.partRef := by
  change GenitiveJoin.joined (gen i) ∈ _ ↔ _
  rw [GenitiveJoin.join_iff]
  have swap : Supported (gen i).pair ↔ Supported (pair i) := by
    simp only [Supported,gen,pair]
    constructor
    · rintro ⟨d,a,b,h⟩
      exact ⟨Ne.symm d,b,a,h.symm⟩
    · rintro ⟨d,a,b,h⟩
      exact ⟨Ne.symm d,b,a,h.symm⟩
  rw [CompoundLimits.Source,swap]
  simp [GenitiveJoin.Barred,GenitiveJoin.Withheld,GenitiveJoin.Present,
    GenitiveJoin.Place,CompoundLimits.Restricted,gen,whole,ne_comm]

def ready (i : Input) :=
  (GenitiveJoin.plans (gen i)).contains (reversePlan i) &&
  i.part.key == "ardha" && i.source == some i.wholeRef && i.wholes == [i.wholeRef] &&
  i.amount != 0 && i.remaining != 0

theorem ready_iff (i : Input) : ready i = true ↔ Context i := by
  simp only [ready,Bool.and_eq_true,List.contains_iff_mem,default_iff,beq_iff_eq,
    bne_iff_ne,Context,Nat.pos_iff_ne_zero,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => and_left_comm

def first (i : Input) := partStep equalPart .optional ⟨partition i,direct i⟩

theorem first_iff (i : Input) (h : Context i) : first i = true ↔ Equal i := by
  obtain ⟨s,_,key,_,src,ws,pos,_⟩ := h
  have one : PartOf (partition i) := ⟨s,i.wholeRef,src,ws⟩
  have choice : Choice .tatpurusa (partition i).words.ids (direct i) := .inr rfl
  rw [first,exactHalf.iff_spec]
  simp only [halfSpec,one,choice,true_and,and_true]
  change (i.part.key = "ardha" ∧ i.gender = .neuter ∧
    ∃ k, 0 < k ∧ i.amount = k ∧ i.remaining = k) ↔ Equal i
  constructor
  · rintro ⟨_,g,k,_,a,b⟩
    exact ⟨g,a.trans b.symm⟩
  · rintro ⟨g,e⟩
    exact ⟨key,g,i.amount,pos,rfl,e.symm⟩

def portionReading (i : Input) :=
  i.gender == .masculine && (i.noun == .village || i.noun == .city)

theorem portion_iff (i : Input) : portionReading i = true ↔ Ordinary i := by
  simp [portionReading,Ordinary]

inductive Node where
  | free (w : Noun)
  | before (w : Noun)
  | after (w : Noun)
  deriving DecidableEq

def forms (i : Input) : List (Plan × Node) :=
  if ready i then
    if first i then [(unjoined i,.free i.noun),(direct i,.before i.noun)]
    else if portionReading i then [(unjoined i,.free i.noun),(reversePlan i,.after i.noun)]
    else []
  else []

def Formed (i : Input) (p : Plan) (n : Node) :=
  Context i ∧
    ((p = unjoined i ∧ n = .free i.noun ∧ (Equal i ∨ Ordinary i)) ∨
     (p = direct i ∧ n = .before i.noun ∧ Equal i) ∨
     (p = reversePlan i ∧ n = .after i.noun ∧ Ordinary i))

-- connects: Panini.Certified.Coordination | Panini.Whole.GenitiveJoin | forms_iff | Resolve the equal-half exception against the reverse genitive plan on the same two occurrences.
theorem forms_iff (i : Input) (p : Plan) (n : Node) :
    (p,n) ∈ forms i ↔ Formed i p n := by
  by_cases h : Context i
  · by_cases e : Equal i
    · have no : ¬ Ordinary i := by simp [Ordinary,e.1]
      simp [forms,Formed,ready_iff,h,first_iff i h,e,no]
    · by_cases o : Ordinary i <;>
        simp [forms,Formed,ready_iff,h,first_iff i h,e,portion_iff,o]
  · simp [forms,Formed,ready_iff,h]

theorem forms_progress (i : Input) : Domain i ↔ ∃ p n, Formed i p n := by
  constructor
  · exact fun d => ⟨_,_,d.1,.inl ⟨rfl,rfl,d.2⟩⟩
  · rintro ⟨p,n,c,⟨_,_,v⟩|⟨_,_,h⟩|⟨_,_,a⟩⟩
    · exact ⟨c,v⟩
    · exact ⟨c,.inl h⟩
    · exact ⟨c,.inr a⟩

def formation : Pass Input Plan Node :=
  ⟨Domain,Formed,forms,forms_iff,forms_progress⟩

/-! Only the orientation actually chosen enters the suffix competition. -/

def frame : Node → CompoundsFinal.Frame
  | .free w => {kind := .other,left := "arDa",right := slp w}
  | .before w => {kind := .tat,left := "arDa",right := slp w}
  | .after w => {kind := .tat,left := slp w,right := "arDa"}

def suffixSite (n : Node) : Samasanta.Input := {f := frame n}

def ship (n : Node) := Samasanta.active (suffixSite n) .halfBoat
def grain (n : Node) := Samasanta.active (suffixSite n) .measure
def noGrain (n : Node) :=
  Samasanta.raw (suffixSite n) (CompoundsFinal.bare (frame n)) .measure

open CompoundsFinal (attach bare)

theorem ship_iff (n : Node) : ship n = true ↔ n = .before .boat := by
  change CompoundsFinal.run .tac false (CompoundsFinal.tatPair ["arDa"] "nO")
    ⟨frame n,attach (frame n) .tac⟩ = true ↔ _
  rw [CompoundsFinal.exactHalfBoat.iff_spec]
  have endOk := (CompoundSuffixes.extension_iff (frame n) .tac _).mp rfl
  simp only [CompoundsFinal.halfBoat,endOk,and_true]
  cases n with
  | free w | before w | after w => cases w <;> simp [frame,slp,CompoundsFinal.Tat]

theorem grain_iff (n : Node) :
    grain n = true ↔ n = .before .measure := by
  change CompoundsFinal.run .tac true CompoundsFinal.measure
    ⟨frame n,attach (frame n) .tac⟩ = true ↔ _
  rw [CompoundsFinal.exactMeasure.iff_spec]
  have endOk := (CompoundSuffixes.extension_iff (frame n) .tac _).mp rfl
  simp only [CompoundsFinal.measureSpec,endOk,true_or,and_true]
  cases n with
  | free w | before w | after w =>
      cases w <;> simp [frame,slp,CompoundsFinal.Tat,CompoundsFinal.NoLuk]

theorem grain_bare (n : Node) : noGrain n = true ↔ n = .before .measure := by
  rw [noGrain,Samasanta.source]
  change CompoundsFinal.measureSpec ⟨frame n,bare (frame n)⟩ ↔ _
  have bareOk := (CompoundSuffixes.unchanged_iff (frame n) _).mp rfl
  simp only [CompoundsFinal.measureSpec,bareOk,or_true,and_true]
  cases n with
  | free w | before w | after w =>
      cases w <;> simp [frame,slp,CompoundsFinal.Tat,CompoundsFinal.NoLuk]

def choices (n : Node) : List Bool :=
  if ship n then [true]
  else if grain n then true :: (if noGrain n then [false] else [])
  else [false]

def Extension (n : Node) (tac : Bool) :=
  (tac = true ∧ (n = .before .boat ∨ n = .before .measure)) ∨
  (tac = false ∧ n ≠ .before .boat)

theorem choices_iff (n : Node) (t : Bool) : t ∈ choices n ↔ Extension n t := by
  by_cases s : n = .before .boat
  · subst n
    simp [choices,Extension,ship_iff]
  · by_cases g : n = .before .measure <;>
      simp [choices,Extension,ship_iff,grain_iff,grain_bare,s,g]

/-! The same two-window procedure runs at the suffix junction, then at
the member boundary. On our reachable inputs all other contacts have
a consonant or an empty side. -/

abbrev Text := List Char
open Sandhi (basic aa)

def mergeSite (x y : Text) : Sandhi.Window :=
  ⟨basic .a,basic .a,x.getLast? == some 'a' && y.head? == some 'a',[aa]⟩

def glideSite (x y : Text) : Sandhi.Window :=
  ⟨basic .au,basic .a,x.getLast? == some 'O' && y.head? == some 'a',
    [aa,basic .v,basic .a]⟩

def meet (x y : Text) : Text :=
  if Sandhi.homogeneous (mergeSite x y) then x.dropLast ++ 'A' :: y.tail
  else if Sandhi.beforeVowel Sandhi.ec (glideSite x y) then x.dropLast ++ ['A','v'] ++ y
  else x ++ y

def Touch (x y : Text) (c : Char) := x.getLast? = some c ∧ y.head? = some 'a'

def Contact (x y z : Text) :=
  (Touch x y 'a' ∧ z = x.dropLast ++ 'A' :: y.tail) ∨
  (Touch x y 'O' ∧ z = x.dropLast ++ ['A','v'] ++ y) ∨
  (¬Touch x y 'a' ∧ ¬Touch x y 'O' ∧ z = x ++ y)

theorem merge_iff (x y : Text) :
    Sandhi.homogeneous (mergeSite x y) = true ↔ Touch x y 'a' := by
  rw [Sandhi.exactHomogeneous.iff_spec]
  have h : (mergeSite x y).connected = true ↔ Touch x y 'a' := by
    simp [mergeSite,Touch]
  exact ⟨fun k => h.mp k.1,fun k =>
    ⟨h.mpr k,aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩⟩

theorem glide_iff (x y : Text) :
    Sandhi.beforeVowel Sandhi.ec (glideSite x y) = true ↔ Touch x y 'O' := by
  rw [Sandhi.exactExpansion.iff_spec]
  have h : (glideSite x y).connected = true ↔ Touch x y 'O' := by
    simp [glideSite,Touch]
  exact ⟨fun k => h.mp k.1,fun k =>
    ⟨h.mpr k,.inl (.head _),.au,[aa,basic .v],rfl,by decide,rfl⟩⟩

theorem meet_iff (x y z : Text) : meet x y = z ↔ Contact x y z := by
  by_cases a : Touch x y 'a'
  · have no : ¬ Touch x y 'O' := by simp [Touch,a.1]
    simp [meet,merge_iff,Contact,a,no]
    exact eq_comm
  · by_cases o : Touch x y 'O' <;> simp [meet,merge_iff,glide_iff,Contact,a,o] <;>
      exact eq_comm

def edge (n : Node) (t : Bool) : CompoundEnd.Edge :=
  {stem := (frame n).right,affix := if t then some .tac else none}

def exposed (r : CompoundEnd.Reading) : Text := r.ending.map (fun _ => 'a')

theorem exponent (n : Node) (t : Bool) (r : CompoundEnd.Reading)
    (h : CompoundEnd.Realization (edge n t) r) :
    exposed r = (if t then ['a'] else []) := by
  rw [← (CompoundEnd.spell_iff _ _).mpr h]
  cases t <;> simp [edge,exposed,CompoundEnd.spell,CompoundEnd.sole_vowel]

/-- A successful free plan has no compound stem. Its occurrence IDs
are retained in the plan. Failure of the grammar is an empty list. -/
abbrev Output := Option Text

def realize (n : Node) (t : Bool) : Output :=
  if (frame n).kind = .other then none else
    let r := CompoundEnd.spell (edge n t)
    some (meet (frame n).left.toList (meet r.body (exposed r)))

def Surface (n : Node) (t : Bool) (o : Output) :=
  if (frame n).kind = .other then o = none else
  ∃ r m s, CompoundEnd.Realization (edge n t) r ∧
    Contact r.body (if t then ['a'] else []) m ∧
    Contact (frame n).left.toList m s ∧ o = some s

-- connects: Panini.Whole.CompoundEnd | Panini.Certified.Sandhi | realize_iff | Feed the actual surviving ṭac vowel into au expansion, after bha loss, then test contraction across the ordered members.
theorem realize_iff (n : Node) (t : Bool) (o : Output) :
    realize n t = o ↔ Surface n t o := by
  unfold realize Surface
  split
  · exact eq_comm
  · constructor
    · rintro rfl
      let r := CompoundEnd.spell (edge n t)
      have ok : CompoundEnd.Realization (edge n t) r := (CompoundEnd.spell_iff ..).mp rfl
      refine ⟨r,meet r.body (exposed r),_,ok,?_,(meet_iff ..).mp rfl,rfl⟩
      rw [← exponent n t r ok]
      exact (meet_iff ..).mp rfl
    · rintro ⟨r,m,s,h,u,v,rfl⟩
      dsimp only
      rw [(CompoundEnd.spell_iff ..).mpr h,exponent n t r h,(meet_iff ..).mpr u,
        (meet_iff ..).mpr v]

def Finishes (n : Node) (t : Bool) (o : Output) := Extension n t ∧ Surface n t o
def results (n : Node) := (choices n).map fun t => (t,realize n t)

theorem results_iff (n : Node) (t : Bool) (o : Output) :
    (t,o) ∈ results n ↔ Finishes n t o := by
  simp only [results,List.mem_map,Prod.mk.injEq,choices_iff,realize_iff,Finishes]
  constructor
  · rintro ⟨b,e,rfl,s⟩
    exact ⟨e,s⟩
  · exact fun h => ⟨t,h.1,rfl,h.2⟩

theorem finish_progress (n : Node) : ∃ t o, Finishes n t o := by
  by_cases s : n = .before .boat
  · exact ⟨true,_,.inl ⟨rfl,.inl s⟩,(realize_iff ..).mp rfl⟩
  · exact ⟨false,_,.inr ⟨rfl,s⟩,(realize_iff ..).mp rfl⟩

def finish : Pass Node Bool Output :=
  ⟨fun _ => True,Finishes,results,results_iff,fun n => iff_of_true trivial (finish_progress n)⟩

theorem feeds : formation.Feeds finish := fun _ _ _ _ => True.intro
def grammar := formation.chain finish feeds

-- connects: Panini.Certified.Coordination | Panini.Certified.CompoundsFinal | derivation_iff | Only a successful half-first tatpuruṣa reaches the obligatory nau or optional khārī addition, and both choices reach their exact junctions.
-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.Sandhi | derivation_iff | The surviving ordinary genitive order places a settlement before ardha and triggers a different member contact.
theorem derivation_iff (i : Input) (p : Plan) (n : Node) (t : Bool) (o : Output) :
    ((p,n,t),o) ∈ grammar.run i ↔ Formed i p n ∧ Extension n t ∧ Surface n t o :=
  grammar.checked i (p,n,t) o

theorem productive (i : Input) : grammar.run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

theorem continuation {i : Input} {p : Plan} {n : Node} (a : (p,n) ∈ forms i) :
    ∃ t o, ((p,n,t),o) ∈ grammar.run i :=
  formation.continues finish feeds a

/-- Recover the input conditions even from an observation that forgets
all the trace except whether the internal ṭac was present. -/
theorem addition_iff (i : Input) :
    (∃ p n o, ((p,n,true),o) ∈ grammar.run i) ↔
      Context i ∧ Equal i ∧ (i.noun = .boat ∨ i.noun = .measure) := by
  constructor
  · rintro ⟨p,n,o,h⟩
    obtain ⟨⟨c,f⟩,e,_⟩ := (derivation_iff ..).mp h
    have k : n = .before .boat ∨ n = .before .measure := by simpa [Extension] using e
    rcases f with ⟨_,rfl,_⟩ | ⟨_,rfl,a⟩ | ⟨_,rfl,_⟩
    · simp at k
    · exact ⟨c,a,by simpa using k⟩
    · simp at k
  · rintro ⟨c,a,q⟩
    refine ⟨direct i,.before i.noun,realize (.before i.noun) true,
      (derivation_iff ..).mpr ⟨⟨c,.inr (.inl ⟨rfl,rfl,a⟩)⟩,
      .inl ⟨rfl,?_⟩,(realize_iff ..).mp rfl⟩⟩
    simpa using q

/-- The genitive proposal really is present before the exception takes
priority. No trace can smuggle it back into an equal-half derivation. -/
theorem priority (i : Input) (c : Context i) (e : Equal i) :
    reversePlan i ∈ GenitiveJoin.plans (gen i) ∧
    (∃ t o, ((direct i,.before i.noun,t),o) ∈ grammar.run i) ∧
    ∀ n t o, ((reversePlan i,n,t),o) ∉ grammar.run i := by
  refine ⟨(default_iff i).mpr ⟨⟨c.1,c.2.1⟩,c.2.2.2.1⟩,
    continuation ((forms_iff ..).mpr ⟨c,.inr (.inl ⟨rfl,rfl,e⟩)⟩),?_⟩
  intro n t o h
  have form := ((derivation_iff ..).mp h).1
  have diff : i.id ≠ i.part.id := Ne.symm c.1.1
  simp [Formed,unjoined,direct,reversePlan,diff,Ordinary,e.1] at form

/-- Two acyclic passes. The free plan has one continuation. The sole
joined orientation has at most two. The remaining scans are structural
recursion on the finite links, stem and marker lists. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 3 := by
  have small (n : Node) : (results n).length ≤ 2 := by
    simp only [results,List.length_map,choices]
    repeat' split
    all_goals simp
  have one (w : Noun) : (results (.free w)).length = 1 := by
    simp [results,choices,ship_iff,grain_iff]
  change ((forms i).flatMap fun z =>
    (results z.2).map fun r => ((z.1,z.2,r.1),r.2)).length ≤ 3
  unfold forms
  repeat' split
  all_goals simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil,one,Nat.add_zero]
  all_goals first | decide | exact Nat.add_le_add_left (small _) 1

def sample (w : Noun) : Input :=
  ⟨⟨11,"ardha",some .nom⟩,24,w,some .gen,[(24,11)],9,8,some 8,[8],.neuter,3,3⟩

def ordinaryTown (w : Noun) : Input :=
  {sample w with gender := .masculine,remaining := 7}

def observe (i : Input) := (grammar.outputs i).map (Option.map String.mk)

theorem boat_example : observe (sample .boat) = [none,some "arDanAva"] := by decide
theorem measure_example :
    observe (sample .measure) = [none,some "arDaKAra",some "arDaKArI"] := by decide
example : observe (sample .pepper) = [none,some "arDapippalI"] := by decide

theorem competing_orders :
    observe (sample .village) = [none,some "arDagrAma"] ∧
    observe (ordinaryTown .village) = [none,some "grAmArDa"] := by decide
example : observe (ordinaryTown .city) = [none,some "nagarArDa"] := by decide

example : observe {sample .boat with remaining := 7} = [] := by decide
example : observe {sample .measure with source := some 7} = [] := by decide
example : observe {sample .pepper with wholes := [8,7]} = [] := by decide
example : observe {sample .village with partRef := 8} = [] := by decide
example : observe {ordinaryTown .city with cas := some .loc} = [] := by decide
example : observe {sample .measure with amount := 0, remaining := 0} = [] := by decide
example : observe {sample .boat with links := []} = [] := by decide

end Panini.Whole.HalfJoin
