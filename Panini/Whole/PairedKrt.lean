import Panini.Certified.Absolutives
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Whole.BhujSuffix

/-!
# Joint prescription through the upapada compound decision

Scope: one analyzed modifier, one verbal occurrence, and the agent and
time of the following action. The six candidate prescriptions are
3.4.59–64. For each we compute the joint prescription before selecting
one suffix. We retain the source even if multiple readings are supplied.
The output is a structural derivation with marked word, removed markers
and effective suffix at the input to 2.2.21–22. Later lyap, stem changes,
sandhi, and other sources of ktvā are outside this interface.

Readings and examples follow the Kāśikā on
[3.4.59–64](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/),
[3.1.92](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/),
and [2.2.19–22](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/).
See also the Padamañjarī references in Certified.Absolutives on 59, 61 and 62.
In particular 59 explicitly prescribes both suffixes, 61 allows each on
both roots, and the exceptional optionality overrides 2.2.20.

The supplied lexical and semantic analysis includes root identity, preverb
history, the upapada's derivational history where relevant, directed
modifier-to-head dependencies, and any finite occurrences. The companion's
case annotation can be arbitrary. The locative belongs to the prescription.
No assumptions about suffix licensing, compound status, or indeclinability
of the verbal derivative are supplied by the caller.
-/

namespace Panini.Whole.PairedKrt
open Certified
open Bhuj (Suffix)

inductive Rule where
  | report | finish | limb | change | quiet | follow
  deriving DecidableEq

def number : Rule → Nat
  | .report => 59
  | .finish => 60
  | .limb => 61
  | .change => 62
  | .quiet => 63
  | .follow => 64

structure Site where
  companion : ClassMarkers.Word
  head : Nat
  verb : Absolutives.Verb
  links : List (Nat × Nat)
  finite : List Nat := []
  agent : Nat
  mainAgent : Nat
  time : Nat
  mainTime : Nat
  adverb : Bool := false
  manner : Option Nat := none
  intended : Nat := 0
  reading : Absolutives.Reading := .other
  bodyPart : Option Absolutives.Loss := none
  ending : Option Absolutives.Origin := none
  prior : Bool := false
  later : Bool := false

def edge (x : Site) := (x.companion.token,x.head)
def ids (x : Site) := [x.companion.token,x.head]

/-- Conditions on the analyzed utterance, with no suffix or plan argument. -/
def Ground (x : Site) : Rule → Prop
  | .report => x.adverb = true ∧ x.verb.key = .krny ∧
      ∃ m, x.manner = some m ∧ m ≠ x.intended
  | .finish => x.companion.lemma = "tiryak" ∧ x.verb.key = .krny ∧
      x.reading = .completion
  | .limb => (∃ a, x.bodyPart = some a) ∧ x.ending = some .tas ∧
      (x.verb.key = .krny ∨ x.verb.key = .bhu)
  | .change => (x.ending = some .na ∨ x.ending = some .nany ∨
      ∃ n, x.ending = some (.division n)) ∧ x.prior = false ∧ x.later = true ∧
      (x.verb.key = .krny ∨ x.verb.key = .bhu)
  | .quiet => x.companion.lemma = "tūṣṇīm" ∧ x.verb.key = .bhu
  | .follow => x.companion.lemma = "anvak" ∧ x.verb.key = .bhu ∧
      x.reading = .compliance

def Prior (x : Site) (r : Rule) : Prop :=
  Ground x r ∧ x.agent = x.mainAgent ∧ x.time < x.mainTime

def Linked (x : Site) : Prop :=
  x.companion.token ≠ x.head ∧ edge x ∈ x.links ∧
    x.companion.token ∉ x.finite ∧ x.head ∉ x.finite

def Licensed (x : Site) (r : Rule) := Prior x r ∧ Linked x

def marked : Suffix → Absolutives.Suffix
  | .ktva => .ktva
  | .namul => .namul

def candidate (x : Site) (s : Suffix) : Absolutives.Earlier :=
  {c := {verb := x.verb,word := Absolutives.attach x.verb (marked s)},
   agent := x.agent,mainAgent := x.mainAgent,time := x.time,mainTime := x.mainTime,
   lemma := x.companion.lemma,limb := x.bodyPart}

open Absolutives in
def propose (x : Site) (r : Rule) (s : Bhuj.Suffix) : Bool :=
  let e := candidate x s
  match r with
  | .report => delivery ⟨e,x.adverb,x.manner,x.intended⟩
  | .finish => finish ⟨e,x.reading⟩
  | .limb => tasLimb ⟨e,x.ending,x.prior,x.later⟩
  | .change => become ⟨e,x.ending,x.prior,x.later⟩
  | .quiet => silence e
  | .follow => comply ⟨e,x.reading⟩

open Absolutives in
theorem earlier_iff (x : Site) (s : Bhuj.Suffix) :
    Alternatives (candidate x s) ↔ x.agent = x.mainAgent ∧ x.time < x.mainTime := by
  cases s <;>
    simp [Alternatives,Anterior,Takes,candidate,attach,marked,List.append_assoc]

open Absolutives in
theorem propose_iff (x : Site) (r : Rule) (s : Bhuj.Suffix) :
    propose x r s = true ↔ Prior x r := by
  cases r <;>
    simp only [propose,exactDelivery.iff_spec,exactFinish.iff_spec,exactTas.iff_spec,
      exactBecome.iff_spec,exactSilence.iff_spec,exactComply.iff_spec,
      DeliverySpec,FinishSpec,TasSpec,BecomeSpec,SilenceSpec,ComplySpec,Both,
      earlier_iff,Prior,Ground,and_assoc] <;> rfl

def joint (x : Site) (r : Rule) :=
  [Suffix.ktva,.namul].filter (propose x r)

theorem offered (x : Site) (r : Rule) (h : Prior x r) :
    joint x r = [.ktva,.namul] := by
  simp [joint,List.filter,(propose_iff x r .ktva).mpr h,(propose_iff x r .namul).mpr h]

theorem refused (x : Site) (r : Rule) (h : ¬ Prior x r) :
    joint x r = [] := by
  have no (s : Suffix) : propose x r s = false :=
    Bool.eq_false_iff.mpr (mt (propose_iff x r s).mp h)
  simp [joint,List.filter,no]

/- The single companion is a referent of the locative term only in an
applicable prescription. Designation still needs an actual directed link.
The link is reused by the compound rule, which also requires two distinct
nonfinite occurrences. -/
def mention (x : Site) (r : Rule) : ClassMarkers.Environment :=
  ⟨⟨3,4,number r⟩,x.head,
   [⟨.seventh,if (joint x r).isEmpty then [] else [x.companion]⟩],
   x.links,("upapada",x.companion)⟩

theorem designation (x : Site) (r : Rule) :
    ClassMarkers.designate (mention x r) = true ↔ Prior x r ∧ edge x ∈ x.links := by
  have scope : Obligation.AfterHeading ⟨3,4,number r⟩ := by
    apply (Obligation.inScope_iff _).mp
    cases r <;> decide
  rw [ClassMarkers.exactUpapada.iff_spec]
  by_cases h : Prior x r
  · simp [ClassMarkers.Designate,mention,offered x r h,scope,h,edge]
  · simp [ClassMarkers.Designate,mention,refused x r h,h]

def rootKey : Absolutives.Root → String
  | .krny => "kṛñ"
  | .bhu => "bhū"
  | _ => "other"

def governor (x : Site) (r : Rule) : Coordination.Governor :=
  ⟨⟨⟨⟨x.companion.token,x.companion.lemma,none⟩,
      ⟨x.head,rootKey x.verb.key,none⟩,x.links⟩,x.finite⟩,
   if ClassMarkers.designate (mention x r) then [edge x] else []⟩

theorem governor_iff (x : Site) (r : Rule) :
    Coordination.Upapada (governor x r) ↔ Licensed x r := by
  have link : edge x ∈ (governor x r).upapadaOf ↔ Prior x r ∧ edge x ∈ x.links := by
    simp [governor,designation]
  change Coordination.Compatible (governor x r).context ∧
    edge x ∈ (governor x r).upapadaOf ↔ _
  rw [link]
  constructor
  · exact fun ⟨⟨d,_,a,b⟩,p,l⟩ => ⟨p,d,l,a,b⟩
  · exact fun ⟨p,d,l,a,b⟩ => ⟨⟨d,.inl l,a,b⟩,p,l⟩

/- Use the parsed teaching form of this very suffix. The verbal derivative
gets its avyaya designation from 1.1.39 or 1.1.40 as appropriate. -/
def effective (s : Suffix) : Coordination.Suffix :=
  ⟨if s = .ktva then "ktvā" else "ṇamul",(Bhuj.suffixText s).toList⟩

def input (x : Site) (r : Rule) (s : Suffix) : Coordination.Gerund :=
  ⟨governor x r,if Bhuj.avyaya s then [x.head] else [],.thirdFourth (number r),
   (joint x r).map effective,effective s⟩

theorem avyaya (s : Suffix) : Bhuj.avyaya s = true := (Bhuj.stable s).2.2.1

theorem bound_iff (x : Site) (r : Rule) (s : Suffix) :
    Coordination.Bound (input x r s) ↔ Licensed x r := by
  constructor
  · exact fun h => (governor_iff x r).mp h.1
  · intro h
    refine ⟨(governor_iff x r).mpr h,?_,?_⟩
    · simp [input,governor,avyaya]
    · cases s <;> simp [input,offered x r h.1]

def allow (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan) :=
  Coordination.upapadaDecision ⟨input x r s,p⟩

def Layout (x : Site) (p : Coordination.Plan) :=
  p = .separate (ids x) ∨ p = .join .tatpurusa (ids x)

-- connects: Panini.Certified.Absolutives | Panini.Certified.Coordination | allow_iff | Feed the actual pair and selected affix through designation and compound priority.
theorem allow_iff (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan) :
    allow x r s p = true ↔ Licensed x r ∧ Layout x p := by
  have series : Coordination.Series (.thirdFourth (number r)) :=
    ⟨number r,rfl,by cases r <;> decide,by cases r <;> decide⟩
  have recognized : (effective s).audible = ['a','m'] ∨ (effective s).name = "ktvā" := by
    cases s <;> decide
  have ind : (input x r s).frame.context.words.y.id ∈ (input x r s).indeclinables := by
    simp [input,governor,avyaya]
  exact (Coordination.both_in_series ⟨input x r s,p⟩ ind series recognized).trans
    (and_congr (bound_iff x r s) Iff.rfl)

/-- A provisional exclusion by 2.2.20 cannot survive this resolution.
In particular a selected ṇamul cannot be mistaken for a sole grant of am. -/
theorem priority (x : Site) (r : Rule) (s : Suffix) (h : Licensed x r) :
    Coordination.restriction ⟨input x r s,.exclude .tatpurusa (ids x)⟩ = true ∧
    allow x r s (.exclude .tatpurusa (ids x)) = false ∧
    allow x r s (.join .tatpurusa (ids x)) = true ∧
    allow x r s (.separate (ids x)) = true := by
  refine ⟨(Coordination.exactExclusive.iff_spec _).mpr
    ⟨(bound_iff x r s).mpr h,.inr ⟨⟨effective .ktva,?_,by decide⟩,rfl⟩⟩,
    Bool.eq_false_iff.mpr ?_,(allow_iff _ _ _ _).mpr ⟨h,.inr rfl⟩,
    (allow_iff _ _ _ _).mpr ⟨h,.inl rfl⟩⟩
  · simp [input,offered x r h.1]
  · simp [allow_iff,Layout]

/-! ## Generation and independent evidence

Each result records enough history to reject a mismatched marker log,
root index, prefix sequence, suffix body, source or member order.
All searches are list traversals over six sources, two suffixes and two
layouts. Other traversals are structural on the finite input lists.
-/
structure Result where
  source : Rule
  selected : Suffix
  pieces : List Absolutives.Piece
  removed : List Char
  affix : Coordination.Suffix
  plan : Coordination.Plan
  deriving DecidableEq

def build (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan) : Result :=
  ⟨r,s,(candidate x s).c.word,Bhuj.tags s,(input x r s).selected,p⟩

def plans (x : Site) (r : Rule) (s : Suffix) :=
  (Coordination.offers .tatpurusa (ids x) .optional).filter (allow x r s)

def row (x : Site) (r : Rule) : List Result :=
  (joint x r).flatMap fun s => (plans x r s).map (build x r s)

def series : List Rule := [.report,.finish,.limb,.change,.quiet,.follow]

def run (x : Site) : List Result := series.flatMap (row x)

def Evidence (x : Site) (o : Result) : Prop :=
  Licensed x o.source ∧ Layout x o.plan ∧
  o.pieces = (x.verb.pre.map Absolutives.Piece.pre ++
    [.dhatu x.verb.key x.verb.index]) ++ [.krt (marked o.selected)] ∧
  o.removed = (if o.selected = .ktva then ['k'] else ['ṇ','u','l']) ∧
  o.affix = (if o.selected = .ktva then ⟨"ktvā",['t','v','ā']⟩ else ⟨"ṇamul",['a','m']⟩)

theorem plans_iff (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan) :
    p ∈ plans x r s ↔ Licensed x r ∧ Layout x p := by
  rw [plans,List.mem_filter,allow_iff]
  exact ⟨And.right,fun h => ⟨(List.contains_iff_mem.mp
    ((Coordination.optional_iff .tatpurusa (ids x) p).mpr h.2)),h⟩⟩

theorem assembled (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan)
    (h : Licensed x r) (hp : Layout x p) : Evidence x (build x r s p) := by
  have f := Bhuj.affix s
  refine ⟨h,hp,?_,f.2.2.2.1,?_⟩
  · simp [build,candidate,Absolutives.attach,List.append_assoc]
  · change effective s = _
    simp only [effective,f.2.2.2.2.2.1,build]
    cases s <;> rfl

theorem reconstruct (x : Site) (o : Result) (h : Evidence x o) :
    build x o.source o.selected o.plan = o := by
  have t := assembled x o.source o.selected o.plan h.1 h.2.1
  rcases o with ⟨r,s,w,m,a,p⟩
  have hw : (build x r s p).pieces = w := t.2.2.1.trans h.2.2.1.symm
  have hm : (build x r s p).removed = m := t.2.2.2.1.trans h.2.2.2.1.symm
  have ha : (build x r s p).affix = a := t.2.2.2.2.trans h.2.2.2.2.symm
  rw [← hw,← hm,← ha]
  rfl

theorem row_iff (x : Site) (r : Rule) (o : Result) :
    o ∈ row x r ↔ o.source = r ∧ Evidence x o := by
  rw [row,List.mem_flatMap]
  constructor
  · rintro ⟨s,_,m⟩
    obtain ⟨p,v,rfl⟩ := List.mem_map.mp m
    have h := (plans_iff x r s p).mp v
    exact ⟨rfl,assembled x r s p h.1 h.2⟩
  · rintro ⟨rfl,h⟩
    refine ⟨o.selected,?_,List.mem_map.mpr ⟨o.plan,
      (plans_iff ..).mpr ⟨h.1,h.2.1⟩,reconstruct x o h⟩⟩
    rw [offered x _ h.1.1]
    cases o.selected <;> simp

-- connects: Panini.Whole.BhujSuffix | Panini.Certified.Coordination | run_iff | Recover the exact source, member IDs, marked word, marker log and effective suffix for every generated derivation.
theorem run_iff (x : Site) (o : Result) : o ∈ run x ↔ Evidence x o := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨r,_,m⟩
    exact ((row_iff x r o).mp m).2
  · intro h
    exact ⟨o.source,by cases o.source <;> decide,(row_iff ..).mpr ⟨rfl,h⟩⟩

theorem sound {x : Site} {o : Result} (h : o ∈ run x) : Evidence x o :=
  (run_iff x o).mp h

theorem complete {x : Site} {o : Result} (h : Evidence x o) : o ∈ run x :=
  (run_iff x o).mpr h

/-- Complete branch count for a single prescription, with all four
possibilities independent of how the grounds for it were supplied. -/
theorem four (x : Site) (r : Rule) (h : Licensed x r) :
    row x r = [build x r .ktva (.join .tatpurusa (ids x)),
               build x r .ktva (.separate (ids x)),
               build x r .namul (.join .tatpurusa (ids x)),
               build x r .namul (.separate (ids x))] := by
  have both (s : Suffix) : plans x r s =
      [.join .tatpurusa (ids x),.separate (ids x)] := by
    simp [plans,Coordination.offers,List.filter,
      (priority x r s h).2.2.1,(priority x r s h).2.2.2]
  simp [row,offered x r h.1,both]

theorem none_of_unlicensed (x : Site) (r : Rule) (h : ¬ Licensed x r) :
    row x r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro o m
  obtain ⟨rfl,v⟩ := (row_iff x r o).mp m
  exact h v.1

theorem distinct (x : Site) : (run x).Nodup := by
  unfold run List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    change (row x r).Nodup
    by_cases h : Licensed x r
    · rw [four x r h]
      simp [build]
    · rw [none_of_unlicensed x r h]
      exact .nil
  · have d : series.Nodup := by decide
    apply List.Pairwise.imp _ d
    intro a b ne u hu v hv eq
    exact ne (((row_iff x a u).mp hu).1.symm.trans
      ((congrArg Result.source eq).trans ((row_iff x b v).mp hv).1))

theorem bound (x : Site) : (run x).length ≤ 24 := by
  have rows (rs : List Rule) : (rs.flatMap (row x)).length ≤ 4 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have small : (row x r).length ≤ 4 := by
        by_cases h : Licensed x r
        · rw [four x r h]
          exact Nat.le_refl _
        · rw [none_of_unlicensed x r h]
          exact Nat.zero_le _
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact rows series

/-- Identify which exception supplies the choice, preserving the distinction
between the effective am of ṇamul and the prescribed identity ktvā. -/
theorem branch_iff (x : Site) (r : Rule) (s : Suffix) (p : Coordination.Plan) :
    (Coordination.optionStep Coordination.isAm ⟨input x r s,p⟩ = true ↔
      Licensed x r ∧ s = .namul ∧ Layout x p) ∧
    (Coordination.optionStep Coordination.selectedKtva ⟨input x r s,p⟩ = true ↔
      Licensed x r ∧ s = .ktva ∧ Layout x p) := by
  have scope : Coordination.Series (input x r s).source :=
    ⟨number r,rfl,by cases r <;> decide,by cases r <;> decide⟩
  have am : (effective s).audible = ['a','m'] ↔ s = .namul := by cases s <;> decide
  have kt : (effective s).name = "ktvā" ↔ s = .ktva := by cases s <;> decide
  simp only [Coordination.exactAmOption.iff_spec,Coordination.exactKtvaOption.iff_spec,
    Coordination.amSpec,Coordination.ktvaSpec,scope,true_and,bound_iff]
  exact ⟨and_congr Iff.rfl (and_congr am Iff.rfl),
         and_congr Iff.rfl (and_congr kt Iff.rfl)⟩

/-! ## Worked examples and controls from the cited readings -/

private def useOf (word : String) (root : Absolutives.Root) : Site :=
  {companion := ⟨7,word,.first⟩,head := 11,verb := {key := root},
   links := [(7,11)],agent := 4,mainAgent := 4,time := 2,mainTime := 3}

/-- The Kāśikā's uccais example. Codes 1 and 0 distinguish the actual loud
report from the intended quiet one. The compound ktvā plan precedes lyap. -/
private def loud : Site :=
  {useOf "uccais" .krny with adverb := true,manner := some 1,intended := 0}

example : (run loud).map (fun o => (o.source,o.affix,o.plan)) =
    [(.report,⟨"ktvā",['t','v','ā']⟩,.join .tatpurusa [7,11]),
     (.report,⟨"ktvā",['t','v','ā']⟩,.separate [7,11]),
     (.report,⟨"ṇamul",['a','m']⟩,.join .tatpurusa [7,11]),
     (.report,⟨"ṇamul",['a','m']⟩,.separate [7,11])] := by rfl

example : run {loud with intended := 1} = [] ∧
    run {loud with agent := 8} = [] ∧
    run {loud with time := 3} = [] ∧
    run {loud with links := [(7,12)]} = [] ∧
    run {loud with finite := [11]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : build loud .report .ktva (.join .tatpurusa [11,7]) ∉ run loud := by
  rw [run_iff]
  intro h
  rcases h.2.1 with h | h <;> contradiction

private def finished : Site := {useOf "tiryak" .krny with reading := .completion}
private def face (k : Absolutives.Root) : Site :=
  {useOf "mukhatas" k with bodyPart := some .fatal,ending := some .tas}
private def divided : Site :=
  {useOf "dvidhā" .krny with ending := some (.division 0),later := true}
private def silent : Site := useOf "tūṣṇīm" .bhu
private def compliant : Site := {useOf "anvak" .bhu with reading := .compliance}

example : (row finished .finish).length = 4 ∧
    (row (face .krny) .limb).length = 4 ∧ (row (face .bhu) .limb).length = 4 ∧
    (row divided .change).length = 4 ∧ (row silent .quiet).length = 4 ∧
    (row compliant .follow).length = 4 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : run {finished with reading := .other} = [] ∧
    run {face .bhu with ending := none} = [] ∧
    run {divided with prior := true} = [] ∧
    run (useOf "tūṣṇīm" .krny) = [] ∧
    run {compliant with reading := .other} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.PairedKrt
