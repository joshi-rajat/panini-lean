import Panini.Whole.CommandVerb
import Panini.Whole.PlutaDuration
import Panini.Whole.Pass

/-!
# The expectant verb in a spoken command

Two ordinary, addressed singular loṭ forms are generated at the stem stages
of CommandVerb. The focus precedes the second predicate. A directed edge
records a still open expectation of that particular continuation. Other
edges and particles can occur in the input. The two speech events must
be distinct. We supply the pragmatic reading separately from the vidhi
analysis of the imperatives, without inferring praiṣa from mood alone.

Kāśikā on 3.3.161–162 gives the mood setting. On 8.2.96 it requires
associated aṅga, menace and expectancy. On 8.2.104 the praiṣa branch
gives svarita. Nyāsa there motivates requiring a further finite predicate.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.161.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.162.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.104.htm

Only positive prescriptions of these two readings are generated. The
examples are constructed. The focus has a supplied incoming contour,
one tone per vowel, with no prior pluta. The second verb is retained in
unaccented IAST. Other moods, kṣiyā, blessings, general optionality,
interword sandhi and competing sentence intonations are outside this pass.
-/

namespace Panini.Whole.CallLength
open Batch Certified.WordEndings
open Directive (Speech Verb)

inductive Delivery where
  | menace | instruction | other
  deriving DecidableEq

structure Scene where
  focus : Speech
  verb : Verb
  later : Speech
  continuation : Verb
  dependencies : List (Nat × Nat)
  particles : List (Nat × String)
  delivery : Delivery
  contour : B183.Contour

def Linked (q : Scene) :=
  q.focus.event ≠ q.later.event ∧ (q.focus.event,q.later.event) ∈ q.dependencies

def OccasionOK (q : Scene) :=
  (q.delivery = .menace ∧ (q.focus.event,"aṅga") ∈ q.particles) ∨
  q.delivery = .instruction

def pitch (d : Delivery) : Tone :=
  if d = .menace then .high else .svarita

def pending (q : Scene) :=
  if q.focus.event != q.later.event &&
      q.dependencies.contains (q.focus.event,q.later.event)
  then [q.later.event] else []

def associated (q : Scene) :=
  (q.particles.filter (fun p => p.1 == q.focus.event)).map Prod.snd

theorem attachment (q : Scene) (s : String) :
    s ∈ associated q ↔ (q.focus.event,s) ∈ q.particles := by
  simp [associated,List.mem_map,Prod.exists]

def attitude : Delivery → Attitude
  | .menace => .threat
  | .instruction => .order
  | .other => .other

/-- Invoked only inside the continuation of two successful finite runs.
The loss of hi in preṣya does not erase its finite provenance. -/
def site (q : Scene) (xs ys : Line) : PredicateSite :=
  ⟨true,pending q,associated q,attitude q.delivery,⟨xs,ys⟩⟩

def test (q : Scene) (xs ys : Line) :=
  urging (site q xs ys) || unfinished (site q xs ys)

theorem accepted (q : Scene) (xs ys : Line) :
    test q xs ys = true ↔
      Linked q ∧ OccasionOK q ∧ Last ⟨xs,ys⟩ (pitch q.delivery) := by
  have p : pending q ≠ [] ↔ Linked q := by
    simp [pending,Linked]
  simp only [test,Bool.or_eq_true,exactUrging.iff_spec,exactUnfinished.iff_spec,
    UrgingSpec,UnfinishedSpec,ExpectantSpec,site,attachment,p,true_and]
  cases e : q.delivery <;>
    simp [e,attitude,OccasionOK,pitch,and_comm,and_left_comm,and_assoc]

/-! The reference inventories are independent of the IAST reader. The
executable path takes its vowels from the spelling produced by the verb. -/
def prior : Verb → List Vocalic
  | .say => [.uu]
  | .repeatAfter => [.a,.u,.uu]
  | .send => [.e]

def lastVowel : Verb → Vocalic
  | .say | .repeatAfter => .i
  | .send => .a

def nuclei (w : String) : Option (List Vocalic) :=
  (Grammar.Phonemes.uniqueIAST? w).map fun ps =>
    (Pluta.sites ps).map (fun s => Pluta.vowel s.nucleus)

theorem read_target (v : Verb) :
    nuclei (Directive.target v) = some (prior v ++ [lastVowel v]) := by
  cases v <;> rfl

def untimed (v : Vocalic) (t : B183.Tone) : Nucleus := ⟨v,Pluta.tone t,false⟩

def Fits (q : Scene) := q.contour.length = (prior q.verb).length + 1

def spoken (q : Scene) : Line :=
  List.zipWith untimed (prior q.verb) q.contour ++
    [⟨lastVowel q.verb,pitch q.delivery,true⟩]

theorem terminal (vs : List Vocalic) (v : Vocalic) (ts : B183.Contour)
    (h : ts.length = vs.length + 1) :
    ∃ t, List.zipWith untimed (vs ++ [v]) ts =
      List.zipWith untimed vs ts ++ [untimed v t] := by
  induction vs generalizing ts with
  | nil =>
    cases ts with
    | nil => contradiction
    | cons t ts => exact ⟨t,rfl⟩
  | cons v0 vs ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      obtain ⟨s,g⟩ := ih ts (by simpa using h)
      exact ⟨s,congrArg (untimed v0 t :: ·) g⟩

def intone (q : Scene) (w : String) : Option Line := do
  let vs ← nuclei w
  if q.contour.length = vs.length then
    let xs := List.zipWith untimed vs q.contour
    let ys ← changeLast (pitch q.delivery) xs
    if test q xs ys then some ys else none
  else none

def Prosody (q : Scene) := Fits q ∧ Linked q ∧ OccasionOK q

theorem intone_iff (q : Scene) (o : Line) :
    intone q (Directive.target q.verb) = some o ↔ Prosody q ∧ o = spoken q := by
  unfold intone
  rw [read_target]
  simp only [Option.bind_eq_bind,Option.some_bind,List.length_append,List.length_singleton]
  by_cases h : Fits q
  · let xs := List.zipWith untimed (prior q.verb ++ [lastVowel q.verb]) q.contour
    obtain ⟨t,j⟩ := terminal (prior q.verb) (lastVowel q.verb) q.contour h
    have e : Last ⟨xs,spoken q⟩ (pitch q.delivery) := ⟨_,untimed _ t,j,rfl⟩
    have k : changeLast (pitch q.delivery) xs = some (spoken q) :=
      (changeLast_iff ⟨xs,spoken q⟩ _).mpr e
    unfold Fits at h
    dsimp [xs] at e k
    rw [if_pos h,k,Option.some_bind]
    simp only [Prosody,Fits,h,true_and]
    split
    · rename_i b
      rw [accepted,and_iff_left e] at b
      rw [and_iff_right b,Option.some.injEq,eq_comm]
    · rename_i b
      rw [accepted,and_iff_left e] at b
      exact iff_of_false (by simp) (fun z => b z.1)
  · unfold Fits at h
    simp [Prosody,Fits,h]

abbrev Trace := Directive.Trace × Directive.Trace
abbrev Output := String × String × Line

def run (q : Scene) : List (Trace × Output) :=
  if q.focus.force == .injunction && q.later.force == .injunction then
    (Directive.verbs true q.focus q.verb).flatMap fun (p,w) =>
      (Directive.verbs true q.later q.continuation).flatMap fun (r,u) =>
        (intone q w).toList.map fun ys => ((p,r),w,u,ys)
  else []

def Commands (q : Scene) :=
  (q.focus.force = .injunction ∧ q.later.force = .injunction) ∧
  Directive.Eligible q.focus ∧ Directive.Eligible q.later

def Domain (q : Scene) := Commands q ∧ Prosody q

def history (v : Verb) : Directive.Trace :=
  (Directive.hi false,Directive.finalSlot v)

def result (q : Scene) : Trace × Output :=
  ((history q.verb,history q.continuation),Directive.target q.verb,
    Directive.target q.continuation,spoken q)

def Allows (q : Scene) (r : Trace) (o : Output) :=
  Domain q ∧ (r,o) = result q

theorem blocked (i : Speech) (v : Verb) (h : ¬ Directive.Eligible i) :
    Directive.verbs true i v = [] := by
  apply Classical.byContradiction
  intro e
  obtain ⟨⟨p,w⟩,m⟩ := List.exists_mem_of_ne_nil _ e
  exact h ((Directive.spells_iff ..).mp m).1

theorem succeeds (q : Scene) (h : Domain q) : run q = [result q] := by
  obtain ⟨⟨⟨f,g⟩,a,b⟩,p⟩ := h
  simp [run,f,g,Directive.spells true _ q.verb a,
    Directive.spells true _ q.continuation b,
    (intone_iff q _).mpr ⟨p,rfl⟩,result,history]

theorem fails (q : Scene) (h : ¬ Domain q) : run q = [] := by
  unfold run
  split
  · rename_i k
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    by_cases a : Directive.Eligible q.focus
    · rw [Directive.spells true _ q.verb a]
      by_cases b : Directive.Eligible q.later
      · have z : intone q (Directive.target q.verb) = none := by
          cases e : intone q (Directive.target q.verb) with
          | none => rfl
          | some ys => exact False.elim (h ⟨⟨k,a,b⟩,((intone_iff ..).mp e).1⟩)
        simp [Directive.spells true _ q.continuation b,z]
      · simp [blocked _ q.continuation b]
    · rw [blocked _ q.verb a]
      rfl
  · rfl

-- connects: Panini.Whole.CommandVerb | Panini.Certified.WordEndings | complete | Generate both imperatives, enforce forward expectancy and particle attachment, and prolong exactly the last surviving vowel of the first verb.
theorem complete (q : Scene) (r : Trace) (o : Output) :
    (r,o) ∈ run q ↔ Allows q r o := by
  by_cases h : Domain q
  · rw [succeeds q h,Allows,and_iff_right h,List.mem_singleton]
  · simp [fails q h,Allows,h]

theorem progress (q : Scene) : Domain q ↔ ∃ r o, Allows q r o := by
  exact ⟨fun h => ⟨(result q).1,(result q).2,h,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def grammar : Pass Scene Trace Output where
  accepts := Domain
  allows := Allows
  run := run
  checked := complete
  progress := progress

/-- The two finite passes have at most one result each. The IAST reader
consumes one or two letters at each recursive step. The remaining list
scans and the single optional edit use only their finite inputs. -/
theorem bound (q : Scene) : (run q).length ≤ 1 := by
  by_cases a : Domain q
  · rw [succeeds _ a]; exact Nat.le_refl _
  · rw [fails _ a]; exact Nat.zero_le _

theorem unmarked (vs : List Vocalic) (ts : B183.Contour) :
    (List.zipWith untimed vs ts).filter (·.pluta) = [] := by
  induction vs generalizing ts with
  | nil => rfl
  | cons v vs ih =>
    cases ts with
    | nil => rfl
    | cons t ts => exact ih ts

/-- The prolonged segment is i after retained hi and a after its loss.
The result contains precisely one three-mora interval. -/
theorem duration {q : Scene} {r : Trace} {w u : String} {ys : Line}
    (h : (r,w,u,ys) ∈ run q) :
    Pluta.timings ys = [⟨pitch q.delivery,[(lastVowel q.verb,3)]⟩] := by
  have k : ys = spoken q := congrArg (fun z : Trace × Output => z.2.2.2)
    ((complete ..).mp h).2
  rw [k,spoken,Pluta.timings,List.filter_append,unmarked]
  cases q.verb <;> rfl

def request (n : Nat) : Speech :=
  ⟨n,.injunction,⟨1,1⟩,some ⟨.yusmad,1,.understood⟩,false⟩

def warning : Scene :=
  ⟨request 5,.say,request 8,.send,[(5,8)],[(5,"aṅga")],.menace,[.anudatta,.udatta]⟩

def order : Scene :=
  {warning with verb := .send,continuation := .say,particles := [],delivery := .instruction}

theorem witnesses :
    grammar.outputs warning =
      [("brūhi","preṣya",[⟨.uu,.low,false⟩,⟨.i,.high,true⟩])] ∧
    grammar.outputs {warning with delivery := .instruction} =
      [("brūhi","preṣya",[⟨.uu,.low,false⟩,⟨.i,.svarita,true⟩])] ∧
    grammar.outputs order =
      [("preṣya","brūhi",[⟨.e,.low,false⟩,⟨.a,.svarita,true⟩])] ∧
    grammar.outputs {order with
      verb := .repeatAfter,contour := [.udatta,.anudatta,.anudatta,.anudatta]} =
      [("anubrūhi","brūhi",[⟨.a,.high,false⟩,⟨.u,.low,false⟩,⟨.uu,.low,false⟩,
        ⟨.i,.svarita,true⟩])] := by
  repeat' first | exact rfl | constructor

theorem controls :
    run {warning with particles := [(8,"aṅga")]} = [] ∧
    run {warning with delivery := .other} = [] ∧
    run {order with dependencies := [(8,5)]} = [] ∧
    run {order with later := request 5,dependencies := [(5,5)]} = [] ∧
    run {order with later := {request 8 with actor := ⟨1,2⟩}} = [] ∧
    run {order with contour := [.anudatta]} = [] ∧
    run {order with contour := [.anudatta,.udatta,.svarita]} = [] := by
  repeat' first | exact rfl | constructor

end Panini.Whole.CallLength
