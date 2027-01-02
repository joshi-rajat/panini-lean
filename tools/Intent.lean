import Panini.Whole.DeclIntent

/-!
A fixed mention order is distinct from the order of resolving contacts.
The event supplies rankings, dependencies and result types. The expected
roles below occur only in the tests. All vocabulary alternatives and
reference events are constructed probes without claims of attestation.
-/

open Panini Panini.Whole
open Certified.CaseAssignment (Role)
open DeclGround (Facts)
open DeclIntent (Request)
open DeclLexicon (Book)
open DeclLine (Item)
open DeclListen (Reading)

private def names : Nat → Book
  | 1 => [.ordinary "rāma" .masc]
  | 2 => [.ordinary "aśva" .masc]
  | 3 => [.ordinary "avatāra" .masc]
  | _ => []

private def facts (actor goal : Nat) : Facts :=
  { participants := [1,2,3], controls := [(actor,goal),(actor,3)]
    goals := fun a i => if a == actor && i == goal then 5 else 0 }

private def pair (flip : Bool) (k : Nat) : Request :=
  let (a,b) := if flip then (2,1) else (1,2)
  { facts := facts a b, actor := ⟨a,k⟩, people := [⟨1,k⟩,⟨2,k⟩],
    names, adverb := FordAdverb.here, time := DeclIdentity.now, plan := .pair }

private def basic := pair false 1

/-- Two equal maxima in each ranking. The core requirement keeps
exactly one object, with the other participant as instrument. -/
private def tied : Request :=
  let high (i : Nat) := if i == 2 || i == 3 then 5 else 0
  { basic with
    facts := {basic.facts with
      goals := fun a i => if a == 1 then high i else 0
      efficacy := high}
    people := [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩], plan := .core }

/-- The location edge comes from a controlled participant. Without
an object proposal for 2 this edge cannot supply a locus. -/
private def atFord : Request :=
  { tied with facts := {basic.facts with locations := [(2,3)]} }

/-- No goal in this event. Only the chief target 9 in the reference
for seeing supplies result 42. The lesser target supplies 41. -/
private def incidental : Request :=
  { atFord with facts := {atFord.facts with
      goals := fun _ _ => 0, effects := [(2,42)]
      references := fun e => if e == .see then [⟨[8,9],id,[(8,41),(9,42)]⟩] else []} }

private def hidden : Request :=
  { incidental with people := [⟨3,1⟩], plan := .free }

/-- The efficacy ranking alone supports the horse. The unspoken actor
still has to be independent and controls the number of the verb. -/
private def ride : Request :=
  { basic with
    facts := { action := .cross, participants := [1,2,3], controls := [(1,2)]
               efficacy := fun i => if i == 2 then 5 else 0 }
    people := [⟨2,1⟩], adverb := FordAdverb.now, plan := .free }

private def aliases : Request :=
  { basic with names := fun i =>
      if i == 2 then [.ordinary "aśva" .masc,.ordinary "aśva" .neuter,
                      .ordinary "amara" .masc,.ordinary "aśva" .masc]
      else names i }

private def repeatObject (k : Nat) : Request :=
  { basic with people := [⟨2,3⟩,⟨2,k⟩], plan := .free }

private def forward := "rāmośvamatrapaśyati"
private def reversed := "rāmamaśvotrapaśyati"
private def dual := "rāmāvaśvāvatrapaśyataḥ"
private def located := "rāmośvamavatāretrapaśyati"
private def fordOnly := "avatāretrapaśyati"

structure Trial where
  label : String
  request : Request
  expected : List (List Role × String)
  reject : List String := []

private def trials : List Trial :=
  let shared := {tied with people := basic.people, plan := DeclLexicon.Plan.free}
  let alternate := {basic with names := fun i => names (i+1)}
  let repeated := "aśvānaśvānatrapaśyati"
  let plural := "rāmāyaśvamatrapaśyanti"
  let instrument := "rāmośvenātrapaśyati"
  let crossing := "aśvenādhunātarati"
  [⟨"Rāma sees the horse",basic,[([.agent,.object],forward)],
      [reversed,dual,"rāmośvamatrapibati","rāmośvamadhunāpaśyati"]⟩,
   ⟨"Horse as actor",pair true 1,[([.object,.agent],reversed)],[forward]⟩,
   ⟨"Dual, first actor",pair false 2,[([.agent,.object],dual)],[forward]⟩,
   ⟨"Dual, second actor",pair true 2,[([.object,.agent],dual)],[reversed]⟩,
   ⟨"Plural agent",{basic with actor := ⟨1,3⟩, people := [⟨1,3⟩,⟨2,1⟩]},
     [([.agent,.object],plural),([.agent,.object],"rāmāaśvamatrapaśyanti")],[forward]⟩,
   ⟨"Gender alternatives and a repeated entry",aliases,
     [([.agent,.object],forward),([.agent,.object],forward),
      ([.agent,.object],"rāmomaramatrapaśyati")],[]⟩,
   ⟨"Names belong to particular participants",alternate,
     [([.agent,.object],"aśvovatāramatrapaśyati")],["avatārośvamatrapaśyati"]⟩,
   ⟨"Goal and causal efficacy",shared,
     [([.agent,.object],forward),([.agent,.instrument],instrument)],[]⟩,
   ⟨"Pair requires an object",{shared with plan := .pair},
     [([.agent,.object],forward)],[instrument]⟩,
   ⟨"Tied goals and instruments",tied,
     [([.agent,.object,.instrument],"rāmośvamavatāreṇātrapaśyati"),
      ([.agent,.instrument,.object],"rāmośvenāvatāramatrapaśyati")],[located]⟩,
   ⟨"Object at the ford",atFord,[([.agent,.object,.locus],located)],[forward]⟩,
   ⟨"Incidental object at the ford",incidental,[([.agent,.object,.locus],located)],[]⟩,
   ⟨"Unmentioned bearer",hidden,[([.locus],fordOnly)],[]⟩,
   ⟨"Wrong reference action",{hidden with facts := {hidden.facts with action := .cross}},
     [],["avatāretratarati"]⟩,
   ⟨"Lower reference goal",{hidden with facts := {hidden.facts with effects := [(2,41)]}},
     [],[fordOnly]⟩,
   ⟨"Missing result",{hidden with facts := {hidden.facts with effects := []}},[],[fordOnly]⟩,
   ⟨"A lower positive goal is not incidental",{hidden with
     facts := {hidden.facts with
       participants := [1,2,3,4]
       goals := fun _ i => if i == 2 then 1 else if i == 4 then 5 else 0}},[],[fordOnly]⟩,
   ⟨"Independent bearer needs no result",{hidden with
     facts := {hidden.facts with controls := [(1,3)], effects := []}},[([.locus],fordOnly)],[]⟩,
   ⟨"Missing goal",{basic with facts := {basic.facts with goals := fun _ _ => 0}},[],[forward]⟩,
   ⟨"Missing name",{basic with names := fun i => if i == 2 then [] else names i},[],[forward]⟩,
   ⟨"Controlled actor",{basic with facts := {basic.facts with controls := [(2,1)]}},[],[forward]⟩,
   ⟨"Horse as instrument",ride,[([.instrument],crossing)],["aśvenādhunātarataḥ"]⟩,
   ⟨"Dual unmentioned actor",{ride with actor := ⟨1,2⟩},
     [([.instrument],"aśvenādhunātarataḥ")],[crossing]⟩,
   ⟨"Controlled unmentioned actor",{ride with
     facts := {ride.facts with controls := [(3,1),(1,2)]}},[],[crossing]⟩,
   ⟨"Actor outside the event",{ride with actor := ⟨4,1⟩},[],[crossing]⟩,
   ⟨"No third mention under pair",{atFord with plan := .pair},[],[located]⟩,
   ⟨"Zero population",{basic with people := [⟨1,1⟩,⟨2,0⟩]},[],[forward]⟩,
   ⟨"Actor count disagrees",{basic with actor := ⟨1,3⟩, people := [⟨1,4⟩,⟨2,1⟩]},
     [],[plural]⟩,
   ⟨"Same identity twice",repeatObject 3,[([.object,.object],repeated)],[]⟩,
   ⟨"Inconsistent plural populations",repeatObject 4,[],[repeated]⟩]

private def insertAtEach (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: bs => (a :: b :: bs) :: (insertAtEach a bs).map (b :: ·)

private def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | a :: rest => (permutations rest).flatMap (insertAtEach a)

/-- Expected readings retain the actual gender, body and number of
each assignment. Distinct spellings of one assignment are queried
separately. Duplicated names must never introduce another rank. -/
private def projected (r : Request) (rows : List (List Item × String)) (w : String) :
    IO (List Reading) := do
  let mut expected := []
  for (xs,u) in rows do
    if w == u then
      let some zs := DeclRepresent.tags xs | throw (IO.userError "Zero nominal count.")
      let some m := Integration.NumberCase.number? r.actor.count | throw (IO.userError "Zero actor count.")
      expected := (zs,r.adverb.cue,r.facts.action,m) :: expected
  return expected

private def verify (t : Trial) : IO (Nat × Nat × Nat) := do
  let r := t.request
  let indices := List.range r.people.length
  let orders := permutations indices
  let rows := DeclIntent.run r indices
  let actual := rows.map fun (xs,w) => (xs.map Item.role,w)
  unless actual.isPerm t.expected && rows.eraseDups.length == rows.length &&
      rows.all (fun (xs,_) => xs.map Item.focus == r.people) do
    throw (IO.userError s!"Unexpected forward result for {t.label} · {reprStr actual}")
  let factorial := indices.foldl (fun n i => n * (i + 1)) 1
  unless orders.eraseDups.length == orders.length && orders.length == factorial do
    throw (IO.userError "Missing contact order.")
  for order in orders do
    unless order.isPerm indices && (DeclIntent.run r order).isPerm rows do
      throw (IO.userError s!"Changed assignments for {t.label} under {order}.")
  for wrong in [indices.tail,0 :: indices,indices.map Nat.succ] do
    unless (DeclIntent.run r wrong).isEmpty do
      throw (IO.userError s!"Invalid schedule accepted for {t.label}.")
  let words := (rows.map Prod.snd).eraseDups
  for w in words ++ t.reject do
    let wanted ← projected r rows w
    let n := DeclIntent.count r w
    unless n == wanted.length && (n == 0) == t.reject.contains w &&
        wanted.eraseDups.length == n do
      throw (IO.userError s!"Count mismatch for {t.label} at {w} · {n}")
    let mut got := []
    for i in [0:n] do
      let some reading := DeclIntent.get r w i | throw (IO.userError s!"Missing index {i} for {w}.")
      got := reading :: got
    unless got.isPerm wanted && (DeclIntent.get r w n).isNone do
      throw (IO.userError s!"Wrong indexed readings for {t.label} at {w}.")
  return (orders.length,rows.length,words.length)

private def checkAll : IO Unit := do
  let mut schedules := 0
  let mut assignments := 0
  let mut accepted := 0
  let mut rejected := 0
  for t in trials do
    let (n,k,m) ← verify t
    schedules := schedules + n
    assignments := assignments + k
    accepted := accepted + m
    rejected := rejected + t.reject.length
  IO.println s!"Checked {trials.length} requests across {schedules} schedules. Matched {assignments} indexed readings to {accepted} accepted (request, spelling) pairs. Rejected {rejected} probes."

private def describe (r : Reading) : String :=
  String.intercalate " · " <| r.1.mapIdx fun i z =>
    let name := DeclLine.base (i == 0) (z.item i) ++ "a"
    let role := match z.role with
      | .agent => "agent" | .object => "object" | .instrument => "instrument"
      | .locus => "locus" | .source => "source" | .recipient => "recipient"
    s!"{name} ({role})"

private def demonstrate (label : String) (r : Request) : IO Unit := do
  IO.println label
  let rows := DeclIntent.run r (List.range r.people.length)
  for w in (rows.map Prod.snd).eraseDups do
    let n := DeclIntent.count r w
    for i in [0:n] do
      let some reading := DeclIntent.get r w i | throw (IO.userError "Missing replay.")
      IO.println s!"  {w}  →  {describe reading}"

def main (args : List String) : IO Unit := do
  if args.contains "--check-all" then
    checkAll
    return
  IO.println "Constructed events. The names stay in the same order when the actor changes."
  demonstrate "Rāma sees the horse." basic
  demonstrate "The horse sees Rāma." (pair true 1)
  demonstrate "Two of each, with Rāma as agent." (pair false 2)
  demonstrate "The same dual spelling, with the horses as agents." (pair true 2)
  demonstrate "Two participants tie as goals and as instruments." tied
  demonstrate "A matching result in another seeing event licenses the object and its location." incidental
  let missing := {incidental with facts := {incidental.facts with effects := []}}
  IO.println s!"  Removing the result leaves {DeclIntent.count missing located} readings."
