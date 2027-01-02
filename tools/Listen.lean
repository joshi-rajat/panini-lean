import Panini.Whole.DeclFast

/-!
Read a connected line of short-a nominals, atra or adhunā, and a paused
active present verb. Ranks start at zero. Only the small regression
fixtures use the full list from DeclListen. A replay supplies fresh
identities for nonagents and uses three as a witness for a plural.
-/
open Panini Panini.Whole
open Batch.B063 (Count)
open Grammar.Paradigm (Gender)
open Certified.CaseAssignment (Role)
open DeclListen (Reading)
open DrinkGrade (Cue)
open Sight (Event)

private def gender : Gender → String
  | .masc => "masculine" | .neuter => "neuter"

private def number : Count → String
  | .sg => "singular" | .du => "dual" | .pl => "plural"

private def assignment : Role → String
  | .agent => "nominative agent" | .object => "accusative object"
  | .instrument => "instrumental instrument" | .recipient => "dative recipient"
  | .source => "ablative source" | .locus => "locative locus"

private def adverb : Cue → String
  | .place => "atra" | .time => "adhunā"

private def action : Event → String
  | .see => "see" | .drink => "drink" | .cross => "cross"

private def nouns (r : Reading) : List String :=
  r.1.mapIdx fun i z =>
    let head := DeclLine.base (i == 0) (z.item i) ++ "a"
    s!"{head} {gender z.gender} {assignment z.role} {number z.num}"

/-- Even one reading can have exponentially many *spellings*. When
that product is large, select the observed branch at each junction.
DeclProduct.prefix_free guarantees at most one matching local prefix.
Check each choice again with its actual following phones. -/
private def selected (f : DeclLine.Frame) (xs : List DeclLine.Item) (q : Cue)
    (e : Event) (m : Count) (w : String) : Bool := Id.run do
  let some (u,v,n) := VerbTail.read w | return false
  unless v == e && n == m && (DeclContact.right (VowelScene.plain q)).contains q &&
      (VowelVerb.run e DeclIdentity.now f.actor.id f.actor.count).contains (Sight.finite e m) do
    return false
  let mut rest := u
  let mut first := true
  for x in xs do
    let some part := (DeclLine.add f first x "").find? (rest.startsWith ·) | return false
    let t := rest.drop part.length
    unless (DeclLine.add f first x t).contains rest do return false
    rest := t
    first := false
  return rest == DrinkGrade.tail q

private def replay (w : String) (r : Reading) (test : Bool) : Bool := Id.run do
  let (zs,q,e,m) := r
  let f := DeclChunk.frame m
  let a := VowelScene.plain q
  let x :: xs := DeclRepresent.items 0 zs | return false
  unless (DeclIdentity.diagnose f x xs).isNone do return false
  -- Keep the number of fully expanded spellings linear in input length.
  let small := DeclProduct.total f x xs a DeclIdentity.now ≤ w.length
  if test || !small then
    unless selected f (x :: xs) q e m w do return false
  if test || small then
    return (DeclIdentity.run f x xs a e DeclIdentity.now).contains w
  return true

private def showWord (w : String) (i : Nat) : IO UInt32 := do
  let n := DeclFast.count w
  IO.println s!"{w}  ·  {n} {if n == 1 then "reading" else "readings"}"
  if n == 0 then
    IO.println "  No reading in this fragment."
    return 1
  if i ≥ n then
    IO.eprintln s!"Index {i} is outside the range 0 through {n-1}."
    return 2
  let some r := DeclFast.unrank w i | throw (IO.userError s!"Missing reading {i}")
  unless replay w r false do throw (IO.userError s!"Reading {i} did not replay.")
  let (_,q,e,m) := r
  IO.println s!"  Index {i} (zero-based)"
  for x in nouns r do IO.println s!"    {x}"
  IO.println s!"    {adverb q} · {Sight.finite e m} · {action e} · third person {number m}"
  return 0

private def examples :=
  ["rāmośvamatrapaśyati","rāmāvaśvāvatrapaśyataḥ","devebhyotrapaśyati",
   "mitreatrapaśyati","teeetrapaśyati"]

private def smallInputs := examples ++
  ["rāmāṇyadhunātaranti","rāmāṇiadhunātaranti","devāyadhunāpibanti","devāadhunāpibanti",
   "rāmeṇādhunātarati","rāmābhyāmatrapibataḥ","rāmādatratarataḥ","devānamarānatrapaśyati",
   "deveṣvatrapaśyanti","deveṣuatrapaśyanti","devāyamarāyatrapaśyanti",
   "devebhyodhunāpibataḥ","mitretrataraṃti","mitretrapibati","mitreadhunāpaśyataḥ",
   "aṃotrapaśyati","teṃotrapaśyati","rāmodhunāpibataḥ","rāmenādhunātarati",
   "devasyātrapaśyati","otrapaśyati","trapaśyati","paśyati","rāmo tra paśyati",
   "devotrapaśyatas","?etratarati",""]

private def emit (w : String) (n i : Nat) (r : Reading) : IO Unit := do
  unless replay w r true do throw (IO.userError s!"Replay failed at {w} [{i}].")
  let (_,q,e,m) := r
  IO.println (String.intercalate "\t" [w,toString n,toString i,adverb q,action e,
    Sight.finite e m,number m,String.intercalate "|" (nouns r)])

private def outside (w : String) (n : Nat) : IO Unit := do
  unless (DeclFast.unrank w n).isNone do throw (IO.userError s!"Unexpected reading {n} for {w}.")
  IO.println s!"{w}\t{n}\t{n}\t\t\t\t\t"

private def checkAll : IO Unit := do
  IO.println "word\tcount\tindex\tadverb\tevent\tverb\tagreement\tnouns"
  for w in smallInputs do
    let n := DeclFast.count w
    let rs := DeclListen.read w
    unless rs.length == n && rs.eraseDups.length == n do
      throw (IO.userError s!"Count or uniqueness mismatch for {w}.")
    for r in rs, i in [0:n] do
      unless DeclFast.unrank w i == some r do throw (IO.userError s!"Wrong index {i} for {w}.")
      emit w n i r
    outside w n
  -- With 41 e's the answer exceeds 64 bits. Never enumerate this chart.
  let w := "t" ++ String.mk (List.replicate 41 'e') ++ "trapaśyati"
  let n := DeclFast.count w
  unless n == 2 * 3^40 do throw (IO.userError "Unexpected count for 41 copies of e.")
  for i in [0,n-1] do
    let some r := DeclFast.unrank w i | throw (IO.userError s!"No large-case reading {i}.")
    emit w n i r
  outside w n

private def usage := "Usage: lake env lean --run tools/Listen.lean -- WORD [INDEX]"

def main (args : List String) : IO UInt32 := do
  let args := args.dropWhile (· == "--")
  if args == ["--check-all"] then
    checkAll
    return 0
  IO.println "Spelling candidates for ordinary short-a nouns. Each replay uses representative counts and identities."
  match args with
  | [] =>
    IO.println usage
    for w in examples do
      let code ← showWord w 0
      unless code == 0 do return code
    return 0
  | ["--help"] => IO.println usage; return 0
  | [w] => showWord w 0
  | [w,idx] =>
    let some i := idx.toNat? | do
      IO.eprintln "Use a nonnegative decimal index starting at zero."
      return 2
    showWord w i
  | _ => IO.eprintln usage; return 2
