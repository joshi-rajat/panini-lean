import Panini.Whole.DeclLexicon
import Panini.Whole.DeclQuery

/-!
Read a connected line of short-a nominals, atra or adhunā, and a paused
active present verb. Ranks start at zero. Only the small regression
fixtures use the full list from DeclListen. A replay supplies fresh
identities for nonagents and uses three as a witness for a plural.
Optional vocabulary and role requirements restrict the chart itself.
Indices in that mode refer to the remaining readings in their original
order. The supplied vocabulary is a spelling filter on ordinary nouns.
-/
open Panini Panini.Whole
open Batch.B063 (Count)
open Grammar.Paradigm (Gender)
open Certified.CaseAssignment (Role)
open DeclListen (Reading)
open DrinkGrade (Cue)
open Sight (Event)
open DeclLexicon (Plan Book machine start)

private def plan? : String → Option Plan
  | "--book" => some .free
  | "--pair" => some .pair
  | "--core" => some .core
  | _ => none

private def parseEntry (s : String) : Except String Nouns.Entry := do
  let [head,label] := s.splitOn ":" | throw s!"Expected a headword with :m or :n, got {s}."
  let g : Gender ← match label with
    | "m" => pure .masc
    | "n" => pure .neuter
    | _ => throw s!"Unknown gender in {s}. Use :m or :n."
  let e := Nouns.Entry.ordinary head g
  unless e.check do throw s!"Expected an ordinary short-a headword in precomposed IAST, got {head}."
  return e

private def parseBook (raw : List String) : Except String Book := do
  if raw.isEmpty then throw "Supply at least one headword with :m or :n."
  raw.mapM parseEntry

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

private def quantity (n : Nat) := s!"{n} {if n == 1 then "reading" else "readings"}"

private def showWord (w : String) (i : Nat) (limits : Option (Book × Plan) := none) :
    IO UInt32 := do
  let (n,atRank) := match limits with
    | none => (DeclFast.count w,DeclFast.unrank w)
    | some (b,p) =>
      let a := machine b p
      (DeclQuery.count a start w,DeclQuery.unrank a start w)
  if limits.isSome then IO.println s!"Before filtering · {quantity (DeclFast.count w)}"
  IO.println s!"{w}  ·  {quantity n}"
  if n == 0 then
    IO.println (if limits.isSome then "  No reading meets these conditions."
      else "  No reading in this fragment.")
    return 1
  if i ≥ n then
    IO.eprintln s!"Index {i} is outside the range 0 through {n-1}."
    return 2
  let some r := atRank i | throw (IO.userError s!"Missing reading {i}")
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

private def emit (w : String) (n i : Nat) (r : Reading) (extra : List String := []) : IO Unit := do
  unless replay w r true do throw (IO.userError s!"Replay failed at {w} [{i}].")
  let (_,q,e,m) := r
  IO.println (String.intercalate "\t" (extra ++ [w,toString n,toString i,adverb q,action e,
    Sight.finite e m,number m,String.intercalate "|" (nouns r)]))

private def outside (w : String) (n : Nat) (atRank : Nat → Option Reading)
    (extra : List String := []) : IO Unit := do
  unless (atRank n).isNone do throw (IO.userError s!"Unexpected reading {n} for {w}.")
  IO.println (String.intercalate "\t" (extra ++ [w,toString n,toString n,"","","","",""]))

private def longInput := "t" ++ String.mk (List.replicate 41 'e') ++ "trapaśyati"
private def header := "word\tcount\tindex\tadverb\tevent\tverb\tagreement\tnouns"

private def checkAll : IO Unit := do
  IO.println header
  for w in smallInputs do
    let n := DeclFast.count w
    let rs := DeclListen.read w
    unless rs.length == n && rs.eraseDups.length == n do
      throw (IO.userError s!"Count or uniqueness mismatch for {w}.")
    for r in rs, i in [0:n] do
      unless DeclFast.unrank w i == some r do throw (IO.userError s!"Wrong index {i} for {w}.")
      emit w n i r
    outside w n (DeclFast.unrank w)
  -- With 41 e's the answer exceeds 64 bits. Never enumerate this chart.
  let w := longInput
  let n := DeclFast.count w
  unless n == 2 * 3^40 do throw (IO.userError "Unexpected count for 41 copies of e.")
  for i in [0,n-1] do
    let some r := DeclFast.unrank w i | throw (IO.userError s!"No large-case reading {i}.")
    emit w n i r
  outside w n (DeclFast.unrank w)

private def checkBook (flag w : String) (raw : List String) (expected : Option Nat := none) :
    IO Unit := do
  let some p := plan? flag | throw (IO.userError s!"Unknown plan {flag}")
  let extra := [flag,String.intercalate "|" raw,toString (DeclFast.count w)]
  let .ok b := parseBook raw | do
    IO.println (String.intercalate "\t" (extra ++ [w,"invalid","","","","","",""]))
    return
  let a := machine b p
  let n := DeclQuery.count a start w
  let atRank := DeclQuery.unrank a start w
  match expected with
  | none =>
    let rs := DeclQuery.read a start w
    unless n == rs.length do throw (IO.userError s!"Filtered count mismatch for {w}.")
    for r in rs, i in [0:n] do
      unless atRank i == some r do throw (IO.userError s!"Filtered rank mismatch at {w} [{i}].")
      emit w n i r extra
  | some total =>
    unless n == total do throw (IO.userError s!"Expected {total} filtered readings, found {n}.")
    for i in [0,n/2,n-1] do
      let some r := atRank i | throw (IO.userError s!"Missing large filtered reading {i}.")
      emit w n i r extra
  outside w n atRank extra

private def checkBooks : IO Unit := do
  IO.println ("plan\tbook\tbefore\t" ++ header)
  let w := "rāmośvamatrapaśyati"
  let pair := ["rāma:m","aśva:m"]
  for flag in ["--book","--core","--pair"] do
    checkBook flag "rāmāvaśvāvatrapaśyataḥ" pair
    checkBook flag "rāmośvamambareṇātrapaśyati" (pair ++ ["ambara:n"])
    checkBook flag "rāmośvamaśvetrapaśyati" pair
  checkBook "--pair" w pair
  checkBook "--pair" w (pair ++ pair)
  checkBook "--pair" w (pair ++ ["aśva:n"])
  checkBook "--pair" "rāmamaśvotrapaśyati" pair
  checkBook "--pair" w ["rāma:m","śva:m"]
  checkBook "--pair" w ["rāma:n","aśva:m"]
  checkBook "--core" "rāmośvamaśvotrapaśyati" pair
  checkBook "--core" "rāmośvamaśvamatrapaśyati" pair
  checkBook "--book" "devebhyotrapaśyati" ["deva:m","deva:n","devebhya:m","deva:m"]
  checkBook "--book" "mitreatrapaśyati" ["mitra:n"]
  checkBook "--book" "mitreatrapaśyati" ["mitra:m"]
  checkBook "--book" "devānamarānatrapaśyati" ["deva:m","amara:m"]
  checkBook "--book" "teeetrapaśyati" ["ta:m","aa:n","tea:n"]
  for bad in [[],["rāma"],["rāma:f"],["rāma:m:n"],["a:m"],["rāmā:m"],
      ["ra\u0304ma:m"],pair ++ ["a?śva:n"]] do
    checkBook "--book" w bad
  -- The first headword ta consumes te, while tea consumes tee.
  -- Subsequent aa consumes just e, with two genders per mention.
  checkBook "--book" longInput ["ta:m","ta:n","aa:m","aa:n"] (some (2^41))
  checkBook "--book" longInput ["tea:m","tea:n","aa:m","aa:n"] (some (2^40))

private def usage := String.intercalate "\n" [
  "lake env lean --run tools/Listen.lean -- WORD [INDEX]",
  "lake env lean --run tools/Listen.lean -- MODE WORD INDEX HEADWORD:m [HEADWORD:n ...]",
  "Ranks start at zero. Use :m for masculine or :n for neuter.",
  "--book   Require every mention to be in the supplied vocabulary.",
  "--pair   Require exactly two listed mentions, one agent and one object in either order.",
  "--core   Require that same pair and allow additional mentions in other roles."]

private def showBook (p : Plan) (args : List String) : IO UInt32 := do
  let w :: idx :: raw := args | do
    IO.eprintln usage
    return 2
  let some i := idx.toNat? | do
    IO.eprintln "Use a nonnegative decimal index starting at zero."
    return 2
  match parseBook raw with
  | .error err => IO.eprintln err; return 2
  | .ok b => showWord w i (some (b,p))

def main (args : List String) : IO UInt32 := do
  let args := args.dropWhile (· == "--")
  if args == ["--check-all"] then
    checkAll
    return 0
  if args == ["--check-books"] then
    checkBooks
    return 0
  IO.println "Spelling candidates for ordinary short-a nouns. Each replay uses representative counts and identities."
  if let flag :: rest := args then
    if let some p := plan? flag then return ← showBook p rest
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
