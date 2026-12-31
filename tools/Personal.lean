import Panini.Whole.PersonalReader

/-! Compare independent pronoun derivations. -/
open Panini Panini.Whole.Personal Panini.Batch
open B169 (Register)

private def count : B063.Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

private def describe (x : Cell) : String :=
  let role := match x.row with
    | .nom => "nominative" | .acc => "accusative" | .instr => "instrumental"
    | .dat => "dative" | .abl => "ablative" | .gen => "genitive" | .loc => "locative"
  let size := match x.number with
    | .sg => "singular" | .du => "dual" | .pl => "plural"
  s!"{key x.person} {role} {size}"

private def table (r : Register) : IO Unit := do
  let words := (cells.map (other r)).eraseDups
  IO.println s!"{cells.length} cells, {words.length} spellings"
  IO.println "stem + suffix under d deletion    |    under ad deletion    |    at pause"
  for x in cells do
    let h := history r x
    let a := String.mk (stem x h)
    let b := String.mk (secondStem r x)
    let w := render x h
    if a != b || h.exponent != secondEnding x then
      IO.println s!"{a} + {h.exponent}    |    {b} + {secondEnding x}    |    {w}"
  IO.println "The table shows just the rows with a visible stem or suffix difference."

private def check (r : Register) : IO Unit := do
  let mut differences := 0
  let mut changed := 0
  let mut distinct := []
  for x in cells do
    let i : Input := ⟨x.person,x.row,count x.number⟩
    let h := history r x
    let w := render x h
    unless generate r i == [((x,h),w)] && w == other r x &&
        (read r w).contains x && recover r w == some (standard r x) do
      throw <| IO.userError s!"Pronoun replay failed on {describe x}"
    for y in cells do
      unless (standard r x == standard r y) == (w == other r y) do
        throw <| IO.userError s!"Mismatch for {describe x} and {describe y}"
    if stem x h != secondStem r x then
      differences := differences + 1
      unless (alternatives (secondEnding x).data).contains h.exponent.data do
        throw <| IO.userError s!"Unexplained contact for {describe x}"
    if h.last == .delete then changed := changed + 1
    distinct := w :: distinct
    unless (generate r {i with count := 0}).isEmpty do
      throw <| IO.userError "Allowed a zero count."
  let usual := r == .ordinary
  unless cells.length == 42 && differences == 6 && changed == (if usual then 16 else 18) &&
      distinct.eraseDups.length == (if usual then 34 else 36) do
    throw <| IO.userError "Unexpected personal pronoun grid."

def main (args : List String) : IO Unit := do
  let args := args.filter (· != "--")
  let r := if args.contains "--vedic" then Register.vedic else Register.ordinary
  match args.filter (· != "--vedic") with
  | ["--check-all"] =>
    check .ordinary
    check .vedic
    IO.println "Checked 84 personal pronoun cells, including 12 differing stems. Compared 3,528 pairs."
  | [] => table r
  | ws =>
    for w in ws do
      IO.println w
      let options := read r w
      if options.isEmpty then IO.println "  No full-form reading at pause."
      for x in options do IO.println s!"  {describe x}"
