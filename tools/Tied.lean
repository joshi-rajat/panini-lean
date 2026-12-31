import Panini.Whole.TiedChoices
open Panini.Whole
open Sight (Sentence)

private def one : String := Liquid.render ⟨.cow,"jal",.place,false,true⟩
private def two : String := Liquid.render ⟨.tree,"jal",.time,true,false⟩
private def milk : String := Liquid.render ⟨.tree,"dugdh",.time,true,false⟩
private def sees : Sentence := ("jalam","rājā","paśyati")
private def reverse : Sentence := ("jalam","rājānam","paśyati")
private def both : Sentence := ("jalam","phalam","paśyati")
private def wrong : Sentence := ("dugdham","rājā","paśyati")

private def describe (u : Sentence) (us : List Sentence) (w : String) : IO Unit := do
  IO.println s!"{w}   {(u::us)}"
  IO.println s!"  {StreamCut.count w.data} divisions before checking the other observations"
  IO.println s!"  {Tied.total u us w.data} joint explanations"
  for js in (Tied.positions u us w.data).eraseDups do
    IO.println ("  " ++ String.intercalate " | " ((StreamCut.pieces w.data 0 js).map String.mk))

open StreamCut (seed fuse)
private def sharp : Sentence := ("jam",(fuse seed seed).base ++ "am","paśyati")
private def doubled := Liquid.render seed ++ Liquid.render seed

private def checkAll : IO Unit := do
  let mut tests := 0
  let s := (one ++ two).data
  unless Tied.total sees [] s == 2 && Tied.total sees [reverse] s == 1 &&
      Tied.positions sees [reverse] s == [[one.data.length]] &&
      Tied.total wrong [] s == 0 && Tied.total sees [] (one ++ milk).data == 0 do
    throw <| IO.userError "Lexical link or role evidence failed."
  unless Tied.positions sharp [] doubled.data == [[19],[]] do
    throw <| IO.userError "The sharp example lost one of its readings."
  for w in [one,two,one ++ two,one ++ milk,milk,one ++ "a",""] do
    let t := w.data
    for u in [sees,reverse,wrong,both,("rājā","jalam","paśyati")] do
      for us in [[],[reverse],[sees],[u,u]] do
        let all := Tied.search u us t
        let cuts := Tied.positions u us t
        unless all.length == Tied.total u us t && all.eraseDups == all &&
            cuts.length ≤ 2 && (all.all fun a => cuts.contains a.2.2.2) &&
            cuts.all (fun js => all.any fun a => js == a.2.2.2) do
          throw <| IO.userError "Joint count, list or position search disagrees."
        tests := tests + 1
  let big := (String.join (List.replicate 32 one)).data
  let many := List.replicate 999 both
  unless Tied.total both many big ≥ 2^1000 && Tied.total both (many ++ [wrong]) big == 0 &&
      (Tied.positions both many big).eraseDups == [StreamCut.cuts big] do
    throw <| IO.userError "Long input, unique division or late contradiction failed."
  IO.println s!"Tied checked {tests} joint inputs, both divisions at the length threshold, 1000 triples with 32 unspaced clauses and one late contradiction."

def main (args : List String) : IO Unit := do
  if (args.filter (· != "--")).isEmpty then
    describe sees [] (one ++ two)
    describe sees [reverse] (one ++ two)
    describe sees [] (one ++ milk)
    describe sharp [] doubled
  else checkAll
