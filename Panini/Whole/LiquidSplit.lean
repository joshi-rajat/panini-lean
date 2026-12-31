import Panini.Whole.LiquidRun

/-!
# A left inverse without word breaks

Only the first and last characters are needed to select the widths of
the two cuts. After cutting, check the entire proposed spelling. The
middle can contain arbitrary repetitions of any part of the endings.
-/

namespace Panini.Whole.Liquid
open DrinkGrade (Cue)

def item (w : String) : Gomati.Item :=
  match w.data.head? with
  | some 'g' => .cow
  | some 'v' => .tree
  | _ => .barley

def cue (cs : List Char) : Cue :=
  if cs.getLast? = some 'a' then .place else .time

def marks (c : Cue) (s : String) : Bool × Bool :=
  ([(false,false),(true,false),(false,true),(true,true)].find?
    fun (m,g) => span c m g == s).getD (false,false)

def split (i : Gomati.Item) (cs : List Char) : Reading :=
  let c := cue cs
  let k := cs.length - (span c false false).data.length
  let a := marks c (String.mk (cs.drop k))
  ⟨i,String.mk (cs.take k),c,a.1,a.2⟩

def guess (w : String) : Reading :=
  let i := item w
  split i (w.data.drop i.expected.data.length)

theorem item_read (r : Reading) : item (render r) = r.item := by
  rcases r with ⟨i,b,c,m,g⟩
  cases i <;> rfl

theorem cue_read (c : Cue) (m g : Bool) (b : List Char) :
    cue (b ++ (span c m g).data) = c := by
  rw [cue,List.getLast?_append]
  cases c <;> cases m <;> cases g <;> rfl

theorem right_width (c : Cue) (m g : Bool) :
    (span c m g).data.length = (span c false false).data.length := by
  cases c <;> cases m <;> cases g <;> rfl

theorem marked (c : Cue) (m g : Bool) : marks c (span c m g) = (m,g) := by
  cases c <;> cases m <;> cases g <;> decide +kernel

theorem invert (r : Reading) : guess (render r) = r := by
  rw [guess,item_read]
  rcases r with ⟨i,b,c,m,g⟩
  change split i ((_ ++ (b ++ span c m g) : String).data.drop i.expected.data.length) = _
  simp only [String.data_append,List.drop_left]
  unfold split
  dsimp only
  rw [cue_read,List.length_append,right_width c m g,Nat.add_sub_cancel,
    List.drop_left,List.take_left,marked]

theorem unique {r t : Reading} (h : render r = render t) : r = t :=
  (invert r).symm.trans ((congrArg guess h).trans (invert t))

def parse (w : String) : Option Reading :=
  let r := guess w
  if render r = w ∧ onset r.base ∧ Integration.Retroflex.supported r.base then some r else none

theorem parse_iff (w : String) (r : Reading) :
    parse w = some r ↔ Valid r.base ∧ w = render r := by
  have d (b : String) : (onset b = true ∧ Integration.Retroflex.supported b = true) ↔ Valid b := by
    simp [onset,Valid,and_comm]
  simp only [parse,Option.ite_none_right_eq_some,Option.some.injEq,← and_assoc]
  constructor
  · rintro ⟨⟨⟨h,t⟩,f⟩,rfl⟩
    exact ⟨(d _).mp ⟨t,f⟩,h.symm⟩
  · rintro ⟨h,rfl⟩
    rw [invert]
    exact ⟨⟨⟨rfl,((d _).mpr h).1⟩,((d _).mpr h).2⟩,rfl⟩

end Panini.Whole.Liquid
