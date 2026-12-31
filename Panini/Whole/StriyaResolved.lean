import Panini.Whole.StriyaLift
import Panini.Whole.VanStem
import Panini.Whole.AgeStem

/-!
# Licensing the case slot after overruling a feminine proposal

Keep each earlier record intact. The slot follows the winning instruction,
including a bare nominal after a prohibition. A body already altered by
the van operation must not be replaced by the stored lexical spelling.
-/

namespace Panini.Whole.Striya
open Batch Certified Feminines
open B063 (Case Count)

def formed (f : VanStem.Form) : Base := ⟨String.mk f.1,match f.2 with
  | .ngip => .ngip
  | .bare => .stem
  | .tap => .tap
  | .dap => .dap
  | _ => .other⟩

open VanStem in
theorem survives (s : Stem) : Usable formed (VanStem.grammar.outputs s) := by
  intro f h
  have shiftedOk (a : FeminineDerivations.Early.Coupled ⟨s,f⟩) :
      Nominal (formed f).source := by
    obtain ⟨_,p,_,e⟩ := a
    change f = (p ++ ['v','a','r'],Offer.ngip) at e
    rw [e]
    exact Or.inr (Or.inl (Or.inl rfl))
  have a := (results s f).mp h
  rcases a with ⟨_,_,rfl⟩ | ⟨_,⟨_,r⟩ | ⟨_,t⟩⟩
  · exact .inl rfl
  · rcases r with ⟨_,⟨_,c⟩ | ⟨_,rfl⟩⟩ | ⟨_,rfl | rfl | ⟨_,c⟩⟩
    · exact shiftedOk c
    · exact .inr (.inl (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inl rfl
    · exact shiftedOk c
  · rcases t with ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inl (.inl rfl))
    · exact .inl rfl

def casesOf (s : Stem) (c : Case) (n : Count) :=
  attach formed (VanStem.grammar.outputs s) c n

-- connects: Panini.Whole.VanStem | Panini.Whole.StriyaSlot | resolved | A veto or a restoration changes the base, and only the surviving pair receives the underlying case ending.
theorem resolved (s : Stem) (c : Case) (n : Count) (f : VanStem.Form) (u : String) :
    (f,u) ∈ casesOf s c n ↔ VanStem.Reading s f ∧ u = B063.sup c n := by
  rw [casesOf,reflect _ _ (survives s),VanStem.results]

theorem atMostThree (s : Stem) (c : Case) (n : Count) :
    (casesOf s c n).length ≤ 3 := by
  rw [casesOf,count _ _ (survives s),Pass.outputs,List.length_map]
  exact VanStem.bound s

def oralBase (o : AgeStem.Output) : Base :=
  ⟨o.1, match o.2.getLast? with
    | some (.tap,_) => .tap
    | some (.ngip,_) => .ngip
    | some (.ngis,_) => .ngis
    | _ => .other⟩

theorem terminal (x : AgeStem.Input) : Usable oralBase (AgeStem.derive.outputs x) := by
  intro o h
  obtain ⟨_,_,_,k,_,rfl⟩ := (AgeStem.outcomes x o).mp h
  cases k <;> simp [oralBase,AgeStem.visible,Nominal]

def inflections (x : AgeStem.Input) (c : Case) (n : Count) :=
  attach oralBase (AgeStem.derive.outputs x) c n

-- connects: Panini.Whole.AgeStem | Panini.Whole.StriyaSlot | age | The last affix of the licensed chain supplies the nominal support, including ṅīṣ after ṣpha.
theorem age (x : AgeStem.Input) (c : Case) (n : Count) (o : AgeStem.Output) (u : String) :
    (o,u) ∈ inflections x c n ↔
      (AgeStem.Scope x ∧ ∃ e, AgeStem.Heard x e ∧
          ∃ k, AgeStem.Wins x (AgeStem.stem x e) k ∧ o = AgeStem.visible x.word k) ∧
      u = B063.sup c n := by
  rw [inflections,reflect _ _ (terminal x),AgeStem.outcomes]

theorem atMostTwo (x : AgeStem.Input) (c : Case) (n : Count) :
    (inflections x c n).length ≤ 2 := by
  rw [inflections,count _ _ (terminal x)]
  exact (AgeStem.bounded _).1

def three : Stem := {word := "bahudhīvan",kind := .bahuvrihi,suffixName := "kvanip"}

theorem sharp (c : Case) (n : Count) : (casesOf three c n).length = 3 := by
  rw [casesOf,count _ _ (survives three)]
  decide +kernel

theorem distinct :
    casesOf three .dat .du =
      [(("bahudhīvan".toList,.dap),"bhyām"),(("bahudhīvan".toList,.bare),"bhyām"),
       (("bahudhīvar".toList,.ngip),"bhyām")] ∧
    casesOf {word := "svasṛ",citation := "svasṛ"} .nom .sg =
      [(("svasṛ".toList,.bare),"su")] := by
  decide +kernel

end Panini.Whole.Striya
