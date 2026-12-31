import Panini.Grammar.VowelJunction
import Panini.Whole.MealHead
import Panini.Certified.Sibilants
import Panini.Certified.Sandhi
import Panini.Certified.Consonants
import Panini.Certified.Pause

/-!
# Joining two genitives to the place head

The first junction precedes o and the second precedes bh. Keep the
internal dual s until its actual neighbor is known. The two possible
nasal spellings occur only before bh in the plural food genitive.
-/

namespace Panini.Whole.Meal
open Batch Grammar Certified
open B063 (Case Count)

def actor (i : Count) := "devadatt" ++ Nominal.underlying .masc .gen i
def patient (j : Count) := "odan" ++ Nominal.underlying .masc .gen j

def ruSite (b : String) : Pause.RuQuery := ⟨b.toList,'s',true,(b.toList,.ru)⟩

def softR (b : String) (p : B191.Phone) (code : Char) :=
  Pause.ruRun (ruSite b) && decide (Visarga.atSite b true Visarga.nominal (.across p) = [.ru]) &&
    B128.ruLetter 'o' false .ru code false == 'r'

def beforeO : B191.Phone := .vowel .o
def beforeBh : B191.Phone := .voiced .labial true

open Sandhi in
def av : Window := ⟨basic .a,basic .o,true,[basic .au]⟩

open Sibilants in
def nasal (sym : Sound) := propose (lit .m) (lit sym) .anusvara

def nasalSite (r : B200.Segment) : Consonants.NasalSite := ⟨.anusvara,.bh,true,true,r⟩

def choices := (B192.nasals B192.ordinary [] .labial (.stop .labial .voicedAsp) []).flatMap
  fun z => match z with
  | .anusvara => B200.parasavarna .anusvara .bh true
  | _ => []

def spellNasal : B200.Segment → String
  | .bare .m => "m"
  | .anusvara => "ṃ"
  | _ => ""

def afterFood (u v : String) :=
  let b := String.mk u.toList.dropLast
  if v.toList.take 2 != ['b','h'] then []
  else match u.toList.getLast? with
  | some 's' => if softR b beforeBh 'B' then [b ++ "r" ++ v] else []
  | some 'm' =>
    if Sibilants.finalM (nasal .bh) then
      (choices.filter (fun r => Consonants.wordNasal (nasalSite r))).map fun x =>
        b ++ spellNasal x ++ v
    else []
  | some 'a' => [u ++ v]
  | _ => []

def beforeFood (u v : String) :=
  let b := String.mk u.toList.dropLast
  if v.toList.head? != some 'o' then []
  else match u.toList.getLast? with
  | some 's' => if softR b beforeO 'o' then [b ++ "r" ++ v] else []
  | some 'm' => if Sibilants.finalM (nasal .o) then [] else [u ++ v]
  | some 'a' =>
    if Sandhi.elevated av then
      (VowelJunction.primary .word .a .o).map (·.surface b (String.mk v.toList.tail))
    else []
  | _ => []

def join (x y w : String) := (afterFood y w).flatMap (beforeFood x)

def Kept (b : String) (p : B191.Phone) :=
  Pause.Ru (ruSite b) ∧ ¬Pause.Visarga ⟨b.toList,.ru,.across p,b.toList ++ ['ḥ']⟩

theorem dual :
    Kept "devadattayo" beforeO ∧ Kept "odanayo" beforeBh := by
  constructor <;> constructor
  all_goals first
    | exact (Pause.exactRu.iff_spec _).mp rfl
    | rw [← Pause.exactVisarga.iff_spec]; decide

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | nasal_iff | The m before o cannot become anusvāra. Before bh both allowed nasal spellings are generated.
theorem nasal_iff :
    ¬Sibilants.FinalMSpec (nasal .o) ∧ Sibilants.FinalMSpec (nasal .bh) ∧
    ∀ r, r ∈ choices ↔ Consonants.wordNasalSpec (nasalSite r) := by
  refine ⟨?_,(Sibilants.exactFinalM.iff_spec _).mp rfl,?_⟩
  · rw [← Sibilants.exactFinalM.iff_spec]
    decide
  · intro r
    rw [← Consonants.exactFinalAnusvara.iff_spec,Consonants.wordNasal,
      Bool.and_eq_true,and_iff_right (show (nasalSite r).atEnd = true from rfl),Consonants.nasalRun,List.contains_iff]
    rfl

theorem strong : Sandhi.Elevated av := (Sandhi.exactVrddhi.iff_spec _).mp rfl

def firstPart : Count → String
  | .sg => "devadattasyau"
  | .du => "devadattayoro"
  | .pl => "devadattānāmo"

def secondPart : Count → List String
  | .sg => ["danasya"]
  | .du => ["danayor"]
  | .pl => ["danānāṃ","danānām"]

def reference (i j k : Count) :=
  (secondPart j).map fun z => firstPart i ++ z ++ word k

theorem joins (i j k : Count) :
    join (actor i) (patient j) (word k) = reference i j k := by
  cases i <;> cases j <;> cases k <;> rfl

end Panini.Whole.Meal
