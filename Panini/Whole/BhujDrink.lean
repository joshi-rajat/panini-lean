import Panini.Whole.BhujGrade
import Panini.Certified.StemChanges
import Panini.Certified.VrddhiBases

/-!
# pā + tvā and pā + am, and a common printer

Nyāsa on 3.4.22 cites 7.3.33 for pāyaṃ pāyam.
The general vṛddhi candidate on ā is an identity here.
-/

namespace Panini.Whole.Bhuj
open Batch Certified Grammar

def recode (s : Suffix) := (tags s).map fun ch => if ch = 'ṇ' then 'R' else ch

def drinkSite (s : Suffix) : StemChanges.LongSite :=
  {left := ['p'],last := 'A',entry := .paDrink,out := ['p','I'],
   following :=
    {tag := if s = .ktva then .ktva else .other,sounds := slp s,
     marks := recode s,secondary := Absolutives.assigns (designation s) .ardhadhatuka,
     it := insert .drink s}}

def lengthSite (s : Suffix) : VerbAlternation.Site :=
  {left := ['p'],trial := 'A',right := [],a := following .drink s,out := shape .drink}

def ySite (s : Suffix) : VrddhiBases.Verb :=
  {key := "pA",stem := ['p'],final := 'A',affix := ⟨.krt,recode s,suffixText s⟩,
   out := ['p','A','y']}

def afterA (s : Suffix) :=
  if StemChanges.ghuI (drinkSite s) then (drinkSite s).out
  else if VrddhiBases.longARun (ySite s) then (ySite s).out
  else shape .drink

def Drinking (s : Suffix) :=
  ((drinkSite s).following.kn = kit .drink s) ∧
  (StemChanges.GhuI (drinkSite s) ↔ s = .ktva) ∧
  (VerbAlternation.Last (lengthSite s) ↔ s = .namul) ∧
  (VrddhiBases.LongA (ySite s) ↔ s = .namul) ∧
  afterA s = (if s = .ktva then ['p','I'] else ['p','A','y'])

-- connects: Panini.Certified.StemChanges | Panini.Certified.VrddhiBases | drinking | Separate pā of drinking before effective k from the independent ṇit kṛt environment of yuk.
theorem drinking (s : Suffix) : Drinking s := by
  unfold Drinking
  rw [← StemChanges.exactGhuI.iff_spec,← VerbAlternation.exactLast.iff_spec,
    ← VrddhiBases.exactLongA.iff_spec]
  cases s <;> exact ⟨rfl,by decide,by decide,by decide,rfl⟩

def changes : Act → Suffix → List Char
  | .eat => afterJ
  | .drink => afterA

def realize (a : Act) (s : Suffix) : Option String :=
  if avyaya s then
    Phonemes.slpToIAST? (String.mk (changes a s ++ (if insert a s then ['i'] else []) ++ slp s))
  else none

def text : Act → Suffix → String
  | .eat,.ktva => "bhuktvā"
  | .eat,.namul => "bhojam"
  | .drink,.ktva => "pītvā"
  | .drink,.namul => "pāyam"

def Realizes (a : Act) (s : Suffix) (w : String) :=
  Bare a s ∧ reprOK a s ∧ Indeclinable s ∧
  (match a with
    | .eat => Grade s ∧ Contact s
    | .drink => Drinking s) ∧
  Phonemes.slpToIAST? (String.mk (changes a s ++ slp s)) = some w

theorem forms (a : Act) (s : Suffix) :
    realize a s = some (text a s) ∧ Realizes a s (text a s) := by
  refine ⟨?_,bare a s,spelling a s,stable s,?_,?_⟩
  · cases a <;> cases s <;> rfl
  · cases a
    · exact ⟨grade s,final_j s⟩
    · exact drinking s
  · cases a <;> cases s <;> rfl

theorem forms_iff (a : Act) (s : Suffix) (w : String) :
    realize a s = some w ↔ Realizes a s w := by
  rw [(forms ..).1,Option.some.injEq]
  constructor
  · rintro rfl
    exact (forms ..).2
  · intro h
    exact Option.some.inj ((forms a s).2.2.2.2.2.symm.trans h.2.2.2.2)

end Panini.Whole.Bhuj
