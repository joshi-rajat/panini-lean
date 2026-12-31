import Panini.Whole.Pass
import Panini.Whole.StackForced
import Panini.Derivation.Nominalizer
import Panini.Certified.ActionNouns
import Panini.Certified.Declension
import Panini.Certified.Sandhi
import Panini.Certified.ClusterChanges

/-!
# The instrumental singular of a prefixed grah noun

Only pra, pari, ava or ni, one immediately preceding token. The particle and
the semantic observations must concern this occurrence of grah. We compare
the a-affixes in an ordinary action reading or a named balance cord or rein.
The instrumental singular is supplied for the entire noun, independently of
whether the noun denotes an action or an instrument. A positive observation
reports the meaning expressed here. Absent observations are false. Exclude
a mixed imprecation and drought reading instead of inventing a priority.
A missed action trigger leaves ordinary ap available in this comparison.
That fallback does not certify any particular lexical use of a noun.

Nominalizer stops at an uninflected stem. We reuse its marked suffixes and
grade calculation. New here are occurrence-local competition after verbal
designation and the continuation through ṭā, ina, guṇa and ṇatva, including
the two lengths inside the intervening string. No ud, sam, bare stake,
pervasion, extra naming licenses, gender alternatives, external modifiers,
Vedic options, accent or external junction. In the illustrations with a
longer compound only the prefixed final member is modeled.

Kāśikā on imprecation, desire to acquire and the sacrificial sense
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.46.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.47.htm
Nyāsa on optional displacement of ap, the two kinds of cord, and lexical ap
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.51.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.52.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm
Kāśikā on the three operations after nominalization
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.ActionName
open Certified Derivation
open ActionNouns (Feature Meaning Preverb)
open Nominalizer (Suffix)

inductive Left where
  | pra | pari | ava | ni
  deriving DecidableEq

def Left.text : Left → String
  | .pra => "pra" | .pari => "pari" | .ava => "ava" | .ni => "ni"

def Left.entry : Left → Preverb
  | .pra => .pra | .pari => .pari | .ava => .ava | .ni => .ni

structure Input where
  left : Left
  node : Nat
  related : List Nat
  tags : List (Nat × Feature)
  meaning : Meaning := .action
  use : Batch.B017.Frame := .other
  reference : Particles.Reference := .nonSubstantial

def action (x : Input) : Particles.Action := ⟨x.node,.other "grah",false⟩
def token (x : Input) : Stack.Token := ⟨x.left.text,x.use,x.reference,x.related⟩

def AtSite (x : Input) (f : Feature) := (x.node,f) ∈ x.tags

def Strong (x : Input) :=
  x.meaning = .action ∧
    (((x.left = .ava ∨ x.left = .ni) ∧ AtSite x .curse) ∨
     (x.left = .pra ∧ AtSite x .seekingGain) ∨
     (x.left = .pari ∧ AtSite x .sacrifice))

def Drought (x : Input) :=
  x.meaning = .action ∧ x.left = .ava ∧ AtSite x .rain ∧
    AtSite x .due ∧ ¬ AtSite x .occurred

def Cord (x : Input) :=
  x.meaning = .participant .instrument true ∧ x.left = .pra ∧ AtSite x .cord ∧
    (AtSite x .suspendingScales ∨ AtSite x .controllingTeam)

def Scope (x : Input) :=
  Stack.Prefix (action x) true (token x) ∧ (x.meaning = .action ∨ Cord x) ∧
    ¬ (Strong x ∧ Drought x)

def Licensed (x : Input) : Suffix → Prop
  | .ap => ¬ Strong x
  | .ghan => Strong x ∨ Drought x ∨ Cord x

def facts (x : Input) :=
  (x.tags.filter (fun t => t.1 == x.node)).map Prod.snd

theorem facts_iff (x : Input) (f : Feature) : f ∈ facts x ↔ AtSite x f := by
  simp [facts,AtSite,List.mem_map,Prod.exists]

def offer (x : Input) (a : ActionNouns.Affix) : ActionNouns.Query :=
  let ps := [x.left.entry]
  ⟨⟨"grah","grah",ps,x.meaning,facts x⟩,ps,"grah",a⟩

def strong (x : Input) :=
  let q := offer x .ghan
  x.meaning == .action &&
    (ActionNouns.select ActionNouns.curseTest [.ghan] q ||
     ActionNouns.select ActionNouns.seekTest [.ghan] q ||
     ActionNouns.select ActionNouns.ritualTest [.ghan] q)

def drought (x : Input) := x.meaning == .action &&
  ActionNouns.select ActionNouns.droughtTest [.ghan,.ap] (offer x .ghan)

def cord (x : Input) :=
  let q := offer x .ghan
  ActionNouns.select ActionNouns.balanceTest [.ghan,.ap] q ||
  ActionNouns.select ActionNouns.reinTest [.ghan,.ap] q

section
open ActionNouns (Ordinary Gives Result nextTo next_iff)

theorem strong_iff (x : Input) : strong x = true ↔ Strong x := by
  by_cases m : x.meaning = .action
  · cases p : x.left <;>
      simp [strong,Strong,ActionNouns.exactCurse.iff_spec,ActionNouns.exactSeek.iff_spec,
        ActionNouns.exactRitual.iff_spec,ActionNouns.CurseReading,ActionNouns.SeekReading,
        ActionNouns.RitualReading,offer,Ordinary,Gives,Result,← next_iff,nextTo,
        facts_iff,m,p,Left.entry]
  · simp [strong,Strong,m]

theorem drought_iff (x : Input) : drought x = true ↔ Drought x := by
  by_cases m : x.meaning = .action
  · cases p : x.left <;>
      simp [drought,Drought,ActionNouns.exactDrought.iff_spec,ActionNouns.DroughtReading,
        offer,Ordinary,Gives,Result,← next_iff,nextTo,facts_iff,m,p,Left.entry]
  · simp [drought,Drought,m]

theorem cord_iff (x : Input) : cord x = true ↔ Cord x := by
  by_cases m : x.meaning = .participant .instrument true
  · cases p : x.left <;>
      simp [cord,Cord,ActionNouns.exactBalance.iff_spec,ActionNouns.exactRein.iff_spec,
        ActionNouns.BalanceReading,ActionNouns.ReinReading,offer,Ordinary,Gives,
        Result,← next_iff,nextTo,facts_iff,m,p,Left.entry,and_or_left]
  · simp [cord,Cord,ActionNouns.exactBalance.iff_spec,ActionNouns.exactRein.iff_spec,
      ActionNouns.BalanceReading,ActionNouns.ReinReading,offer,m]

def ready (x : Input) :=
  Stack.bit (action x) true (token x) &&
    ActionNouns.select ActionNouns.specialApTest [.ap] (offer x .ap) &&
    (x.meaning == .action || cord x) && !(strong x && drought x)

-- connects: Panini.Whole.StackForced | Panini.Certified.ActionNouns | ready_iff | A verbal link and the lexical ap grant must hold on the same grah before competition.
theorem ready_iff (x : Input) : ready x = true ↔ Scope x := by
  have o (h : x.meaning = .action ∨ Cord x) : Ordinary (offer x .ap).x := by
    rcases h with a|c
    · exact .inl a
    · exact .inr ⟨.instrument,c.1,by decide⟩
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Stack.bit_iff _ _ _ (by simp [action]),ActionNouns.exactSpecialAp.iff_spec,
    Bool.or_eq_true,beq_iff_eq,cord_iff,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,
    strong_iff,drought_iff]
  constructor
  · exact fun ⟨⟨⟨p,_⟩,h⟩,k⟩ => ⟨p,h,k⟩
  · exact fun ⟨p,h,k⟩ => ⟨⟨⟨p,o h,.inl rfl,rfl,rfl,rfl⟩,h⟩,k⟩

end

def choices (x : Input) : List Suffix :=
  if ready x then
    if strong x then [.ghan]
    else if drought x || cord x then [.ap,.ghan] else [.ap]
  else []

theorem selection (x : Input) (a : Suffix) :
    a ∈ choices x ↔ Scope x ∧ Licensed x a := by
  cases a <;> by_cases r : Scope x <;> by_cases s : Strong x <;>
    by_cases m : Drought x ∨ Cord x <;>
    simp [choices,ready_iff,strong_iff,drought_iff,cord_iff,Licensed,r,s,m]

/-- The instrumental operation takes the actual stem, including the
single surviving a, from the earlier marked-suffix calculation. -/
def body (p : Left) (a : Suffix) :=
  p.text.toList ++ (Nominalizer.iast (Nominalizer.rootStem false a)).toList

def vowel (a : Suffix) : Char := if a = .ghan then 'ā' else 'a'

theorem graded (p : Left) (a : Suffix) :
    body p a = p.text.toList ++ ['g','r',vowel a,'h','a'] := by
  have g := Nominalizer.length ['g','r'] 'h' (by decide) a
  have b : Nominalizer.base false = ['g','r'] ++ ['a','h'] := rfl
  rw [body,Nominalizer.rootStem,b,g,(Nominalizer.markers a).2.2.1]
  cases a <;> rfl

def oblique (w : List Char) :=
  Declension.ShortA.run .triple ⟨w,none,.ins,.sg,.replace "ina"⟩

def contact (w : List Char) :=
  Sandhi.basicGuna ⟨Sandhi.basic .a,Sandhi.basic .i,
    w.getLast? == some 'a',[Sandhi.basic .e]⟩

def dental (w : List Char) :=
  if oblique w && contact w then some (w.dropLast ++ ['e','n','a']) else none

-- connects: Panini.Certified.Declension | Panini.Certified.Sandhi | dental_iff | Only a short-a base gives ina here and supports the joint e with its initial vowel.
theorem dental_iff (w z : List Char) :
    dental w = some z ↔ ∃ u, w = u ++ ['a'] ∧ z = u ++ ['e','n','a'] := by
  have i : oblique w = true ↔ ∃ u, w = u ++ ['a'] := by
    rw [oblique,Declension.orderedObliques.iff_spec,Declension.ShortA.triple]
    exact and_iff_left ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have g : contact w = true ↔ ∃ u, w = u ++ ['a'] := by
    rw [contact,Sandhi.exactGuna.iff_spec,Sandhi.Guna]
    simp only [beq_iff_eq,List.getLast?_eq_some_iff]
    exact and_iff_left ⟨rfl,.i,rfl,List.Mem.head _⟩
  have ok : (oblique w && contact w) = true ↔ ∃ u, w = u ++ ['a'] := by
    rw [Bool.and_eq_true,i,g,and_self]
  unfold dental
  constructor
  · split
    · next h =>
      obtain ⟨u,rfl⟩ := ok.mp h
      intro e
      exact ⟨u,rfl,by simpa using (Option.some.inj e).symm⟩
    · simp
  · rintro ⟨u,rfl,rfl⟩
    rw [if_pos (ok.mpr ⟨u,rfl⟩)]
    simp

def letter : Char → ClusterChanges.Letter
  | 'r' => ClusterChanges.lit .r
  | 'a' => ClusterChanges.lit .a
  | 'ā' => .plain .aa
  | 'h' => ClusterChanges.lit .h
  | 'e' => ClusterChanges.lit .e
  | _ => .other

/-- Scan back from the ending to the nearest r. The r of pra or pari
cannot stand in for the r of the root. -/
def scan (back : List Char) : ClusterChanges.Local :=
  let source := (back.dropWhile (· != 'r')).headD '?'
  let gap := (back.takeWhile (· != 'r')).reverse.map letter
  ⟨ClusterChanges.propose (letter source) gap,0,0⟩

def turn (w : List Char) : Option String :=
  match w.reverse with
  | 'a' :: 'n' :: back =>
    if ClusterChanges.separated (scan back) then some (String.mk (back.reverse ++ ['ṇ','a']))
    else none
  | _ => none

theorem turns (u : List Char) (v : Char) (h : v = 'a' ∨ v = 'ā') :
    turn (u ++ ['r',v,'h','e','n','a']) =
      some (String.mk (u ++ ['r',v,'h','e','ṇ','a'])) := by
  have t : ClusterChanges.separated (scan ('e' :: 'h' :: v :: 'r' :: u.reverse)) = true := by
    rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
      ← ClusterChanges.sound_iff]
    rcases h with rfl|rfl <;> exact ⟨rfl,rfl,by intro e; contradiction,rfl⟩
  rw [turn,List.reverse_append]
  change (if ClusterChanges.separated (scan ('e' :: 'h' :: v :: 'r' :: u.reverse)) then
      some (String.mk (('e' :: 'h' :: v :: 'r' :: u.reverse).reverse ++ ['ṇ','a']))
      else none) = _
  rw [if_pos t]
  simp

def finish (p : Left) (a : Suffix) := (dental (body p a)).bind turn

def spelling (p : Left) (a : Suffix) :=
  p.text ++ (if a = .ghan then "grāheṇa" else "graheṇa")

-- connects: Panini.Derivation.Nominalizer | Panini.Certified.Declension | finish_eq | Marker retention grades the root while the overt suffix supplies the short a licensing ina.
-- connects: Panini.Certified.Sandhi | Panini.Certified.ClusterChanges | finish_eq | The new e and the actual graded vowel are both in the span from r to the ending nasal.
theorem finish_eq (p : Left) (a : Suffix) : finish p a = some (spelling p a) := by
  have d := (dental_iff (body p a) (p.text.toList ++ ['g','r',vowel a,'h','e','n','a'])).mpr
    ⟨p.text.toList ++ ['g','r',vowel a,'h'],by simp [graded],by simp⟩
  have t := turns (p.text.toList ++ ['g']) (vowel a) (by cases a <;> decide)
  rw [finish,d,Option.some_bind]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    (show turn ((p.text.toList ++ ['g']) ++ ['r',vowel a,'h','e','n','a']) =
        some (spelling p a) from t.trans (by cases p <;> cases a <;> rfl))

def paths (x : Input) : List (Suffix × String) :=
  (choices x).filterMap fun a => (finish x.left a).map (a,·)

def Derives (x : Input) (a : Suffix) (z : String) :=
  Scope x ∧ Licensed x a ∧ z = spelling x.left a

-- connects: Panini.Certified.ActionNouns | Panini.Derivation.Nominalizer | sound_complete | The winning grants determine the length inside the inflected member via the original suffix markers.
theorem sound_complete (x : Input) (a : Suffix) (z : String) :
    (a,z) ∈ paths x ↔ Derives x a z := by
  constructor
  · intro h
    obtain ⟨b,mem,e⟩ := List.mem_filterMap.mp h
    have eq : (b,spelling x.left b) = (a,z) := by
      rw [finish_eq] at e
      exact Option.some.inj e
    obtain ⟨d,k⟩ := (selection ..).mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨d,k,rfl⟩
  · rintro ⟨d,k,rfl⟩
    apply List.mem_filterMap.mpr
    exact ⟨a,(selection ..).mpr ⟨d,k⟩,by rw [finish_eq]; rfl⟩

theorem continues (x : Input) (a : Suffix) (h : a ∈ choices x) :
    (a,spelling x.left a) ∈ paths x := by
  obtain ⟨d,k⟩ := (selection ..).mp h
  exact (sound_complete ..).mpr ⟨d,k,rfl⟩

theorem progress (x : Input) : Scope x ↔ ∃ a z, Derives x a z := by
  constructor
  · intro h
    by_cases s : Strong x
    · exact ⟨.ghan,_,h,.inl s,rfl⟩
    · exact ⟨.ap,_,h,s,rfl⟩
  · exact fun ⟨_,_,h,_,_⟩ => h

def derive : Pass Input Suffix String :=
  ⟨Scope,Derives,paths,sound_complete,progress⟩

theorem outputs_iff (x : Input) (z : String) :
    z ∈ derive.outputs x ↔ Scope x ∧
      ((¬ Strong x ∧ z = x.left.text ++ "graheṇa") ∨
       ((Strong x ∨ Drought x ∨ Cord x) ∧ z = x.left.text ++ "grāheṇa")) := by
  rw [Pass.realizes]
  change (∃ a, Derives x a z) ↔ _
  constructor
  · rintro ⟨a,d,k,rfl⟩
    cases a
    · exact ⟨d,.inl ⟨k,rfl⟩⟩
    · exact ⟨d,.inr ⟨k,rfl⟩⟩
  · rintro ⟨d,⟨k,rfl⟩ | ⟨k,rfl⟩⟩
    · exact ⟨.ap,d,k,rfl⟩
    · exact ⟨.ghan,d,k,rfl⟩

/-- The number of branches is independent of the size of the lists of
links and observations. All scans are structural on finite lists. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  rw [Pass.outputs,List.length_map]
  change (paths x).length ≤ 2
  apply Nat.le_trans (List.length_filterMap_le ..)
  unfold choices
  split
  · split
    · decide
    · split <;> decide
  · decide

def seek : Input := ⟨.pra,2,[1,2],[(2,.seekingGain)],.action,.other,.nonSubstantial⟩

def rain : Input := {seek with left := .ava,tags := [(2,.rain),(2,.due),(9,.occurred)]}

def balance : Input :=
  {seek with meaning := .participant .instrument true,tags := [(2,.cord),(2,.suspendingScales)]}

theorem examples :
    derive.outputs seek = ["pragrāheṇa"] ∧
    derive.outputs rain = ["avagraheṇa","avagrāheṇa"] ∧
    derive.outputs balance = ["pragraheṇa","pragrāheṇa"] ∧
    derive.outputs {balance with tags := [(2,.cord),(2,.controllingTeam)]} =
      ["pragraheṇa","pragrāheṇa"] ∧
    derive.outputs {seek with left := .ni,tags := [(2,.curse)]} = ["nigrāheṇa"] ∧
    derive.outputs {seek with left := .pari,tags := [(2,.sacrifice)]} = ["parigrāheṇa"] := by
  decide

theorem controls :
    derive.outputs {seek with related := [1]} = [] ∧
    derive.outputs {seek with tags := [(1,.seekingGain)]} = ["pragraheṇa"] ∧
    derive.outputs {rain with tags := (2,.occurred) :: rain.tags} = ["avagraheṇa"] ∧
    derive.outputs {rain with tags := (2,.curse) :: rain.tags} = [] ∧
    derive.outputs {balance with tags := [(2,.cord),(2,.merchant),(1,.suspendingScales)]} = [] ∧
    derive.outputs {balance with meaning := .participant .instrument false} = [] ∧
    "pragrāhena" ∉ derive.outputs seek := by
  decide

end Panini.Whole.ActionName
