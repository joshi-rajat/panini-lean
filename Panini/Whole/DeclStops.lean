import Panini.Whole.VowelAdverb
import Panini.Certified.ConsonantChoice
import Panini.Certified.Sibilants

/-!
# Ordinary nominal m, n and t before atra or adhunā

The caller supplies the visible ending after any internal ṇatva.
The final m in this partition belongs to an inflection, so there is
no root ending at that position. By contrast, an actual root-final m
at a pada boundary becomes n, which must then be tested for 8.3.32.
The test retains the quantity of the last vowel on the left. For t
we read the result of jaś when checking khar and avasāna, as in
Whole.Surface. Here both adverbs supply a nonempty right context.

The returned string starts immediately after the stem body. We also
prove that including arbitrary earlier phones in these local tests
simply prefixes their spelling. We assume ordinary connected speech,
with no Vedic, lexical, accentual or internal edits at this stage.
The consonant and pause controls below concern individual steps only.

See Certified.ConsonantChoice on 8.2.39, 64 and 8.4.55–56, and
Certified.Sibilants on 8.3.23, 32. Compare the Kāśikā examples at
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.32.htm
-/

namespace Panini.Whole.DeclStops
open Batch.B126 (Phone Form)
open DrinkGrade (Cue)
open Certified
open ConsonantChoice
open Sibilants (lit)

/-- Keep the entire context through voicing and check the two
possible sources of t on the resulting d. -/
def dental (right : Form) : List Sound :=
  let r := right.map Phone.radical
  if finalVoiced {x := .t, right := r, out := .d} then
    if hardContact {x := .d, right := r, out := .t} then [.t]
    else if pause {x := .d, right := r, out := .t} then [.t,.d]
    else [.d]
  else []

theorem dental_eq (right : Form) :
    dental right = match right with
      | [] => [.t,.d]
      | z :: _ => if z.radical ∈ Sibilants.hard then [.t] else [.d] := by
  cases right <;>
    simp [dental,exactFinalVoiced.iff_spec,FinalVoicedSpec,Voice,
      exactHard.iff_spec,HardContactSpec,exactPause.iff_spec,PauseSpec,Car,Sibilants.hard]

def copy (left : Form) (p : Phone) (r : Form) : Sibilants.Contact :=
  {x := lit .n, y := .plain p, before := left.map .plain, after := r.head?.map .plain,
   out := ⟨[lit .n],[lit .n,.plain p]⟩}

def labial (left : Form) (p : Phone) (r : Form) : Sibilants.Contact :=
  {x := lit .m, y := .plain p, before := left.map .plain, after := r.head?.map .plain,
   out := ⟨[.anusvara],[.plain p]⟩}

open Sibilants in
theorem copy_iff (left : Form) (p : Phone) (r : Form) :
    nasalCopy (copy left p r) = true ↔
      (∃ v, left.getLast? = some v ∧ Short (.plain v)) ∧ Ac (.plain p) := by
  simp [exactCopy.iff_spec,CopySpec,ShortBefore,OnRight,copy,lit,List.getLast?_map]
  intro _
  constructor
  · rintro ⟨_,⟨v,h,rfl⟩,hv⟩
    exact ⟨v,h,hv⟩
  · rintro ⟨v,h,hv⟩
    exact ⟨_,⟨v,h,rfl⟩,hv⟩

open Sibilants in
theorem labial_iff (left : Form) (p : Phone) (r : Form) :
    finalM (labial left p r) = true ↔ Hal (.plain p) := by
  simp [exactFinalM.iff_spec,FinalMSpec,labial,Output]

/-- The inserted n is attached to the following word in the query.
Only after that check do we join the two parts for transcription. -/
def fromN (left : Form) (p : Phone) (r : Form) : String :=
  if Sibilants.nasalCopy (copy left p r) then "nn" else "n"

def fromM (root : Option String) (left : Form) (p : Phone) (r : Form) : String :=
  if endM {x := .m, root, right := (p :: r).map Phone.radical, out := .n} then
    fromN left p r
  else if Sibilants.finalM (labial left p r) then "ṃ" else "m"

theorem fromN_a (xs : Form) (v : Phone) (r : Form) :
    fromN (xs ++ [v]) (.p .a) r = if v.short then "nn" else "n" := by
  have ac : Sibilants.Ac (lit .a) := (Sibilants.ac_iff _).mp rfl
  have sh : Sibilants.Short (.plain v) ↔ v.short = true :=
    (Sibilants.short_iff _).symm
  simp [fromN,copy_iff,show Sibilants.Ac (.plain (.p .a)) from ac,sh]

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Sibilants | fromM_a | Only a root ending at m creates n eligible for copying before a.
theorem fromM_a (root : Option String) (xs : Form) (v : Phone) (r : Form) :
    fromM root (xs ++ [v]) (.p .a) r =
      match root with
      | none => "m"
      | some _ => if v.short then "nn" else "n" := by
  have nh : ¬ Sibilants.Hal (.plain (.p .a)) := by
    rw [← Sibilants.hal_iff]
    exact Bool.false_ne_true
  cases root <;> simp [fromM,exactEndM.iff_spec,EndMSpec,RootM,labial_iff,nh,fromN_a]

inductive Final where
  | m | n | t

/-- Split off precisely the last consonant. -/
def splitEnd (s : String) : Option (Form × Final) :=
  if s = "am" then some ([.p .a],.m)
  else if s = "ān" then some ([.aa],.n)
  else if s = "āt" then some ([.aa],.t)
  else if s = "ābhyām" then some ([.aa,.p .bh,.p .y,.aa],.m)
  else if s = "ānām" then some ([.aa,.p .n,.aa],.m)
  else if s = "āṇām" then some ([.aa,.p .«ṇ»,.aa],.m)
  else none

def join (left : Form) (last : Final) (p : Phone) (r : Form) : List String :=
  let edges := match last with
    | .m => [fromM none left p r]
    | .n => [fromN left p r]
    | .t => (dental (p :: r)).map fun x => Ru.spell [.p x]
  edges.map fun e => Ru.spell left ++ e ++ Ru.spell (p :: r)

def framed (xs : Form) (s : String) (q : Cue) : List String :=
  let w := VowelAdverb.next q
  (splitEnd s).toList.flatMap fun a => join (xs ++ a.1) a.2 w.onset w.tail

def run (s : String) (q : Cue) : List String := framed [] s q

def table (s : String) (q : Cue) : List String :=
  if s = "āt" then ["āda" ++ DrinkGrade.tail q]
  else if s ∈ ["am","ān","ābhyām","ānām","āṇām"] then [s ++ "a" ++ DrinkGrade.tail q]
  else []

private theorem spell_append (xs ys : Form) :
    Ru.spell (xs ++ ys) = Ru.spell xs ++ Ru.spell ys := by
  simp only [Ru.spell,List.map_append,Grammar.Phonemes.spell_append]

theorem join_a (xs : Form) (v : Phone) (last : Final) (q : Cue) :
    join (xs ++ [v]) last (VowelAdverb.next q).onset (VowelAdverb.next q).tail =
      [Ru.spell xs ++ Ru.spell [v] ++
        (match last with
        | .m => "m"
        | .n => if v.short then "nn" else "n"
        | .t => "d") ++ ("a" ++ DrinkGrade.tail q)] := by
  have on : (VowelAdverb.next q).onset = .p .a := rfl
  have word : Ru.spell (.p .a :: (VowelAdverb.next q).tail) =
      "a" ++ DrinkGrade.tail q := by cases q <;> rfl
  have soft : (Phone.p .a).radical ∉ Sibilants.hard := by decide
  rw [on]
  cases last <;> simp [join,fromM_a,fromN_a,dental_eq,soft,word,spell_append]
  rfl

theorem framed_exact (xs : Form) (s : String) (q : Cue) :
    framed xs s q = (table s q).map (Ru.spell xs ++ ·) := by
  have step (f : Form) (v : Phone) (e : Final)
      (h : splitEnd s = some (f ++ [v],e)) :
      framed xs s q = [Ru.spell xs ++ Ru.spell f ++ Ru.spell [v] ++
        (match e with
        | .m => "m"
        | .n => if v.short then "nn" else "n"
        | .t => "d") ++ ("a" ++ DrinkGrade.tail q)] := by
    simp only [framed,h,Option.toList_some,List.flatMap_singleton,← List.append_assoc,
      join_a,spell_append]
    cases e <;> rfl
  by_cases ht : s = "āt"
  · subst s
    rw [step [] .aa .t rfl]
    cases q <;> simp only [List.map_singleton,String.append_assoc] <;> rfl
  by_cases hm : s ∈ ["am","ān","ābhyām","ānām","āṇām"]
  · simp only [table,if_neg ht,if_pos hm,List.map_singleton]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl
    · rw [step [] (.p .a) .m rfl]
      simp only [String.append_assoc]
      rfl
    · rw [step [] .aa .n rfl]
      simp only [String.append_assoc]
      rfl
    · rw [step [.aa,.p .bh,.p .y] .aa .m rfl]
      simp only [String.append_assoc]
      rfl
    · rw [step [.aa,.p .n] .aa .m rfl]
      simp only [String.append_assoc]
      rfl
    · rw [step [.aa,.p .«ṇ»] .aa .m rfl]
      simp only [String.append_assoc]
      rfl
  · simp only [table,if_neg ht,if_neg hm]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hm
    simp [framed,splitEnd,ht,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2]

theorem exact (s : String) (q : Cue) : run s q = table s q := by
  simpa [run,show Ru.spell [] = "" from rfl] using framed_exact [] s q

example : run "āt" .place = ["ādatra"] ∧ run "ān" .time = ["ānadhunā"] ∧
    run "āṇām" .place = ["āṇāmatra"] ∧ run "ād" .place = [] := by decide

example : dental [] = [.t,.d] ∧ dental [.p .k] = [.t] ∧ dental [.p .a] = [.d] := by
  decide

example : fromM none [.p .a] (.p .k) [] = "ṃ" ∧
    fromM none [.p .a] (.p .a) [] = "m" ∧
    fromM (some "śam") [.p .«ś»,.p .a] (.p .a) [] = "nn" := by decide

end Panini.Whole.DeclStops
