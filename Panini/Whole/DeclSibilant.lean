import Panini.Whole.VowelAdverb
import Panini.Whole.Unknown

/-!
# Final s of short-a nominal endings before atra and adhunā

Use the five unpaused case tails as, ās, ais, ayos and ebhyas.
The base is outside the returned string. These are ordinary nominal
padas in connected speech. In particular the o in ayos belongs to
none of the three particles of 8.3.17. The right words are supplied
by VowelAdverb.next. Both start with a single short a. Neither is uñ.

Extend the comparison of RuCompetition to the actual vowel preceding
s. Keep Ru.chosen, with named access to ru and priority for u when y
also competes. Only short as reaches u, then o and pūrvarūpa. As in
RuGlide, read 8.3.18–19 with the ordinary glide available for Śākalya's
choice. After ā we distinguish the light, full and deleted outputs
before identifying the first two in IAST. These are alternatives of
the combined reading. No claim of universal optionality across schools
or of preferred pronunciation. We stop after deletion, with no second
earlier vowel operation, and omit external accent and avagraha.

* [Kāśikā and Bālamanoramā at 8.2.66](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm)
* [Kāśikā at 6.1.113](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm)
* [Kāśikā at 8.3.17](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.17.htm)
* [Nyāsa at 8.3.19](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm)
-/

namespace Panini.Whole.DeclSibilant
open Batch Certified
open B126 (Phone)
open DrinkGrade (Cue)
open VowelAdverb (next)

def right (q : Cue) := (next q).onset :: (next q).tail

theorem onset (q : Cue) : (next q).onset = .p .a := rfl

theorem spelled (q : Cue) : Ru.spell (right q) = "a" ++ DrinkGrade.tail q := by
  have h := (DrinkGrade.source q).2.1
  rw [← h]
  exact Grammar.Phonemes.spell_append [Grammar.Phonemes.from126 (.p .a)] _

def tag (body : String) :=
  Pause.ruRun ⟨body.data,'s',true,(body.data,.ru)⟩

theorem tagged (body : String) : tag body = true := by
  rw [tag,Pause.exactRu.iff_spec]
  exact ⟨rfl,.inl rfl,rfl,rfl⟩

def breath (body : String) (q : Cue) :=
  Pause.visargaRun ⟨body.data,.ru,Ru.atSite (some (next q).onset),body.data ++ ['ḥ']⟩

theorem no_breath (body : String) (q : Cue) : breath body q = false := by
  rw [← Bool.not_eq_true,breath,Pause.exactVisarga.iff_spec]
  simp [Pause.Visarga,Pause.Environment,Pause.Hard,Ru.atSite,onset,Ru.forPause,
    B126.Phone.radical]

def uTest (v : Phone) (q : Cue) :=
  let before := WordContact.oral v
  let focus := Ru.question (next q).onset (Ru.see Ru.chosen.access Ru.between)
  Hiatus.substitute Hiatus.atShort {focus with before}

theorem u_iff (v : Phone) (q : Cue) : uTest v q = true ↔ v = .p .a := by
  simp only [uTest,Hiatus.exactRuA.iff_spec,(Ru.views _).1]
  simp [Hiatus.RuA,Hiatus.RuSpec,Hiatus.ShortA,Ru.question,Ru.chosen,Ru.named,
    WordContact.oral,Hiatus.lit,onset]

open Sibilants

def yTest (v : Phone) (q : Cue) :=
  let z := Ru.see Ru.chosen.access Ru.later
  glideY {c := {propose (if z.2 = [.r] then lit .r else lit .s)
    (.plain (next q).onset) (lit .y) with before := [.plain v]}, sourceRu := z.1 == .new}

private theorem ash_onset (q : Cue) : Ash (.plain (next q).onset) :=
  ⟨.a,rfl,List.mem_cons_self⟩

theorem y_iff (v : Phone) (q : Cue) : yTest v q = true ↔ v.radical = .a := by
  simp only [yTest,exactGlideY.iff_spec,(Ru.views _).2.2]
  simp [GlideYSpec,AtAsh,ash_onset,Left,ABefore,Named,propose,base,Output]

def choose (body : String) (v : Phone) (q : Cue) : Option Ru.Step :=
  Ru.resolve Ru.chosen.preferU ⟨uTest v q,yTest v q,breath body q⟩

theorem choice (body : String) (v : Phone) (q : Cue) :
    choose body v q = if v = .p .a then some .u else
      if v.radical = .a then some .y else none := by
  simp [choose,Ru.resolve,no_breath,show Ru.chosen.preferU = true by rfl,u_iff,y_iff]

/-! ## The three pronunciations just before the adverb -/

def stage (v : Phone) (q : Cue) (out : List Letter) : Glide :=
  {c := {before := [.plain v],x := lit .y,y := .plain (next q).onset,
          out := ⟨out,[.plain (next q).onset]⟩},sourceRu := true}

def licensed (v : Phone) (q : Cue) : Ru.Voice → Bool
  | .light => soften (stage v q [.weakY])
  | .full => soften (stage v q [lit .y]) && sakalya (stage v q [lit .y])
  | .lost => soften (stage v q [lit .y]) && sakalya (stage v q [])

theorem voice_iff (v : Phone) (q : Cue) (t : Ru.Voice) :
    licensed v q t = true ↔ v.radical = .a := by
  cases t <;>
    simp only [licensed,Bool.and_eq_true,exactLight.iff_spec,exactSakalya.iff_spec] <;>
    simp [LightSpec,SakalyaSpec,AtAsh,Left,ABefore,Named,base,stage,ash_onset,
      Same,Lost,Output,lit]

def marks (v : Phone) (q : Cue) : List String :=
  let voices := [Ru.Voice.light,.full,.lost].filter (licensed v q)
  Unknown.unique (voices.map (fun t => if t = .lost then "" else "y"))

theorem marks_eq (v : Phone) (q : Cue) (h : v.radical = .a) : marks v q = ["y",""] := by
  have all : [Ru.Voice.light,.full,.lost].filter (licensed v q) = [.light,.full,.lost] :=
    List.filter_eq_self.mpr (fun t _ => (voice_iff v q t).mpr h)
  rw [marks,all]
  rfl

def afterU (pre : String) (q : Cue) :=
  let rest := (next q).tail
  let context := (DrinkGrade.ruSite pre rest).recital
  (Ru.vowels context [pre] [Ru.spell rest]).toList.map String.join

theorem absorbed (pre : String) (q : Cue) :
    afterU pre q = [pre ++ ("o" ++ DrinkGrade.tail q)] := by
  let f := (DrinkGrade.ruSite pre (next q).tail).recital
  have clear : ∀ g, ¬ Ru.Reason f g := by
    intro g
    cases g <;> simp [Ru.Reason,Ru.SameQuarter,f,Ru.Site.recital,DrinkGrade.ruSite]
  have merger := (Ru.final_o f [pre] [Ru.spell (next q).tail]).1.mpr clear
  have tail : Ru.spell (next q).tail = DrinkGrade.tail q := (DrinkGrade.source q).2.1
  change (Ru.vowels f [pre] [Ru.spell (next q).tail]).toList.map String.join = _
  rw [merger,tail]
  simp [String.join,String.append_assoc]

/-- The terminal s is outside both pre and v. Ru.resolve returning
none after successful tagging leaves the r of ru unchanged. -/
def contact (pre : String) (v : Phone) (q : Cue) : List String :=
  let body := pre ++ Ru.spell [v]
  if tag body then
    match choose body v q with
    | some .u => afterU pre q
    | some .y => (marks v q).map (fun y => body ++ (y ++ Ru.spell (right q)))
    | some .visarga => [body ++ ("ḥ" ++ Ru.spell (right q))]
    | none => [body ++ ("r" ++ Ru.spell (right q))]
  else []

theorem contact_eq (pre : String) (v : Phone) (q : Cue) :
    contact pre v q =
      let body := pre ++ Ru.spell [v]
      let word := "a" ++ DrinkGrade.tail q
      if v = .p .a then [pre ++ ("o" ++ DrinkGrade.tail q)]
      else if v.radical = .a then [body ++ ("y" ++ word),body ++ word]
      else [body ++ ("r" ++ word)] := by
  by_cases a : v = .p .a
  · simp [contact,tagged,choice,a,absorbed]
  by_cases h : v.radical = .a
  · simp [contact,tagged,choice,a,h,marks_eq v q h,spelled]
  · simp [contact,tagged,choice,a,h,spelled]

def run (s : String) (q : Cue) : List String :=
  if s = "as" then contact "" (.p .a) q
  else if s = "ās" then contact "" .aa q
  else if s = "ais" then contact "" (.p .ai) q
  else if s = "ayos" then contact "ay" (.p .o) q
  else if s = "ebhyas" then contact "ebhy" (.p .a) q
  else []

/-- Expected spellings without the stem base or word separators. -/
def table (s : String) (q : Cue) : List String :=
  if s = "as" then
    match q with | .place => ["otra"] | .time => ["odhunā"]
  else if s = "ās" then
    match q with | .place => ["āyatra","āatra"] | .time => ["āyadhunā","āadhunā"]
  else if s = "ais" then
    match q with | .place => ["airatra"] | .time => ["airadhunā"]
  else if s = "ayos" then
    match q with | .place => ["ayoratra"] | .time => ["ayoradhunā"]
  else if s = "ebhyas" then
    match q with | .place => ["ebhyotra"] | .time => ["ebhyodhunā"]
  else []

-- connects: Panini.Certified.Pause | Panini.Certified.Hiatus | exact | A tagged final s reaches u only after short a before the actual adverb onset.
-- connects: Panini.Certified.Hiatus | Panini.Certified.Sibilants | exact | Priority for u suppresses y after short a, while after ā the y readings yield two spellings.
-- connects: Panini.Certified.Sandhi | Panini.Whole.VowelAdverb | exact | Guṇa and pūrvarūpa remove the initial a and preserve the separate adverb tails.
theorem exact (s : String) (q : Cue) : run s q = table s q := by
  unfold run table
  simp only [contact_eq]
  cases q <;> rfl

theorem outside (s : String) (q : Cue) (h : s ∉ ["as","ās","ais","ayos","ebhyas"]) :
    run s q = [] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp [run,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

/-- Both rules offer a change in as. Length blocks u alone, whereas
neither prescription supplies a change to r in ais or ayos. -/
theorem competition (q : Cue) :
    (uTest (.p .a) q = true ∧ yTest (.p .a) q = true) ∧
    (uTest .aa q = false ∧ yTest .aa q = true) ∧
    choose "ai" (.p .ai) q = none ∧ choose "ayo" (.p .o) q = none := by
  simp [← Bool.not_eq_true,u_iff,y_iff,choice,Phone.radical]

example :
    run "ebhyas" .place = ["ebhyotra"] ∧ run "as" .time = ["odhunā"] ∧
    run "ās" .time = ["āyadhunā","āadhunā"] ∧ run "ayos" .place = ["ayoratra"] ∧
    run "ais" .time = ["airadhunā"] ∧ run "aḥ" .place = [] ∧
    run "am" .place = [] ∧ run "yas" .time = [] := by
  simp only [exact]
  decide

end Panini.Whole.DeclSibilant
