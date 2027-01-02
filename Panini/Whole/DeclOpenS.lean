import Panini.Whole.DeclSibilant

/-!
# Short-a case endings in s before any short-a onset

The right word is given as short a followed by arbitrary ordinary
phones, possibly none. Keep every one of those later phones. Use the
unaccented, non-Vedic conditions of DeclSibilant, with neither quarter
addresses nor Yajus, no pluta and no special particle on the left.
There is one close contact. No later operation or vowel restart after
y deletion is included.

The left ending is one of as, ās, ais, ayos or ebhyas, supplied before
pause. A further left context, if supplied, is opaque. Follow the ru
visibility and priority reading of RuCompetition. After ā the light
and ordinary y share an IAST spelling. Retain Śākalya's deletion as
another reading, checking the two overriding losses of RuGlide.
See DeclSibilant for sources on 6.1.113, 8.2.66 and 8.3.17–19 and
Certified.Sibilants for the conditions of 8.3.21–22.
-/

namespace Panini.Whole.DeclOpenS
open Batch Certified
open B126 (Form Phone)
open Sibilants (Glide Letter lit)

def right (t : Form) : Form := .p .a :: t

theorem spelled (t : Form) : Ru.spell (right t) = "a" ++ Ru.spell t :=
  Grammar.Phonemes.spell_append [Grammar.Phonemes.from126 (.p .a)] _

/-- The same three queries as DeclSibilant, factored through the
adjacent phone. The left context includes the vowel before s. -/
def offers (body : String) (v z : Phone) : Ru.Offers :=
  let early := Ru.question z (Ru.see Ru.chosen.access Ru.between)
  let late := Ru.see Ru.chosen.access Ru.later
  let x := if late.2 = [.r] then lit .r else lit .s
  let site := {Sibilants.propose x (.plain z) (lit .y) with before := [.plain v]}
  ⟨Hiatus.substitute Hiatus.atShort {early with before := WordContact.oral v},
   Sibilants.glideY {c := site,sourceRu := late.1 == .new},
   Pause.visargaRun ⟨body.data,.ru,Ru.atSite (some z),body.data ++ ['ḥ']⟩⟩

theorem original (body : String) (v : Phone) (q : DrinkGrade.Cue) :
    offers body v (VowelAdverb.next q).onset =
      ⟨DeclSibilant.uTest v q,DeclSibilant.yTest v q,DeclSibilant.breath body q⟩ := rfl

private theorem ash : Sibilants.Ash (lit .a) := ⟨.a,rfl,List.mem_cons_self⟩

theorem offers_eq (body : String) (v : Phone) :
    offers body v (.p .a) = ⟨decide (v = .p .a),decide (v.radical = .a),false⟩ := by
  have u : (offers body v (.p .a)).u = true ↔ v = .p .a := by
    simp only [offers,Hiatus.exactRuA.iff_spec,(Ru.views _).1]
    simp [Hiatus.RuA,Hiatus.RuSpec,Hiatus.ShortA,Ru.question,Ru.chosen,Ru.named,
      WordContact.oral,Hiatus.lit]
  have y : (offers body v (.p .a)).y = true ↔ v.radical = .a := by
    simp only [offers,Sibilants.exactGlideY.iff_spec,(Ru.views _).2.2]
    simp [Sibilants.GlideYSpec,Sibilants.AtAsh,show Sibilants.Ash (.plain (.p .a)) from ash,
      Sibilants.Left,Sibilants.ABefore,Sibilants.Named,Sibilants.propose,
      Sibilants.base,Sibilants.Output]
  have h : (offers body v (.p .a)).h = false := by
    rw [← Bool.not_eq_true]
    simp only [offers,Pause.exactVisarga.iff_spec]
    simp [Pause.Visarga,Pause.Environment,Pause.Hard,Ru.atSite,Ru.forPause,Phone.radical]
  let p := offers body v (.p .a)
  change Ru.Offers.mk p.u p.y p.h = _
  rw [Ru.Offers.mk.injEq]
  exact ⟨Bool.eq_iff_iff.mpr (u.trans (by simp)),Bool.eq_iff_iff.mpr (y.trans (by simp)),h⟩

def choose (body : String) (v : Phone) (t : Form) :=
  (right t).head?.bind fun z => Ru.resolve Ru.chosen.preferU (offers body v z)

theorem choice (body : String) (v : Phone) (t : Form) :
    choose body v t = if v = .p .a then some .u else
      if v.radical = .a then some .y else none := by
  simp [choose,right,offers_eq,Ru.resolve,show Ru.chosen.preferU = true by rfl]

/-! ## The y branch

Neither an a-initial particle nor any other a-initial word presents
the u of uñ or a voiced consonant. No rule forces deletion here. -/

open Sibilants (soften sakalya)

def stage (v z : Phone) (x : Letter) (out : List Letter) : Glide :=
  {c := {before := [.plain v],x,y := .plain z,out := ⟨out,[.plain z]⟩},sourceRu := true}

def forced (v z : Phone) (x : Letter) :=
  let a := stage v z x []
  Sibilants.particleU a || Sibilants.allSchools a

theorem optional (v : Phone) (x : Letter) : forced v (.p .a) x = false := by
  have h : ¬ Sibilants.Among (.plain (.p .a)) Sibilants.soft := by
    simp [Sibilants.Among,Sibilants.soft,Sibilants.base,Phone.radical]
  rw [← Bool.not_eq_true,forced,Bool.or_eq_true,Sibilants.exactParticle.iff_spec,
    Sibilants.exactAll.iff_spec]
  simp [Sibilants.ParticleSpec,Sibilants.AllSpec,stage,h]

def free (v z : Phone) : Ru.Voice → Bool
  | .light => soften (stage v z (lit .y) [.weakY])
  | .full => soften (stage v z (lit .y) [lit .y]) && sakalya (stage v z (lit .y) [lit .y])
  | .lost => soften (stage v z (lit .y) [lit .y]) && sakalya (stage v z (lit .y) [])

theorem free_iff (v : Phone) (a : Ru.Voice) :
    free v (.p .a) a = true ↔ v.radical = .a := by
  cases a <;> simp only [free,Bool.and_eq_true,Sibilants.exactLight.iff_spec,
    Sibilants.exactSakalya.iff_spec] <;>
    simp [Sibilants.LightSpec,Sibilants.SakalyaSpec,Sibilants.AtAsh,Sibilants.Left,
      Sibilants.ABefore,Sibilants.Named,Sibilants.base,stage,
      show Sibilants.Ash (.plain (.p .a)) from ash,Sibilants.Same,Sibilants.Lost,
      Sibilants.Output,lit]

def voices (v z : Phone) :=
  [Ru.Voice.light,.full,.lost].filter fun a =>
    let src := if a = .light then Letter.weakY else lit .y
    if forced v z src then a == .lost else free v z a

def marks (v z : Phone) :=
  Unknown.unique ((voices v z).map fun a => if a = .lost then "" else "y")

theorem marks_eq (v : Phone) (h : v.radical = .a) : marks v (.p .a) = ["y",""] := by
  have all : voices v (.p .a) = [.light,.full,.lost] := by
    apply List.filter_eq_self.mpr
    intro a _
    simp [optional,free_iff,h]
  rw [marks,all]
  rfl

/-! ## The u branch

Give the recital the actual left spelling and full right word.
The onset of the remainder is still inspected. Ordinary speech has
no ṛc addresses or Yajus condition, so none of the exceptions fires. -/

def afterU (pre : String) (t : Form) :=
  let f := (DrinkGrade.ruSite pre t).recital
  (Ru.vowels f [pre] [Ru.spell t]).toList.map String.join

theorem absorbed (pre : String) (t : Form) :
    afterU pre t = [pre ++ ("o" ++ Ru.spell t)] := by
  let f := (DrinkGrade.ruSite pre t).recital
  have clear : ∀ g, ¬ Ru.Reason f g := by
    intro g
    cases g <;> simp [Ru.Reason,Ru.SameQuarter,f,Ru.Site.recital,DrinkGrade.ruSite]
  have joined := (Ru.final_o f [pre] [Ru.spell t]).1.mpr clear
  change (Ru.vowels f [pre] [Ru.spell t]).toList.map String.join = _
  rw [joined]
  simp [String.join,String.append_assoc]

def contact (pre : String) (v : Phone) (t : Form) : List String :=
  let body := pre ++ Ru.spell [v]
  if DeclSibilant.tag body then
    match choose body v t with
    | some .u => afterU pre t
    | some .y => (marks v (.p .a)).map (fun y => body ++ (y ++ Ru.spell (right t)))
    | some .visarga => [body ++ ("ḥ" ++ Ru.spell (right t))]
    | none => [body ++ ("r" ++ Ru.spell (right t))]
  else []

theorem contact_eq (pre : String) (v : Phone) (t : Form) :
    contact pre v t =
      let body := pre ++ Ru.spell [v]
      let word := "a" ++ Ru.spell t
      if v = .p .a then [pre ++ ("o" ++ Ru.spell t)]
      else if v.radical = .a then [body ++ ("y" ++ word),body ++ word]
      else [body ++ ("r" ++ word)] := by
  by_cases a : v = .p .a
  · simp [contact,DeclSibilant.tagged,choice,a,absorbed]
  by_cases l : v.radical = .a
  · simp [contact,DeclSibilant.tagged,choice,a,l,marks_eq v l,spelled]
  · simp [contact,DeclSibilant.tagged,choice,a,l,spelled]

/-! ## Supply the preceding material before testing ru -/

def cut (s : String) : Option (String × Phone) :=
  if s = "as" then some ("",.p .a)
  else if s = "ās" then some ("",.aa)
  else if s = "ais" then some ("",.p .ai)
  else if s = "ayos" then some ("ay",.p .o)
  else if s = "ebhyas" then some ("ebhy",.p .a)
  else none

theorem source (s u : String) (v : Phone) (h : cut s = some (u,v)) :
    s = u ++ Ru.spell [v] ++ "s" := by
  unfold cut at h
  repeat' first | split at h | contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    assumption

def full (b s : String) (t : Form) :=
  (cut s).toList.flatMap fun p => contact (b ++ p.1) p.2 t

def run (s : String) (t : Form) : List String := full "" s t

/-- Independently specified output spans, including any surviving
initial short a but excluding everything after that onset. -/
def core (s : String) : List String :=
  if s = "as" then ["o"]
  else if s = "ās" then ["āya","āa"]
  else if s = "ais" then ["aira"]
  else if s = "ayos" then ["ayora"]
  else if s = "ebhyas" then ["ebhyo"]
  else []

theorem full_eq (b s : String) (t : Form) :
    full b s t = (core s).map (fun z => b ++ (z ++ Ru.spell t)) := by
  unfold full cut core
  repeat' split
  all_goals
    simp only [Option.toList_none,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_cons,List.map_nil,contact_eq,Phone.radical,
      reduceCtorEq,if_true,if_false,String.append_assoc] <;> rfl

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sibilants | exact | The shared onset admits both proposals after a and only y after ā. All later phones survive.
-- connects: Panini.Certified.Pause | Panini.Whole.RuGrade | exact | The tagged s can give a single o taking the next short a into pūrvarūpa even with an empty remainder.
theorem exact (s : String) (t : Form) :
    run s t = (core s).map (· ++ Ru.spell t) := by
  simp [run,full_eq]

theorem restore (b s : String) (t : Form) :
    full b s t = (run s t).map (b ++ ·) := by
  rw [full_eq,exact,List.map_map]
  rfl

/-- An arbitrarily long extension on the right changes no decision,
including a decision initially made with no following material after a. -/
theorem extend (s : String) (t u : Form) :
    run s (t ++ u) = (run s t).map (· ++ Ru.spell u) := by
  have spell : Ru.spell (t ++ u) = Ru.spell t ++ Ru.spell u := by
    simp only [Ru.spell,List.map_append,Grammar.Phonemes.spell_append]
  simp [exact,spell,List.map_map,Function.comp_def,String.append_assoc]

/-- Specialization to actual adverbs compares the local choices
themselves, including light y before spelling deduplication. -/
theorem voices_original (v : Phone) (q : DrinkGrade.Cue) :
    voices v (.p .a) =
      [Ru.Voice.light,.full,.lost].filter (DeclSibilant.licensed v q) := by
  simp only [voices,optional,Bool.false_eq_true,if_false]
  apply List.filter_congr
  intro a _
  cases a <;> rfl

theorem specialize_contact (pre : String) (v : Phone) (q : DrinkGrade.Cue) :
    contact pre v (DrinkGrade.rest q) = DeclSibilant.contact pre v q := by
  have y : marks v (.p .a) = DeclSibilant.marks v q := by
    rw [marks,voices_original v q]
    rfl
  have operation (b : String) : choose b v (DrinkGrade.rest q) = DeclSibilant.choose b v q := by
    change Ru.resolve Ru.chosen.preferU (offers b v (VowelAdverb.next q).onset) = _
    rw [original]
    rfl
  simp only [contact,DeclSibilant.contact,y,operation]
  rfl

-- connects: Panini.Whole.DeclSibilant | Panini.Whole.VowelAdverb | specialize | With the original two adverb tails all five routes and all rejected inputs agree.
theorem specialize (s : String) (q : DrinkGrade.Cue) :
    run s (DrinkGrade.rest q) = DeclSibilant.run s q := by
  unfold run full cut DeclSibilant.run
  repeat' split
  all_goals simp [specialize_contact]

theorem examples :
    run "as" [] = ["o"] ∧
    run "ās" [.p .g,.p .n,.p .i,.p .m] = ["āyagnim","āagnim"] ∧
    run "ais" [.p .p,.p .i] = ["airapi"] ∧
    run "ayos" [.p .s,.p .t,.p .i] = ["ayorasti"] ∧
    full "dev" "ebhyas" [.p .n,.p .n,.p .a,.p .m] = ["devebhyonnam"] ∧
    full "rām" "as" [.p .v,.p .a,.p .t,.aa,.p .r,.p .a,.p .m] = ["rāmovatāram"] ∧
    run "aḥ" [.p .p,.p .i] = [] ∧ run "ar" [] = [] := by
  simp only [exact,full_eq]
  decide +kernel

end Panini.Whole.DeclOpenS
