import Panini.Whole.PerfectPast
import Panini.Certified.RootRealization
import Panini.Certified.Absolutives
import Panini.Certified.Retention
import Panini.Derivation.VerbalReplacements

/-!
# When can the replacement itself give a middle perfect?

VerbalReplacements.perfect_grid fixes the active series for khyāñ.
We ask only for third singular *middle* results of ordinary agentive
ā + cakṣiṅ in telling. The two histories
differ both in their pada grounds and in their eligibility for kit.
The Kāśikā under 2.4.55 has ācacakṣe beside active ācakhyau.
Bālamanoramā there explicitly lists cakhye. Its combination with ā
here, ācakhye, and the illustrative event assignments are predictions.
Kāśikā and Nyāsa under 54 exclude avoidance and explain why the
replacement's ñ prevents inheritance of obligatory middle from ṅ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.55.htm

Use only the common khyāñ reading of 54–55, direct liṭ, one counted
controller without a pronoun and exhaustive principal-result evidence.
A cue allows the middle to survive even when the active is possible.
The veto excludes a request from this telling fragment, without
predicting the forms of avoidance. No other preverbs, kś alternative,
Vedic or name variation, other tense or voice grounds, accent or
external junction. The two phonemic root analyses are lexical data.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm

For ta → eś, the exclusive liṭ classification and the loss of ā
compare especially Nyāsa on 3.4.115. The apit test uses the original
ending, the cluster test the current root, and the contact the audible e.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
-/

namespace Panini.Whole.TellRoot
open Batch Certified Grammar Derivation
open B008 (Phone oral)

structure Input where
  root : String
  time : Tense.Calendar
  party : Personal.Party
  event : Nat
  seen : List Nat := []
  avoids : List Nat := []
  facts : List (Nat × ActiveChoice.Fact) := []

def setting (x : Input) : CallingBase.Input :=
  {root := x.root, time := x.time, party := x.party, event := x.event, seen := x.seen}

def Domain (x : Input) :=
  CallingBase.Occasion (setting x) ∧ x.root = "cakṣiṅ" ∧ x.event ∉ x.avoids

def Own (x : Input) :=
  ∃ i, (x.event, ActiveChoice.Fact.principal i x.party.id) ∈ x.facts

inductive Path where
  | change | keep
  deriving DecidableEq, Repr

/-- Technical keys as spelled in the replacement certificates. Only
the final marker is read from this encoding, never the surface body. -/
def key : Path → List Phone
  | .change => [.c (.stop .velar .voicelessAsp),.c .y,oral .aa,.c (.stop .palatal .nasal)]
  | .keep => [.c (.stop .palatal .voiceless),oral .a,.c (.stop .velar .voiceless),
      .c .ss,oral .i,.c (.stop .velar .nasal)]

def log (r : Path) := Markers.parse .root (key r)
def name (r : Path) := Markers.spell (Markers.source (log r))

def designation : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lit,⟨.atmane,.third,.sg⟩),
   markers := (Markers.spell (Markers.deleted
     (CallingBase.parsed (CallingBase.substitute .atmane)))).toList, out := [.ardhadhatuka]}

def secondary := Absolutives.overrideAt .lit designation

theorem ending :
    CallingBase.Substitution .atmane "eś" ∧
    CallingBase.ending (CallingBase.substitute .atmane) = ['e'] ∧
    Absolutives.primary designation = some .sarvadhatuka ∧ secondary = true :=
  ⟨(CallingBase.substitute_iff ..).mpr rfl,PerfectPast.sounds_eq .finite,rfl,
    (Absolutives.exactPerfect.iff_spec _).mpr ⟨rfl,⟨_,rfl⟩,rfl⟩⟩

def trial (x : Input) (r : Path) : StemOptions.Verb :=
  {root := x.root, preverbs := ["ā"], following := "liṭ", phones := [],
   division := if secondary then .ardha else .sarva,
   use := if x.event ∈ x.avoids then .avoidance else .other,
   result := (if r = .change then .replace (name r) else .retain,["ā",name r,"liṭ"])}

/-- Test the positive replacement against 54 and the added retention
against 55. The agreement theorem checks both against the liṭ reading. -/
def propose (x : Input) (r : Path) :=
  match r with
  | .change => RootRealization.run (trial x r)
  | .keep => StemOptions.perfectRun (trial x r)

theorem fork (x : Input) (r : Path) :
    propose x r = true ↔ StemOptions.perfectRun (trial x r) = true := by
  cases r
  · rw [RootRealization.perfect _ rfl]
    change _ ↔ (_ ∧ StemOptions.Act.replace "khyāñ" = .replace "khyāñ") ∨
      (_ ∧ _ ∧ _ ∧ StemOptions.Retained _)
    simp [propose,StemOptions.Retained,StemOptions.Verb.site,trial]
  · rfl

def enter (x : Input) (r : Path) := CallingBase.applicable (setting x) && propose x r

-- connects: Panini.Certified.RootRealization | Panini.Whole.CallingBase | enter_iff | The ordinary indirect past licenses the optional liṭ branch only outside the semantic veto on the source lexeme.
theorem enter_iff (x : Input) (r : Path) : enter x r = true ↔ Domain x := by
  have c : name .change = "khyāñ" := rfl
  have k : name .keep = "cakṣiṅ" := rfl
  rw [enter,Bool.and_eq_true,CallingBase.applicable_iff,fork,StemOptions.exactPerfect.iff_spec]
  cases r <;> by_cases h : x.event ∈ x.avoids <;>
    simp [StemOptions.Perfect,StemOptions.Changed,StemOptions.Retained,StemOptions.Verb.site,
      trial,c,k,ending.2.2.2,h,Domain,eq_comm]

def fixed (r : Path) : ItMarkers.RootSelection :=
  ⟨(log r).map Markers.Event.piece,⟨.finite ⟨.prathama,.singular⟩,.tang .ta⟩⟩

def ask (x : Input) (r : Path) : ActiveChoice.Query :=
  {stem := .plain .other, actor := x.party.id, event := x.event, facts := x.facts,
   marks := if (log r).any Markers.byBenefit then [.nya] else [],
   candidate := .ting (CallingBase.first .atmane).index}

def middle (x : Input) (r : Path) :=
  ItMarkers.inherent (fixed r) ||
  ActiveChoice.benefitMiddle ActiveChoice.marked (ask x r) ||
  ActiveChoice.both ActiveChoice.explicitWord (ask x r)

/-- Reuse only the finite ñit query of PerfectPast, whose argument
does not test a Vedic register or the identity of the cited root. -/
def evidence (x : Input) : PerfectPast.Input :=
  {time := x.time, speech := .bhasa, event := x.event, actor := x.party.id, facts := x.facts}

theorem current (x : Input) : ask x .change = PerfectPast.ask (evidence x) .finite ∧
    ItMarkers.inherentSpec (fixed .keep) ∧ ¬ItMarkers.inherentSpec (fixed .change) :=
  ⟨rfl,(ItMarkers.exactInherent.iff_spec _).mp rfl,
    fun h => Bool.false_ne_true ((ItMarkers.exactInherent.iff_spec _).mpr h)⟩

-- connects: Panini.Certified.ItMarkers | Panini.Whole.PerfectPast | middle_iff | The marked replacement requires the actor's principal result whereas the retained root independently licenses ta.
theorem middle_iff (x : Input) (r : Path) :
    middle x r = true ↔ r = .keep ∨ Own x := by
  cases r with
  | keep =>
    simp [middle, (ItMarkers.exactInherent.iff_spec _).mpr (current x).2.1]
  | change =>
    have h : ItMarkers.inherent (fixed .change) = false := rfl
    rw [middle,h,Bool.false_or,(current x).1]
    change PerfectPast.benefit (evidence x) .finite = true ↔ _
    rw [PerfectPast.benefit_iff]
    exact ⟨fun m => .inr m.2,fun m => ⟨rfl,m.resolve_left (by decide)⟩⟩

def shape : Path → B179.Copy
  | .change => ⟨[.kh,.y],.aa,[]⟩
  | .keep => ⟨[.c],.a,[.k,.«ṣ»]⟩

def body (r : Path) :=
  (shape r).onset.map B175.code ++ [if (shape r).v = .aa then 'A' else 'a'] ++
    (shape r).coda.map B175.code

def marking (r : Path) : Retention.Request :=
  let c := CallingBase.cell .atmane
  let b := shape r
  let root : Retention.Root :=
    ⟨.other,b.onset.headD .c,b.onset.tail ++ [.a] ++ b.coda,.other⟩
  {left := [some root], suffix := .lit, front := .ordinary .e, result := .asK,
   markers := if (B061.basic c.row c.slot).pit then [.p,.«ś»] else [.«ś»]}

def edge (r : Path) (kit : Bool) : StemChanges.Edge :=
  let w := body r
  ⟨w.dropLast,w.getLast?.getD ' ',
    {tag := .other, secondary, sounds := CallingBase.ending (CallingBase.substitute .atmane),
     marks := if kit then ['k','S'] else ['S']},w.dropLast⟩

def drops (r : Path) := StemChanges.aLopa (edge r (Retention.perfect (marking r)))

-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | loss_iff | The final cluster of cakṣ blocks kit, but the replacement ends in ā and loses that vowel before e.
theorem loss_iff (r : Path) :
    (Retention.perfectSpec (marking r) ↔ r = .change) ∧
    (drops r = true ↔ r = .change) := by
  have h : Retention.perfect (marking r) = true ↔ r = .change := by cases r <;> decide
  refine ⟨(Retention.exactPerfect.iff_spec _).symm.trans h,?_⟩
  rw [drops,StemChanges.exactALopa.iff_spec]
  cases r
  · exact iff_of_true ⟨rfl,ending.2.2.2,⟨'e',[],ending.2.1,by decide⟩,
      .inl (.inl (by decide)),rfl⟩ rfl
  · exact iff_of_false (fun m => (by decide : 'z' ≠ 'A') m.1) (by decide)

def form (r : Path) :=
  let stem := if drops r then (body r).dropLast else body r
  let word := stem ++ CallingBase.ending (CallingBase.substitute .atmane)
  "ā" ++ (VerbalReplacements.copy (shape r)).text ++ (Phonemes.slpToIAST? (String.mk word)).getD ""

def Reading (x : Input) (r : Path) (w : String) :=
  Domain x ∧ (r = .keep ∨ Own x) ∧ w = (if r = .change then "ācakhye" else "ācacakṣe")

def run (x : Input) :=
  ([Path.change,.keep].filter fun r => enter x r && middle x r).map fun r => (r,form r)

theorem surface (r : Path) :
    form r = (if r = .change then "ācakhye" else "ācacakṣe") := by
  unfold form
  simp only [(loss_iff r).2,ending.2.1]
  cases r <;> rfl

-- connects: Panini.Certified.StemOptions | Panini.Derivation.VerbalReplacements | sound_complete | The optional marked liṭ history reaches an additional middle perfect with the same reduced copy as the active replacement.
theorem sound_complete (x : Input) (r : Path) (w : String) :
    (r,w) ∈ run x ↔ Reading x r w := by
  have mem : r ∈ [Path.change,.keep] := by cases r <;> decide
  simp only [run,List.mem_map,List.mem_filter,Prod.mk.injEq,Bool.and_eq_true,
    enter_iff,middle_iff,Reading]
  constructor
  · rintro ⟨s,⟨_,e,m⟩,eq,hw⟩
    subst s
    exact ⟨e,m,hw.symm.trans (surface r)⟩
  · exact fun ⟨e,m,f⟩ => ⟨r,⟨mem,e,m⟩,rfl,(surface r).trans f.symm⟩

theorem progress (x : Input) : Domain x ↔ ∃ r w, Reading x r w :=
  ⟨fun h => ⟨.keep,"ācacakṣe",h,.inl rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def grammar : Pass Input Path String := ⟨Domain,Reading,run,sound_complete,progress⟩

/-- Two alternatives, each scanning finite input lists and one fixed root. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  rw [run,List.length_map]
  exact List.length_filter_le _ _

theorem gain (x : Input) : (.change,"ācakhye") ∈ run x ↔ Domain x ∧ Own x := by
  rw [sound_complete]
  simp [Reading]

def scene : Input :=
  {root := "cakṣiṅ",time := ⟨40,30,20,⟨16,some 2⟩,[]⟩,party := ⟨4,1⟩,event := 7,
   facts := [(7,.principal 3 4)]}

theorem examples :
    grammar.outputs scene = ["ācakhye","ācacakṣe"] ∧
    grammar.outputs {scene with facts := [(7,.principal 3 4),(7,.cue 3 4)]} =
      ["ācakhye","ācacakṣe"] ∧
    grammar.outputs {scene with facts := [(8,.principal 3 4),(7,.incidental 3 4)]} =
      ["ācacakṣe"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run {scene with avoids := [7]} = [] ∧ run {scene with seen := [7]} = [] ∧
    run {scene with time := {scene.time with first := ⟨36,some 2⟩}} = [] ∧
    run {scene with root := "khyāñ"} = [] ∧
    StemChanges.aLopa (edge .change (Retention.perfect (marking .keep))) = false ∧
    drops .change = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.TellRoot
