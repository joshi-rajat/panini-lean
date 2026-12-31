import Panini.Whole.FinalLoss
import Panini.Certified.ConsonantChoice

/-!
# What the nominative leaves before lunāti and hasati

FinalLoss stops at an isolated word. Here we use its morphological
decisions *before* pause. Only loss of the singular residue exposes
the augmented t. It voices at the word edge. The following l requires
replacement of that d, whereas h can itself be replaced or retained.
In particular an optional change on the right does not give a free
choice of voicing on the left.

Kāśikā on 3.2.90–91 for the objects, past agent formations and numbers
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
Kāśikā on 8.2.39, including agnicid atra, and Bālamanoramā on t → d
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
Kāśikā on 8.4.60 and 8.4.62, Puṣpā text. The six positive spellings
below are attested there. The controls are excluded by this model.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/

Ordinary saṃhitā, masculine agent as singular subject. The caller
supplies the analysis of the compound and one of two already inflected
third singular verbs. We require agreement, with no construction of
the predicate itself. No optional consonant copying, accent, pluta,
Vedic alternatives or subsequent contacts. A space before retained h
distinguishes two sounds from the IAST digraph dh.
-/

namespace Panini.Whole.RetroContact

open Batch Certified
open FinalLoss (Scene Trace)

inductive Verb where
  | cut | laugh
  deriving DecidableEq

def onset : Verb → Sound
  | .cut => .l
  | .laugh => .h

def tail : Verb → String
  | .cut => "unāti"
  | .laugh => "asati"

structure Input where
  agent : Scene
  verb : Verb
  joined : Bool := true

def Domain (x : Input) :=
  FinalLoss.Reading x.agent ∧ x.agent.people = 1 ∧
    x.agent.root ≠ .bhu ∧ x.joined = true

def history (x : Input) := FinalLoss.changes x.agent.root .sg

def admit (x : Input) :=
  FinalLoss.eligible x.agent && Nominal.acceptsNumber .nom x.agent.people .sg &&
    (history x).drop && x.joined

theorem admit_iff (x : Input) : admit x = true ↔ Domain x := by
  simp only [admit, Bool.and_eq_true, FinalLoss.eligible_iff, Nominal.number_iff,
    Nominal.Numbered, and_assoc, Domain]
  apply and_congr_right
  intro read
  apply and_congr_right
  intro one
  have prior : FinalLoss.Derives x.agent (history x)
      (FinalLoss.pause (FinalLoss.visible x.agent (history x))) :=
    ⟨read,one,(FinalLoss.licensed_iff ..).mpr rfl,(FinalLoss.pause_iff ..).mpr rfl⟩
  rw [(FinalLoss.endpoint prior).2.2, and_iff_left one]

structure Window where
  body : String
  stop : Sound
  verb : Verb

/-- The actual edge in the trace. Its final phone is a word end here
only if the following nominative residue has gone. -/
def edge (x : Input) := FinalLoss.current x.agent.root (history x)

def trial (x : Input) : ConsonantChoice.Contact :=
  let phone := (edge x).last.radical
  { x := phone, right := [onset x.verb], padaEnd := (history x).drop,
    out := (ConsonantChoice.voice phone).getD phone }

def transfer (x : Input) : Window :=
  ⟨FinalLoss.companionText x.agent ++ FinalLoss.text (edge x).left,
    (trial x).out, x.verb⟩

def prepare (x : Input) : List (Trace × Window) :=
  if admit x && ConsonantChoice.finalVoiced (trial x) then
    [(history x, transfer x)] else []

/-- Independent left contexts on the admitted lexical readings. -/
def stem (x : Input) := if x.agent.root = .su then "somasu" else "agnici"

def Prepared (x : Input) (t : Trace) (b : Window) :=
  Domain x ∧ t.num = .sg ∧ FinalLoss.Licensed x.agent.root t ∧
    b = ⟨stem x,.d,x.verb⟩

theorem exposed {x : Input} (h : Domain x) :
    (trial x).x = .t ∧ (trial x).padaEnd = true ∧
    (trial x).out = .d ∧ transfer x = ⟨stem x,.d,x.verb⟩ := by
  have r := h.1.2
  cases k : x.agent.root <;> rw [k] at r
  · obtain ⟨_,_,c⟩ := r
    simp only [transfer,trial,edge,history,FinalLoss.companionText,stem,k,c]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,c⟩ := r
    simp only [transfer,trial,edge,history,FinalLoss.companionText,stem,k,c]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · exact (h.2.2.1 k).elim

private theorem nominal (x : Input) (t : Trace) :
    t.num = .sg ∧ FinalLoss.Licensed x.agent.root t ↔ t = history x := by
  rw [FinalLoss.licensed_iff]
  constructor
  · rintro ⟨n,l⟩
    rwa [n] at l
  · rintro rfl
    exact ⟨rfl,rfl⟩

-- connects: Panini.Whole.FinalLoss | Panini.Certified.ConsonantChoice | prepare_iff | The loss of nominative s exposes the tuk augment as the final jhal, feeding voicing before either verb.
theorem prepare_iff (x : Input) (t : Trace) (b : Window) :
    (t,b) ∈ prepare x ↔ Prepared x t b := by
  rw [Prepared, ← and_assoc (a := t.num = .sg), nominal]
  unfold prepare
  by_cases h : Domain x
  · obtain ⟨src,last,out,send⟩ := exposed h
    have yes : ConsonantChoice.FinalVoicedSpec (trial x) := by
      rw [ConsonantChoice.FinalVoicedSpec,src,last,out]
      exact ⟨rfl,.inr (.inr (.inr (.inl ⟨by decide,rfl⟩)))⟩
    rw [if_pos (Bool.and_eq_true .. |>.mpr ⟨(admit_iff x).mpr h,
      (ConsonantChoice.exactFinalVoiced.iff_spec _).mpr yes⟩)]
    simp [h,send]
  · rw [if_neg (fun e => h ((admit_iff x).mp ((Bool.and_eq_true ..).mp e).1))]
    simp [h]

def first : Pass Input Trace Window where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepare_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨history x,_,h,rfl,(FinalLoss.licensed_iff ..).mpr rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

abbrev Pair := Sound × Sound

def lateral (b : Window) : Consonants.NasalSite :=
  ⟨.bare b.stop,onset b.verb,true,true,.bare .l⟩

def aspirate (b : Window) (z : Sound) : Consonants.Aspiration :=
  ⟨b.stop,onset b.verb,true,true,some .a,false,z⟩

def moves (b : Window) : List Pair :=
  if Consonants.lateral (lateral b) then [(.l,onset b.verb)]
  else ([Sound.dh,.h].filter fun z => Consonants.hRun (aspirate b z)).map (b.stop,·)

theorem lateral_iff (b : Window) (h : b.stop = .d) :
    Consonants.lateral (lateral b) = true ↔ b.verb = .cut := by
  rw [Consonants.exactLateral.iff_spec]
  cases v : b.verb <;> simp [Consonants.lateralSpec,lateral,h,v,onset]

theorem aspirate_iff (b : Window) (h : b.stop = .d) (z : Sound) :
    Consonants.hRun (aspirate b z) = true ↔
      b.verb = .laugh ∧ (z = .dh ∨ z = .h) := by
  rw [Consonants.exactAfterJhay.iff_spec]
  cases v : b.verb <;> simp [Consonants.hSpec,aspirate,h,v,onset,Consonants.Fourth]

theorem choices (b : Window) (h : b.stop = .d) :
    moves b = match b.verb with
      | .cut => [(.l,.l)]
      | .laugh => [(.d,.dh),(.d,.h)] := by
  unfold moves
  cases v : b.verb
  · rw [if_pos ((lateral_iff b h).mpr v)]
    rfl
  · have dh := (aspirate_iff b h .dh).mpr ⟨v,.inl rfl⟩
    have no := (aspirate_iff b h .h).mpr ⟨v,.inr rfl⟩
    rw [if_neg (fun yes => by have e := (lateral_iff b h).mp yes; rw [v] at e; contradiction)]
    simp [dh,no,h]

def spell (b : Window) (p : Pair) :=
  b.body ++ FinalLoss.text [.p p.1] ++ (if p.2 = .h then " " else "") ++
    FinalLoss.text [.p p.2] ++ tail b.verb

def finish (b : Window) : List (Pair × String) :=
  if b.stop = .d then (moves b).map fun p => (p,spell b p) else []

def Contact (v : Verb) (u : String) (p : Pair) (w : String) :=
  match v with
  | .cut => p = (Sound.l,Sound.l) ∧ w = u ++ "llunāti"
  | .laugh => (p = (Sound.d,Sound.dh) ∧ w = u ++ "ddhasati") ∨
      (p = (Sound.d,Sound.h) ∧ w = u ++ "d hasati")

def Final (b : Window) (p : Pair) (w : String) :=
  b.stop = .d ∧ Contact b.verb b.body p w

theorem finish_iff (b : Window) (p : Pair) (w : String) :
    (p,w) ∈ finish b ↔ Final b p w := by
  by_cases h : b.stop = .d
  · rw [finish,if_pos h,choices b h,Final,and_iff_right h]
    cases v : b.verb <;> simp only [List.map_cons,List.map_nil,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq,Contact,spell,tail,v,String.append_assoc]
    · rfl
    · rfl
  · simp [finish,Final,h]

def second : Pass Window Pair String where
  accepts b := b.stop = .d
  allows := Final
  run := finish
  checked := finish_iff
  progress := by
    intro b
    constructor
    · intro h
      cases v : b.verb
      · exact ⟨(.l,.l),b.body ++ "llunāti",h,by rw [v]; exact ⟨rfl,rfl⟩⟩
      · exact ⟨(.d,.h),b.body ++ "d hasati",h,by rw [v]; exact .inr ⟨rfl,rfl⟩⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : first.Feeds second := by
  rintro x t b ⟨_,_,_,rfl⟩
  rfl

def grammar := first.chain second safe

abbrev Path := Trace × Window × Pair

def Derives (x : Input) (p : Path) (w : String) :=
  Prepared x p.1 p.2.1 ∧ Contact x.verb (stem x) p.2.2 w

-- connects: Panini.Whole.FinalLoss | Panini.Certified.Consonants | sound_complete | The exposed and voiced dental feeds required lateral substitution or optional aspiration of the following verb.
theorem sound_complete (x : Input) (p : Path) (w : String) :
    (p,w) ∈ grammar.run x ↔ Derives x p w := by
  rw [grammar.checked]
  change Prepared x p.1 p.2.1 ∧ Final p.2.1 p.2.2 w ↔ _
  unfold Derives
  apply and_congr_right
  intro h
  rw [h.2.2.2]
  exact and_iff_right rfl

theorem progress (x : Input) : Domain x ↔ ∃ p w, Derives x p w := by
  simp only [← sound_complete,grammar.checked]
  exact grammar.progress x

theorem continues {x : Input} {t : Trace} {b : Window} (h : Prepared x t b) :
    ∃ p w, ((t,b,p),w) ∈ grammar.run x :=
  first.continues second safe ((prepare_iff ..).mpr h)

def Forms (x : Input) (w : String) :=
  Domain x ∧ match x.verb with
    | .cut => w = stem x ++ "llunāti"
    | .laugh => w = stem x ++ "ddhasati" ∨ w = stem x ++ "d hasati"

theorem outputs_iff (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Forms x w := by
  rw [grammar.realizes]
  simp only [← grammar.checked,sound_complete,Derives,Forms]
  constructor
  · rintro ⟨⟨t,b,p⟩,a,c⟩
    refine ⟨a.1,?_⟩
    cases v : x.verb <;> rw [v] at c
    · exact c.2
    · exact c.imp And.right And.right
  · rintro ⟨d,c⟩
    have a : Prepared x (history x) ⟨stem x,.d,x.verb⟩ :=
      ⟨d,rfl,(FinalLoss.licensed_iff ..).mpr rfl,rfl⟩
    cases v : x.verb <;> rw [v] at c
    · exact ⟨⟨_,_,.l,.l⟩,a,by rw [v]; exact ⟨rfl,c⟩⟩
    · rcases c with e|e
      · exact ⟨⟨_,_,.d,.dh⟩,a,by rw [v]; exact .inl ⟨rfl,e⟩⟩
      · exact ⟨⟨_,_,.d,.h⟩,a,by rw [v]; exact .inr ⟨rfl,e⟩⟩

/-- Fixed two stages, one number check, one word edge, at most two
right-side trials. No result feeds back into the morphological scan. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have short (b : Window) : (finish b).length ≤ 2 := by
    unfold finish
    split
    · rename_i h
      rw [List.length_map,choices b h]
      cases b.verb <;> decide
    · decide
  unfold grammar Pass.chain first second
  simp only [prepare]
  split
  · simpa using short (transfer x)
  · decide

def presser : Input := ⟨FinalLoss.pressing,.laugh,true⟩
def builder : Input := ⟨FinalLoss.piling,.cut,true⟩

theorem examples :
    grammar.outputs presser = ["somasuddhasati","somasud hasati"] ∧
    grammar.outputs {presser with verb := .cut} = ["somasullunāti"] ∧
    grammar.outputs builder = ["agnicillunāti"] ∧
    grammar.outputs {builder with verb := .laugh} = ["agniciddhasati","agnicid hasati"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {presser with agent.people := 2} = [] ∧
    grammar.outputs {presser with agent.time := .present} = [] ∧
    grammar.outputs {builder with joined := false} = [] ∧
    grammar.outputs {builder with agent := FinalLoss.surety} = [] ∧
    grammar.outputs {presser with agent.companion := .nominal "surā" .object .particular} = [] ∧
    "somasut hasati" ∉ grammar.outputs presser ∧
    "somasudghasati" ∉ grammar.outputs presser ∧
    "agnicidlunāti" ∉ grammar.outputs builder := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [examples.1,examples.2.2.1]
  decide

end Panini.Whole.RetroContact
