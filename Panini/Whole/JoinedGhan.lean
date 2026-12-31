import Panini.Whole.MotionBase
import Panini.Whole.NayaRestore
import Panini.Whole.Pass
import Panini.Certified.ActionNouns
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi

/-!
# Gaming, due performance and turns in a sequence

Five single-preverb masculine nominal analyses. Only pari + nī, ni or pari
+ iṇ and vi or upa + śī are in this lexicon. This excludes bare nī and
its other prefixes. The pari + nī case reuses the ṇ restoration of Naya
on a nominal derivative, with no imperative sign or personal ending.

The input supplies normalized lexical identities, an intended meaning,
preverb dependencies and complete semantic observations indexed by event.
The five pairings are read from separate inputs. Only observations about
the governed event count. An ordinary action or a named non-agent is
required. Compare only ghañ under 3.3.37–39 against the ivarṇa default
ac of 3.3.56. A failed exception can still give an actual shorter stem.
Output is the joined unaccented stem, including the head upaśāya in the
commentary's rājopaśāya. No external governor, other suffixes, gender
selection, feminine or neuter overrides, Vedic variation or inflection.

Kāśikā on 3.3.37–39 and 56, with the short counterparts
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
Nyāsa on pariṇāya and Tattvabodhinī on play with dice or the like
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.56.htm
Vowel grades, inner and outer contacts, and restoration
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.14.htm
-/

namespace Panini.Whole.JoinedGhan
open Batch Certified Derivation
open ActionNouns (Feature Preverb Meaning)

structure Input where
  key : String
  word : String
  node : Nat
  linked : List Nat
  reference : Particles.Reference := .nonSubstantial
  reading : Meaning := .action
  observations : List (Nat × Feature) := []

inductive Entry where
  | lead | observance | sequence | sleepVi | sleepUpa
  deriving DecidableEq

def Entry.key : Entry → String
  | .lead => "nī"
  | .observance | .sequence => "iṇ"
  | .sleepVi | .sleepUpa => "śī"

def Entry.word : Entry → String
  | .lead | .sequence => "pari"
  | .observance => "ni"
  | .sleepVi => "vi"
  | .sleepUpa => "upa"

def Entry.pre : Entry → Preverb
  | .lead | .sequence => .pari
  | .observance => .ni
  | .sleepVi => .vi
  | .sleepUpa => .upa

def Entry.sound : Entry → String
  | .lead => "nī"
  | .observance | .sequence => "i"
  | .sleepVi | .sleepUpa => "śī"

def identify (x : Input) :=
  [Entry.lead,.observance,.sequence,.sleepVi,.sleepUpa].find? fun e =>
    x.key == e.key && x.word == e.word

def Fits (x : Input) (e : Entry) := x.key = e.key ∧ x.word = e.word

theorem identify_iff (x : Input) (e : Entry) : identify x = some e ↔ Fits x e := by
  constructor
  · intro h
    have t := List.find?_some (p := fun a : Entry => x.key == a.key && x.word == a.word) h
    simpa [Fits] using t
  · rintro ⟨k,w⟩
    rw [identify,k,w]
    cases e <;> decide

def nominal (x : Input) :=
  x.reading = .action ∨ ∃ r, x.reading = .participant r true ∧ r ≠ .agent

def admits (x : Input) (e : Entry) :=
  Fits x e ∧ x.reference = .nonSubstantial ∧ x.node ∈ x.linked ∧ nominal x

def Domain (x : Input) := ∃ e, admits x e

def attached (x : Input) :=
  Stack.marked ⟨x.node,.other x.key,true⟩
    {word := x.word,related := x.linked,reference := x.reference}

def localFacts (x : Input) :=
  (x.observations.filter fun t => t.1 == x.node).map Prod.snd

theorem local_iff (x : Input) (f : Feature) :
    f ∈ localFacts x ↔ (x.node,f) ∈ x.observations := by
  simp [localFacts,List.mem_map,Prod.exists]

def query (x : Input) (e : Entry) (a : ActionNouns.Affix) : ActionNouns.Query :=
  ⟨⟨e.key,e.sound,[e.pre],x.reading,localFacts x⟩,⟨[e.pre],e.sound,a⟩⟩

def ordinary (x : Input) (e : Entry) :=
  ActionNouns.select ActionNouns.acEnding [.ac] (query x e .ac)

theorem ordinary_iff (x : Input) (e : Entry) : ordinary x e = true ↔ nominal x := by
  have ends : ActionNouns.acEnding (query x e .ac).x = true := by cases e <;> rfl
  simp only [ActionNouns.acEnding,Bool.or_eq_true,ActionNouns.ends_iff] at ends
  rw [ordinary,ActionNouns.exactAc.iff_spec,ActionNouns.AcReading]
  exact ⟨fun h => h.1,fun h => ⟨h,ends,rfl,rfl,rfl⟩⟩

-- connects: Panini.Whole.PrefixStack | Panini.Certified.ActionNouns | licensed_iff | An adjacent particle must govern this event before its ivarṇa default can participate in the nominal competition.
theorem licensed_iff (x : Input) (e : Entry) :
    identify x = some e ∧ (attached x && ordinary x e) = true ↔ admits x e := by
  have known : e.word ∈ B015.pradi := by cases e <;> decide
  rw [identify_iff,Bool.and_eq_true,attached,Stack.marked_iff,Stack.Member,ordinary_iff]
  exact ⟨fun ⟨f,⟨⟨_,r⟩,l⟩,m⟩ => ⟨f,r,l,m⟩,
    fun ⟨f,r,l,m⟩ => ⟨f,⟨⟨f.2.symm ▸ known,r⟩,l⟩,m⟩⟩

def Special (x : Input) : Entry → Prop
  | .lead => (x.node,.game) ∈ x.observations ∧
      ((x.node,.dice) ∈ x.observations ∨ (x.node,.diceLike) ∈ x.observations)
  | .observance => (x.node,.prescribed) ∈ x.observations ∧
      (x.node,.accomplished) ∈ x.observations
  | .sequence => (x.node,.turn) ∈ x.observations ∧ (x.node,.skipped) ∉ x.observations
  | .sleepVi | .sleepUpa => (x.node,.turn) ∈ x.observations

def exception (x : Input) (e : Entry) :=
  let q := query x e .ghan
  ActionNouns.select ActionNouns.orderedPairsTest [.ghan] q ||
    ActionNouns.select ActionNouns.sequenceTest [.ghan] q ||
    ActionNouns.select ActionNouns.sleepTest [.ghan] q

theorem exception_iff (x : Input) (e : Entry) :
    exception x e = true ↔ nominal x ∧ Special x e := by
  simp only [exception,Bool.or_eq_true,ActionNouns.exactOrderedPairs.iff_spec,
    ActionNouns.exactSequence.iff_spec,ActionNouns.exactSleep.iff_spec,
    ActionNouns.OrderedPairsReading,ActionNouns.SequenceReading,ActionNouns.SleepReading,
    ← ActionNouns.next_iff]
  cases e <;> simp [ActionNouns.Ordinary,ActionNouns.Gives,ActionNouns.Result,
    ActionNouns.nextTo,query,Entry.key,Entry.pre,local_iff,nominal,Special,and_assoc]

inductive Ending where | ghan | ac
  deriving DecidableEq

structure Head where
  node : Nat
  entry : Entry
  ending : Ending
  deriving DecidableEq

def issue (x : Input) (e : Entry) : Head :=
  ⟨x.node,e,if exception x e then .ghan else .ac⟩

def Choice (x : Input) (e : Entry) (h : Head) :=
  admits x e ∧
  ((Special x e ∧ h = ⟨x.node,e,.ghan⟩) ∨ (¬ Special x e ∧ h = ⟨x.node,e,.ac⟩))

def proposals (x : Input) :=
  (identify x).toList.flatMap fun e =>
    if attached x && ordinary x e then [(e,issue x e)] else []

theorem priority (x : Input) (e : Entry) (h : Head) :
    (e,h) ∈ proposals x ↔ Choice x e h := by
  have step (a : Entry) :
      (e,h) ∈ (if attached x && ordinary x a then [(a,issue x a)] else []) ↔
      (attached x && ordinary x a) = true ∧ e = a ∧ h = issue x a := by
    split <;> simp_all
  simp only [proposals,List.mem_flatMap,Option.mem_toList,step]
  have reduce : (∃ a, identify x = some a ∧ (attached x && ordinary x a) = true ∧
      e = a ∧ h = issue x a) ↔ admits x e ∧ h = issue x e := by
    constructor
    · rintro ⟨a,f,k,rfl,m⟩
      exact ⟨(licensed_iff ..).mp ⟨f,k⟩,m⟩
    · rintro ⟨f,m⟩
      exact ⟨e,((licensed_iff ..).mpr f).1,((licensed_iff ..).mpr f).2,rfl,m⟩
  change (∃ a, identify x = some a ∧ (attached x && ordinary x a) = true ∧
      e = a ∧ h = issue x a) ↔ Choice x e h
  rw [reduce,Choice]
  apply and_congr_right
  intro d
  by_cases s : Special x e <;> simp [issue,exception_iff,d.2.2.2,s]

def grant : Pass Input Entry Head where
  accepts := Domain
  allows := Choice
  run := proposals
  checked := priority
  progress := by
    intro x
    constructor
    · rintro ⟨e,d⟩
      by_cases s : Special x e
      · exact ⟨e,_,d,Or.inl ⟨s,rfl⟩⟩
      · exact ⟨e,_,d,Or.inr ⟨s,rfl⟩⟩
    · exact fun ⟨e,_,d,_⟩ => ⟨e,d⟩

/-! Keep the marker history, even though the audible a is the same. -/

def acLog := Markers.parse (.affix false false)
  [B008.oral .a,.c (.stop .palatal .voiceless)]

def following : Ending → VerbAlternation.Suffix
  | .ghan => MotionBase.following .ghan
  | .ac =>
    let tags := (Markers.spell (Markers.deleted acLog)).toList
    let d : Absolutives.Designation :=
      {basis := .dhatoh,personal := none,markers := tags,out := [.ardhadhatuka]}
    {cls := if Absolutives.assigns d .ardhadhatuka then .ardha else .other,
     text := (Markers.spell (Markers.audible acLog)).toList,
     marks := if tags.contains 'ñ' then [.ny] else []}

theorem residues (s : Ending) :
    (following s).text = ['a'] ∧ (following s).cls = .ardha ∧
      (following s).marks = (if s = .ghan then [.ny] else []) := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

inductive Grade where | ai | e
  deriving DecidableEq

def site (h : Head) (g : Grade) : VerbAlternation.Site :=
  let onset := match h.entry with
    | .lead => ['n']
    | .observance | .sequence => []
    | .sleepVi | .sleepUpa => ['S']
  {left := onset,trial := if onset.isEmpty then 'i' else 'I',right := [],
   a := following h.ending,out := onset ++ [if g = .ai then 'E' else 'e']}

def grade (h : Head) : Option Grade :=
  if VerbAlternation.lastRun (site h .ai) then some .ai
  else if VerbAlternation.regularRun (site h .e) then some .e else none

theorem grades (h : Head) :
    (VerbAlternation.Last (site h .ai) ↔ h.ending = .ghan) ∧
    VerbAlternation.Regular (site h .e) := by
  rw [← VerbAlternation.exactLast.iff_spec,← VerbAlternation.exactRegular.iff_spec]
  rcases h with ⟨n,e,a⟩
  dsimp only [site]
  cases e <;> cases a <;> decide

theorem grade_eq (h : Head) :
    grade h = some (if h.ending = .ghan then .ai else .e) := by
  have k := (VerbAlternation.exactRegular.iff_spec _).mpr (grades h).2
  simp [grade,VerbAlternation.exactLast.iff_spec,(grades h).1,k,apply_ite]

open Sandhi (basic Letter)

def Grade.sound : Grade → Sound
  | .ai => .ai
  | .e => .e

def right (a : Ending) : Letter :=
  if (following a).text = ['a'] then basic .a else .accessory

def expand (a : Ending) (g : Grade) :=
  (Sandhi.ec g.sound).getD [] ++ [right a]

theorem expansion (a : Ending) (g : Grade) (z : List Letter) :
    Sandhi.BeforeVowel Sandhi.ecRows ⟨basic g.sound,right a,true,z⟩ ↔ z = expand a g := by
  rw [← Sandhi.exactExpansion.iff_spec]
  have eq : Sandhi.beforeVowel Sandhi.ec ⟨basic g.sound,right a,true,z⟩ =
      [expand a g].contains z := by cases a <;> cases g <;> rfl
  rw [eq]
  simp

def glide (xs : List Letter) := (Sandhi.yan .i).getD [] ++ xs

theorem glide_iff (a : Ending) (g : Grade) (z : List Letter) :
    let y := (expand a g).headD .accessory
    Sandhi.BeforeVowel Sandhi.yanRows ⟨basic .i,y,true,z⟩ ↔ z = [basic .y,y] := by
  dsimp only
  rw [← Sandhi.exactGlide.iff_spec]
  have eq : Sandhi.beforeVowel Sandhi.yan
      ⟨basic .i,(expand a g).headD .accessory,true,z⟩ =
      [[basic .y,(expand a g).headD .accessory]].contains z := by
    cases a <;> cases g <;> rfl
  rw [eq]
  simp

def transcribe (xs : List Letter) :=
  Ru.spell (xs.filterMap fun l => match l with
    | .ordinary p => some p
    | _ => none)

def join (h : Head) (g : Grade) : String :=
  let v := expand h.ending g
  match h.entry with
  | .lead => Naya.speak .pari h.node h.node ("n" ++ transcribe v)
  | .observance | .sequence => String.mk h.entry.word.data.dropLast ++ transcribe (glide v)
  | .sleepVi | .sleepUpa => h.entry.word ++ "ś" ++ transcribe v

def Entry.front : Entry → String
  | .lead => "pariṇ"
  | .observance => "ny"
  | .sequence => "pary"
  | .sleepVi => "viś"
  | .sleepUpa => "upaś"

def Grade.tail : Grade → String
  | .ai => "āya"
  | .e => "aya"

theorem joined (h : Head) (g : Grade) :
    join h g = h.entry.front ++ g.tail := by
  have r : ClusterChanges.restored (Naya.restore .pari h.node h.node) = true :=
    (Naya.retroflex ..).mpr ⟨rfl,Or.inr rfl⟩
  unfold join
  simp only [Naya.speak,r,Bool.true_and]
  rcases h with ⟨n,e,a⟩
  cases e <;> cases a <;> cases g <;> rfl

def Outcome (h : Head) (g : Grade) (w : String) :=
  ((h.ending = .ghan ∧ g = .ai) ∨ (h.ending = .ac ∧ g = .e)) ∧
    w = h.entry.front ++ g.tail

def spell (h : Head) := (grade h).toList.map fun g => (g,join h g)

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.NayaRestore | spell_iff | Feed the grade from the surviving suffix to the joined nominal stem, restoring the initial of nī across pari.
theorem spell_iff (h : Head) (g : Grade) (w : String) :
    (g,w) ∈ spell h ↔ Outcome h g w := by
  rw [spell,grade_eq]
  cases k : h.ending <;> cases g <;> simp [Outcome,k,joined]

/-- At the outer boundary the i of ni or pari sees the initial of
the expanded sequence. With nī the same governing event is used to
recover the retroflex initial. The two śī cases need no outer edit. -/
def Outer (h : Head) (v : List Letter) (w : String) : Prop :=
  match h.entry with
  | .lead => ClusterChanges.RestoredSpec (Naya.restore .pari h.node h.node) ∧
      w = "pariṇ" ++ transcribe v
  | .observance | .sequence =>
    ∃ y ys z, v = y :: ys ∧
      Sandhi.BeforeVowel Sandhi.yanRows ⟨basic .i,y,true,z⟩ ∧
      w = String.mk h.entry.word.data.dropLast ++ transcribe (z ++ ys)
  | .sleepVi | .sleepUpa => w = h.entry.word ++ "ś" ++ transcribe v

-- connects: Panini.Certified.Sandhi | Panini.Whole.NayaPrefix | contacts | The actual inner expansion supplies the outer glide contact or the remainder after restoring ṇ at the linked preverb.
theorem contacts (h : Head) (g : Grade) (w : String) (m : (g,w) ∈ spell h) :
    ∃ v, Sandhi.BeforeVowel Sandhi.ecRows ⟨basic g.sound,right h.ending,true,v⟩ ∧
      Outer h v w := by
  refine ⟨_,(expansion h.ending g _).mpr rfl,?_⟩
  rw [((spell_iff ..).mp m).2]
  have changed : ClusterChanges.RestoredSpec (Naya.restore .pari h.node h.node) :=
    (ClusterChanges.exactRestore.iff_spec _).mp ((Naya.retroflex ..).mpr ⟨rfl,Or.inr rfl⟩)
  have moves := (glide_iff h.ending g _).mpr rfl
  rcases h with ⟨n,e,a⟩
  cases e with
  | lead =>
    refine ⟨changed,?_⟩
    cases a <;> cases g <;> rfl
  | observance | sequence =>
    refine ⟨_,(expand a g).tail,_,?_,moves,?_⟩
    all_goals cases a <;> cases g <;> rfl
  | sleepVi | sleepUpa => cases a <;> cases g <;> rfl

def finish : Pass Head Grade String where
  accepts _ := True
  allows := Outcome
  run := spell
  checked := spell_iff
  progress := by
    intro h
    constructor
    · intro _
      cases k : h.ending
      · exact ⟨.ai,_,Or.inl ⟨k,rfl⟩,rfl⟩
      · exact ⟨.e,_,Or.inr ⟨k,rfl⟩,rfl⟩
    · exact fun _ => trivial

theorem feeds : grant.Feeds finish := fun _ _ _ _ => trivial

def grammar := grant.chain finish feeds

def Derives (x : Input) (w : String) :=
  ∃ e, admits x e ∧ ((Special x e ∧ w = e.front ++ "āya") ∨
    (¬ Special x e ∧ w = e.front ++ "aya"))

-- connects: Panini.Certified.ActionNouns | Panini.Certified.VerbAlternation | sound_complete | Paired preverbs and event-specific evidence decide between two homophonous suffix residues whose marker histories determine different stem grades.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Derives x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨e,h,g⟩,ch,out⟩
    change Choice x e h at ch
    change Outcome h g w at out
    obtain ⟨d,⟨s,rfl⟩|⟨s,rfl⟩⟩ := ch
    · obtain ⟨⟨_,rfl⟩|⟨k,_⟩,j⟩ := out
      · exact ⟨e,d,Or.inl ⟨s,j⟩⟩
      · cases k
    · obtain ⟨⟨k,_⟩|⟨_,rfl⟩,j⟩ := out
      · cases k
      · exact ⟨e,d,Or.inr ⟨s,j⟩⟩
  · rintro ⟨e,d,⟨s,j⟩|⟨s,j⟩⟩
    · exact ⟨(e,⟨x.node,e,.ghan⟩,.ai),⟨d,Or.inl ⟨s,rfl⟩⟩,Or.inl ⟨rfl,rfl⟩,j⟩
    · exact ⟨(e,⟨x.node,e,.ac⟩,.e),⟨d,Or.inr ⟨s,rfl⟩⟩,Or.inr ⟨rfl,rfl⟩,j⟩

theorem continues {x : Input} {e : Entry} {h : Head} (p : (e,h) ∈ proposals x) :
    ∃ g w, ((e,h,g),w) ∈ grammar.run x := Pass.continues grant finish feeds p

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

/-- No recursive search. One finite lexicon scan, fixed feature checks on
finite lists, one grade choice and two contacts. At most one full trace. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  simp only [grammar,Pass.chain,grant,finish,proposals]
  cases identify x with
  | none => simp
  | some e =>
    cases h : attached x && ordinary x e <;> simp [h,spell,grade_eq,-Bool.and_eq_true]

def exampleOf (key word : String) (fs : List Feature) : Input :=
  {key,word,node := 7,linked := [2,7],observations := fs.map fun f => (7,f)}

theorem paired :
    grammar.outputs (exampleOf "nī" "pari" [.game,.dice]) = ["pariṇāya"] ∧
    grammar.outputs (exampleOf "nī" "pari" [.game]) = ["pariṇaya"] ∧
    grammar.outputs (exampleOf "iṇ" "ni" [.prescribed,.accomplished]) = ["nyāya"] ∧
    grammar.outputs (exampleOf "iṇ" "ni" [.prescribed]) = ["nyaya"] := by decide

theorem turns :
    grammar.outputs (exampleOf "iṇ" "pari" [.turn]) = ["paryāya"] ∧
    grammar.outputs (exampleOf "iṇ" "pari" [.turn,.skipped]) = ["paryaya"] ∧
    grammar.outputs (exampleOf "śī" "vi" [.turn]) = ["viśāya"] ∧
    grammar.outputs (exampleOf "śī" "vi" []) = ["viśaya"] ∧
    grammar.outputs (exampleOf "śī" "upa" [.turn]) = ["upaśāya"] ∧
    grammar.outputs (exampleOf "śī" "upa" []) = ["upaśaya"] := by decide

theorem controls :
    grammar.outputs (exampleOf "nī" "ni" [.game,.dice]) = [] ∧
    grammar.outputs (exampleOf "iṇ" "pari" [.prescribed,.accomplished]) = ["paryaya"] ∧
    grammar.outputs {(exampleOf "nī" "pari" []) with
      observations := [(7,.game),(2,.dice)]} = ["pariṇaya"] ∧
    grammar.outputs {(exampleOf "śī" "vi" [.turn]) with linked := [2]} = [] ∧
    grammar.outputs {(exampleOf "iṇ" "ni" [.prescribed,.accomplished]) with
      reading := .participant .agent true} = [] := by decide

end Panini.Whole.JoinedGhan
