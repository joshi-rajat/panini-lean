import Panini.Certified.Schools
import Panini.Certified.RegionalDerivation
import Panini.Whole.Pass

/-!
# A 4.2.59–66. From the linked object to the pupil's actual suffix

Scope is a single analysed study or knowledge relation. The input includes
the dependency analysis of the **object**, its actual ending,
a sense-disambiguated SLP1 citation, optional immediate constituent citations
in IAST, and the last derivational layer. A prokta layer carries its original
4.3 prescription even if its own affix was lost. Those analyses are supplied.
The parent grammar may already have made a paraphrase available. This file
can remove that option but cannot introduce it. Output retains the token,
the lexical base and the marked outer suffix even on the silent path.

Use the Kāśikā numbering in this project. The two verbs license the same
construction. In particular krama and pada occur in *both* lists. Follow
the kramaka and padaka examples in 61 in preference to the general ṭhak
of 60. For anuguṇa the more particular text citation of 63 is recorded
when both grants give ṭhak. On the compound supplements of 60 use the
Tattvabodhinī's Bhāṣya reading in RegionalDerivation, without an extra
optional aṇ. The specific final-member prescriptions precede the general
grant. Assume coherent lexical and compound senses. We make no philological
claim for simultaneous incompatible analyses of the same word.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.66.htm

Nyāsa on 65 requires the numeral source. On 66 it excludes even a
paraphrase for the restricted titles. We do not decide uses outside this
construction, the inner 4.3 derivation, grading, accent or inflection.
The nominative constructions 55–58 and place names 67–74 are outside it.
-/

namespace Panini.Whole.SchoolStudy
open Certified Schools

inductive Origin where
  | prokta (teacher : String) (rule : Nat) (work : RegionalDerivation.Work)
  | counted (numeral affix : String)
  | plain

structure Input where
  frame : Associations.Frame
  sense : Study
  genre : Genre := .text
  origin : Origin := .plain
  members : Option (String × String) := none
  dvigu : Bool := false
  kratuName : Bool := false
  samanManual : Bool := false
  astrology : Bool := false
  akhyana : Bool := false
  akhyayika : Bool := false
  phrase : Bool := false

def key (x : Input) := x.frame.source.stem

/-- One lexical source for the SLP1 and IAST rule interfaces. -/
def citation (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'F' => "ṝ"
    | 'x' => "ḷ" | 'X' => "ḹ" | 'E' => "ai" | 'O' => "au"
    | 'M' => "ṃ" | 'H' => "ḥ" | 'K' => "kh" | 'G' => "gh" | 'N' => "ṅ"
    | 'C' => "ch" | 'J' => "jh" | 'Y' => "ñ" | 'w' => "ṭ" | 'W' => "ṭh"
    | 'q' => "ḍ" | 'Q' => "ḍh" | 'R' => "ṇ" | 'T' => "th" | 'D' => "dh"
    | 'P' => "ph" | 'B' => "bh" | 'S' => "ś" | 'z' => "ṣ"
    | c => String.singleton c)

def formation : Origin → Formation
  | .prokta t _ _ => .taughtBy t
  | .counted n a => .fromNumber n a
  | .plain => .other

def ask (x : Input) (pending : Option String) (a : Act) : Question Lesson :=
  ⟨x.frame, ⟨x.sense, x.genre, formation x.origin, pending⟩,
    (x.frame.source.token, key x, a)⟩

def activity : Study → RegionalDerivation.Activity
  | .reads => .study
  | .knows => .knowledge
  | .other => .other

/-- The accusative projection is used only under the actual suP check. -/
def topic (x : Input) (pending : Option String) (a : RegionalDerivation.SchoolStep) :
    RegionalDerivation.Lesson :=
  { frame :=
      {stem := citation (key x), source := x.frame.source.token,
       head := x.frame.focus, order := x.frame.arguments, links := x.frame.dependencies,
       role := .acc, relation := .outside}
    act := activity x.sense
    kratuName := x.kratuName
    samanManual := x.samanManual
    astrology := x.astrology
    akhyana := x.akhyana
    akhyayika := x.akhyayika
    members := x.members
    dvigu := x.dvigu
    pending := pending
    result := a }

/-- The special uktha reading is a work on sāman. The chants and the
distinct word aukthikya are outside the domain even for the fallback. -/
def Eligible (x : Input) :=
  Associations.Related x.frame 1 ∧ (x.sense = .reads ∨ x.sense = .knows) ∧
  (key x = "ukTa" → x.samanManual = true) ∧ key x ≠ "OkTikya"

def opens (x : Input) :=
  propose school (fun _ _ => ["aṇ"]) (ask x none (.add "aṇ")) &&
    (key x != "ukTa" || x.samanManual) && key x != "OkTikya"

theorem opens_iff (x : Input) : opens x = true ↔ Eligible x := by
  simp only [opens, Bool.and_eq_true, exactStudy.iff_spec]
  by_cases h : x.frame.source.stem = "ukTa" <;>
    simp [Eligible, Accepts, Law, school, ask, key, and_assoc,h]

theorem supported (x : Input) (h : Eligible x) (m a) :
    OriginSense.Supported (topic x m a).frame :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

theorem active (x : Input) (h : Eligible x) :
    activity x.sense = .study ∨ activity x.sense = .knowledge := by
  rcases h.2.1 with e|e <;> simp [e,activity]

/-! ## Competition at one token -/

inductive Ground where
  | ordinary | group | sequence | ancillary | seasonal | pada | pathin
  deriving DecidableEq, Repr

def Ground.mark : Ground → String
  | .ordinary => "aṇ"
  | .group | .seasonal => "ṭhak"
  | .sequence => "vun"
  | .ancillary => "ini"
  | .pada => "ikan"
  | .pathin => "ṣikan"

def Ground.rank : Ground → Nat
  | .ordinary => 0
  | .group => 1
  | _ => 2

def Applies (x : Input) : Ground → Prop
  | .ordinary => True
  | .group =>
    let q := topic x none (.attach "ṭhak")
    x.kratuName ∨ RegionalDerivation.InGroup q ∨ RegionalDerivation.Title q
  | .sequence => key x ∈ ["krama","pada","SikzA","mImAMsA","sAman"]
  | .ancillary => key x = "anubrAhmaRa"
  | .seasonal => x.genre ≠ .other ∧
      key x ∈ ["vasanta","varzASarada","hemanta","SiSira","praTama",
        "guRa","carama","anuguRa","aparvan","aTarvan"]
  | .pada => ∃ c, x.members = some (c,"pada")
  | .pathin => x.members = some ("śata","pathin") ∨ x.members = some ("ṣaṣṭi","pathin")

def Wins (x : Input) (g : Ground) :=
  Applies x g ∧ ∀ k, Applies x k → k.rank ≤ g.rank

def offered (x : Input) : Ground → Bool
  | .ordinary => true
  | .sequence => propose school krama (ask x none (.add "vun"))
  | .ancillary => propose school ancillary (ask x none (.add "ini"))
  | .seasonal => propose school seasonal (ask x none (.add "ṭhak"))
  | g => RegionalDerivation.teaching (topic x none (.attach g.mark))

theorem offered_iff (x : Input) (h : Eligible x) (g : Ground) :
    offered x g = true ↔ Applies x g := by
  have hr := h.1
  have hs := h.2.1
  cases g with
  | ordinary => simp [offered, Applies]
  | sequence | ancillary | seasonal =>
    simp only [offered, exactKrama.iff_spec, exactAncillary.iff_spec, exactSeasonal.iff_spec]
    simp [Accepts, Law, ask, school, hr, hs, Applies, key]
  | group | pada | pathin =>
    simp only [offered, RegionalDerivation.exactStudy.iff_spec, RegionalDerivation.lessonSpec,
      supported x h, true_and]
    simp [topic, Ground.mark, active x h, RegionalDerivation.Additional, Applies]

def allGrounds : List Ground :=
  [.ordinary, .group, .sequence, .ancillary, .seasonal, .pada, .pathin]

theorem listed (g : Ground) : g ∈ allGrounds := by cases g <;> decide

def choices (x : Input) : List Ground :=
  let grants := allGrounds.filter (offered x)
  grants.filter fun g => grants.all fun k => decide (k.rank ≤ g.rank)

theorem choices_iff (x : Input) (h : Eligible x) (g : Ground) :
    g ∈ choices x ↔ Wins x g := by
  simp only [choices, List.mem_filter, List.all_eq_true, listed, true_and,
    decide_eq_true_eq, offered_iff x h, Wins]

theorem winner (x : Input) : ∃ g, Wins x g := by
  by_cases h : ∃ g, Applies x g ∧ g.rank = 2
  · obtain ⟨g,a,e⟩ := h
    exact ⟨g,a,fun k _ => by rw [e]; cases k <;> decide⟩
  have bound (k : Ground) (a : Applies x k) : k.rank ≤ 1 := by
    have small : k.rank ≤ 2 := by cases k <;> decide
    have ne : k.rank ≠ 2 := fun he => h ⟨k,a,he⟩
    omega
  by_cases u : Applies x .group
  · exact ⟨.group,u,bound⟩
  refine ⟨.ordinary, trivial, fun k a => ?_⟩
  have small := bound k a
  cases k <;> simp [Ground.rank] at small ⊢
  exact u a

structure Pending where
  source : Input
  suffix : String

def select : Pass Input Ground Pending where
  accepts := Eligible
  allows x g p := Eligible x ∧ Wins x g ∧ p = ⟨x,g.mark⟩
  run x := if opens x then (choices x).map fun g => (g,⟨x,g.mark⟩) else []
  checked := by
    intro x g p
    split
    · rename_i h
      rw [opens_iff] at h
      simp [choices_iff x h, h, eq_comm (a := p)]
      exact ⟨fun ⟨_,a,e,b⟩ => e ▸ And.intro a b, fun ⟨a,b⟩ => ⟨g,a,rfl,b⟩⟩
    · rename_i h
      rw [opens_iff] at h
      simp [h]
  progress := by
    intro x
    obtain ⟨g,w⟩ := winner x
    exact ⟨fun h => ⟨g,_,h,w,rfl⟩, fun ⟨_,_,h,_,_⟩ => h⟩


/-! ## Filter actual continuations before losing the outer suffix -/

inductive Route where
  | pupil | phrase
  deriving DecidableEq

def layer : Origin → RegionalDerivation.Layer
  | .prokta _ n _ => .prokta n
  | _ => .other

def kind : Origin → RegionalDerivation.Work
  | .prokta _ _ w => w
  | _ => .other

def Restricted (x : Input) : Prop :=
  RegionalDerivation.Restricted ⟨layer x.origin,kind x.origin,[],.independent⟩

def pupil (p : Pending) : RegionalDerivation.Continuation :=
  match p.source.sense with
  | .reads => .study p.suffix
  | .knows => .know p.suffix
  | .other => .other p.suffix

def attempt (p : Pending) (r : Route) : RegionalDerivation.TextUse :=
  ⟨layer p.source.origin, kind p.source.origin,
    pupil p :: (if p.source.phrase then [.paraphrase] else []),
    match r with | .pupil => pupil p | .phrase => .paraphrase⟩

def permit (p : Pending) (r : Route) :=
  let q := attempt p r
  if RegionalDerivation.reserved q then RegionalDerivation.confine q
  else q.alternatives.contains q.result

def Retained (x : Input) : Route → Prop
  | .pupil => True
  | .phrase => x.phrase ∧ ¬ Restricted x

theorem permit_iff (p : Pending) (h : Eligible p.source) (r : Route) :
    permit p r = true ↔ Retained p.source r := by
  have eq : RegionalDerivation.reserved (attempt p r) = true ↔ Restricted p.source :=
    RegionalDerivation.reserved_iff _
  have rest : RegionalDerivation.Restricted (attempt p r) ↔ Restricted p.source := Iff.rfl
  simp only [permit]
  split
  · rename_i yes
    rw [RegionalDerivation.exactPupil.iff_spec, RegionalDerivation.pupilSpec, rest]
    have b := eq.mp yes
    cases r <;> rcases h.2.1 with e|e <;>
      simp [attempt, pupil, e, Retained, b]
  · rename_i no
    have b := mt eq.mpr no
    cases r <;> rcases h.2.1 with e|e <;> cases f : p.source.phrase <;>
      simp [attempt, pupil, e, Retained, b, f]

/-- The inner title and the source of its last suffix are inspected
independently of the selected outer affix. These are three possible
grounds for a single operation, never three successive deletions. -/
def Loss (x : Input) :=
  (∃ t, formation x.origin = .taughtBy t) ∨
  (Penultimate (key x) 'k' ∧ x.genre = .sutra ∧
    ∃ n a, formation x.origin = .fromNumber n a) ∨
  x.dvigu ∨ ∃ a b, x.members = some (a,b) ∧ (a = "sarva" ∨ a = "sa")

def elide (p : Pending) :=
  let q := ask p.source (some p.suffix) (.luk p.suffix)
  run school taught q || run school numbered q ||
    RegionalDerivation.teaching (topic p.source (some p.suffix) (.luk p.suffix))

theorem elide_iff (p : Pending) (h : Eligible p.source) :
    elide p = true ↔ Loss p.source := by
  simp only [elide, Bool.or_eq_true, exactTaught.iff_spec, exactNumbered.iff_spec,
    RegionalDerivation.exactStudy.iff_spec, RegionalDerivation.lessonSpec, supported p.source h]
  simp [Law, school, ask, topic, active p.source h, h.1, h.2.1, Loss, key, or_assoc]

inductive Output where
  | marked (token : Nat) (base suffix : String)
  | silent (token : Nat) (base suffix : String)
  | phrase (order : List Nat)
  deriving DecidableEq, Repr

def realize (p : Pending) : Route → Output
  | .phrase => .phrase p.source.frame.arguments
  | .pupil =>
    if elide p then .silent p.source.frame.source.token (key p.source) p.suffix
    else .marked p.source.frame.source.token (key p.source) p.suffix

def Derivative (x : Input) (a : String) (o : Output) :=
  (Loss x ∧ o = .silent x.frame.source.token (key x) a) ∨
  (¬ Loss x ∧ o = .marked x.frame.source.token (key x) a)

def Follows (p : Pending) (r : Route) (o : Output) :=
  match r with
  | .pupil => Derivative p.source p.suffix o
  | .phrase => o = Output.phrase p.source.frame.arguments

theorem realize_iff (p : Pending) (h : Eligible p.source) (r : Route) (o : Output) :
    realize p r = o ↔ Follows p r o := by
  cases r with
  | phrase => exact eq_comm
  | pupil =>
    simp only [realize, Follows, Derivative, ← elide_iff p h]
    cases elide p <;> simp [eq_comm]

def routes (p : Pending) := [Route.pupil,.phrase].filter (permit p)

theorem routes_iff (p : Pending) (h : Eligible p.source) (r : Route) :
    r ∈ routes p ↔ Retained p.source r := by
  have listed : r ∈ [Route.pupil,.phrase] := by cases r <;> decide
  rw [routes,List.mem_filter,permit_iff p h, and_iff_right listed]

def finish : Pass Pending Route Output where
  accepts p := Eligible p.source
  allows p r o := Eligible p.source ∧ Retained p.source r ∧ Follows p r o
  run p := if opens p.source then (routes p).map fun r => (r, realize p r) else []
  checked := by
    intro p r o
    split
    · rename_i h
      rw [opens_iff] at h
      simp only [List.mem_map, Prod.mk.injEq, routes_iff p h, realize_iff p h, h, true_and]
      constructor
      · rintro ⟨_,a,rfl,b⟩
        exact ⟨a,b⟩
      · exact fun ⟨a,b⟩ => ⟨r,a,rfl,b⟩
    · rename_i h
      rw [opens_iff] at h
      simp [h]
  progress := by
    intro p
    exact ⟨fun h => ⟨.pupil,_,h,trivial,(realize_iff p h .pupil _).mp rfl⟩,
      fun ⟨_,_,h,_,_⟩ => h⟩

theorem safe : select.Feeds finish := by
  rintro x g p ⟨h,_,rfl⟩
  exact h

/-- Two acyclic passes. At most seven grounds, two continuations per
survivor and one loss decision per pupil branch. Traversals of the supplied
lists and strings are structural. No fuel bound discards analyses. -/
def pipeline := select.chain finish safe

def Licensed (x : Input) (o : Output) :=
  Eligible x ∧ ((∃ g, Wins x g ∧ Derivative x g.mark o) ∨
    (x.phrase ∧ ¬ Restricted x ∧ o = .phrase x.frame.arguments))

-- connects: Panini.Certified.Schools | Panini.Certified.RegionalDerivation | effect_iff | The same linked accusative drives specific suffix competition, the prokta restriction on the paraphrase, and luk of exactly the winning suffix.
theorem effect_iff (x : Input) (o : Output) :
    o ∈ pipeline.outputs x ↔ Licensed x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨g,p,r⟩,⟨h,w,e⟩,_,a,b⟩
    change p = ⟨x,g.mark⟩ at e
    subst p
    refine ⟨h,?_⟩
    cases r with
    | pupil => exact .inl ⟨g,w,b⟩
    | phrase => exact .inr ⟨a.1,a.2,b⟩
  · rintro ⟨h, ⟨g,w,b⟩ | ⟨a,n,b⟩⟩
    · exact ⟨(g,⟨x,g.mark⟩,.pupil),⟨h,w,rfl⟩,h,trivial,b⟩
    · obtain ⟨g,w⟩ := winner x
      exact ⟨(g,⟨x,g.mark⟩,.phrase),⟨h,w,rfl⟩,h,⟨a,n⟩,b⟩


/-- Every accepted input produces a pupil derivative even if the
paraphrase survives. A rejected input has no output of either kind. -/
theorem productive (x : Input) :
    Eligible x ↔ ∃ a o, o ∈ pipeline.outputs x ∧ Derivative x a o := by
  constructor
  · intro h
    obtain ⟨g,w⟩ := winner x
    let p : Pending := ⟨x,g.mark⟩
    have b := (realize_iff p h .pupil _).mp rfl
    exact ⟨g.mark,_,(effect_iff _ _).mpr ⟨h,.inl ⟨g,w,b⟩⟩,b⟩
  · rintro ⟨_,_,m,_⟩
    exact ((effect_iff _ _).mp m).1

theorem fallback_iff (x : Input) (h : Eligible x) :
    Ground.ordinary ∈ choices x ↔ ∀ g, g ≠ .ordinary → ¬ Applies x g := by
  rw [choices_iff x h]
  constructor
  · rintro ⟨_,all⟩ g n a
    have b := all g a
    cases g <;> simp [Ground.rank] at b n
  · intro none
    refine ⟨trivial,fun k a => ?_⟩
    by_cases e : k = .ordinary
    · simp [e]
    · exact (none k e a).elim

/-- A real overlap, independent of whether the outer suffix will be heard. -/
theorem sequence_preempts (x : Input) (h : Eligible x)
    (u : key x = "krama" ∨ key x = "pada") :
    offered x .group = true ∧ Ground.sequence ∈ choices x ∧
    Ground.group ∉ choices x ∧ Ground.ordinary ∉ choices x := by
  have a : Applies x .sequence := by rcases u with e|e <;> simp [Applies,e]
  have b : Applies x .group := by
    refine Or.inr (Or.inl (Or.inl ?_))
    rcases u with e|e <;> simp only [topic,e] <;> decide
  refine ⟨(offered_iff _ h _).mpr b,(choices_iff _ h _).mpr
    ⟨a,fun k _ => by cases k <;> decide⟩,?_,?_⟩
  · intro m
    exact (by decide : ¬ Ground.sequence.rank ≤ Ground.group.rank)
      (((choices_iff x h _).mp m).2 _ a)
  · intro m
    exact (by decide : ¬ Ground.sequence.rank ≤ Ground.ordinary.rank)
      (((choices_iff x h _).mp m).2 _ a)

theorem restricted_loss (x : Input) (r : Restricted x) : Loss x := by
  left
  cases e : x.origin with
  | prokta t _ _ => exact ⟨t,rfl⟩
  | counted | plain => simp [Restricted, RegionalDerivation.Restricted, e, layer] at r

/-- A restricted prokta input cannot leave a visible outer marker or
use its prior paraphrase. Conversely every winning marker survives as
a recorded luk operation. -/
theorem restricted_iff (x : Input) (r : Restricted x) (o : Output) :
    o ∈ pipeline.outputs x ↔ Eligible x ∧ ∃ g, Wins x g ∧
      o = .silent x.frame.source.token (key x) g.mark := by
  rw [effect_iff]
  simp [Licensed, Derivative, restricted_loss x r, r]

/-- Given the option upstream, 66 is precisely the reason that only
silent derivatives can be returned. Mere loss of the suffix, e.g. on
a numbered title, is insufficient. -/
theorem silence_iff (x : Input) (h : Eligible x) (u : x.phrase = true) :
    (∀ o ∈ pipeline.outputs x, ∃ a, o = .silent x.frame.source.token (key x) a) ↔
    Restricted x := by
  constructor
  · intro all
    by_cases r : Restricted x
    · exact r
    · obtain ⟨a,e⟩ := all _ ((effect_iff x _).mpr ⟨h,.inr ⟨u,r,rfl⟩⟩)
      contradiction
  · intro r o m
    obtain ⟨_,g,_,e⟩ := (restricted_iff x r o).mp m
    exact ⟨_,e⟩

theorem bound (x : Input) : (pipeline.outputs x).length ≤ 14 := by
  have first : (select.outputs x).length ≤ 7 := by
    simp only [Pass.outputs, select, List.length_map]
    split
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)
    · decide
  have last (p : Pending) : (finish.outputs p).length ≤ 2 := by
    simp only [Pass.outputs, finish, List.length_map]
    split
    · rw [List.length_map]
      exact List.length_filter_le ..
    · decide
  have total (ps : List Pending) : (ps.flatMap finish.outputs).length ≤ 2 * ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := last p
      omega
  rw [pipeline,Pass.outputs_chain]
  exact Nat.le_trans (total _) (Nat.mul_le_mul_left 2 first)


/-! ## Worked readings and controls on the same source -/

private def sample (s : String) (a : Study := .reads) (i : Fin 21 := 3) : Input :=
  {frame := ⟨⟨5,s,.sup i⟩,9,[5,9],[(5,9)]⟩,sense := a}

example : pipeline.outputs (sample "krama") = [.marked 5 "krama" "vun"] := by decide
example : pipeline.outputs (sample "pada" .knows 5) = [.marked 5 "pada" "vun"] := by decide
example : pipeline.outputs (sample "anubrAhmaRa") = [.marked 5 "anubrAhmaRa" "ini"] := by decide
example : pipeline.outputs (sample "vasanta") = [.marked 5 "vasanta" "ṭhak"] := by decide
example : pipeline.outputs (sample "vasanta" .other) = [] := by decide
example : pipeline.outputs (sample "krama" .reads 0) = [] := by decide
example : pipeline.outputs {sample "krama" with
    frame := {(sample "krama").frame with dependencies := [(9,5)]}} = [] := by decide

example : pipeline.outputs {sample "ukTa" with samanManual := true} =
    [.marked 5 "ukTa" "ṭhak"] := by decide
example : pipeline.outputs (sample "ukTa") = [] := by decide
example : pipeline.outputs {sample "vArttikasUtra" with members := some ("vārttika","sūtra")} =
    [.marked 5 "vArttikasUtra" "ṭhak"] := by decide
example : pipeline.outputs {sample "kalpasUtra" with members := some ("kalpa","sūtra")} =
    [.marked 5 "kalpasUtra" "aṇ"] := by decide
example : pipeline.outputs {sample "pUrvapada" with members := some ("pūrva","pada")} =
    [.marked 5 "pUrvapada" "ikan"] := by decide
example : pipeline.outputs {sample "SatapaTa" with members := some ("śata","pathin")} =
    [.marked 5 "SatapaTa" "ṣikan"] := by decide
example : pipeline.outputs {sample "sarvaveda" with members := some ("sarva","veda")} =
    [.silent 5 "sarvaveda" "aṇ"] := by decide

private def eight : Input :=
  {sample "azwaka" .knows with
    genre := .sutra, origin := .counted "azwan" "kan", phrase := true}

example : pipeline.outputs eight = [.silent 5 "azwaka" "aṇ",.phrase [5,9]] := by decide
example : pipeline.outputs {eight with genre := .other} =
    [.marked 5 "azwaka" "aṇ",.phrase [5,9]] := by decide
example : pipeline.outputs {sample "mahAvArttika" with genre := .sutra} =
    [.marked 5 "mahAvArttika" "aṇ"] := by decide

/-- The title's earlier ṇini is already absent. Its prokta provenance
still excludes the paraphrase and triggers luk of a newly selected aṇ. -/
private def katha : Input :=
  {sample "kaWa" with origin := .prokta "kaWa" 104 .mantra, phrase := true}

example : pipeline.outputs katha = [.silent 5 "kaWa" "aṇ"] := by decide

/-- A recent Brāhmaṇa does undergo the same outer luk, but 66 leaves
the independently licensed paraphrase alone. -/
example : pipeline.outputs {sample "sOlaBa" with
    origin := .prokta "sulaBa" 108 (.brahmana .recent), phrase := true} =
    [.silent 5 "sOlaBa" "aṇ",.phrase [5,9]] := by decide

end Panini.Whole.SchoolStudy
