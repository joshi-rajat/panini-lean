import Panini.Whole.KrtRole
import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.Tense
import Panini.Certified.StemChanges
import Panini.Certified.FinalConsonants
import Panini.Certified.ClusterChanges

/-!
# Which past kta of kṣi can accompany this actor?

Take the intransitive kṣi in the sense of decay. Given the observed
case and number of its actor, recover the denotation of the kta head
and compute its unaccented stem. This is the expressive branch of the
6.4.41–63 assignment. The actor case constrains the vowel indirectly.
On the action reading the vowel stays short even in an imprecation.
Only a long vowel feeds the two successive consonant changes.

We assume a prior analysis of the root, discourse context and actor
occurrence, ordinary past kta, direct contact without iṭ, a single
connected pada, and the absence of independent case grounds. Prior
expression is interpreted exactly as in Whole.KrtRole. The output is
the local stem, without external preverbs, inflection or sandhi. No
ktavatu, homonymous root, lyap, causative or general iṭ decisions.

Kāśikā and Nyāsa on the intransitive agent, action and locus readings,
including the actor genitive with the locus, and the scope of the option
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.61.htm
On the dependence on actual vowel length and the intervening vowel
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.46.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.LostCause

open Batch Grammar Certified Integration
open Absolutives (Denoted)
open B063 (Case Count)
open StemChanges (ShortRoot Expression)

structure Input where
  time : Tense.Calendar
  root : ShortRoot
  style : Expression
  observed : Case
  number : Count := .sg
  event : Nat := 0
  actor : Nat := 1
  prior : List CaseAssignment.Expression := []

/-! The case frame uses the unedited concatenation before any length
decision. Its unused patient index never contributes a seat. -/
def frame (i : Input) : KrtRole.Frame :=
  {family := .kta .past, verb := {key := .other}, stem := "kṣita",
   valency := .intransitive, event := i.event, actor := i.actor, patient := 0,
   prior := i.prior, ending := StemChanges.kta.sounds}

def Pending (i : Input) :=
  CaseAssignment.Unexpressed ⟨⟨i.event,i.actor,.agent⟩,i.prior⟩

def Action (i : Input) :=
  (Pending i ∧ i.observed = .instr) ∨ (¬Pending i ∧ i.observed = .nom)

def Place (i : Input) :=
  (Pending i ∧ i.observed = .gen) ∨ (¬Pending i ∧ i.observed = .nom)

def Reading (i : Input) (d : Denoted) :=
  (d = .action ∧ Action i) ∨ (d = .agent ∧ i.observed = .nom) ∨
  (d = .locus ∧ Place i)

def Heading (i : Input) := i.root = .ksiDecay ∧ Tense.Past i.time

def Domain (i : Input) :=
  Heading i ∧ (i.observed = .nom ∨
    (Pending i ∧ (i.observed = .instr ∨ i.observed = .gen)))

def gate (i : Input) :=
  i.root == .ksiDecay && Tense.nistha {time := i.time,result := .give .kta}

theorem gate_iff (i : Input) : gate i = true ↔ Heading i := by
  simp [gate,Heading,Tense.exactNistha.iff_spec,Tense.NisthaLaw]

def fits (i : Input) (d : Denoted) :=
  (KrtRole.select (frame i) d .actor (Roles.nominalCount i.number)).contains i.observed

theorem seats (i : Input) :
    KrtRole.roles (frame i) = [.action,.agent,.locus] := by rfl

-- connects: Panini.Whole.KrtRole | Panini.Certified.CaseAssignment | reading_iff | Recover possible kta meanings by checking the same actor occurrence against the observed case, including prior expressions.
theorem reading_iff (i : Input) (d : Denoted) :
    d ∈ KrtRole.roles (frame i) ∧ fits i d = true ↔ Reading i d := by
  have u : CaseAssignment.Unexpressed ⟨⟨i.event,i.actor,.agent⟩,i.prior⟩ ↔ Pending i :=
    Iff.rfl
  rw [seats,fits,List.contains_iff_mem,KrtRole.select_iff]
  cases d <;> by_cases p : Pending i <;>
    simp [Reading,Action,Place,KrtRole.Row,KrtRole.Genitive,KrtRole.Restored,
      KrtRole.OpenHead,KrtRole.Gerundive,KrtRole.Free,KrtRole.Seat.denotes,
      KrtRole.slot,Arguments.row,frame,u,p]

/-! ## One length decision per reading

The later permission licenses a second, short result where the earlier
prescription had required length. Absence of that prescription leaves
the original vowel alone. -/

inductive Grade where
  | short | long
  deriving DecidableEq

def Grade.phone : Grade → B126.Phone
  | .short => .p .i
  | .long => .ii

def letter (p : B126.Phone) := Strong.slp (Phonemes.from126 p)

def meaning : Denoted → StemChanges.Meaning
  | .action => .bhava
  | .object => .karman
  | .agent => .agent
  | .locus => .locus
  | _ => .other

def site (i : Input) (d : Denoted) (v : Grade) : StemChanges.LengthSite :=
  {left := ['k','z'],last := 'i',root := i.root,following := StemChanges.kta,
   meaning := meaning d,expression := i.style,out := ['k','z',letter v.phone]}

def grades (i : Input) (d : Denoted) : List Grade :=
  if StemChanges.normalPart (site i d .long) then
    if StemChanges.expressive (site i d .short) then [.long,.short] else [.long]
  else [.short]

def Special (i : Input) := i.style = .akrosa ∨ i.style = .dainya

def Length (i : Input) (d : Denoted) (v : Grade) :=
  (d = .action ∧ v = .short) ∨ (d ≠ .action ∧ (v = .long ∨ Special i))

theorem grades_eq (i : Input) (d : Denoted) (h : Heading i)
    (k : d = .action ∨ d = .agent ∨ d = .locus) :
    grades i d = if d = .action then [.short] else
      if i.style = .plain then [.long] else [.long,.short] := by
  have lg : letter Grade.long.phone = 'I' := rfl
  have sh : letter Grade.short.phone = 'i' := rfl
  rcases k with rfl | rfl | rfl <;> cases e : i.style <;>
    simp [grades,StemChanges.exactNormalPart.iff_spec,StemChanges.exactExpressive.iff_spec,
      StemChanges.NormalPart,StemChanges.Expressive,StemChanges.DecayPart,
      StemChanges.Kshi,StemChanges.Nistha,site,StemChanges.kta,meaning,h.1,e,lg,sh]

theorem grades_iff (i : Input) (d : Denoted) (v : Grade)
    (h : Heading i) (r : Reading i d) :
    v ∈ grades i d ↔ Length i d v := by
  have k : d = .action ∨ d = .agent ∨ d = .locus := by
    rcases r with a | b | c
    · exact .inl a.1
    · exact .inr (.inl b.1)
    · exact .inr (.inr c.1)
  rw [grades_eq i d h k]
  by_cases a : d = .action <;> cases v <;> cases e : i.style <;>
    simp [Length,Special,e,a]

def branches (i : Input) (d : Denoted) :=
  if fits i d then (grades i d).map (fun v => (d,v)) else []

def stems (i : Input) :=
  if gate i then (KrtRole.roles (frame i)).flatMap (branches i) else []

def Legal (i : Input) (d : Denoted) (v : Grade) :=
  Heading i ∧ Reading i d ∧ Length i d v

-- connects: Panini.Certified.Tense | Panini.Whole.KrtRole | stems_iff | Require a past kta and a compatible actor case on the same reading.
-- connects: Panini.Whole.KrtRole | Panini.Certified.StemChanges | stems_iff | The observed case and its shared expression history restrict the denotation that controls obligatory or optional lengthening.
theorem stems_iff (i : Input) (d : Denoted) (v : Grade) :
    (d,v) ∈ stems i ↔ Legal i d v := by
  rw [stems,List.mem_ite_nil_right,gate_iff,List.mem_flatMap]
  constructor
  · rintro ⟨h,x,m,b⟩
    rw [branches,List.mem_ite_nil_right,List.mem_map] at b
    obtain ⟨f,_,k,eq⟩ := b
    cases eq
    have r := (reading_iff i d).mp ⟨m,f⟩
    exact ⟨h,r,(grades_iff i d _ h r).mp k⟩
  · rintro ⟨h,r,g⟩
    obtain ⟨m,f⟩ := (reading_iff i d).mpr r
    refine ⟨h,d,m,?_⟩
    rw [branches,if_pos f]
    exact List.mem_map.mpr ⟨v,(grades_iff i d v h r).mpr g,rfl⟩

theorem available (i : Input) : Domain i ↔ ∃ d v, Legal i d v := by
  constructor
  · rintro ⟨h,n | ⟨p,c | c⟩⟩
    · exact ⟨.agent,.long,h,.inr (.inl ⟨rfl,n⟩),.inr ⟨by decide,.inl rfl⟩⟩
    · exact ⟨.action,.short,h,.inl ⟨rfl,.inl ⟨p,c⟩⟩,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨.locus,.long,h,.inr (.inr ⟨rfl,.inl ⟨p,c⟩⟩),.inr ⟨by decide,.inl rfl⟩⟩
  · rintro ⟨_,_,h,r,_⟩
    refine ⟨h,?_⟩
    rcases r with ⟨_,⟨p,c⟩ | ⟨_,n⟩⟩ | ⟨_,n⟩ | ⟨_,⟨p,c⟩ | ⟨_,n⟩⟩
    · exact .inr ⟨p,.inl c⟩
    · exact .inl n
    · exact .inl n
    · exact .inr ⟨p,.inr c⟩
    · exact .inl n

def stemPass : Pass Input Denoted Grade :=
  ⟨Domain,Legal,stems,stems_iff,available⟩

/-! ## Preserve the contact selected by the actual vowel through ṇatva -/

inductive Dental where
  | t | n
  deriving DecidableEq

def Dental.sound : Dental → Sound
  | .t => .t
  | .n => .n

def junction (v : Grade) : FinalConsonants.Frame :=
  {key := "kzi",lead := ['k','z'],last := letter v.phone,ending := .kta}

def joined (v : Grade) (h : Dental) :=
  FinalConsonants.realize (junction v) .kta (letter (.p h.sound))

def nasal (v : Grade) :=
  FinalConsonants.test (FinalConsonants.operations .kshi)
    ⟨junction v,joined v .n⟩

def dental (v : Grade) : Dental := if nasal v then .n else .t

theorem nasal_iff (v : Grade) :
    nasal v = true ↔ v = .long := by
  rw [nasal,FinalConsonants.exactKshi.iff_spec]
  constructor
  · rintro ⟨_,c,⟨_,e,_⟩,_⟩
    cases v
    · exact absurd e (by decide)
    · rfl
  · rintro rfl
    exact ⟨rfl,'n',⟨rfl,rfl,rfl⟩,.inl ⟨rfl,.inr ⟨.inl (by decide),rfl⟩⟩⟩

theorem no_substitute (z : List Char) :
    ¬ FinalConsonants.prescription .kshi ⟨junction .short,z⟩ := by
  rintro ⟨_,_,⟨_,e,_⟩,_⟩
  exact absurd e (show 'i' ≠ 'I' by decide)

def cluster (v : Grade) (h : Dental) : ClusterChanges.Local :=
  let test := ClusterChanges.propose (ClusterChanges.lit .«ṣ») [.plain v.phone]
  ⟨{test with target := ClusterChanges.lit h.sound},0,0⟩

def phones (v : Grade) (head : Sound) : B126.Form := [.p .k,.p .«ṣ»,v.phone,.p head,.p .a]

/-- The pre-ṇatva word read by the next operation is exactly the
preceding contact's SLP1 output, including the suffix head. -/
theorem agreement (v : Grade) (h : Dental) :
    joined v h = (phones v h.sound).map letter ∧
    (cluster v h).w.target = ClusterChanges.lit h.sound ∧
    (cluster v h).w.gap = [.segment (.plain v.phone)] := by
  cases v <;> cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem retro_iff (v : Grade) (h : Dental) :
    ClusterChanges.separated (cluster v h) = true ↔ h = .n := by
  rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
    ← ClusterChanges.sound_iff,ClusterChanges.Changes]
  cases v <;> cases h <;> decide

def write (v : Grade) (h : Dental) :=
  let head := if ClusterChanges.separated (cluster v h) then Sound.«ṇ» else h.sound
  Nasal.spell ((phones v head).map Phonemes.from126)

def Spelling (v : Grade) (h : Dental) (w : String) :=
  (v = .short ∧ h = .t ∧ w = "kṣita") ∨
  (v = .long ∧ h = .n ∧ w = "kṣīṇa")

def finish (v : Grade) := [(dental v,write v (dental v))]

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ClusterChanges | finish_iff | Only long ī feeds t to n and only that n can undergo retroflexion across the vowel.
theorem finish_iff (v : Grade) (h : Dental) (w : String) :
    (h,w) ∈ finish v ↔ Spelling v h w := by
  simp only [finish,List.mem_singleton,Prod.mk.injEq,dental,nasal_iff,write,retro_iff]
  cases v
  · simp [Spelling]
    intro _
    rfl
  · simp [Spelling]
    intro _
    rfl

def contactPass : Pass Grade Dental String where
  accepts _ := True
  allows := Spelling
  run := finish
  checked := finish_iff
  progress v := iff_of_true trivial ⟨_,_,(finish_iff v _ _).mp (List.mem_singleton_self _)⟩

abbrev Path := Denoted × Grade × Dental
def grammar : Pass Input Path String :=
  stemPass.chain contactPass (fun _ _ _ _ => trivial)

-- connects: Panini.Certified.StemChanges | Panini.Certified.FinalConsonants | path_iff | Invert the coupled vowel and suffix contact in the history from the observed actor case to the changed kta stem.
theorem path_iff (i : Input) (d : Denoted) (v : Grade) (h : Dental) (w : String) :
    ((d,v,h),w) ∈ grammar.run i ↔ Legal i d v ∧ Spelling v h w :=
  grammar.checked i (d,v,h) w

theorem continues {i : Input} {d : Denoted} {v : Grade} (k : (d,v) ∈ stems i) :
    ∃ h w, ((d,v,h),w) ∈ grammar.run i :=
  stemPass.continues contactPass (fun _ _ _ _ => trivial) k

theorem progress (i : Input) : Domain i ↔ ∃ p w, (p,w) ∈ grammar.run i := by
  simp only [grammar.checked]
  exact grammar.progress i

def Personal (i : Input) := i.observed = .nom ∨ Place i

/-- An observation-level criterion. No mention of the computed roles,
intermediate vowels, dental contacts or enumeration order. -/
def Heard (i : Input) (w : String) :=
  Heading i ∧ ((w = "kṣita" ∧ (Action i ∨ (Personal i ∧ Special i))) ∨
    (w = "kṣīṇa" ∧ Personal i))

theorem surface_iff (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Heard i w := by
  rw [Pass.realizes]
  have person : Personal i ↔ ∃ d, Reading i d ∧ d ≠ .action := by
    constructor
    · rintro (a|l)
      · exact ⟨.agent,.inr (.inl ⟨rfl,a⟩),by decide⟩
      · exact ⟨.locus,.inr (.inr ⟨rfl,l⟩),by decide⟩
    · rintro ⟨d,⟨a,_⟩ | ⟨_,a⟩ | ⟨_,l⟩,n⟩
      · exact (n a).elim
      · exact .inl a
      · exact .inr l
  constructor
  · rintro ⟨⟨d,v,h⟩,rule⟩
    change Legal i d v ∧ Spelling v h w at rule
    obtain ⟨⟨k,r,g⟩,s⟩ := rule
    refine ⟨k,?_⟩
    rcases s with ⟨rfl,_,e⟩ | ⟨rfl,_,e⟩
    · refine .inl ⟨e,?_⟩
      rcases g with ⟨rfl,_⟩ | ⟨n,b⟩
      · exact .inl (by simpa [Reading] using r)
      · exact .inr ⟨person.mpr ⟨d,r,n⟩,b.resolve_left (by decide)⟩
    · have n := (g.resolve_left (fun bad => by cases bad.2)).1
      exact .inr ⟨e,person.mpr ⟨d,r,n⟩⟩
  · rintro ⟨k,⟨e,a | ⟨p,s⟩⟩ | ⟨e,p⟩⟩
    · exact ⟨(.action,.short,.t),⟨k,.inl ⟨rfl,a⟩,.inl ⟨rfl,rfl⟩⟩,.inl ⟨rfl,rfl,e⟩⟩
    · obtain ⟨d,r,n⟩ := person.mp p
      exact ⟨(d,.short,.t),⟨k,r,.inr ⟨n,.inr s⟩⟩,.inl ⟨rfl,rfl,e⟩⟩
    · obtain ⟨d,r,n⟩ := person.mp p
      exact ⟨(d,.long,.n),⟨k,r,.inr ⟨n,.inl rfl⟩⟩,.inr ⟨rfl,rfl,e⟩⟩

/-- Distinguish the two sources of ambiguity. A marked discourse
licenses the short branch on a personal reading. With prior expression,
the same nominative can also accompany an action reading. -/
theorem both_iff (i : Input) :
    "kṣita" ∈ grammar.outputs i ∧ "kṣīṇa" ∈ grammar.outputs i ↔
      Heading i ∧ Personal i ∧ (Special i ∨ ¬ Pending i) := by
  rw [surface_iff,surface_iff]
  by_cases p : Pending i <;> cases e : i.observed <;>
    simp [Heard,Personal,Action,Place,p,e] <;> exact fun k _ => k

theorem blocked (i : Input) :
    "kṣīna" ∉ grammar.outputs i ∧ "kṣīta" ∉ grammar.outputs i ∧
    "kṣiṇa" ∉ grammar.outputs i := by
  simp [surface_iff,Heard]

/-! Both passes are acyclic. The calendar and history scans are
structural on finite inputs. Three roles survive the intransitive
analysis, with at most 1 + 2 + 2 paths and one continuation per path.
Distinct readings that sound alike retain separate histories. -/
theorem bounded (i : Input) : (grammar.outputs i).length ≤ 5 := by
  have card (xs : List Grade) :
      (xs.flatMap contactPass.outputs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 1 + xs.length = xs.length + 1
      exact Nat.add_comm _ _
  rw [grammar,Pass.outputs_chain,card]
  change ((stems i).map Prod.snd).length ≤ 5
  rw [List.length_map,stems,seats]
  split
  · rename_i yes
    have k := (gate_iff i).mp yes
    have a : (branches i .action).length ≤ 1 := by
      rw [branches,grades_eq i _ k (.inl rfl)]
      split <;> simp
    have other (d : Denoted) (m : d = .agent ∨ d = .locus) :
        (branches i d).length ≤ 2 := by
      rw [branches,grades_eq i d k (.inr m)]
      have a' : d ≠ .action := by rcases m with rfl | rfl <;> decide
      by_cases f : fits i d <;>
        by_cases p : i.style = .plain <;> simp [f,a',p]
    have b := other .agent (.inl rfl)
    have c := other .locus (.inr rfl)
    simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil]
    omega
  · simp

def sample : Input :=
  {time := {now := 9,dawn := 6,recent := 7,first := ⟨3,some 4⟩},
   root := .ksiDecay, style := .plain, observed := .nom}

theorem witness :
    grammar.run sample = [((.agent,.long,.n),"kṣīṇa")] ∧
    grammar.run {sample with observed := .gen} = [((.locus,.long,.n),"kṣīṇa")] ∧
    grammar.run {sample with observed := .instr} = [((.action,.short,.t),"kṣita")] := by
  decide +kernel

theorem expressive_controls :
    grammar.outputs {sample with style := .dainya} = ["kṣīṇa","kṣita"] ∧
    grammar.outputs {sample with style := .akrosa} = ["kṣīṇa","kṣita"] ∧
    grammar.outputs {sample with style := .akrosa,observed := .instr} = ["kṣita"] ∧
    grammar.outputs {sample with observed := .acc} = [] ∧
    grammar.outputs {sample with root := .ksisHarm} = [] ∧
    grammar.outputs {sample with time.more := [⟨9,none⟩]} = [] := by
  decide +kernel

theorem history_controls :
    grammar.outputs {sample with style := .dainya, prior := [⟨⟨0,1,.agent⟩,some .compound⟩]} =
      ["kṣita","kṣīṇa","kṣita","kṣīṇa","kṣita"] ∧
    grammar.outputs {sample with observed := .gen, prior := [⟨⟨0,1,.agent⟩,some .compound⟩]} =
      [] ∧
    grammar.outputs {sample with observed := .gen, prior := [⟨⟨2,1,.agent⟩,some .compound⟩]} =
      ["kṣīṇa"] := by
  decide +kernel

end Panini.Whole.LostCause
