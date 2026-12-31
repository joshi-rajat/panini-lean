import Panini.Whole.Pass
import Panini.Certified.Relations
import Panini.Certified.Tense
import Panini.Certified.Habitual
import Panini.Derivation.Markers
import Panini.Certified.VerbAlternation
import Panini.Certified.VrddhiBases

/-!
# Two habitual stems of ut + madī and the short vowel of śamin

Ordinary present agent, intransitive readings supplied upstream. The
calendar is for the disposition, practice or skill being predicated.
Dependency edges, participants, lexical senses and the entire sequence
of preverbs (nearest first) are supplied. We use divādi śam, tam, dam
unprefixed, madī in joy with pra or ut, and pat of motion with ut.
Other contexts get no result in this slice. This is separate from
kṛtya, śatṛ and nominal habit derivatives. There is no general priority
claim about tṛn, other kṛts or the rest of the śam group.

Kāśikā on the three independent qualifications, and 136 including
ut-pat and ut-mad (Tattvabodhinī for pat and madī in joy)
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.134.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.136.htm
Kāśikā, Nyāsa and Bālamanoramā at 141 for the two licences of ut-mad,
the function of ṇ and the intransitive restriction. Follow Kāśikā
in excluding the merely pronunciational u of ghinuṇ before it analysis.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.141.htm
Kāśikā on the penult and Nyāsa on the original udātta of śam, tam, dam
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.34.htm

Output keeps the ordered preverbs separately from the SLP1 derivative.
Thus ut + mAdin and ut + madizRu are the two stems before preverb
sandhi. No inflection, pitch, further affixes or junctions are inferred.
-/

namespace Panini.Whole.HabitKrt
open Batch Certified Derivation
open B008 (Phone oral)

inductive Root where
  | sham | tam | dam | mad | pat
  deriving DecidableEq

inductive Affix where
  | ishnu | ghin
  deriving DecidableEq

structure Input where
  root : Root
  front : List Habitual.Prior
  time : Tense.Calendar
  scene : B015.Scene
  subject : Nat
  readings : List Habitual.Reading

def key : Root → String
  | .sham => "śam" | .tam => "tam" | .dam => "dam"
  | .mad => "madī" | .pat => "pat"

def name : Affix → String
  | .ishnu => "iṣṇuc" | .ghin => "ghinuṇ"

def Qualified (x : Input) : Prop :=
  Tense.Present x.time ∧ Relations.Principal x.scene x.subject ∧
  (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def MFinal (r : Root) := r = .sham ∨ r = .tam ∨ r = .dam

def Host (x : Input) : Affix → Prop
  | .ishnu => x.front = [.upa "ut"] ∧ (x.root = .pat ∨ x.root = .mad)
  | .ghin => (MFinal x.root ∧ x.front = []) ∨
      (x.root = .mad ∧ (x.front = [.upa "pra"] ∨ x.front = [.upa "ut"]))

def Domain (x : Input) := Qualified x ∧ (Host x .ishnu ∨ Host x .ghin)

def independent (x : Input) :=
  Relations.agentRun ⟨x.scene,x.subject,[.kartr]⟩

def query (x : Input) (a : Affix) : Habitual.Query :=
  let q : Habitual.Query :=
    {stem := .root (key x.root), front := x.front, present := Tense.going x.time,
     role := if independent x then .agent else .other,
     readings := x.readings, result := .give []}
  {q with result := .give (Habitual.attach q (name a))}

-- connects: Panini.Certified.Relations | Panini.Certified.Habitual | qualified_iff | Only the principal participant of the dated event receives the agent reading needed for the marked attachment.
theorem qualified_iff (x : Input) (a : Affix) :
    Habitual.Licensed (query x a) (name a) ↔ Qualified x := by
  have hp : independent x = true ↔ Relations.Principal x.scene x.subject := by
    simp [independent, Relations.exactAgent.iff_spec, Relations.agentSpec]
  cases h : independent x <;>
    simp [Habitual.Licensed, ← Habitual.takes_iff, Habitual.Relevant, Habitual.Typical,
      query, Habitual.attach, Habitual.assemble, Tense.going_iff, Qualified, ← hp, h]

/-- Restrict the eight-entry prescription to its cited combinations here.
In particular the unrestricted pat test below still has to consult 136. -/
def inSlice (x : Input) :=
  if x.root == .mad then
    x.front == [.upa "pra"] || x.front == [.upa "ut"]
  else x.front.isEmpty

def offer (x : Input) : Affix → Bool
  | .ishnu => Habitual.ishnu (query x .ishnu)
  | .ghin => inSlice x && Habitual.listed (query x .ghin) Habitual.eight (name .ghin)

theorem offer_iff (x : Input) (a : Affix) :
    offer x a = true ↔ Qualified x ∧ Host x a := by
  cases a with
  | ishnu =>
    rw [offer, Habitual.exactIshnu.iff_spec]
    change (Habitual.IshnuRoots (query x .ishnu) ∧
      Habitual.Licensed (query x .ishnu) (name .ishnu)) ↔ _
    rw [qualified_iff, and_comm]
    apply and_congr_right
    intro _
    cases hr : x.root <;>
      simp +decide [Habitual.IshnuRoots, query, key, Host, hr]
  | ghin =>
    change (inSlice x && Habitual.listed (query x .ghin) Habitual.eight "ghinuṇ") = true ↔ _
    rw [Bool.and_eq_true, Habitual.exactEight.iff_spec, Habitual.EightSpec]
    have h : Habitual.Licensed (query x .ghin) "ghinuṇ" ↔ Qualified x := qualified_iff x .ghin
    rw [h, ← and_assoc, and_comm]
    apply and_congr_right
    intro _
    cases hr : x.root <;>
      simp +decide [query, key, Host, MFinal, inSlice, hr]

def choices (x : Input) :=
  (if offer x .ishnu then [Affix.ishnu] else []) ++
  (if offer x .ghin then [Affix.ghin] else [])

theorem choices_iff (x : Input) (a : Affix) :
    a ∈ choices x ↔ Qualified x ∧ Host x a := by
  cases a <;> simp [choices, List.mem_ite_nil_right, offer_iff]

structure Site where
  root : Root
  front : List Habitual.Prior
  affix : Affix
  deriving DecidableEq

def site (x : Input) (a : Affix) : Site := ⟨x.root,x.front,a⟩

def select : Pass Input Affix Site where
  accepts := Domain
  allows x a s := (Qualified x ∧ Host x a) ∧ site x a = s
  run x := (choices x).map fun a => (a,site x a)
  checked := by
    intro x a s
    simp [choices_iff]
    constructor
    · rintro ⟨_,p,rfl,h⟩
      exact ⟨p,h⟩
    · rintro ⟨p,h⟩
      exact ⟨_,p,rfl,h⟩
  progress := by
    intro x
    constructor
    · rintro ⟨q,h|h⟩
      · exact ⟨.ishnu,_,⟨q,h⟩,rfl⟩
      · exact ⟨.ghin,_,⟨q,h⟩,rfl⟩
    · rintro ⟨a,_,⟨q,h⟩,_⟩
      cases a
      · exact ⟨q,.inl h⟩
      · exact ⟨q,.inr h⟩

/-! Both grade probes consume information removed by the same phone
analysis that produces the audible body of the suffix. The velar gh
is a marker distinct from g. Only ṇ here projects to a grade trigger. -/

def citation : Affix → List Phone
  | .ishnu => [oral .i,.c .ss,.c (.stop .retroflex .nasal),oral .u,
      .c (.stop .palatal .voiceless)]
  | .ghin => [.c (.stop .velar .voicedAsp),oral .i,.c (.stop .dental .nasal),
      .c (.stop .retroflex .nasal)]

def slp : Phone → Char
  | .v .i .. => 'i'
  | .v .u .. => 'u'
  | .c .ss => 'z'
  | .c (.stop .retroflex .nasal) => 'R'
  | .c (.stop .dental .nasal) => 'n'
  | .c (.stop .palatal .voiceless) => 'c'
  | .c (.stop .velar .voicedAsp) => 'G'
  | _ => '?'

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def body (a : Affix) := (Markers.audible (log a)).map slp
def marks (a : Affix) := (Markers.deleted (log a)).map slp

theorem parsed (a : Affix) :
    Markers.source (log a) = citation a ∧
    body a = (if a = .ishnu then ['i','z','R','u'] else ['i','n']) ∧
    marks a = (if a = .ishnu then ['c'] else ['G','R']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl⟩

def onset : Root → Char
  | .sham => 'S' | .tam => 't' | .dam => 'd' | .mad => 'm' | .pat => 'p'

def coda : Root → Char
  | .mad => 'd' | .pat => 't' | _ => 'm'

def base (r : Root) (v : Char) := [onset r,v,coda r]

def proposal (s : Site) : VerbAlternation.Site :=
  {left := [onset s.root], trial := 'a', right := [coda s.root],
   a := {cls := .ardha, text := body s.affix,
         marks := (marks s.affix).filterMap fun c => if c == 'R' then some .nn else none},
   out := base s.root 'A'}

def veto (s : Site) : VrddhiBases.Verb :=
  {key := String.mk (base s.root 'a'), stem := [onset s.root,'a'], final := coda s.root,
   affix := ⟨.krt,marks s.affix,name s.affix⟩, out := base s.root 'a',
   preverbs := s.front.filterMap fun p => match p with
     | .upa k => some k
     | .word _ => none
   accent := if coda s.root == 'm' then .high else .other}

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | grade_tests | A deleted ṇ licenses penultimate lengthening, but the same marked kṛt also invokes the high m-final veto on its original base.
theorem grade_tests (s : Site) :
    (VerbAlternation.penultRun (proposal s) = true ↔ s.affix = .ghin) ∧
    (VrddhiBases.highMRun (veto s) = true ↔ s.affix = .ghin ∧ MFinal s.root) := by
  rw [VerbAlternation.exactPenult.iff_spec, VrddhiBases.exactHighM.iff_spec]
  constructor
  · cases ha : s.affix <;>
      simp [VerbAlternation.Penult, VerbAlternation.Marked, proposal, base, ha, (parsed _).2.2]
  · rw [VrddhiBases.HighM, ← VrddhiBases.shortSite_iff]
    cases hr : s.root <;> cases ha : s.affix <;>
      simp +decide [veto, VrddhiBases.shortSite, VrddhiBases.cinKrt, VrddhiBases.ny,
        VrddhiBases.Effect, MFinal, hr, ha, base, onset, coda, (parsed _).2.2]

inductive Grade where
  | unmarked | inhibited | raised
  deriving DecidableEq

def grade (s : Site) :=
  if VerbAlternation.penultRun (proposal s) then
    if VrddhiBases.highMRun (veto s) then Grade.inhibited else .raised
  else .unmarked

def GradeLaw (r : Root) (a : Affix) (g : Grade) :=
  (a = .ishnu ∧ g = .unmarked) ∨
  (a = .ghin ∧ ((MFinal r ∧ g = .inhibited) ∨ (¬ MFinal r ∧ g = .raised)))

theorem grade_iff (s : Site) (g : Grade) : grade s = g ↔ GradeLaw s.root s.affix g := by
  have p := (grade_tests s).1
  have b := (grade_tests s).2
  cases ha : s.affix <;> by_cases h : MFinal s.root <;>
    simp [grade, GradeLaw, p, b, ha, h, eq_comm]

abbrev Word := List Habitual.Prior × List Char

def spell (s : Site) (g : Grade) : Word :=
  (s.front, (if g == .raised then (proposal s).out else (veto s).out) ++ body s.affix)

def Shape (r : Root) (ps : List Habitual.Prior) (a : Affix) (g : Grade) (w : Word) :=
  w.1 = ps ∧ w.2 = [onset r, if g = .raised then 'A' else 'a', coda r] ++
    (if a = .ishnu then ['i','z','R','u'] else ['i','n'])

theorem spell_iff (s : Site) (g : Grade) (w : Word) :
    spell s g = w ↔ Shape s.root s.front s.affix g w := by
  rcases w with ⟨ps,t⟩
  rw [eq_comm, spell, Prod.mk.injEq, (parsed _).2.1]
  cases g <;> simp [Shape, proposal, veto, base]

def realize : Pass Site Grade Word where
  accepts _ := True
  allows s g w := GradeLaw s.root s.affix g ∧ Shape s.root s.front s.affix g w
  run s := [(grade s,spell s (grade s))]
  checked := by
    intro s g w
    rw [List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨(grade_iff _ _).mp rfl,(spell_iff _ _ _).mp rfl⟩
    · rintro ⟨p,b⟩
      obtain rfl := (grade_iff _ _).mpr p
      exact ⟨rfl,((spell_iff _ _ _).mpr b).symm⟩
  progress := by
    intro s
    exact iff_of_true trivial ⟨_,_,(grade_iff s _).mp rfl,(spell_iff s _ _).mp rfl⟩

theorem safe : select.Feeds realize := by
  intro _ _ _ _
  exact trivial

def grammar := select.chain realize safe

/-- The independent relation records phonemes, readings and conditioning
environments, with no use of the candidate lists, marker parser or probes. -/
def Derives (x : Input) (a : Affix) (g : Grade) (w : Word) :=
  (Qualified x ∧ Host x a) ∧ GradeLaw x.root a g ∧ Shape x.root x.front a g w

theorem path_iff (x : Input) (a : Affix) (g : Grade) (w : Word) :
    ((a,site x a,g),w) ∈ grammar.run x ↔ Derives x a g w := by
  rw [grammar.checked]
  change (((Qualified x ∧ Host x a) ∧ site x a = site x a) ∧ _) ↔ _
  simp [Derives, realize, site]

-- connects: Panini.Certified.Habitual | Panini.Certified.VerbAlternation | sound_complete | Enumerate precisely the marked habitual histories and the resulting segmented stems after effective upadhā grade.
theorem sound_complete (x : Input) (w : Word) :
    w ∈ grammar.outputs x ↔ ∃ a g, Derives x a g w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,s,g⟩,h⟩
    change (((Qualified x ∧ Host x a) ∧ site x a = s) ∧ _) at h
    obtain ⟨⟨p,rfl⟩,q⟩ := h
    exact ⟨a,g,p,q⟩
  · rintro ⟨a,g,h⟩
    exact ⟨(a,site x a,g),(grammar.checked _ _ _).mp ((path_iff _ _ _ _).mpr h)⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {a : Affix} {s : Site} (h : (a,s) ∈ select.run x) :
    ∃ g w, ((a,s,g),w) ∈ grammar.run x :=
  select.continues realize safe h

/-- Two finite passes. The only scans are structural over the supplied
lists and the two fixed citations. Each surviving affix yields one word. -/
theorem output_count (x : Input) :
    (grammar.outputs x).length = (choices x).length := by
  rw [grammar, Pass.outputs_chain]
  simp [Pass.outputs, select, realize, List.flatMap_map, Function.comp_def]
  rw [choices]
  split <;> split <;> rfl

theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [output_count, choices, List.length_append]
  split <;> split <;> decide

theorem overlap (x : Input) :
    (grammar.outputs x).length = 2 ↔
      Qualified x ∧ x.root = .mad ∧ x.front = [.upa "ut"] := by
  have both : (grammar.outputs x).length = 2 ↔
      offer x .ishnu = true ∧ offer x .ghin = true := by
    rw [output_count, choices, List.length_append]
    cases offer x .ishnu <;> cases offer x .ghin <;> decide
  rw [both, offer_iff, offer_iff]
  cases h : x.root <;>
    simp [Host, MFinal, h, and_assoc, and_left_comm, and_comm]
  exact fun _ e => .inr e

/-- Two licensed suffixes give distinguishable stems, even with no pitch
or internal markers left in the result. -/
theorem recover (x : Input) (a : Affix) (g : Grade) (w : Word)
    (h : Derives x a g w) :
    (w.2.length = 7 ↔ a = .ishnu) ∧ (w.2.length = 5 ↔ a = .ghin) := by
  rw [h.2.2.2]
  cases a <;> simp

private def joy : Input :=
  {root := .mad, front := [.upa "ut"], time := ⟨10,7,3,⟨7,none⟩,[]⟩,
   scene := {participants := [1,2], controls := [(1,2)]}, subject := 1,
   readings := [.custom]}

theorem witnesses :
    grammar.outputs joy = [([.upa "ut"],"madizRu".toList),([.upa "ut"],"mAdin".toList)] ∧
    grammar.outputs {joy with front := [.upa "pra"],readings := [.excellence]} =
      [([.upa "pra"],"mAdin".toList)] ∧
    grammar.outputs {joy with root := .sham,front := [],readings := [.disposition]} =
      [([],"Samin".toList)] ∧
    grammar.outputs {joy with root := .tam,front := []} = [([],"tamin".toList)] ∧
    grammar.outputs {joy with root := .dam,front := []} = [([],"damin".toList)] ∧
    grammar.outputs {joy with root := .pat} = [([.upa "ut"],"patizRu".toList)] := by
  decide

theorem controls :
    grammar.outputs {joy with subject := 2} = [] ∧
    grammar.outputs {joy with readings := [.ability]} = [] ∧
    grammar.outputs {joy with front := [.word "ut"]} = [] ∧
    grammar.outputs {joy with time := {joy.time with more := [⟨7,some 2⟩]}} = [] ∧
    grammar.outputs {joy with root := .pat,front := [.upa "ut",.upa "sam"]} = [] ∧
    ([.upa "ut"],"mAdizRu".toList) ∉ grammar.outputs joy ∧
    ([.upa "ut"],"madin".toList) ∉ grammar.outputs joy ∧
    ([],"SAmin".toList) ∉ grammar.outputs {joy with root := .sham,front := []} := by
  decide

end Panini.Whole.HabitKrt
