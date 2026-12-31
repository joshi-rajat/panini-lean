import Panini.Whole.Pass
import Panini.Derivation.Markers
import Panini.Grammar.Phonemes
import Panini.Certified.KrtFormation
import Panini.Certified.ActionRelations
import Panini.Certified.Absolutives
import Panini.Certified.EndingChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi

/-!
# The four contacts of ci and lū in the Kāśikā on 6.1.78

Derive the unaccented stems of cayana, lavana, cāyaka and lāvaka.
The first pass selects a marked kṛt, parses its citation and applies 7.1.1.
The second uses both parts of this analysis. Deleted ṇ licenses vṛddhi
even where general guṇa is possible. The new initial a allows e/o/ai/au
to expand and the whole suffix, including its initial vowel, survives.

* Kāśikā on the agent alternative ṇvul and the neuter action alternative lyuṭ
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.115.htm
* Kāśikā and Nyāsa on nasal glides, retained marker information and grade
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* The four examples in the Kāśikā, with the project's numbering
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm

Scope is bare ciñ in gathering or lūñ in cutting, ordinary masculine
agent or neuter action, no companion, prefix, accent, inflection or
other competing provisions. In particular tṛc and kta are outside the
chosen branches. The lexicon supplies the root analysis. As in
Certified.EndingChanges, nasal positions concern the marker-free
recitation and only membership of position zero matters. The glide's
nasality is independent of the vowel feature used by the it parser.
Input keys and markers are IAST, phonemic output is SLP1.

Two acyclic passes. The first scans a four-phone citation and a finite
nasal index list. The second computes one grade and one optional ec
expansion. All further maps and scans use finite lists.
-/

namespace Panini.Whole.YuVuStem
open Certified Batch Derivation
open B008 (Phone oral)
open VerbAlternation (Text)

inductive Root where | ci | lu
  deriving DecidableEq

def key : Root → String
  | .ci => "ciñ" | .lu => "lūñ"

def radical : Root → String
  | .ci => "ci" | .lu => "lū"

def initial : Root → Char
  | .ci => 'c' | .lu => 'l'

def finalVowel : Root → Char
  | .ci => 'i' | .lu => 'U'

inductive Affix where | nvul | lyut
  deriving DecidableEq

structure Request where
  root : Root
  sense : ActionRelations.Sense
  gender : ActionRelations.Gender
  nasalAt : List Nat

def Granted (x : Request) : Affix → Prop
  | .nvul => x.sense = .agent ∧ x.gender = .masc
  | .lyut => x.sense = .action ∧ x.gender = .neut

def Domain (x : Request) :=
  (Granted x .nvul ∨ Granted x .lyut) ∧ 0 ∈ x.nasalAt

def citation : Affix → List Phone
  | .nvul => [.c (.stop .retroflex .nasal),.c .v,oral .u,.c .l]
  | .lyut => [.c .l,.c .y,oral .u,.c (.stop .retroflex .voiceless)]

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def residue (a : Affix) := (Markers.spell (Markers.audible (log a))).toList
def deleted (a : Affix) := (Markers.spell (Markers.deleted (log a))).toList

theorem citations (a : Affix) :
    Markers.source (log a) = citation a ∧
    Markers.spell (citation a) = (if a = .nvul then "ṇvul" else "lyuṭ") ∧
    residue a = (if a = .nvul then ['v','u'] else ['y','u']) ∧
    deleted a = (if a = .nvul then ['ṇ','l'] else ['l','ṭ']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl,rfl⟩

def agentQuery (x : Request) : KrtFormation.Query :=
  let i : KrtFormation.Input := {key := key x.root, gender := .m}
  let role := if x.sense == .agent then KrtFormation.Role.agent else .action
  ⟨i,KrtFormation.assemble i role (Markers.spell (citation .nvul))⟩

def actionQuery (x : Request) : ActionRelations.Query :=
  let i : ActionRelations.Input :=
    {key := key x.root, sounds := radical x.root, gender := x.gender,
     sense := x.sense, transitive := true}
  ⟨i,i.left,i.sounds,ActionRelations.add .lyut⟩

def grant (x : Request) : Affix → Bool
  | .nvul => x.gender == .masc && KrtFormation.run KrtFormation.agents (agentQuery x)
  | .lyut => ActionRelations.applyOne ActionRelations.neuterLyutTest .lyut .ordinary
      (actionQuery x)

theorem grant_iff (x : Request) (a : Affix) : grant x a = true ↔ Granted x a := by
  cases a with
  | nvul =>
    rw [grant,Bool.and_eq_true,KrtFormation.exactAgents.iff_spec]
    simp [agentQuery,KrtFormation.Parses,KrtFormation.assemble,Granted,
      (citations .nvul).2.1,and_comm]
  | lyut =>
    rw [grant,ActionRelations.exactNeuterLyut.iff_spec]
    simp [actionQuery,ActionRelations.NeuterLyutReading,ActionRelations.NeuterAction,
      ActionRelations.Gives,ActionRelations.Result,ActionRelations.add,Granted,and_comm]

def select (x : Request) := if x.sense == .agent then Affix.nvul else .lyut

theorem selected (x : Request) (a : Affix) (h : Granted x a) : select x = a := by
  cases a <;> simp [select,h.1]

def trial (x : Request) (a : Affix) (b : Text) : EndingChanges.Glide :=
  ⟨.afterRoot,residue a,x.nasalAt,b⟩

def replacement (a : Affix) : Text :=
  if (residue a).head? == some 'y' then ['a','n','a'] else ['a','k','a']

theorem replaces (x : Request) (a : Affix) (b : Text) :
    EndingChanges.YuVu (trial x a b) ↔ 0 ∈ x.nasalAt ∧ b = replacement a := by
  cases a <;> simp [EndingChanges.YuVu,trial,replacement,(citations _).2.2.1]

structure Base where
  root : Root
  affix : Affix
  text : Text

def Intro (x : Request) (a : Affix) (m : Base) :=
  Granted x a ∧ m.root = x.root ∧ m.affix = a ∧ EndingChanges.YuVu (trial x a m.text)

def enabled (x : Request) (a : Affix) :=
  grant x a && EndingChanges.glideRun (trial x a (replacement a))

def start (x : Request) : List (Affix × Base) :=
  let a := select x
  if enabled x a then [(a,⟨x.root,a,replacement a⟩)] else []

theorem enabled_iff (x : Request) (a : Affix) :
    enabled x a = true ↔ Granted x a ∧ 0 ∈ x.nasalAt := by
  simp [enabled,grant_iff,EndingChanges.exactYuVu.iff_spec,replaces]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.EndingChanges | start_iff | The ṇvul agent grant carries its own parsed glide to substitution.
-- connects: Panini.Certified.ActionRelations | Panini.Certified.EndingChanges | start_iff | The neuter action grant exposes the distinct lyuṭ residue to the same test.
theorem start_iff (x : Request) (a : Affix) (m : Base) :
    (a,m) ∈ start x ↔ Intro x a m := by
  rcases m with ⟨r,d,b⟩
  simp only [start,Intro,replaces]
  constructor
  · split
    · rename_i h
      simp only [List.mem_singleton,Prod.mk.injEq,Base.mk.injEq]
      rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨((enabled_iff ..).mp h).1,rfl,rfl,((enabled_iff ..).mp h).2,rfl⟩
    · simp
  · rintro ⟨ha,rfl,rfl,hn,rfl⟩
    rw [selected x _ ha,if_pos ((enabled_iff ..).mpr ⟨ha,hn⟩)]
    exact List.mem_singleton_self _

theorem intro_progress (x : Request) : Domain x ↔ ∃ a m, Intro x a m := by
  constructor
  · rintro ⟨h,n⟩
    obtain ⟨a,ha⟩ : ∃ a, Granted x a := h.elim (fun k => ⟨.nvul,k⟩) (fun k => ⟨.lyut,k⟩)
    exact ⟨a,⟨x.root,a,replacement a⟩,ha,rfl,rfl,(replaces ..).mpr ⟨n,rfl⟩⟩
  · rintro ⟨a,m,h,_,_,y⟩
    exact ⟨by cases a <;> simp [h],((replaces ..).mp y).1⟩

def first : Pass Request Affix Base :=
  ⟨Domain,Intro,start,start_iff,intro_progress⟩

/-! The ārdhadhātuka classification uses the log. The grade query sees
the same suffix after substitution. The unmarked guṇa path is barred
whenever the original affix has the vṛddhi marker. -/

def classification (a : Affix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := deleted a,out := [.ardhadhatuka]}

def suffix (m : Base) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (classification m.affix) .ardhadhatuka then .ardha else .other
   text := m.text
   marks := if (deleted m.affix).contains 'ṇ' then [.nn] else []}

def site (m : Base) (g : Text) : VerbAlternation.Site :=
  ⟨[initial m.root],finalVowel m.root,[],suffix m,g,false,false⟩

def Grade (m : Base) (g : Text) :=
  Absolutives.RemainderSpec (classification m.affix) ∧
  (VerbAlternation.Last (site m g) ∨
    (¬VerbAlternation.Marked (suffix m) ∧ VerbAlternation.Regular (site m g)))

def grade (m : Base) : Text :=
  initial m.root :: (if VerbAlternation.marked (suffix m)
    then VerbAlternation.vrddhi (finalVowel m.root) else B175.guna (finalVowel m.root))

-- connects: Panini.Certified.Absolutives | Panini.Certified.VerbAlternation | grade_iff | The parsed marker and the remainder class determine a single prioritized vowel grade.
theorem grade_iff (m : Base) (g : Text) : Grade m g ↔ g = grade m := by
  rw [Grade,← Absolutives.exactRemainder.iff_spec,← VerbAlternation.exactLast.iff_spec,
    ← VerbAlternation.marked_iff,← VerbAlternation.exactRegular.iff_spec]
  rcases m with ⟨r,a,b⟩
  cases r <;> cases a
  all_goals
    first
    | change true = true ∧ ((true && true && (true && (g == _))) = true ∨
        (¬ true = true) ∧ _) ↔ _
      simp
      rfl
    | change true = true ∧ (false = true ∨
        (¬ false = true) ∧ (true && true && (true && (g == _))) = true) ↔ _
      simp
      rfl

/-- Even a locally licensed guṇa does not survive on this ṇit branch. -/
theorem priority (r : Root) (b : Text) :
    let m : Base := ⟨r,.nvul,b⟩
    let g := initial r :: B175.guna (finalVowel r)
    VerbAlternation.Regular (site m g) ∧ ¬Grade m g := by
  dsimp only
  rw [← VerbAlternation.exactRegular.iff_spec,grade_iff]
  cases r <;> exact ⟨rfl,by intro h; cases h⟩

/-! The ec expansion keeps the entire right context. Each contact uses
the last sound actually produced by the grade and the first sound of
the new suffix. The second pass works with arbitrary suffix tails. -/

def read (c : Option Char) : Sandhi.Letter :=
  match c.bind Grammar.Phonemes.readChar? with
  | none => .accessory
  | some p => .ordinary (Grammar.Phonemes.to126 p)

def pieces (g : Text) := (read g.getLast?).base.bind Sandhi.ec

def window (g b : Text) (z : List Sandhi.Letter) : Sandhi.Window :=
  ⟨read g.getLast?,read b.head?,true,z ++ [read b.head?]⟩

def write (z : List Sandhi.Letter) : Text :=
  z.filterMap fun
    | .ordinary p => some (Integration.Strong.slp (Grammar.Phonemes.from126 p))
    | _ => none

def Contact (g b w : Text) :=
  ∃ z, Sandhi.BeforeVowel Sandhi.ecRows (window g b z) ∧
    w = g.dropLast ++ write z ++ b

def Onset (b : Text) := Sandhi.ac (read b.head?) = true

theorem contact_iff (g b w : Text) :
    Contact g b w ↔ Onset b ∧ ∃ z, pieces g = some z ∧ w = g.dropLast ++ write z ++ b := by
  simp only [Contact,← Sandhi.exactExpansion.iff_spec,Sandhi.beforeVowel,Sandhi.replaceFirst,
    Sandhi.test,window,Bool.and_eq_true,true_and,List.contains_iff_mem,List.mem_map,
    Option.mem_toList,List.append_cancel_right_eq,Onset,pieces]
  constructor
  · rintro ⟨z,⟨h,t,ht,e⟩,hw⟩
    subst t
    exact ⟨h,z,ht,hw⟩
  · rintro ⟨h,z,hz,hw⟩
    exact ⟨z,⟨h,z,hz,rfl⟩,hw⟩

def finish (m : Base) : List (Text × Text) :=
  let g := grade m
  if Sandhi.ac (read m.text.head?) then
    (pieces g).toList.map fun z => (g,g.dropLast ++ write z ++ m.text)
  else []

def Finished (m : Base) (g w : Text) := Grade m g ∧ Contact g m.text w

theorem finish_iff (m : Base) (g w : Text) :
    (g,w) ∈ finish m ↔ Finished m g w := by
  simp only [finish,Finished,grade_iff,contact_iff,Onset]
  split
  · rename_i h
    simp only [h,true_and,List.mem_map,Option.mem_toList,Prod.mk.injEq]
    constructor
    · rintro ⟨z,hz,rfl,rfl⟩
      exact ⟨rfl,z,hz,rfl⟩
    · rintro ⟨rfl,z,hz,rfl⟩
      exact ⟨z,hz,rfl,rfl⟩
  · rename_i h
    simp [h]

theorem expands (m : Base) : ∃ z, pieces (grade m) = some z := by
  rcases m with ⟨r,a,b⟩
  cases r <;> cases a <;> exact ⟨_,rfl⟩

theorem finish_progress (m : Base) : Onset m.text ↔ ∃ g w, Finished m g w := by
  constructor
  · intro onset
    obtain ⟨z,hz⟩ := expands m
    exact ⟨grade m,_,(grade_iff ..).mpr rfl,(contact_iff ..).mpr ⟨onset,z,hz,rfl⟩⟩
  · rintro ⟨g,w,_,h⟩
    exact ((contact_iff ..).mp h).1

def second : Pass Base Text Text :=
  ⟨fun m => Onset m.text,Finished,finish,finish_iff,finish_progress⟩

theorem feeds : first.Feeds second := by
  intro x a m h
  have e := ((replaces ..).mp h.2.2.2).2
  change Onset m.text
  rw [e]
  cases a <;> rfl

theorem unsubstituted (a : Affix) (g w : Text) : ¬Contact g (residue a) w := by
  intro h
  have t := ((contact_iff ..).mp h).1
  cases a <;> exact Bool.false_ne_true t

-- connects: Panini.Certified.EndingChanges | Panini.Certified.Sandhi | substitution_enables | Every licensed replacement exposes a vowel to ec, whereas the two raw residues block contact.
theorem substitution_enables {x : Request} {a : Affix} {m : Base} (h : Intro x a m) :
    (∃ w, Contact (grade m) m.text w) ∧ (∀ w, ¬Contact (grade m) (residue a) w) := by
  obtain ⟨g,w,hg,hc⟩ := (finish_progress m).mp (feeds x a m h)
  rw [(grade_iff m g).mp hg] at hc
  exact ⟨⟨w,hc⟩,unsubstituted a (grade m)⟩

def grammar := first.chain second feeds

/-- Independent witnesses may propose any suffix, substitution, grade or
stem. They use the very same suffix text at grading and at vowel contact. -/
def Stem (x : Request) (w : Text) :=
  ∃ a b g, Granted x a ∧ EndingChanges.YuVu (trial x a b) ∧
    Grade ⟨x.root,a,b⟩ g ∧ Contact g b w

-- connects: Panini.Certified.EndingChanges | Panini.Certified.VerbAlternation | sound_complete | The full stem relation tracks the two distinct recitations through prioritized grade and exposed vowel contact.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | sound_complete | Guṇa or vṛddhi determines which ec expansion precedes the entire 7.1.1 replacement.
theorem sound_complete (x : Request) (w : Text) : w ∈ grammar.outputs x ↔ Stem x w := by
  rw [grammar.realizes]
  change (∃ t : Affix × Base × Text, Intro x t.1 t.2.1 ∧ Finished t.2.1 t.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨a,⟨r,d,b⟩,g⟩,⟨ha,hr,hd,hy⟩,hg,hc⟩
    change r = x.root at hr
    change d = a at hd
    subst r d
    exact ⟨a,b,g,ha,hy,hg,hc⟩
  · rintro ⟨a,b,g,ha,hy,hg,hc⟩
    exact ⟨⟨a,⟨x.root,a,b⟩,g⟩,⟨ha,rfl,rfl,hy⟩,hg,hc⟩

theorem progress (x : Request) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem bound (x : Request) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  change (((start x).map Prod.snd).flatMap fun m => (finish m).map Prod.snd).length ≤ 1
  unfold start
  dsimp only
  split
  · simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_map,finish]
    split
    · rw [List.length_map]
      cases pieces _ <;> simp
    · decide
  · decide

def action (r : Root) : Request := ⟨r,.action,.neut,[0]⟩
def agent (r : Root) : Request := ⟨r,.agent,.masc,[0]⟩

theorem four_contacts :
    grammar.outputs (action .ci) = ["cayana".toList] ∧
    grammar.outputs (action .lu) = ["lavana".toList] ∧
    grammar.outputs (agent .ci) = ["cAyaka".toList] ∧
    grammar.outputs (agent .lu) = ["lAvaka".toList] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {(action .ci) with nasalAt := [1]} = [] ∧
    grammar.outputs {(agent .lu) with nasalAt := []} = [] ∧
    grammar.outputs {(action .lu) with gender := .masc} = [] ∧
    grammar.outputs {(agent .ci) with sense := .object} = [] ∧
    ¬Stem (agent .ci) "cayaka".toList ∧ ¬Stem (action .lu) "lAvana".toList := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [← sound_complete,four_contacts.2.2.1]
    decide
  · rw [← sound_complete,four_contacts.2.1]
    decide

end Panini.Whole.YuVuStem
