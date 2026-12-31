import Panini.Whole.AgentKrt
import Panini.Whole.PrefixStack
import Panini.Whole.PresentGrade
import Panini.Whole.Nominal
import Panini.Whole.Alternating
import Panini.Grammar.Phonemes

/-!
# Ghrā as a description and as the fixed designation of the tiger

The first Kāśikā reading of 3.1.137 requires a preverb. It gives
vijighraḥ and reports a prohibition on the śa of ghrā in a designation,
citing vyāghraḥ. Nyāsa traces the intervening śap and the substitution.
For the analysis vi + ā + ghrā + ka see also Vasu on the supplement.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.137.htm
* https://brijs.github.io/ashtadhyayi-explorer/sutra/3.1.137/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.136.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm

Scope: one resolved ghrā 'smell' and a whole proposed sequence vi or
vi + āṅ in the ordinary non-substantial senses outside karmapravacanīya
uses. Evidence gives the action occurrences each particle modifies.
Reject the entire proposed grouping if even one particle belongs elsewhere.
The role, the intended tiger designation (only with vi + ā), the masculine
reading, case and cardinal count are supplied. Only śa versus ka is tried.
Adopt the final-a convention of PresentGrade for the cited jighra and
apply internal pararūpa twice. The descriptive vi + ā branch and cases
beyond the two attested nominatives are predictions. No other roots,
prefix orders, competing agent families, feminine forms, accent or external
sandhi. AgentNouns treated ud + ghrā and had no naming veto in its short
suffix choice. AgentKrt studied other entries and ka versus ṇa.

The scans of the two link lists are structural. One priority decision,
one stem substitution or deletion and at most two internal contacts
precede the terminating ordinary nominal grammar. No reapplication.
-/

namespace Panini.Whole.GivingStem
open Batch Certified Derivation
open KrtFormation (Role)
open PresentGrade (body)

structure Request where
  node : Nat
  vi : List Nat
  ang : Option (List Nat) := none
  tiger : Bool := false
  role : Role := .agent
  cas : B063.Case := .nom
  count : Nat := 1

def token (x : Request) (s : String) (ns : List Nat) :=
  Stack.marked ⟨x.node,.other "ghrā",false⟩ {word := s,related := ns}

def linked (x : Request) :=
  token x "vi" x.vi && match x.ang with
  | none => true
  | some ns => token x "ā" ns

def Linked (x : Request) :=
  x.node ∈ x.vi ∧ ∀ ns, x.ang = some ns → x.node ∈ ns

theorem linked_iff (x : Request) : linked x = true ↔ Linked x := by
  have vi : "vi" ∈ B015.pradi := by decide
  have ang : "ā" ∈ B015.pradi := by decide
  cases h : x.ang <;> simp [linked,Linked,h,token,Stack.marked_iff,Stack.Member,vi,ang]

def keys (x : Request) := "vi" :: x.ang.toList.map fun _ => "ā"

def entry (x : Request) : KrtFormation.Input :=
  {key := "ghrā",sounds := [.c "gh",.c "r",.longA],gender := .m,
   preverbs := if linked x then keys x else [],
   features := if x.tiger then [.name] else []}

inductive Affix where
  | ka | sha
  deriving DecidableEq

def citation : Affix → List B008.Phone
  | .ka => AgentKrt.citation .ka
  | .sha => [.c .sh,B008.oral .a]

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def label (a : Affix) := Markers.spell (citation a)

def ask (x : Request) (a : Affix) : KrtFormation.Query :=
  ⟨entry x,KrtFormation.assemble (entry x) x.role (label a)⟩

def special (x : Request) := KrtFormation.run KrtFormation.prefixedSha (ask x .sha)
def regular (x : Request) := KrtFormation.run KrtFormation.prefixedKa (ask x .ka)
def Agent (x : Request) := Linked x ∧ x.role = .agent

-- connects: Panini.Whole.PrefixStack | Panini.Certified.KrtFormation | competition | Both grants need a real action link. The naming veto removes only śa.
theorem competition (x : Request) :
    (special x = true ↔ Agent x ∧ x.tiger = false) ∧
    (regular x = true ↔ Agent x) := by
  have ps : (entry x).preverbs ≠ [] ↔ Linked x := by
    simp [entry,keys,linked_iff]
  have last : ∃ pre, (entry x).sounds = pre ++ [.longA] :=
    ⟨[.c "gh",.c "r"],rfl⟩
  have parsed (a : Affix) : KrtFormation.Parses (ask x a) .agent (label a) ↔
      x.role = .agent := by
    rw [← KrtFormation.parses_iff]
    simp [ask,KrtFormation.assemble]
  rw [special,regular,KrtFormation.exactPrefixedSha.iff_spec,
      KrtFormation.exactPrefixedKa.iff_spec]
  change (( (entry x).preverbs ≠ [] ∧ _ ∧ _ ∧
      KrtFormation.Parses (ask x .sha) .agent (label .sha)) ↔ _) ∧
    (((entry x).preverbs ≠ [] ∧ (∃ pre, (entry x).sounds = pre ++ [.longA]) ∧
      KrtFormation.Parses (ask x .ka) .agent (label .ka)) ↔ _)
  rw [ps,parsed,parsed]
  simp only [last,true_and]
  cases h : x.tiger <;> simp [ask,entry,h,Agent]

def Domain (x : Request) :=
  Agent x ∧ (x.tiger = true → x.ang ≠ none) ∧ 0 < x.count

def Winner (x : Request) (a : Affix) :=
  Domain x ∧ ((a = .sha ∧ x.tiger = false) ∨ (a = .ka ∧ x.tiger = true))

def choose (x : Request) : Option Affix :=
  if x.count == 0 || (x.tiger && x.ang.isNone) then none
  else if special x then some .sha
  else if regular x then some .ka else none

theorem priority (x : Request) (a : Affix) : choose x = some a ↔ Winner x a := by
  by_cases h : Agent x
  · have hk := (competition x).2.mpr h
    cases b : x.tiger
    · have hs := (competition x).1.mpr ⟨h,b⟩
      cases a <;> simp [choose,hs,Winner,Domain,b,h,Nat.pos_iff_ne_zero]
    · have hs : ¬special x = true := fun k => by
        have bad := ((competition x).1.mp k).2
        simp [b] at bad
      cases a <;>
        simp [choose,hs,hk,Winner,Domain,b,h,Nat.pos_iff_ne_zero,not_or,and_comm]
  · have hk := mt (competition x).2.mp h
    have hs : ¬special x = true := fun k => h ((competition x).1.mp k).1
    simp [choose,hs,hk,Winner,Domain,h]

/-! The audible vowel alone cannot license śap. -/

def primary (a : Affix) := PresentGrade.designation (log a)
def remainder (a : Affix) : Absolutives.Designation :=
  {primary a with out := [.ardhadhatuka]}

def offer (ps : List String) (a : Affix) :=
  PastStems.trial
    {root := .lex "ghrā", form := .vocalized [.c "gh",.c "r"] .longA [],
     preverbs := ps, next := .other (label a), current := none,
     sarva := Absolutives.assigns (primary a) .sarvadhatuka} .sap

def insertSign (ps : List String) (a : Affix) :=
  PastStems.run PastStems.sap (offer ps a)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | insertion | A deleted ś on the nonfinite agent suffix suffices for the vacant bhvādi slot to receive śap.
theorem insertion (ps : List String) (a : Affix) :
    insertSign ps a = true ↔ Absolutives.SarvaSpec (primary a) := by
  have given : PastStems.Gives (offer ps a) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [insertSign,PastStems.exactSap.iff_spec,PastStems.Sap,and_iff_left given]
  simp only [PastStems.Stem,PastStems.Vacant,PastStems.Agent,offer,PastStems.trial,
    Absolutives.exactSarva.iff_spec]
  simp

theorem contrast (ps : List String) (a : Affix) :
    body (log a) = "a" ∧ (insertSign ps a = true ↔ a = .sha) ∧
    (Absolutives.RemainderSpec (remainder a) ↔ a = .ka) := by
  rw [insertion,← Absolutives.exactSarva.iff_spec,← Absolutives.exactRemainder.iff_spec]
  cases a <;> decide

def sign (ps : List String) (a : Affix) :=
  PresentGrade.parseSign (offer ps a).out.slot

def theme (l : Markers.Log) (w : String) : RootGrades.Theme :=
  ⟨.ghra,PresentGrade.initial l,false,w⟩

def substitute (l : Markers.Log) :=
  B174.substitutions[B174.themeRoots.idxOf RootGrades.Thematic.ghra.key]?.filter
    fun w => RootGrades.themeRun (theme l w)

theorem substitute_iff (l : Markers.Log) (w : String) :
    substitute l = some w ↔ RootGrades.ThemeChange (theme l w) := by
  rw [← RootGrades.exactThemes.iff_spec]
  have e : RootGrades.themeRun (theme l w) = true → w = "jighra" := by
    rw [RootGrades.exactThemes.iff_spec]
    simp [RootGrades.ThemeChange,theme]
  change (some "jighra").filter _ = some w ↔ _
  by_cases h : w = "jighra"
  · subst w
    simp [Option.filter]
  · have k := mt e h
    simp [Option.filter,k,Ne.symm h]

def join (l r : String) :=
  if r = "a" then (PresentGrade.edge l).bind fun t =>
    (PresentGrade.contact t.1 t.2).map (· ++ r)
  else none

def Joined (l r w : String) :=
  r = "a" ∧ ∃ p sym f, PresentGrade.edge l = some (p,sym) ∧
    PresentGrade.Contact p sym f ∧ w = f ++ r

theorem join_iff (l r w : String) : join l r = some w ↔ Joined l r w := by
  by_cases h : r = "a"
  · simp [join,Joined,h,Option.bind_eq_some,Option.map_eq_some,PresentGrade.contact_iff,
      eq_comm (a := w)]
  · simp [join,Joined,h]

def expand (l : Markers.Log) (a : Affix) :=
  (substitute l).bind fun b => (join b (body l)).bind fun t => join t (body (log a))

def Expanded (l : Markers.Log) (a : Affix) (w : String) :=
  ∃ b t, RootGrades.ThemeChange (theme l b) ∧ Joined b (body l) t ∧
    Joined t (body (log a)) w

-- connects: Panini.Certified.RootGrades | Panini.Whole.PresentGrade | expand_iff | The initial marker of śap selects the substitute whose last vowel must join first śap and then the audible kṛt.
theorem expand_iff (l : Markers.Log) (a : Affix) (w : String) :
    expand l a = some w ↔ Expanded l a w := by
  simp only [expand,Option.bind_eq_some,substitute_iff,join_iff,Expanded]
  exact ⟨fun ⟨b,e,t,j,k⟩ => ⟨b,t,e,j,k⟩,fun ⟨b,t,e,j,k⟩ => ⟨b,e,t,j,k⟩⟩

def edge (a : Affix) (b : List Char) : StemChanges.Edge :=
  ⟨['G','r'],'A',
    {tag := .other,sounds := (body (log a)).toList,marks := (remainder a).markers,
     secondary := Absolutives.assigns (remainder a) .ardhadhatuka},b⟩

def cut (a : Affix) :=
  let e := edge a ['G','r']
  if StemChanges.aLopa e then
    (Grammar.Phonemes.slpToIAST? (String.mk e.out)).map (· ++ body (log a))
  else none

def Cut (a : Affix) (w : String) :=
  ∃ b f, StemChanges.ALopa (edge a b) ∧
    Grammar.Phonemes.slpToIAST? (String.mk b) = some f ∧ w = f ++ body (log a)

theorem cut_iff (a : Affix) (w : String) : cut a = some w ↔ Cut a w := by
  simp only [cut]
  constructor
  · split
    · rename_i h
      intro e
      obtain ⟨f,u,g⟩ := Option.map_eq_some.mp e
      exact ⟨_,f,(StemChanges.exactALopa.iff_spec _).mp h,u,g.symm⟩
    · simp
  · rintro ⟨b,f,h,u,g⟩
    have hb : b = ['G','r'] := h.2.2.2.2
    subst b
    rw [if_pos ((StemChanges.exactALopa.iff_spec _).mpr h)]
    exact Option.map_eq_some.mpr ⟨f,u,g.symm⟩

def changeRoot (ps : List String) (a : Affix) :=
  if insertSign ps a then expand (sign ps a) a else cut a

def Changed (ps : List String) (a : Affix) (w : String) :=
  (Absolutives.SarvaSpec (primary a) ∧ Expanded (sign ps a) a w) ∨
  (Absolutives.RemainderSpec (remainder a) ∧ Cut a w)

-- connects: Panini.Certified.PastStems | Panini.Certified.StemChanges | change_iff | The nonfinite classification separates insertion and lexical substitution from k-marked ā loss.
theorem change_iff (ps : List String) (a : Affix) (w : String) :
    changeRoot ps a = some w ↔ Changed ps a w := by
  simp only [changeRoot,Changed,← insertion ps,(contrast ps a).2.1,(contrast ps a).2.2]
  cases a <;> simp [expand_iff,cut_iff]

def result : Affix → String
  | .sha => "jighra"
  | .ka => "ghra"

theorem changed (ps : List String) (a : Affix) (w : String) :
    Changed ps a w ↔ w = result a := by
  have h : changeRoot ps a = some (result a) := by
    simp only [changeRoot,(contrast ps a).2.1]
    cases a <;> rfl
  rw [← change_iff,h,Option.some.injEq,eq_comm]

/-! The two eligible sequences reach a consonant-initial stem. Only
the contact inside vi + ā involves a vowel junction here. -/

def boundary : Sandhi.Window :=
  ⟨Sandhi.basic .i,Sandhi.aa,true,[Sandhi.basic .y,Sandhi.aa]⟩

def initial (x : Request) : Option String :=
  if x.ang.isSome then
    if Sandhi.beforeVowel Sandhi.yan boundary then some "vyā" else none
  else some "vi"

def Initial (x : Request) (p : String) :=
  (x.ang = none ∧ p = "vi") ∨ (x.ang ≠ none ∧ p = "vyā")

theorem initial_iff (x : Request) (p : String) : initial x = some p ↔ Initial x p := by
  have h : Sandhi.BeforeVowel Sandhi.yanRows boundary :=
    ⟨rfl,by decide, .intro .i ⟨[Sandhi.basic .y],rfl,by decide,rfl⟩⟩
  rw [initial,if_pos ((Sandhi.exactGlide.iff_spec boundary).mpr h)]
  cases e : x.ang <;> simp [Initial,e,eq_comm]

def nominal (x : Request) (p b : String) : Nominal.Request :=
  ⟨p ++ b,.masc,x.cas,x.count⟩

def prepare (x : Request) :=
  (choose x).bind fun a =>
    (changeRoot (keys x) a).bind fun b =>
      (initial x).map fun p => (a,nominal x p b)

def Formed (x : Request) (a : Affix) (m : Nominal.Request) :=
  Winner x a ∧ ∃ b p, Changed (keys x) a b ∧ Initial x p ∧ m = nominal x p b

-- connects: Panini.Certified.KrtFormation | Panini.Certified.RootGrades | prepare_iff | The naming prohibition blocks the śit substitution on the very ghrā that qualified for the general ka.
theorem prepare_iff (x : Request) (a : Affix) (m : Nominal.Request) :
    prepare x = some (a,m) ↔ Formed x a m := by
  unfold prepare
  constructor
  · intro k
    obtain ⟨a',h,v⟩ := Option.bind_eq_some.mp k
    obtain ⟨b,e,u⟩ := Option.bind_eq_some.mp v
    obtain ⟨p,i,g⟩ := Option.map_eq_some.mp u
    change (a',nominal x p b) = (a,m) at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact ⟨(priority ..).mp h,b,p,(change_iff ..).mp e,(initial_iff ..).mp i,rfl⟩
  · rintro ⟨h,b,p,e,i,rfl⟩
    exact Option.bind_eq_some.mpr ⟨a,(priority ..).mpr h,
      Option.bind_eq_some.mpr ⟨b,(change_iff ..).mpr e,
        Option.map_eq_some.mpr ⟨p,(initial_iff ..).mpr i,rfl⟩⟩⟩

def lead (x : Request) := if x.ang.isSome then "vyā" else "vi"

theorem formed_iff (x : Request) (a : Affix) (m : Nominal.Request) :
    Formed x a m ↔ Winner x a ∧ m = nominal x (lead x) (result a) := by
  have law (p : String) : Initial x p ↔ p = lead x := by
    cases h : x.ang <;> simp [Initial,lead,h]
  simp [Formed,changed,law]

def formation : Pass Request Affix Nominal.Request where
  accepts := Domain
  allows := Formed
  run x := (prepare x).toList
  checked x a m := by rw [Option.mem_toList,Option.mem_def,prepare_iff]
  progress x := by
    simp only [formed_iff,exists_eq_right]
    constructor
    · intro h
      cases e : x.tiger
      · exact ⟨.sha,h,.inl ⟨rfl,e⟩⟩
      · exact ⟨.ka,h,.inr ⟨rfl,e⟩⟩
    · rintro ⟨_,h,_⟩
      exact h

theorem supported (x : Request) (a : Affix) :
    ∃ b, Nominal.BaseOf (nominal x (lead x) (result a)).stem b := by
  refine ⟨(lead x ++ result a).dropRight 1,?_⟩
  rw [← Nominal.parse_iff]
  simp only [nominal,lead]
  cases x.ang.isSome <;> cases a <;> decide

theorem safe : formation.Feeds (Nominal.grammar false) := by
  intro x a m h
  obtain ⟨win,rfl⟩ := (formed_iff x a m).mp h
  exact ⟨supported x a,win.1.2.2⟩

def grammar := formation.chain (Nominal.grammar false) safe

theorem history_iff (x : Request) (a : Affix) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((a,m,h),w) ∈ grammar.run x ↔ Formed x a m ∧ Nominal.Licenses m h w :=
  grammar.checked x (a,m,h) w

/-- Analyze the final spelling by the independent paradigm and require
that the very same number and case apply to the licensed lexical stem. -/
def Reading (x : Request) (w : String) :=
  ∃ a b p n, Winner x a ∧ Changed (keys x) a b ∧ Initial x p ∧
    Nominal.Numbered x.count n ∧ (x.cas,n) ∈ Grammar.Paradigm.analyze (p ++ b) .masc w

-- connects: Panini.Certified.KrtFormation | Panini.Whole.Nominal | sound_complete | Only a stem with the correct naming status and action links enters the masculine paradigm at the requested count and case.
-- connects: Panini.Certified.StemChanges | Panini.Certified.RootGrades | sound_complete | The two derivations of the final a retain incompatible environments for ā deletion and jighra.
theorem sound_complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,m,h⟩,k⟩
    change Formed x a m ∧ Nominal.Licenses m h w at k
    obtain ⟨⟨win,b,p,e,i,rfl⟩,v⟩ := k
    obtain ⟨n,g,t⟩ := (Nominal.inverse _ _).mp ⟨h,v⟩
    exact ⟨a,b,p,n,win,e,i,g,t⟩
  · rintro ⟨a,b,p,n,win,e,i,g,t⟩
    obtain ⟨h,v⟩ := (Nominal.inverse (nominal x p b) w).mpr ⟨n,g,t⟩
    exact ⟨(a,nominal x p b,h),⟨win,b,p,e,i,rfl⟩,v⟩

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues (x : Request) (a : Affix) (h : Winner x a) :
    ∃ t w, ((a,nominal x (lead x) (result a),t),w) ∈ grammar.run x :=
  formation.continues _ safe ((formation.checked x a _).mpr
    ((formed_iff ..).mpr ⟨h,rfl⟩))

theorem bound (x : Request) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  change (((prepare x).toList.map Prod.snd).flatMap _).length ≤ 2
  cases e : prepare x with
  | none => simp
  | some pair =>
    obtain ⟨a,m⟩ := pair
    obtain ⟨k,rfl⟩ := (formed_iff x a m).mp ((prepare_iff ..).mp e)
    obtain ⟨b,f⟩ := supported x a
    obtain ⟨n,g⟩ := (Alternating.has_number _).mp k.1.2.2
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Pass.outputs,List.length_map]
    rw [Nominal.multiplicity false _ b n f g]
    split <;> decide

def ordinary : Request := {node := 3,vi := [1,3]}
def doublePreverb : Request := {ordinary with ang := some [3,4]}
def tiger : Request := {doublePreverb with tiger := true}

theorem attested :
    grammar.outputs ordinary = ["vijighraḥ"] ∧
    grammar.outputs tiger = ["vyāghraḥ"] := by decide +kernel

theorem predictions :
    grammar.outputs doublePreverb = ["vyājighraḥ"] ∧
    grammar.outputs {tiger with cas := .instr} = ["vyāghreṇa"] ∧
    grammar.outputs {tiger with cas := .instr,count := 4} = ["vyāghraiḥ"] ∧
    grammar.outputs {ordinary with cas := .abl} = ["vijighrāt","vijighrād"] :=
  by decide +kernel

theorem controls :
    ¬Reading tiger "vyājighraḥ" ∧ ¬Reading doublePreverb "vyāghraḥ" ∧
    grammar.outputs {tiger with ang := some [4]} = [] ∧
    grammar.outputs {ordinary with vi := [1]} = [] ∧
    grammar.outputs {ordinary with tiger := true} = [] ∧
    grammar.outputs {ordinary with role := .object} = [] ∧
    grammar.outputs {tiger with count := 0} = [] := by
  rw [← sound_complete,← sound_complete,attested.2,predictions.1]
  decide +kernel

end Panini.Whole.GivingStem
